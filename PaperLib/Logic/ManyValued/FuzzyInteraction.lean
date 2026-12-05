module

public import PaperLib.Logic.ManyValued.FuzzyNumber

/-!
# Fuzzy Interactivity, Trapezoidal Fuzzy Numbers, Joint Constructions, and Weighted Quadrature

Extends `FuzzySet` and `FuzzyNumber` with binary non-interactivity, a three-way interactivity
taxonomy via main diagonals of hyperrectangles, trapezoidal fuzzy numbers, unimodal monotonicity,
unconditional forward extension inclusions, explicit joint membership constructions separating exact
cancellation from interval overestimation, and weighted fuzzy quadrature with composite trapezoidal
weights.

## Main declarations

- **Interactivity & diagonals**: `IsNonInteractiveMembership2`, `IsNonInteractiveAlphaCut2`,
  `isNonInteractiveMembership2_iff_isNonInteractiveAlphaCut2`, `IsInteractiveFuzzyFamily`,
  `IsInteractiveFuzzyPair`, `hyperrectangleMainDiagonal`, `rectangleMainDiagonal`,
  `zero_mem_rectangleMainDiagonal_iff`, `IsCompletelyInteractiveFuzzyFamily`,
  `IsCompletelyInteractiveFuzzyPair`, `IsPartiallyInteractiveFuzzyFamily`,
  `IsPartiallyInteractiveFuzzyPair`.
- **Trapezoidal numbers**: `trapezoidalMembership`, `continuous_trapezoidalMembership`,
  `isUnitIntervalValued_trapezoidalMembership`, `isNormalizedMembership_trapezoidalMembership`,
  `isConvexFuzzySet_trapezoidalMembership`, `isAdmissibleFuzzySet_trapezoidalMembership`,
  `alphaCut_trapezoidalMembership_eq_Icc`, `trapezoidalMembership_eq_triangularMembership`,
  `isPositiveFuzzySet_trapezoidalMembership`, `isNegativeFuzzySet_trapezoidalMembership`.
- **Unimodality, core & extension**: `fuzzyCore`, `alphaCut_one_eq_core`,
  `monotoneOn_Iic_of_isConvexFuzzySet`, `antitoneOn_Ici_of_isConvexFuzzySet`,
  `image_alphaCut_subset_alphaCut_extensionMembership`, `zadehExtensionMembership2`,
  `zadehExtensionMembership2_eq_zadehExtensionMembership`.
- **Joint constructions & quadrature**: `prodJointMembership2`,
  `alphaCut_prodJointMembership2_ssubset_prod`, `diagonalJointMembership`,
  `alphaCut_diagonalJointMembership`, `image_sub_prod_Icc_self`,
  `image_sub_rectangleMainDiagonal_self`, `image_div_prod_Icc_self`,
  `image_div_rectangleMainDiagonal_self`, `weightedFuzzyQuadratureSum`,
  `weightedFuzzyQuadratureAlphaCut`, `trapezoidalQuadratureWeight`,
  `sum_trapezoidalQuadratureWeight`.
-/

@[expose] public section

namespace FuzzySet

section InteractivityTaxonomy

variable {ι α₁ α₂ : Type*} {α : ι → Type*}

/-- Binary membership non-interactivity: `μJoint p = min (μ₁ p.1) (μ₂ p.2)` on `Z₁ ×ˢ Z₂`. -/
def IsNonInteractiveMembership2 (μJoint : α₁ × α₂ → ℝ) (μ₁ : α₁ → ℝ) (μ₂ : α₂ → ℝ)
    (Z₁ : Set α₁) (Z₂ : Set α₂) : Prop :=
  ∀ p ∈ Z₁ ×ˢ Z₂, μJoint p = min (μ₁ p.1) (μ₂ p.2)

@[simp, grind =] lemma isNonInteractiveMembership2_iff {μJ : α₁ × α₂ → ℝ} {μ₁ : α₁ → ℝ}
    {μ₂ : α₂ → ℝ} {Z₁ : Set α₁} {Z₂ : Set α₂} : IsNonInteractiveMembership2 μJ μ₁ μ₂ Z₁ Z₂ ↔
      ∀ p ∈ Z₁ ×ˢ Z₂, μJ p = min (μ₁ p.1) (μ₂ p.2) := Iff.rfl

/-- Binary $\alpha$-cut non-interactivity on `Z₁ ×ˢ Z₂` for all `a ∈ [0, 1]`. -/
def IsNonInteractiveAlphaCut2 [TopologicalSpace α₁] [TopologicalSpace α₂]
    (μJoint : α₁ × α₂ → ℝ) (μ₁ : α₁ → ℝ) (μ₂ : α₂ → ℝ) (Z₁ : Set α₁) (Z₂ : Set α₂) : Prop :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 → alphaCut μJoint (Z₁ ×ˢ Z₂) a = alphaCut μ₁ Z₁ a ×ˢ alphaCut μ₂ Z₂ a

@[simp, grind =] lemma isNonInteractiveAlphaCut2_iff [TopologicalSpace α₁] [TopologicalSpace α₂]
    {μJ : α₁ × α₂ → ℝ} {μ₁ : α₁ → ℝ} {μ₂ : α₂ → ℝ} {Z₁ : Set α₁} {Z₂ : Set α₂} :
    IsNonInteractiveAlphaCut2 μJ μ₁ μ₂ Z₁ Z₂ ↔ ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      alphaCut μJ (Z₁ ×ˢ Z₂) a = alphaCut μ₁ Z₁ a ×ˢ alphaCut μ₂ Z₂ a := Iff.rfl

/-- Equivalence of binary membership and $\alpha$-cut non-interactivity under unit-interval
bounds. -/
theorem isNonInteractiveMembership2_iff_isNonInteractiveAlphaCut2
    [TopologicalSpace α₁] [TopologicalSpace α₂] {μJ : α₁ × α₂ → ℝ} {μ₁ : α₁ → ℝ} {μ₂ : α₂ → ℝ}
    {Z₁ : Set α₁} {Z₂ : Set α₂} (hJ : IsUnitIntervalValued μJ (Z₁ ×ˢ Z₂))
    (h₁ : IsUnitIntervalValued μ₁ Z₁) (h₂ : IsUnitIntervalValued μ₂ Z₂) :
    IsNonInteractiveMembership2 μJ μ₁ μ₂ Z₁ Z₂ ↔ IsNonInteractiveAlphaCut2 μJ μ₁ μ₂ Z₁ Z₂ := by
  constructor
  · rintro h a ha0 -
    by_cases ha : 0 < a
    · ext p; simp only [mem_alphaCut_of_pos ha, Set.mem_prod]
      exact ⟨fun ⟨⟨p1, p2⟩, hle⟩ ↦ by
          rw [h p ⟨p1, p2⟩, le_min_iff] at hle; exact ⟨⟨p1, hle.1⟩, ⟨p2, hle.2⟩⟩,
        fun ⟨⟨p1, l1⟩, ⟨p2, l2⟩⟩ ↦ ⟨⟨p1, p2⟩, by rw [h p ⟨p1, p2⟩]; exact le_min l1 l2⟩⟩
    · obtain rfl : a = 0 := le_antisymm (not_lt.mp ha) ha0
      simp only [alphaCut_zero, ← closure_prod_eq]; congr 1; ext p
      simp only [mem_fuzzySupport, Set.mem_prod]
      exact ⟨fun ⟨⟨p1, p2⟩, hp⟩ ↦ by
          rw [h p ⟨p1, p2⟩, lt_min_iff] at hp; exact ⟨⟨p1, hp.1⟩, ⟨p2, hp.2⟩⟩,
        fun ⟨⟨p1, l1⟩, ⟨p2, l2⟩⟩ ↦ ⟨⟨p1, p2⟩, by rw [h p ⟨p1, p2⟩]; exact lt_min l1 l2⟩⟩
  · intro h p hp; let m := min (μ₁ p.1) (μ₂ p.2)
    have hm0 : 0 ≤ m := le_min (h₁.nonneg hp.1) (h₂.nonneg hp.2)
    have hm1 : m ≤ 1 := (min_le_left _ _).trans (h₁.le_one hp.1)
    apply le_antisymm
    · by_cases hpos : 0 < μJ p
      · have hm : p ∈ alphaCut μJ (Z₁ ×ˢ Z₂) (μJ p) := (mem_alphaCut_of_pos hpos).mpr ⟨hp, le_rfl⟩
        rw [h (μJ p) (hJ.nonneg hp) (hJ.le_one hp), Set.mem_prod, mem_alphaCut_of_pos hpos,
          mem_alphaCut_of_pos hpos] at hm
        exact le_min hm.1.2 hm.2.2
      · linarith
    · by_cases hpos : 0 < m
      · have hm : p ∈ alphaCut μ₁ Z₁ m ×ˢ alphaCut μ₂ Z₂ m :=
          ⟨(mem_alphaCut_of_pos hpos).mpr ⟨hp.1, min_le_left _ _⟩,
           (mem_alphaCut_of_pos hpos).mpr ⟨hp.2, min_le_right _ _⟩⟩
        rw [← h m hm0 hm1] at hm; exact ((mem_alphaCut_of_pos hpos).mp hm).2
      · linarith [hJ.nonneg hp]

/-- A finite nonempty fuzzy family is interactive if it fails membership non-interactivity. -/
def IsInteractiveFuzzyFamily [Fintype ι] [Nonempty ι] (μJoint : (∀ i, α i) → ℝ)
    (μ : ∀ i, α i → ℝ) (Z : ∀ i, Set (α i)) : Prop := ¬ IsNonInteractiveMembership μJoint μ Z

@[simp, grind =] lemma isInteractiveFuzzyFamily_iff [Fintype ι] [Nonempty ι]
    {μJ : (∀ i, α i) → ℝ} {μ : ∀ i, α i → ℝ} {Z : ∀ i, Set (α i)} :
    IsInteractiveFuzzyFamily μJ μ Z ↔ ¬ IsNonInteractiveMembership μJ μ Z := Iff.rfl

/-- `IsInteractiveFuzzyFamily` is equivalent to failing $\alpha$-cut non-interactivity. -/
theorem isInteractiveFuzzyFamily_iff_not_isNonInteractiveAlphaCut [Fintype ι] [Nonempty ι]
    [∀ i, TopologicalSpace (α i)] {μJ : (∀ i, α i) → ℝ} {μ : ∀ i, α i → ℝ} {Z : ∀ i, Set (α i)}
    (hJ : IsUnitIntervalValued μJ (Set.pi Set.univ Z)) (h : ∀ i, IsUnitIntervalValued (μ i) (Z i)) :
    IsInteractiveFuzzyFamily μJ μ Z ↔ ¬ IsNonInteractiveAlphaCut μJ μ Z :=
  not_congr (isNonInteractiveMembership_iff_isNonInteractiveAlphaCut hJ h)

/-- A pair of fuzzy sets is interactive if it fails binary membership non-interactivity. -/
def IsInteractiveFuzzyPair (μJoint : α₁ × α₂ → ℝ) (μ₁ : α₁ → ℝ) (μ₂ : α₂ → ℝ)
    (Z₁ : Set α₁) (Z₂ : Set α₂) : Prop := ¬ IsNonInteractiveMembership2 μJoint μ₁ μ₂ Z₁ Z₂

@[simp, grind =] lemma isInteractiveFuzzyPair_iff {μJ : α₁ × α₂ → ℝ} {μ₁ : α₁ → ℝ} {μ₂ : α₂ → ℝ}
    {Z₁ : Set α₁} {Z₂ : Set α₂} :
    IsInteractiveFuzzyPair μJ μ₁ μ₂ Z₁ Z₂ ↔ ¬ IsNonInteractiveMembership2 μJ μ₁ μ₂ Z₁ Z₂ := Iff.rfl

/-- `IsInteractiveFuzzyPair` is equivalent to failing binary $\alpha$-cut non-interactivity. -/
theorem isInteractiveFuzzyPair_iff_not_isNonInteractiveAlphaCut2
    [TopologicalSpace α₁] [TopologicalSpace α₂] {μJ : α₁ × α₂ → ℝ} {μ₁ : α₁ → ℝ} {μ₂ : α₂ → ℝ}
    {Z₁ : Set α₁} {Z₂ : Set α₂} (hJ : IsUnitIntervalValued μJ (Z₁ ×ˢ Z₂))
    (h₁ : IsUnitIntervalValued μ₁ Z₁) (h₂ : IsUnitIntervalValued μ₂ Z₂) :
    IsInteractiveFuzzyPair μJ μ₁ μ₂ Z₁ Z₂ ↔ ¬ IsNonInteractiveAlphaCut2 μJ μ₁ μ₂ Z₁ Z₂ :=
  not_congr (isNonInteractiveMembership2_iff_isNonInteractiveAlphaCut2 hJ h₁ h₂)

/-- The main diagonal segment connecting `l` to `u` in `ι → ℝ`. -/
def hyperrectangleMainDiagonal (l u : ι → ℝ) : Set (ι → ℝ) :=
  (fun t : ℝ ↦ fun i ↦ l i + t * (u i - l i)) '' Set.Icc (0 : ℝ) 1

lemma hyperrectangleMainDiagonal_def (l u : ι → ℝ) : hyperrectangleMainDiagonal l u =
    (fun t : ℝ ↦ fun i ↦ l i + t * (u i - l i)) '' Set.Icc (0 : ℝ) 1 := rfl

@[simp, grind =] lemma mem_hyperrectangleMainDiagonal_iff {l u x : ι → ℝ} :
    x ∈ hyperrectangleMainDiagonal l u ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, x i = l i + t * (u i - l i) := by
  simp only [hyperrectangleMainDiagonal_def, Set.mem_image, funext_iff]
  exact ⟨fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, fun i ↦ (hx i).symm⟩,
    fun ⟨t, ht, hx⟩ ↦ ⟨t, ht, fun i ↦ (hx i).symm⟩⟩

lemma left_mem_hyperrectangleMainDiagonal (l u : ι → ℝ) : l ∈ hyperrectangleMainDiagonal l u :=
  mem_hyperrectangleMainDiagonal_iff.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ ↦ by ring⟩

lemma right_mem_hyperrectangleMainDiagonal (l u : ι → ℝ) : u ∈ hyperrectangleMainDiagonal l u :=
  mem_hyperrectangleMainDiagonal_iff.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, fun _ ↦ by ring⟩

/-- For `l ≤ u`, `hyperrectangleMainDiagonal l u` lies in the box `∏ [l i, u i]`. -/
theorem hyperrectangleMainDiagonal_subset_pi_Icc {l u : ι → ℝ} (h : ∀ i, l i ≤ u i) :
    hyperrectangleMainDiagonal l u ⊆ Set.pi Set.univ (fun i ↦ Set.Icc (l i) (u i)) := by
  intro x hx i _; obtain ⟨t, ⟨ht0, ht1⟩, hxi⟩ := mem_hyperrectangleMainDiagonal_iff.mp hx
  rw [hxi i]; exact ⟨by nlinarith [h i], by nlinarith [h i]⟩

/-- The main diagonal segment connecting `(l₁, l₂)` to `(u₁, u₂)` in `ℝ × ℝ`. -/
def rectangleMainDiagonal (l₁ u₁ l₂ u₂ : ℝ) : Set (ℝ × ℝ) :=
  (fun t : ℝ ↦ (l₁ + t * (u₁ - l₁), l₂ + t * (u₂ - l₂))) '' Set.Icc (0 : ℝ) 1

lemma rectangleMainDiagonal_def (l₁ u₁ l₂ u₂ : ℝ) : rectangleMainDiagonal l₁ u₁ l₂ u₂ =
    (fun t : ℝ ↦ (l₁ + t * (u₁ - l₁), l₂ + t * (u₂ - l₂))) '' Set.Icc (0 : ℝ) 1 := rfl

@[simp, grind =] lemma mem_rectangleMainDiagonal_iff {l₁ u₁ l₂ u₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ rectangleMainDiagonal l₁ u₁ l₂ u₂ ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, p.1 = l₁ + t * (u₁ - l₁) ∧ p.2 = l₂ + t * (u₂ - l₂) := by
  simp only [rectangleMainDiagonal_def, Set.mem_image, Prod.ext_iff]
  exact ⟨fun ⟨t, ht, h1, h2⟩ ↦ ⟨t, ht, h1.symm, h2.symm⟩,
    fun ⟨t, ht, h1, h2⟩ ↦ ⟨t, ht, h1.symm, h2.symm⟩⟩

lemma left_mem_rectangleMainDiagonal (l₁ u₁ l₂ u₂ : ℝ) :
    (l₁, l₂) ∈ rectangleMainDiagonal l₁ u₁ l₂ u₂ :=
  mem_rectangleMainDiagonal_iff.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, by ring, by ring⟩

lemma right_mem_rectangleMainDiagonal (l₁ u₁ l₂ u₂ : ℝ) :
    (u₁, u₂) ∈ rectangleMainDiagonal l₁ u₁ l₂ u₂ :=
  mem_rectangleMainDiagonal_iff.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, by ring, by ring⟩

/-- For `l₁ ≤ u₁` and `l₂ ≤ u₂`, `rectangleMainDiagonal l₁ u₁ l₂ u₂ ⊆ [l₁, u₁] × [l₂, u₂]`. -/
theorem rectangleMainDiagonal_subset_prod_Icc {l₁ u₁ l₂ u₂ : ℝ} (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂) :
    rectangleMainDiagonal l₁ u₁ l₂ u₂ ⊆ Set.Icc l₁ u₁ ×ˢ Set.Icc l₂ u₂ := by
  intro p hp; obtain ⟨t, ⟨ht0, ht1⟩, hp1, hp2⟩ := mem_rectangleMainDiagonal_iff.mp hp
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- For `l₁ ≤ u₁`, `l₂ ≤ u₂`, `(0, 0)` lies on the main diagonal iff `lᵢ ≤ 0 ≤ uᵢ` and
`l₁ * u₂ = l₂ * u₁`. -/
theorem zero_mem_rectangleMainDiagonal_iff {l₁ u₁ l₂ u₂ : ℝ} (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂) :
    (0 : ℝ × ℝ) ∈ rectangleMainDiagonal l₁ u₁ l₂ u₂ ↔
      l₁ ≤ 0 ∧ 0 ≤ u₁ ∧ l₂ ≤ 0 ∧ 0 ≤ u₂ ∧ l₁ * u₂ = l₂ * u₁ := by
  rw [mem_rectangleMainDiagonal_iff]
  refine ⟨fun ⟨t, ⟨ht0, ht1⟩, h01, h02⟩ ↦ ?_, fun ⟨hl1, hu1, hl2, hu2, hcross⟩ ↦ ?_⟩
  · simp only [Prod.fst_zero, Prod.snd_zero] at h01 h02
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · by_cases hlt1 : l₁ < u₁
    · have hp : 0 < u₁ - l₁ := sub_pos.mpr hlt1
      refine ⟨-l₁ / (u₁ - l₁), ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩,
        ?_, ?_⟩
      · simp only [Prod.fst_zero]; field_simp; ring
      · simp only [Prod.snd_zero]; field_simp
        linarith [show l₂ * (u₁ - l₁) - l₁ * (u₂ - l₂) = l₂ * u₁ - l₁ * u₂ by ring]
    · obtain rfl : l₁ = u₁ := le_antisymm h₁ (not_lt.mp hlt1)
      have hl10 : l₁ = 0 := le_antisymm hl1 hu1
      by_cases hlt2 : l₂ < u₂
      · have hp : 0 < u₂ - l₂ := sub_pos.mpr hlt2
        refine ⟨-l₂ / (u₂ - l₂),
          ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩, by simp [hl10], ?_⟩
        simp only [Prod.snd_zero]; field_simp; ring
      · obtain rfl : l₂ = u₂ := le_antisymm h₂ (not_lt.mp hlt2)
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hl10], by simp [le_antisymm hl2 hu2]⟩

/-- For `l ≤ u`, `rectangleMainDiagonal l u l u` equals the diagonal image of `Set.Icc l u`. -/
theorem rectangleMainDiagonal_self_eq_image_diag {l u : ℝ} (h : l ≤ u) :
    rectangleMainDiagonal l u l u = (fun z : ℝ ↦ (z, z)) '' Set.Icc l u := by
  ext p; rw [mem_rectangleMainDiagonal_iff, Set.mem_image]
  refine ⟨fun ⟨t, ⟨ht0, ht1⟩, hp1, hp2⟩ ↦
      ⟨l + t * (u - l), ⟨by nlinarith, by nlinarith⟩, Prod.ext hp1.symm hp2.symm⟩,
    fun ⟨z, ⟨hl, hu⟩, hp⟩ ↦ ?_⟩
  subst hp; by_cases hlt : l < u
  · have hp : 0 < u - l := sub_pos.mpr hlt
    refine ⟨(z - l) / (u - l), ⟨div_nonneg (by linarith) hp.le,
      (div_le_one hp).mpr (by linarith)⟩, ?_, ?_⟩ <;> field_simp <;> ring
  · obtain rfl : l = u := le_antisymm h (not_lt.mp hlt)
    obtain rfl : z = l := le_antisymm hu hl
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by ring, by ring⟩

/-- When `l₁ < u₁` and `l₂ < u₂`, the off-diagonal corner `(l₁, u₂)` lies off the main diagonal. -/
lemma left_right_notMem_rectangleMainDiagonal {l₁ u₁ l₂ u₂ : ℝ} (h₁ : l₁ < u₁) (h₂ : l₂ < u₂) :
    (l₁, u₂) ∉ rectangleMainDiagonal l₁ u₁ l₂ u₂ := by
  rw [mem_rectangleMainDiagonal_iff]; rintro ⟨t, -, h1, h2⟩
  have ht0 : t = 0 :=
    (mul_eq_zero.mp (by linarith : t * (u₁ - l₁) = 0)).resolve_right (sub_ne_zero.mpr h₁.ne')
  subst ht0; linarith

/-- Complete interactivity for a family: every `a ∈ [0, 1]` cut equals the box main diagonal. -/
def IsCompletelyInteractiveFuzzyFamily (μJoint : (ι → ℝ) → ℝ) (μ : ι → ℝ → ℝ)
    (Z : ι → Set ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 → alphaCut μJoint (Set.pi Set.univ Z) a = hyperrectangleMainDiagonal
    (fun i ↦ sInf (alphaCut (μ i) (Z i) a)) (fun i ↦ sSup (alphaCut (μ i) (Z i) a))

@[simp, grind =] lemma isCompletelyInteractiveFuzzyFamily_iff {μJ : (ι → ℝ) → ℝ} {μ : ι → ℝ → ℝ}
    {Z : ι → Set ℝ} : IsCompletelyInteractiveFuzzyFamily μJ μ Z ↔
      ∀ a : ℝ, 0 ≤ a → a ≤ 1 → alphaCut μJ (Set.pi Set.univ Z) a = hyperrectangleMainDiagonal
        (fun i ↦ sInf (alphaCut (μ i) (Z i) a)) (fun i ↦ sSup (alphaCut (μ i) (Z i) a)) := Iff.rfl

/-- Complete interactivity for a pair: every `a ∈ [0, 1]` cut equals the rectangle main diagonal. -/
def IsCompletelyInteractiveFuzzyPair (μJoint : ℝ × ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ)
    (Z₁ Z₂ : Set ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 → alphaCut μJoint (Z₁ ×ˢ Z₂) a = rectangleMainDiagonal
    (sInf (alphaCut μ₁ Z₁ a)) (sSup (alphaCut μ₁ Z₁ a))
    (sInf (alphaCut μ₂ Z₂ a)) (sSup (alphaCut μ₂ Z₂ a))

@[simp, grind =] lemma isCompletelyInteractiveFuzzyPair_iff {μJ : ℝ × ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    {Z₁ Z₂ : Set ℝ} : IsCompletelyInteractiveFuzzyPair μJ μ₁ μ₂ Z₁ Z₂ ↔
      ∀ a : ℝ, 0 ≤ a → a ≤ 1 → alphaCut μJ (Z₁ ×ˢ Z₂) a = rectangleMainDiagonal
        (sInf (alphaCut μ₁ Z₁ a)) (sSup (alphaCut μ₁ Z₁ a))
        (sInf (alphaCut μ₂ Z₂ a)) (sSup (alphaCut μ₂ Z₂ a)) := Iff.rfl

/-- Partial interactivity for a family: interactive and not completely interactive. -/
def IsPartiallyInteractiveFuzzyFamily [Fintype ι] [Nonempty ι] (μJoint : (ι → ℝ) → ℝ)
    (μ : ι → ℝ → ℝ) (Z : ι → Set ℝ) : Prop :=
  IsInteractiveFuzzyFamily μJoint μ Z ∧ ¬ IsCompletelyInteractiveFuzzyFamily μJoint μ Z

@[simp, grind =] lemma isPartiallyInteractiveFuzzyFamily_iff [Fintype ι] [Nonempty ι]
    {μJ : (ι → ℝ) → ℝ} {μ : ι → ℝ → ℝ} {Z : ι → Set ℝ} : IsPartiallyInteractiveFuzzyFamily μJ μ Z ↔
      IsInteractiveFuzzyFamily μJ μ Z ∧ ¬ IsCompletelyInteractiveFuzzyFamily μJ μ Z := Iff.rfl

/-- Partial interactivity for a pair: interactive and not completely interactive. -/
def IsPartiallyInteractiveFuzzyPair (μJoint : ℝ × ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ)
    (Z₁ Z₂ : Set ℝ) : Prop :=
  IsInteractiveFuzzyPair μJoint μ₁ μ₂ Z₁ Z₂ ∧ ¬ IsCompletelyInteractiveFuzzyPair μJoint μ₁ μ₂ Z₁ Z₂

@[simp, grind =] lemma isPartiallyInteractiveFuzzyPair_iff {μJ : ℝ × ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    {Z₁ Z₂ : Set ℝ} : IsPartiallyInteractiveFuzzyPair μJ μ₁ μ₂ Z₁ Z₂ ↔
      IsInteractiveFuzzyPair μJ μ₁ μ₂ Z₁ Z₂ ∧
        ¬ IsCompletelyInteractiveFuzzyPair μJ μ₁ μ₂ Z₁ Z₂ := Iff.rfl

end InteractivityTaxonomy

section TrapezoidalFuzzyNumbers

/-- Piecewise-linear trapezoidal membership function with support `[a, d]` and core `[b, c]`. -/
noncomputable def trapezoidalMembership (a b c d z : ℝ) : ℝ :=
  max 0 (min (min ((z - a) / (b - a)) 1) ((d - z) / (d - c)))

@[simp, grind =] lemma trapezoidalMembership_apply (a b c d z : ℝ) :
    trapezoidalMembership a b c d z =
      max 0 (min (min ((z - a) / (b - a)) 1) ((d - z) / (d - c))) := rfl

/-- `trapezoidalMembership a b c d` is continuous on `ℝ`. -/
theorem continuous_trapezoidalMembership (a b c d : ℝ) :
    Continuous (trapezoidalMembership a b c d) :=
  continuous_const.max ((((continuous_id.sub continuous_const).div_const (b - a)).min
    continuous_const).min ((continuous_const.sub continuous_id).div_const (d - c)))

/-- `trapezoidalMembership` is unit-interval-valued on any domain `Z : Set ℝ`. -/
theorem isUnitIntervalValued_trapezoidalMembership (a b c d : ℝ) (Z : Set ℝ) :
    IsUnitIntervalValued (trapezoidalMembership a b c d) Z :=
  ⟨fun _ _ ↦ ⟨le_max_left 0 _, max_le zero_le_one ((min_le_left _ _).trans (min_le_right _ _))⟩⟩

private lemma trapezoidalMembership_ge_iff {a b c d α z : ℝ} (hab : a < b) (hcd : c < d)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    α ≤ trapezoidalMembership a b c d z ↔ z ∈ Set.Icc (a + α * (b - a)) (d - α * (d - c)) := by
  rw [trapezoidalMembership_apply, le_max_iff, Set.mem_Icc, or_iff_right (not_le.mpr hα0),
    le_min_iff, le_min_iff, and_iff_left hα1, le_div_iff₀ (sub_pos.mpr hab),
    le_div_iff₀ (sub_pos.mpr hcd)]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- When `a < b` and `c < d`, `trapezoidalMembership a b c d` equals `1` on `[b, c]`. -/
lemma trapezoidalMembership_eq_one_of_mem_Icc {a b c d z : ℝ} (hab : a < b) (hcd : c < d)
    (hz : z ∈ Set.Icc b c) : trapezoidalMembership a b c d z = 1 := by
  apply le_antisymm ((isUnitIntervalValued_trapezoidalMembership a b c d Set.univ).le_one trivial)
  rw [trapezoidalMembership_ge_iff hab hcd one_pos le_rfl]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- When `a < b ≤ c < d`, `trapezoidalMembership` is normalized on any domain containing `b`. -/
theorem isNormalizedMembership_trapezoidalMembership {a b c d : ℝ} {Z : Set ℝ}
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hbZ : b ∈ Z) :
    IsNormalizedMembership (trapezoidalMembership a b c d) Z := by
  have hv := isUnitIntervalValued_trapezoidalMembership a b c d Z
  have hne : Z.Nonempty := ⟨b, hbZ⟩
  refine ⟨hne, hv.bddAbove_image, le_antisymm
    (csSup_le (hne.image _) fun _ ⟨z, hz, h⟩ ↦ h ▸ hv.le_one hz) ?_⟩
  exact (trapezoidalMembership_eq_one_of_mem_Icc hab hcd ⟨le_rfl, hbc⟩) ▸
    le_csSup hv.bddAbove_image ⟨b, hbZ, rfl⟩

/-- When `a < b` and `c < d`, `trapezoidalMembership` is fuzzy convex on any convex domain `Z`. -/
theorem isConvexFuzzySet_trapezoidalMembership {a b c d : ℝ} {Z : Set ℝ}
    (hab : a < b) (hcd : c < d) (hZ : Convex ℝ Z) :
    IsConvexFuzzySet (trapezoidalMembership a b c d) Z := by
  rw [isConvexFuzzySet_iff_forall_convex_superlevel hZ]; intro α
  by_cases hα0 : 0 < α
  · by_cases hα1 : α ≤ 1
    · rw [show {z : ℝ | z ∈ Z ∧ α ≤ trapezoidalMembership a b c d z} =
          Z ∩ Set.Icc (a + α * (b - a)) (d - α * (d - c)) by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        rw [trapezoidalMembership_ge_iff hab hcd hα0 hα1]]
      exact hZ.inter (convex_Icc _ _)
    · rw [show {z : ℝ | z ∈ Z ∧ α ≤ trapezoidalMembership a b c d z} = ∅ by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun _ ↦ not_le.mpr (lt_of_le_of_lt
          ((isUnitIntervalValued_trapezoidalMembership a b c d Set.univ).le_one trivial)
          (not_le.mp hα1))]
      exact convex_empty
  · rw [show {z : ℝ | z ∈ Z ∧ α ≤ trapezoidalMembership a b c d z} = Z by
      ext z; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      exact fun _ ↦ (not_lt.mp hα0).trans (le_max_left 0 _)]
    exact hZ

/-- When `a < b ≤ c < d`, `trapezoidalMembership a b c d` is admissible on `Set.Icc a d`. -/
theorem isAdmissibleFuzzySet_trapezoidalMembership {a b c d : ℝ}
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    IsAdmissibleFuzzySet (trapezoidalMembership a b c d) (Set.Icc a d) where
  mem_Icc := (isUnitIntervalValued_trapezoidalMembership a b c d (Set.Icc a d)).mem_Icc
  domain_nonempty := Set.nonempty_Icc.mpr ((hab.trans_le hbc).trans hcd).le
  domain_isClosed := isClosed_Icc
  domain_isCompact := isCompact_Icc
  domain_convex := convex_Icc a d
  isClosed_superlevel := fun _ _ ↦
    (continuous_trapezoidalMembership a b c d).continuousOn.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  convex_fuzzy := isConvexFuzzySet_trapezoidalMembership hab hcd (convex_Icc a d)
  exists_eq_one := ⟨b, ⟨hab.le, hbc.trans hcd.le⟩,
    trapezoidalMembership_eq_one_of_mem_Icc hab hcd ⟨le_rfl, hbc⟩⟩

/-- Exact $\alpha$-cut of `trapezoidalMembership a b c d` on any domain `Z ⊇ [a, d]`. -/
theorem alphaCut_trapezoidalMembership_of_Icc_subset {a b c d α : ℝ} {Z : Set ℝ}
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hZ : Set.Icc a d ⊆ Z)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    alphaCut (trapezoidalMembership a b c d) Z α =
      Set.Icc (a + α * (b - a)) (d - α * (d - c)) := by
  by_cases hα : 0 < α
  · rw [alphaCut_of_pos hα]; ext z
    rw [Set.mem_ofPred_eq, trapezoidalMembership_ge_iff hab hcd hα hα1]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hZ ⟨by nlinarith [h.1], by nlinarith [h.2]⟩, h⟩⟩
  · obtain rfl : α = 0 := le_antisymm (not_lt.mp hα) hα0
    have hsupp : fuzzySupport (trapezoidalMembership a b c d) Z = Set.Ioo a d := by
      ext z; simp only [mem_fuzzySupport, trapezoidalMembership_apply, lt_max_iff, lt_irrefl,
        false_or, lt_min_iff, zero_lt_one, and_true, div_pos_iff_of_pos_right (sub_pos.mpr hab),
        div_pos_iff_of_pos_right (sub_pos.mpr hcd), sub_pos, Set.mem_Ioo]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hZ ⟨h.1.le, h.2.le⟩, h⟩⟩
    rw [alphaCut_zero, hsupp, closure_Ioo (ne_of_lt ((hab.trans_le hbc).trans hcd))]; ring_nf

/-- Exact $\alpha$-cut of `trapezoidalMembership a b c d` on `Set.Icc a d` for `α ∈ [0, 1]`. -/
theorem alphaCut_trapezoidalMembership_eq_Icc {a b c d α : ℝ} (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    alphaCut (trapezoidalMembership a b c d) (Set.Icc a d) α =
      Set.Icc (a + α * (b - a)) (d - α * (d - c)) :=
  alphaCut_trapezoidalMembership_of_Icc_subset hab hbc hcd Set.Subset.rfl hα0 hα1

/-- Exact $\alpha$-cut of `trapezoidalMembership a b c d` on `Set.univ` for `α ∈ [0, 1]`. -/
theorem alphaCut_trapezoidalMembership_univ_eq_Icc {a b c d α : ℝ} (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    alphaCut (trapezoidalMembership a b c d) Set.univ α =
      Set.Icc (a + α * (b - a)) (d - α * (d - c)) :=
  alphaCut_trapezoidalMembership_of_Icc_subset hab hbc hcd (Set.subset_univ _) hα0 hα1

/-- At level `α = 1`, the $\alpha$-cut of `trapezoidalMembership a b c d` on `[a, d]` is `[b, c]`.
-/
theorem alphaCut_trapezoidalMembership_one {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    alphaCut (trapezoidalMembership a b c d) (Set.Icc a d) 1 = Set.Icc b c := by
  rw [alphaCut_trapezoidalMembership_eq_Icc hab hbc hcd zero_le_one le_rfl]; ring_nf

/-- At level `α = 0`, the $\alpha$-cut of `trapezoidalMembership a b c d` on `[a, d]` is `[a, d]`.
-/
theorem alphaCut_trapezoidalMembership_zero {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) : alphaCut (trapezoidalMembership a b c d) (Set.Icc a d) 0 = Set.Icc a d := by
  rw [alphaCut_trapezoidalMembership_eq_Icc hab hbc hcd le_rfl zero_le_one]; ring_nf

/-- Degeneracy: for `a < b < d`, `trapezoidalMembership a b b d = triangularMembership a b d`. -/
theorem trapezoidalMembership_eq_triangularMembership {a b d : ℝ} (hab : a < b) (hbd : b < d) :
    trapezoidalMembership a b b d = triangularMembership a b d := by
  ext z; rw [trapezoidalMembership_apply, triangularMembership_apply]
  by_cases hzb : z ≤ b
  · rw [min_eq_left ((div_le_one (sub_pos.mpr hab)).mpr (by linarith))]
  · rw [min_assoc, min_eq_right ((div_le_one (sub_pos.mpr hbd)).mpr (by linarith))]

/-- Positivity: if `a < b` and `0 ≤ a`, `trapezoidalMembership a b c d` is positive on any `Z`. -/
theorem isPositiveFuzzySet_trapezoidalMembership {a b c d : ℝ} {Z : Set ℝ}
    (hab : a < b) (ha : 0 ≤ a) : IsPositiveFuzzySet (trapezoidalMembership a b c d) Z := by
  intro z _ hz; rw [trapezoidalMembership_apply, max_eq_left]
  exact ((min_le_left _ _).trans (min_le_left _ _)).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hab).le)

/-- Negativity: if `c < d` and `d ≤ 0`, `trapezoidalMembership a b c d` is negative on any `Z`. -/
theorem isNegativeFuzzySet_trapezoidalMembership {a b c d : ℝ} {Z : Set ℝ}
    (hcd : c < d) (hd : d ≤ 0) : IsNegativeFuzzySet (trapezoidalMembership a b c d) Z := by
  intro z _ hz; rw [trapezoidalMembership_apply, max_eq_left]
  exact (min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hcd).le)

end TrapezoidalFuzzyNumbers

section UnimodalityCoreAndExtension

variable {α β α₁ α₂ : Type*}

/-- The core `{z : α | z ∈ Z ∧ μ z = 1}` of `μ : α → ℝ` on `Z`. -/
def fuzzyCore (μ : α → ℝ) (Z : Set α) : Set α := {z : α | z ∈ Z ∧ μ z = 1}

lemma fuzzyCore_def (μ : α → ℝ) (Z : Set α) : fuzzyCore μ Z = {z : α | z ∈ Z ∧ μ z = 1} := rfl

@[simp, grind =] lemma mem_fuzzyCore_iff {μ : α → ℝ} {Z : Set α} {z : α} :
    z ∈ fuzzyCore μ Z ↔ z ∈ Z ∧ μ z = 1 := Iff.rfl

/-- Under `IsUnitIntervalValued μ Z`, the level-`1` topological $\alpha$-cut equals `fuzzyCore`. -/
theorem alphaCut_one_eq_core [TopologicalSpace α] {μ : α → ℝ} {Z : Set α}
    (hvalid : IsUnitIntervalValued μ Z) : alphaCut μ Z 1 = fuzzyCore μ Z := by
  ext z; rw [mem_alphaCut_of_pos one_pos, mem_fuzzyCore_iff]
  exact ⟨fun ⟨hz, hle⟩ ↦ ⟨hz, le_antisymm (hvalid.le_one hz) hle⟩, fun ⟨hz, h⟩ ↦ ⟨hz, h.symm.le⟩⟩

/-- For every `a ≤ 1`, `alphaCut μ Z 1 ⊆ alphaCut μ Z a`. -/
theorem alphaCut_one_subset_alphaCut [TopologicalSpace α] (μ : α → ℝ) (Z : Set α)
    {a : ℝ} (ha1 : a ≤ 1) : alphaCut μ Z 1 ⊆ alphaCut μ Z a := alphaCut_antitone μ Z ha1

/-- Unimodal monotonicity left of a global maximizer `z₀ ∈ Z` for a convex fuzzy set on `Z`. -/
theorem monotoneOn_inter_Iic_of_isConvexFuzzySet {μ : ℝ → ℝ} {Z : Set ℝ} {z₀ : ℝ}
    (hz₀ : z₀ ∈ Z) (hconv : IsConvexFuzzySet μ Z) (hmax : ∀ z ∈ Z, μ z ≤ μ z₀) :
    MonotoneOn μ (Z ∩ Set.Iic z₀) := by
  intro x hx y hy hxy
  by_cases hyz : y = z₀
  · exact hyz ▸ hmax x hx.1
  · have hpos : 0 < z₀ - x := sub_pos.mpr (lt_of_le_of_lt hxy (lt_of_le_of_ne hy.2 hyz))
    let t := (z₀ - y) / (z₀ - x)
    have hcomb : t • x + (1 - t) • z₀ = y := by simp only [smul_eq_mul, t]; field_simp; ring
    have hle := hconv hx.1 hz₀ (div_nonneg (sub_nonneg.mpr hy.2) hpos.le)
      ((div_le_one hpos).mpr (by linarith))
    rwa [hcomb, min_eq_left (hmax x hx.1)] at hle

/-- Unimodal antitonicity right of a global maximizer `z₀ ∈ Z` for a convex fuzzy set on `Z`. -/
theorem antitoneOn_inter_Ici_of_isConvexFuzzySet {μ : ℝ → ℝ} {Z : Set ℝ} {z₀ : ℝ}
    (hz₀ : z₀ ∈ Z) (hconv : IsConvexFuzzySet μ Z) (hmax : ∀ z ∈ Z, μ z ≤ μ z₀) :
    AntitoneOn μ (Z ∩ Set.Ici z₀) := by
  intro x hx y hy hxy
  by_cases hxz : x = z₀
  · exact hxz ▸ hmax y hy.1
  · have hzx : z₀ ≤ x := hx.2
    have hpos : 0 < y - z₀ := sub_pos.mpr (lt_of_lt_of_le (lt_of_le_of_ne hzx (Ne.symm hxz)) hxy)
    let t := (y - x) / (y - z₀)
    have hcomb : t • z₀ + (1 - t) • y = x := by simp only [smul_eq_mul, t]; field_simp; ring
    have hle := hconv hz₀ hy.1 (div_nonneg (sub_nonneg.mpr hxy) hpos.le)
      ((div_le_one hpos).mpr (by linarith))
    rwa [hcomb, min_eq_right (hmax y hy.1)] at hle

/-- Unimodal monotonicity on `Set.Iic z₀` for a unit-interval convex fuzzy set with `μ z₀ = 1`. -/
theorem monotoneOn_Iic_of_isConvexFuzzySet {μ : ℝ → ℝ} {z₀ : ℝ}
    (hvalid : IsUnitIntervalValued μ Set.univ) (hconv : IsConvexFuzzySet μ Set.univ)
    (hz₀ : μ z₀ = 1) : MonotoneOn μ (Set.Iic z₀) := by
  simpa only [Set.univ_inter] using monotoneOn_inter_Iic_of_isConvexFuzzySet (Set.mem_univ z₀)
    hconv (fun z hz ↦ hz₀ ▸ hvalid.le_one hz)

/-- Unimodal antitonicity on `Set.Ici z₀` for a unit-interval convex fuzzy set with `μ z₀ = 1`. -/
theorem antitoneOn_Ici_of_isConvexFuzzySet {μ : ℝ → ℝ} {z₀ : ℝ}
    (hvalid : IsUnitIntervalValued μ Set.univ) (hconv : IsConvexFuzzySet μ Set.univ)
    (hz₀ : μ z₀ = 1) : AntitoneOn μ (Set.Ici z₀) := by
  simpa only [Set.univ_inter] using antitoneOn_inter_Ici_of_isConvexFuzzySet (Set.mem_univ z₀)
    hconv (fun z hz ↦ hz₀ ▸ hvalid.le_one hz)

private lemma le_extensionMembership_of_mem {μ : α → ℝ} {Z : Set α}
    (hvalid : IsUnitIntervalValued μ Z) (g : α → β) {z : α} (hz : z ∈ Z) :
    μ z ≤ extensionMembership μ Z g (g z) := by
  rw [extensionMembership_of_nonempty ⟨z, hz, rfl⟩]
  exact le_csSup (hvalid.bddAbove_image.mono (Set.image_mono Set.inter_subset_left))
    ⟨z, ⟨hz, rfl⟩, rfl⟩

private lemma fuzzySupport_extensionMembership_eq_image {μ : α → ℝ} {Z : Set α}
    (hvalid : IsUnitIntervalValued μ Z) (g : α → β) :
    fuzzySupport (extensionMembership μ Z g) Set.univ = g '' fuzzySupport μ Z := by
  ext w; simp only [mem_fuzzySupport, Set.mem_univ, true_and, Set.mem_image]
  refine ⟨fun hwpos ↦ ?_, fun ⟨z, ⟨hzZ, hzpos⟩, hzg⟩ ↦
    hzg ▸ hzpos.trans_le (le_extensionMembership_of_mem hvalid g hzZ)⟩
  by_cases hne : (Z ∩ g ⁻¹' {w}).Nonempty
  · rw [extensionMembership_of_nonempty hne] at hwpos
    obtain ⟨_, ⟨z, ⟨hzZ, hzg⟩, rfl⟩, hypos⟩ := exists_lt_of_lt_csSup (hne.image μ) hwpos
    exact ⟨z, ⟨hzZ, hypos⟩, hzg⟩
  · rw [extensionMembership_of_not_nonempty hne] at hwpos; exact (lt_irrefl 0 hwpos).elim

/-- Unconditional forward inclusion for positive $\alpha$-cuts under Fullér's extension
principle. -/
theorem image_alphaCut_subset_alphaCut_extensionMembership_of_pos
    [TopologicalSpace α] [TopologicalSpace β] {μ : α → ℝ} {Z : Set α}
    (hvalid : IsUnitIntervalValued μ Z) (g : α → β) {a : ℝ} (ha : 0 < a) :
    g '' alphaCut μ Z a ⊆ alphaCut (extensionMembership μ Z g) Set.univ a := by
  rw [alphaCut_of_pos ha, alphaCut_of_pos ha]; rintro _ ⟨z, ⟨hzZ, hza⟩, rfl⟩
  exact ⟨Set.mem_univ _, hza.trans (le_extensionMembership_of_mem hvalid g hzZ)⟩

/-- Forward inclusion for all topological $\alpha$-cuts without compactness or Hausdorffness. -/
theorem image_alphaCut_subset_alphaCut_extensionMembership
    [TopologicalSpace α] [TopologicalSpace β] {μ : α → ℝ} {Z : Set α} (hZ_closed : IsClosed Z)
    (hvalid : IsUnitIntervalValued μ Z) {g : α → β} (hg : ContinuousOn g Z) (a : ℝ) :
    g '' alphaCut μ Z a ⊆ alphaCut (extensionMembership μ Z g) Set.univ a := by
  by_cases ha : 0 < a
  · exact image_alphaCut_subset_alphaCut_extensionMembership_of_pos hvalid g ha
  · rw [alphaCut_of_nonpos (not_lt.mp ha), alphaCut_of_nonpos (not_lt.mp ha),
      fuzzySupport_extensionMembership_eq_image hvalid g]
    exact (hg.mono (hZ_closed.closure_subset_iff.mpr (fuzzySupport_subset μ Z))).image_closure

/-- Binary Zadeh sup-min extension principle for marginals `μ₁, μ₂` along `g : α₁ × α₂ → β`. -/
noncomputable def zadehExtensionMembership2 (μ₁ : α₁ → ℝ) (μ₂ : α₂ → ℝ) (Z₁ : Set α₁)
    (Z₂ : Set α₂) (g : α₁ × α₂ → β) (w : β) : ℝ :=
  extensionMembership (fun p : α₁ × α₂ ↦ min (μ₁ p.1) (μ₂ p.2)) (Z₁ ×ˢ Z₂) g w

@[simp, grind =] lemma zadehExtensionMembership2_apply (μ₁ : α₁ → ℝ) (μ₂ : α₂ → ℝ) (Z₁ : Set α₁)
    (Z₂ : Set α₂) (g : α₁ × α₂ → β) (w : β) : zadehExtensionMembership2 μ₁ μ₂ Z₁ Z₂ g w =
      extensionMembership (fun p : α₁ × α₂ ↦ min (μ₁ p.1) (μ₂ p.2)) (Z₁ ×ˢ Z₂) g w := rfl

/-- When `μJ` is binary non-interactive, Fullér's extension matches `zadehExtensionMembership2`. -/
theorem extensionMembership_eq_zadehExtensionMembership2 {μJ : α₁ × α₂ → ℝ} {μ₁ : α₁ → ℝ}
    {μ₂ : α₂ → ℝ} {Z₁ : Set α₁} {Z₂ : Set α₂} (h : IsNonInteractiveMembership2 μJ μ₁ μ₂ Z₁ Z₂)
    (g : α₁ × α₂ → β) (w : β) :
    extensionMembership μJ (Z₁ ×ˢ Z₂) g w = zadehExtensionMembership2 μ₁ μ₂ Z₁ Z₂ g w := by
  rw [zadehExtensionMembership2_apply]
  by_cases hne : ((Z₁ ×ˢ Z₂) ∩ g ⁻¹' {w}).Nonempty
  · rw [extensionMembership_of_nonempty hne, extensionMembership_of_nonempty hne]
    congr 1; ext y; simp only [Set.mem_image, Set.mem_inter_iff]
    exact ⟨fun ⟨p, ⟨hpZ, hpg⟩, hpy⟩ ↦ ⟨p, ⟨hpZ, hpg⟩, by rw [← h p hpZ, hpy]⟩,
      fun ⟨p, ⟨hpZ, hpg⟩, hpy⟩ ↦ ⟨p, ⟨hpZ, hpg⟩, by rw [h p hpZ, hpy]⟩⟩
  · rw [extensionMembership_of_not_nonempty hne, extensionMembership_of_not_nonempty hne]

/-- Equivalence between `zadehExtensionMembership2` and `zadehExtensionMembership` on `Fin 2`. -/
theorem zadehExtensionMembership2_eq_zadehExtensionMembership (μ : Fin 2 → α → ℝ)
    (Z : Fin 2 → Set α) (g : α × α → β) (w : β) :
    zadehExtensionMembership2 (μ 0) (μ 1) (Z 0) (Z 1) g w =
      zadehExtensionMembership μ Z (fun v ↦ g (v 0, v 1)) w := by
  rw [zadehExtensionMembership2_apply, zadehExtensionMembership_apply]
  let S₂ := (Z 0 ×ˢ Z 1) ∩ g ⁻¹' {w}
  let Sf := Set.pi Set.univ Z ∩ (fun v : Fin 2 → α ↦ g (v 0, v 1)) ⁻¹' {w}
  have hiff : S₂.Nonempty ↔ Sf.Nonempty :=
    ⟨fun ⟨⟨x, y⟩, ⟨hx, hy⟩, hgw⟩ ↦ ⟨fun i ↦ if i = 0 then x else y,
        fun i _ ↦ by fin_cases i <;> simpa using ‹_›, by simpa using hgw⟩,
     fun ⟨v, hvZ, hgv⟩ ↦ ⟨(v 0, v 1), ⟨hvZ 0 trivial, hvZ 1 trivial⟩, hgv⟩⟩
  by_cases hne : S₂.Nonempty
  · rw [extensionMembership_of_nonempty hne, extensionMembership_of_nonempty (hiff.mp hne)]
    congr 1; ext y; simp only [Set.mem_image, Set.mem_inter_iff]
    refine ⟨fun ⟨⟨x, z⟩, ⟨⟨hx, hz⟩, hgw⟩, hy⟩ ↦
      ⟨fun i ↦ if i = 0 then x else z, ⟨fun i _ ↦ by fin_cases i <;> simpa using ‹_›,
        by simpa using hgw⟩, by subst hy; simp [Fin.univ_succ]⟩, fun ⟨v, ⟨hvZ, hgv⟩, hy⟩ ↦
      ⟨(v 0, v 1), ⟨⟨hvZ 0 trivial, hvZ 1 trivial⟩, hgv⟩, by subst hy; simp [Fin.univ_succ]⟩⟩
  · rw [extensionMembership_of_not_nonempty hne,
      extensionMembership_of_not_nonempty (mt hiff.mpr hne)]

end UnimodalityCoreAndExtension

section JointConstructionsAndOverestimation

variable {α α₁ α₂ : Type*}

/-- Product t-norm joint membership: `prodJointMembership2 μ₁ μ₂ p = μ₁ p.1 * μ₂ p.2`. -/
def prodJointMembership2 (μ₁ : α₁ → ℝ) (μ₂ : α₂ → ℝ) (p : α₁ × α₂) : ℝ := μ₁ p.1 * μ₂ p.2

@[simp, grind =] lemma prodJointMembership2_apply (μ₁ : α₁ → ℝ) (μ₂ : α₂ → ℝ) (p : α₁ × α₂) :
    prodJointMembership2 μ₁ μ₂ p = μ₁ p.1 * μ₂ p.2 := rfl

/-- The product t-norm preserves `IsUnitIntervalValued`. -/
theorem isUnitIntervalValued_prodJointMembership2 {μ₁ : α₁ → ℝ} {μ₂ : α₂ → ℝ}
    {Z₁ : Set α₁} {Z₂ : Set α₂} (h₁ : IsUnitIntervalValued μ₁ Z₁)
    (h₂ : IsUnitIntervalValued μ₂ Z₂) :
    IsUnitIntervalValued (prodJointMembership2 μ₁ μ₂) (Z₁ ×ˢ Z₂) :=
  ⟨fun _ hp ↦ ⟨mul_nonneg (h₁.nonneg hp.1) (h₂.nonneg hp.2),
    (mul_le_of_le_one_right (h₁.nonneg hp.1) (h₂.le_one hp.2)).trans (h₁.le_one hp.1)⟩⟩

/-- On unit-interval-valued marginals, the product t-norm is bounded above by `min`. -/
lemma prodJointMembership2_le_min {μ₁ : α₁ → ℝ} {μ₂ : α₂ → ℝ} {Z₁ : Set α₁} {Z₂ : Set α₂}
    (h₁ : IsUnitIntervalValued μ₁ Z₁) (h₂ : IsUnitIntervalValued μ₂ Z₂) {p : α₁ × α₂}
    (hp : p ∈ Z₁ ×ˢ Z₂) : prodJointMembership2 μ₁ μ₂ p ≤ min (μ₁ p.1) (μ₂ p.2) :=
  le_min (mul_le_of_le_one_right (h₁.nonneg hp.1) (h₂.le_one hp.2))
    (mul_le_of_le_one_left (h₂.nonneg hp.2) (h₁.le_one hp.1))

/-- At level `0`, the $\alpha$-cut of `prodJointMembership2 μ₁ μ₂` equals the product zero-cut. -/
theorem alphaCut_prodJointMembership2_zero [TopologicalSpace α₁] [TopologicalSpace α₂]
    {μ₁ : α₁ → ℝ} {μ₂ : α₂ → ℝ} {Z₁ : Set α₁} {Z₂ : Set α₂} (h₁ : IsUnitIntervalValued μ₁ Z₁)
    (h₂ : IsUnitIntervalValued μ₂ Z₂) :
    alphaCut (prodJointMembership2 μ₁ μ₂) (Z₁ ×ˢ Z₂) 0 = alphaCut μ₁ Z₁ 0 ×ˢ alphaCut μ₂ Z₂ 0 := by
  simp only [alphaCut_zero, ← closure_prod_eq]; congr 1; ext p
  simp only [mem_fuzzySupport, Set.mem_prod, prodJointMembership2_apply]
  exact ⟨fun ⟨⟨p1, p2⟩, hp⟩ ↦
      ⟨⟨p1, by nlinarith [h₂.nonneg p2]⟩, ⟨p2, by nlinarith [h₁.nonneg p1]⟩⟩,
    fun ⟨⟨p1, l1⟩, ⟨p2, l2⟩⟩ ↦ ⟨⟨p1, p2⟩, mul_pos l1 l2⟩⟩

/-- Every $\alpha$-cut of `prodJointMembership2 μ₁ μ₂` lies in the product of marginal cuts. -/
theorem alphaCut_prodJointMembership2_subset_prod [TopologicalSpace α₁] [TopologicalSpace α₂]
    {μ₁ : α₁ → ℝ} {μ₂ : α₂ → ℝ} {Z₁ : Set α₁} {Z₂ : Set α₂} (h₁ : IsUnitIntervalValued μ₁ Z₁)
    (h₂ : IsUnitIntervalValued μ₂ Z₂) (a : ℝ) :
    alphaCut (prodJointMembership2 μ₁ μ₂) (Z₁ ×ˢ Z₂) a ⊆ alphaCut μ₁ Z₁ a ×ˢ alphaCut μ₂ Z₂ a := by
  by_cases ha : 0 < a
  · intro p hp; rcases (mem_alphaCut_of_pos ha).mp hp with ⟨hpZ, hle⟩
    have hm := hle.trans (prodJointMembership2_le_min h₁ h₂ hpZ)
    exact ⟨(mem_alphaCut_of_pos ha).mpr ⟨hpZ.1, hm.trans (min_le_left _ _)⟩,
      (mem_alphaCut_of_pos ha).mpr ⟨hpZ.2, hm.trans (min_le_right _ _)⟩⟩
  · rw [alphaCut_of_nonpos (not_lt.mp ha), alphaCut_of_nonpos (not_lt.mp ha),
      alphaCut_of_nonpos (not_lt.mp ha), ← alphaCut_zero, ← alphaCut_zero, ← alphaCut_zero]
    exact (alphaCut_prodJointMembership2_zero h₁ h₂).subset

/-- Strict shrinkage: on `tentMembership` at `α = 1 / 2`, the product cut is strictly smaller. -/
theorem alphaCut_prodJointMembership2_ssubset_prod :
    alphaCut (prodJointMembership2 tentMembership tentMembership) (Set.univ ×ˢ Set.univ) (1 / 2) ⊂
      alphaCut tentMembership Set.univ (1 / 2) ×ˢ alphaCut tentMembership Set.univ (1 / 2) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨alphaCut_prodJointMembership2_subset_prod
      isUnitIntervalValued_tentMembership isUnitIntervalValued_tentMembership (1 / 2), fun h ↦ ?_⟩
  have hmem : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈
      alphaCut tentMembership Set.univ (1 / 2) ×ˢ alphaCut tentMembership Set.univ (1 / 2) := by
    rw [alphaCut_tentMembership_eq_Icc (by norm_num)]; exact ⟨by norm_num, by norm_num⟩
  rw [← h, mem_alphaCut_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hmem
  norm_num [prodJointMembership2_apply, tentMembership_apply] at hmem

/-- Diagonal joint membership supported on `p.1 = p.2`: `μ p.1` on the diagonal and `0` off it. -/
noncomputable def diagonalJointMembership (μ : α → ℝ) (p : α × α) : ℝ :=
  by classical exact if p.1 = p.2 then μ p.1 else 0

@[simp, grind =] lemma diagonalJointMembership_diag (μ : α → ℝ) (z : α) :
    diagonalJointMembership μ (z, z) = μ z := by simp [diagonalJointMembership]

lemma diagonalJointMembership_of_ne (μ : α → ℝ) {p : α × α} (hne : p.1 ≠ p.2) :
    diagonalJointMembership μ p = 0 := by simp [diagonalJointMembership, hne]

/-- `diagonalJointMembership` preserves `IsUnitIntervalValued`. -/
theorem isUnitIntervalValued_diagonalJointMembership {μ : α → ℝ} {Z : Set α}
    (hvalid : IsUnitIntervalValued μ Z) :
    IsUnitIntervalValued (diagonalJointMembership μ) (Z ×ˢ Z) := ⟨fun p hp ↦ by
  by_cases h : p.1 = p.2
  · rw [show p = (p.1, p.1) from Prod.ext rfl h.symm, diagonalJointMembership_diag]
    exact hvalid.mem_Icc hp.1
  · rw [diagonalJointMembership_of_ne μ h]; exact ⟨le_rfl, zero_le_one⟩⟩

/-- For `0 < a`, the $\alpha$-cut of `diagonalJointMembership μ` is the diagonal image. -/
theorem alphaCut_diagonalJointMembership_of_pos [TopologicalSpace α] (μ : α → ℝ) (Z : Set α)
    {a : ℝ} (ha : 0 < a) :
    alphaCut (diagonalJointMembership μ) (Z ×ˢ Z) a = (fun z : α ↦ (z, z)) '' alphaCut μ Z a := by
  ext p; rw [mem_alphaCut_of_pos ha, Set.mem_image]
  refine ⟨fun ⟨⟨h1, _⟩, hle⟩ ↦ ?_, fun ⟨z, hz, hp⟩ ↦ ?_⟩
  · by_cases heq : p.1 = p.2
    · have hp : p = (p.1, p.1) := Prod.ext rfl heq.symm
      rw [hp, diagonalJointMembership_diag] at hle
      exact ⟨p.1, (mem_alphaCut_of_pos ha).mpr ⟨h1, hle⟩, hp.symm⟩
    · rw [diagonalJointMembership_of_ne μ heq] at hle; linarith
  · subst hp; rcases (mem_alphaCut_of_pos ha).mp hz with ⟨hzZ, hle⟩
    exact ⟨⟨hzZ, hzZ⟩, by simpa [diagonalJointMembership_diag] using hle⟩

/-- Over a Hausdorff space `α`, for every `a : ℝ`, `alphaCut (diagonalJointMembership μ) (Z ×ˢ Z) a`
equals the diagonal image of `alphaCut μ Z a`. -/
theorem alphaCut_diagonalJointMembership [TopologicalSpace α] [T2Space α] (μ : α → ℝ) (Z : Set α)
    (a : ℝ) :
    alphaCut (diagonalJointMembership μ) (Z ×ˢ Z) a = (fun z : α ↦ (z, z)) '' alphaCut μ Z a := by
  by_cases ha : 0 < a
  · exact alphaCut_diagonalJointMembership_of_pos μ Z ha
  · rw [alphaCut_of_nonpos (not_lt.mp ha), alphaCut_of_nonpos (not_lt.mp ha)]
    have hsupp : fuzzySupport (diagonalJointMembership μ) (Z ×ˢ Z) =
        (fun z : α ↦ (z, z)) '' fuzzySupport μ Z := by
      ext p; simp only [mem_fuzzySupport, Set.mem_prod, Set.mem_image]
      refine ⟨fun ⟨⟨h1, _⟩, hpos⟩ ↦ ?_, fun ⟨z, ⟨hzZ, hpos⟩, hp⟩ ↦ by
          subst hp; exact ⟨⟨hzZ, hzZ⟩, by simpa [diagonalJointMembership_diag] using hpos⟩⟩
      by_cases heq : p.1 = p.2
      · have hp : p = (p.1, p.1) := Prod.ext rfl heq.symm
        rw [hp, diagonalJointMembership_diag] at hpos; exact ⟨p.1, ⟨h1, hpos⟩, hp.symm⟩
      · rw [diagonalJointMembership_of_ne μ heq] at hpos; exact (lt_irrefl 0 hpos).elim
    rw [hsupp]
    refine Set.Subset.antisymm (fun p hp ↦ ?_)
      (image_closure_subset_closure_image (continuous_id.prodMk continuous_id))
    have hdiag : p ∈ Set.diagonal α :=
      isClosed_diagonal.closure_subset_iff.mpr (by rintro _ ⟨z, -, rfl⟩; rfl) hp
    have hfst := image_closure_subset_closure_image continuous_fst ⟨p, hp, rfl⟩
    rw [show Prod.fst '' ((fun z : α ↦ (z, z)) '' fuzzySupport μ Z) = fuzzySupport μ Z by
      ext z; simp] at hfst
    exact ⟨p.1, hfst, Prod.ext rfl hdiag⟩

/-- Exact subtraction range over a Cartesian product of closed intervals. -/
theorem image_sub_prod_Icc {l₁ u₁ l₂ u₂ : ℝ} (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂) :
    (fun p : ℝ × ℝ ↦ p.1 - p.2) '' (Set.Icc l₁ u₁ ×ˢ Set.Icc l₂ u₂) =
      Set.Icc (l₁ - u₂) (u₁ - l₂) := by
  ext y; simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc]
  refine ⟨fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, hy⟩ ↦ by subst hy; exact ⟨by linarith, by linarith⟩,
    fun ⟨_, _⟩ ↦ ?_⟩
  by_cases hy : y ≤ l₁ - l₂
  · exact ⟨(l₁, l₁ - y), ⟨⟨le_rfl, h₁⟩, ⟨by linarith, by linarith⟩⟩, by ring⟩
  · exact ⟨(l₂ + y, l₂), ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, h₂⟩⟩, by ring⟩

/-- Non-interactive self-subtraction overestimation: `[l, u] - [l, u] = [l - u, u - l]`. -/
theorem image_sub_prod_Icc_self {l u : ℝ} (h : l ≤ u) :
    (fun p : ℝ × ℝ ↦ p.1 - p.2) '' (Set.Icc l u ×ˢ Set.Icc l u) = Set.Icc (l - u) (u - l) :=
  image_sub_prod_Icc h h

/-- Completely interactive self-subtraction exact cancellation: image of the diagonal is `{0}`. -/
theorem image_sub_rectangleMainDiagonal_self (l u : ℝ) :
    (fun p : ℝ × ℝ ↦ p.1 - p.2) '' rectangleMainDiagonal l u l u = {0} := by
  ext y; simp only [Set.mem_image, mem_rectangleMainDiagonal_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, ⟨_, _, h1, h2⟩, hy⟩ ↦ by linarith,
    fun hy ↦ ⟨(l, l), ⟨0, ⟨le_rfl, zero_le_one⟩, by ring, by ring⟩, by rw [hy]; ring⟩⟩

/-- Non-interactive self-division overestimation on positive intervals (`0 < l ≤ u`). -/
theorem image_div_prod_Icc_self {l u : ℝ} (hl : 0 < l) (hle : l ≤ u) :
    (fun p : ℝ × ℝ ↦ p.1 / p.2) '' (Set.Icc l u ×ˢ Set.Icc l u) = Set.Icc (l / u) (u / l) := by
  have hu : 0 < u := lt_of_lt_of_le hl hle
  ext y; simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc]
  refine ⟨fun ⟨⟨_, _⟩, ⟨⟨hl1, hu1⟩, ⟨hl2, hu2⟩⟩, hy⟩ ↦ by
      subst hy; exact ⟨div_le_div₀ (hl.le.trans hl1) hl1 (hl.trans_le hl2) hu2,
        div_le_div₀ (hl.le.trans hle) hu1 hl hl2⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  by_cases hy : 1 ≤ y
  · exact ⟨(y * l, l), ⟨⟨by nlinarith, (le_div_iff₀ hl).mp hhi⟩, ⟨le_rfl, hle⟩⟩,
      mul_div_cancel_right₀ y hl.ne'⟩
  · have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hl hu) hlo
    exact ⟨(l, l / y), ⟨⟨le_rfl, hle⟩, ⟨(le_div_iff₀ hy_pos).mpr (by nlinarith),
      (div_le_iff₀ hy_pos).mpr (((div_le_iff₀ hu).mp hlo).trans (by rw [mul_comm]))⟩⟩,
      by field_simp⟩

/-- Completely interactive self-division exact cancellation on positive intervals (`0 < l ≤ u`). -/
theorem image_div_rectangleMainDiagonal_self {l u : ℝ} (hl : 0 < l) (hle : l ≤ u) :
    (fun p : ℝ × ℝ ↦ p.1 / p.2) '' rectangleMainDiagonal l u l u = {1} := by
  ext y; simp only [Set.mem_image, mem_rectangleMainDiagonal_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨p, ⟨t, ⟨ht0, _⟩, h1, h2⟩, hy⟩ ↦ ?_,
    fun hy ↦ ⟨(l, l), ⟨0, ⟨le_rfl, zero_le_one⟩, by ring, by ring⟩, by rw [hy, div_self hl.ne']⟩⟩
  have hp1 : 0 < p.1 := by nlinarith
  rw [← hy, show p.2 = p.1 by linarith, div_self hp1.ne']

end JointConstructionsAndOverestimation

section WeightedFuzzyQuadrature

variable {ι : Type*} [Fintype ι]

/-- Weighted fuzzy quadrature sum `∑ i, w i * g i` over a finite index type `ι`. -/
def weightedFuzzyQuadratureSum (w g : ι → ℝ) : ℝ := ∑ i, w i * g i

lemma weightedFuzzyQuadratureSum_def (w g : ι → ℝ) :
    weightedFuzzyQuadratureSum w g = ∑ i, w i * g i := rfl

@[simp] lemma weightedFuzzyQuadratureSum_const (w : ι → ℝ) (c : ℝ) :
    weightedFuzzyQuadratureSum w (fun _ ↦ c) = (∑ i, w i) * c := by
  simp [weightedFuzzyQuadratureSum_def, Finset.sum_mul]

/-- The $\alpha$-cut interval `[∑ i, w i * l i, ∑ i, w i * u i]` for weighted fuzzy quadrature. -/
def weightedFuzzyQuadratureAlphaCut (w l u : ι → ℝ) : Set ℝ :=
  Set.Icc (∑ i, w i * l i) (∑ i, w i * u i)

lemma weightedFuzzyQuadratureAlphaCut_def (w l u : ι → ℝ) :
    weightedFuzzyQuadratureAlphaCut w l u = Set.Icc (∑ i, w i * l i) (∑ i, w i * u i) := rfl

@[simp, grind =] lemma mem_weightedFuzzyQuadratureAlphaCut_iff {w l u : ι → ℝ} {y : ℝ} :
    y ∈ weightedFuzzyQuadratureAlphaCut w l u ↔ ∑ i, w i * l i ≤ y ∧ y ≤ ∑ i, w i * u i := Iff.rfl

/-- Soundness of weighted fuzzy quadrature under nonnegative weights `w ≥ 0`. -/
theorem weightedFuzzyQuadratureSum_mem_alphaCut {w l u x : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, x i ∈ Set.Icc (l i) (u i)) :
    weightedFuzzyQuadratureSum w x ∈ weightedFuzzyQuadratureAlphaCut w l u :=
  ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i).1 (hw i),
   Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i).2 (hw i)⟩

lemma weightedFuzzyQuadratureSum_left_mem {w l u : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hle : ∀ i, l i ≤ u i) :
    weightedFuzzyQuadratureSum w l ∈ weightedFuzzyQuadratureAlphaCut w l u :=
  weightedFuzzyQuadratureSum_mem_alphaCut hw fun i ↦ ⟨le_rfl, hle i⟩

lemma weightedFuzzyQuadratureSum_right_mem {w l u : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hle : ∀ i, l i ≤ u i) :
    weightedFuzzyQuadratureSum w u ∈ weightedFuzzyQuadratureAlphaCut w l u :=
  weightedFuzzyQuadratureSum_mem_alphaCut hw fun i ↦ ⟨hle i, le_rfl⟩

/-- Exact image of `hyperrectangleMainDiagonal l u` under `weightedFuzzyQuadratureSum w`. -/
theorem image_weightedFuzzyQuadratureSum_hyperrectangleMainDiagonal {w l u : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hle : ∀ i, l i ≤ u i) :
    weightedFuzzyQuadratureSum w '' hyperrectangleMainDiagonal l u =
      weightedFuzzyQuadratureAlphaCut w l u := by
  refine Set.Subset.antisymm (fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ weightedFuzzyQuadratureSum_mem_alphaCut hw
    fun i ↦ hyperrectangleMainDiagonal_subset_pi_Icc hle hx i trivial) fun y hy ↦ ?_
  let L := ∑ i, w i * l i; let U := ∑ i, w i * u i
  have hLU : L ≤ U := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hw i)
  by_cases hlt : L < U
  · have hpos : 0 < U - L := sub_pos.mpr hlt; let t := (y - L) / (U - L)
    refine ⟨fun i ↦ l i + t * (u i - l i), mem_hyperrectangleMainDiagonal_iff.mpr
      ⟨t, ⟨div_nonneg (sub_nonneg.mpr hy.1) hpos.le, (div_le_one hpos).mpr (by linarith [hy.2])⟩,
        fun _ ↦ rfl⟩, ?_⟩
    have hlin : ∑ i, w i * (l i + t * (u i - l i)) = L + t * (U - L) := calc
      ∑ i, w i * (l i + t * (u i - l i)) = ∑ i, (w i * l i + t * (w i * u i - w i * l i)) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = L + t * (U - L) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_sub_distrib]
    rw [weightedFuzzyQuadratureSum_def, hlin]; dsimp only [t]; field_simp; ring
  · exact ⟨l, left_mem_hyperrectangleMainDiagonal l u,
      (le_antisymm (hy.2.trans (le_antisymm hLU (not_lt.mp hlt)).ge) hy.1).symm⟩

/-- Zero-overestimation identity: for `w ≥ 0`, box and main-diagonal quadrature images coincide. -/
theorem image_weightedFuzzyQuadratureSum_pi_Icc {w l u : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hle : ∀ i, l i ≤ u i) :
    weightedFuzzyQuadratureSum w '' Set.pi Set.univ (fun i ↦ Set.Icc (l i) (u i)) =
      weightedFuzzyQuadratureAlphaCut w l u :=
  Set.Subset.antisymm
    (fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ weightedFuzzyQuadratureSum_mem_alphaCut hw fun i ↦ hx i trivial)
    ((image_weightedFuzzyQuadratureSum_hyperrectangleMainDiagonal hw hle).symm.subset.trans
      (Set.image_mono (hyperrectangleMainDiagonal_subset_pi_Icc hle)))

end WeightedFuzzyQuadrature

section CompositeTrapezoidalRule

/-- Composite trapezoidal weights on `n + 2` nodes: `h / 2` at endpoints and `h` in the interior. -/
noncomputable def trapezoidalQuadratureWeight (n : ℕ) (h : ℝ) (i : Fin (n + 2)) : ℝ :=
  if i = 0 ∨ i = Fin.last (n + 1) then h / 2 else h

lemma trapezoidalQuadratureWeight_def (n : ℕ) (h : ℝ) (i : Fin (n + 2)) :
    trapezoidalQuadratureWeight n h i = if i = 0 ∨ i = Fin.last (n + 1) then h / 2 else h := rfl

@[simp, grind =] lemma trapezoidalQuadratureWeight_zero (n : ℕ) (h : ℝ) :
    trapezoidalQuadratureWeight n h 0 = h / 2 := by simp [trapezoidalQuadratureWeight_def]

@[simp, grind =] lemma trapezoidalQuadratureWeight_last (n : ℕ) (h : ℝ) :
    trapezoidalQuadratureWeight n h (Fin.last (n + 1)) = h / 2 := by
  simp [trapezoidalQuadratureWeight_def]

lemma trapezoidalQuadratureWeight_of_ne (n : ℕ) (h : ℝ) {i : Fin (n + 2)} (h0 : i ≠ 0)
    (hlast : i ≠ Fin.last (n + 1)) : trapezoidalQuadratureWeight n h i = h := by
  simp [trapezoidalQuadratureWeight_def, h0, hlast]

/-- Nonnegativity of composite trapezoidal quadrature weights for `0 ≤ h`. -/
theorem trapezoidalQuadratureWeight_nonneg {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (i : Fin (n + 2)) :
    0 ≤ trapezoidalQuadratureWeight n h i := by
  rw [trapezoidalQuadratureWeight_def]; split_ifs <;> linarith

/-- Exact sum of the composite trapezoidal weights: `(n + 1 : ℝ) * h`. -/
theorem sum_trapezoidalQuadratureWeight (n : ℕ) (h : ℝ) :
    ∑ i : Fin (n + 2), trapezoidalQuadratureWeight n h i = (n + 1 : ℝ) * h := by
  have h0ne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := fun heq ↦ by
    have := congr_arg Fin.val heq; simp at this
  have hpoint : ∀ i : Fin (n + 2), trapezoidalQuadratureWeight n h i =
      h - (if i = 0 then h / 2 else 0) - (if i = Fin.last (n + 1) then h / 2 else 0) := fun i ↦ by
    rw [trapezoidalQuadratureWeight_def]
    by_cases hi0 : i = 0
    · subst hi0; simp [h0ne]; ring
    · by_cases hil : i = Fin.last (n + 1)
      · subst hil; simp [h0ne.symm]; ring
      · simp [hi0, hil]
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast; ring

/-- With step `h = (b - a) / (n + 1)`, composite trapezoidal weights sum to `b - a`. -/
theorem sum_trapezoidalQuadratureWeight_step (n : ℕ) (a b : ℝ) :
    ∑ i : Fin (n + 2), trapezoidalQuadratureWeight n ((b - a) / (n + 1 : ℝ)) i = b - a := by
  rw [sum_trapezoidalQuadratureWeight, mul_div_cancel₀ _ (by positivity)]

/-- On `[0, 1]` with `h = 1 / (n + 1)`, composite trapezoidal weights sum to `1`. -/
theorem sum_trapezoidalQuadratureWeight_unit (n : ℕ) :
    ∑ i : Fin (n + 2), trapezoidalQuadratureWeight n (1 / (n + 1 : ℝ)) i = 1 := by
  simpa using sum_trapezoidalQuadratureWeight_step n 0 1

/-- Exact integration of a constant `c` by the composite trapezoidal rule. -/
theorem weightedFuzzyQuadratureSum_trapezoidal_const (n : ℕ) (h c : ℝ) :
    weightedFuzzyQuadratureSum (trapezoidalQuadratureWeight n h) (fun _ ↦ c) =
      c * ((n + 1 : ℝ) * h) := by
  rw [weightedFuzzyQuadratureSum_const, sum_trapezoidalQuadratureWeight, mul_comm]

/-- Soundness of composite trapezoidal fuzzy quadrature for `0 ≤ h`. -/
theorem weightedFuzzyQuadratureSum_trapezoidal_mem_alphaCut {n : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {l u x : Fin (n + 2) → ℝ} (hx : ∀ i, x i ∈ Set.Icc (l i) (u i)) :
    weightedFuzzyQuadratureSum (trapezoidalQuadratureWeight n h) x ∈
      weightedFuzzyQuadratureAlphaCut (trapezoidalQuadratureWeight n h) l u :=
  weightedFuzzyQuadratureSum_mem_alphaCut (trapezoidalQuadratureWeight_nonneg hh) hx

end CompositeTrapezoidalRule

section NonVacuityWitnesses

private lemma prod_tent_not_nonInteractive :
    ¬ IsNonInteractiveMembership2 (prodJointMembership2 tentMembership tentMembership)
      tentMembership tentMembership Set.univ Set.univ := fun h ↦ by
  have h0 := h (1 / 2, 1 / 2) ⟨trivial, trivial⟩
  norm_num [prodJointMembership2_apply, tentMembership_apply] at h0

private lemma prod_tent_not_completelyInteractive :
    ¬ IsCompletelyInteractiveFuzzyPair (prodJointMembership2 tentMembership tentMembership)
      tentMembership tentMembership Set.univ Set.univ := fun h ↦ by
  have hmem : ((0 : ℝ), (1 / 2 : ℝ)) ∈ alphaCut (prodJointMembership2 tentMembership tentMembership)
      (Set.univ ×ˢ Set.univ) (1 / 4) :=
    (mem_alphaCut_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).mpr
      ⟨⟨trivial, trivial⟩, by norm_num [prodJointMembership2_apply, tentMembership_apply]⟩
  rw [h (1 / 4) (by norm_num) (by norm_num), alphaCut_tentMembership_eq_Icc (by norm_num),
    csInf_Icc (by norm_num : (1 / 4 : ℝ) - 1 ≤ 1 - 1 / 4),
    csSup_Icc (by norm_num : (1 / 4 : ℝ) - 1 ≤ 1 - 1 / 4), mem_rectangleMainDiagonal_iff] at hmem
  rcases hmem with ⟨_, -, h1, h2⟩; linarith

private lemma prod_tent_fam_not_nonInteractive :
    ¬ IsNonInteractiveMembership (fun v : Fin 2 → ℝ ↦ tentMembership (v 0) * tentMembership (v 1))
      (fun _ ↦ tentMembership) (fun _ ↦ Set.univ) := fun h ↦ by
  have h0 := h (fun _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ trivial)
  simp only [Fin.univ_succ, tentMembership_apply] at h0; norm_num at h0

private lemma prod_tent_fam_not_completelyInteractive :
    ¬ IsCompletelyInteractiveFuzzyFamily
      (fun v : Fin 2 → ℝ ↦ tentMembership (v 0) * tentMembership (v 1))
      (fun _ ↦ tentMembership) (fun _ ↦ Set.univ) := fun h ↦ by
  let v₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1 / 2
  have hmem : v₀ ∈ alphaCut (fun v : Fin 2 → ℝ ↦ tentMembership (v 0) * tentMembership (v 1))
      (Set.pi Set.univ fun _ : Fin 2 ↦ (Set.univ : Set ℝ)) (1 / 4) :=
    (mem_alphaCut_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).mpr
      ⟨fun _ _ ↦ trivial, by norm_num [v₀, tentMembership_apply]⟩
  rw [h (1 / 4) (by norm_num) (by norm_num), mem_hyperrectangleMainDiagonal_iff] at hmem
  rcases hmem with ⟨_, -, hv⟩; have h01 : v₀ 0 = v₀ 1 := (hv 0).trans (hv 1).symm
  norm_num [v₀] at h01

/-- `diagonalJointMembership tentMembership` is completely interactive on `ℝ × ℝ`. -/
theorem isCompletelyInteractiveFuzzyPair_diagonalJointMembership_tent :
    IsCompletelyInteractiveFuzzyPair (diagonalJointMembership tentMembership)
      tentMembership tentMembership Set.univ Set.univ := fun a ha0 ha1 ↦ by
  have hle : a - 1 ≤ 1 - a := by linarith
  rw [alphaCut_diagonalJointMembership, alphaCut_tentMembership_eq_Icc ha0, csInf_Icc hle,
    csSup_Icc hle, rectangleMainDiagonal_self_eq_image_diag hle]

/-- `prodJointMembership2 tentMembership tentMembership` is partially interactive on `ℝ × ℝ`. -/
theorem isPartiallyInteractiveFuzzyPair_prodJointMembership2_tent :
    IsPartiallyInteractiveFuzzyPair (prodJointMembership2 tentMembership tentMembership)
      tentMembership tentMembership Set.univ Set.univ :=
  ⟨prod_tent_not_nonInteractive, prod_tent_not_completelyInteractive⟩

lemma exists_isNonInteractiveMembership2 : ∃ (μJ : ℝ × ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ) (Z₁ Z₂ : Set ℝ),
    IsNonInteractiveMembership2 μJ μ₁ μ₂ Z₁ Z₂ :=
  ⟨fun p ↦ min (tentMembership p.1) (tentMembership p.2), tentMembership, tentMembership,
    Set.univ, Set.univ, fun _ _ ↦ rfl⟩

lemma exists_not_isNonInteractiveMembership2 : ∃ (μJ : ℝ × ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ) (Z₁ Z₂ : Set ℝ),
    ¬ IsNonInteractiveMembership2 μJ μ₁ μ₂ Z₁ Z₂ := ⟨_, _, _, _, _, prod_tent_not_nonInteractive⟩

lemma exists_isNonInteractiveAlphaCut2 : ∃ (μJ : ℝ × ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ) (Z₁ Z₂ : Set ℝ),
    IsNonInteractiveAlphaCut2 μJ μ₁ μ₂ Z₁ Z₂ :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, Set.univ, Set.univ,
    (isNonInteractiveMembership2_iff_isNonInteractiveAlphaCut2 ⟨fun _ _ ↦ by norm_num⟩
      ⟨fun _ _ ↦ by norm_num⟩ ⟨fun _ _ ↦ by norm_num⟩).mp fun _ _ ↦ by simp⟩

lemma exists_not_isNonInteractiveAlphaCut2 : ∃ (μJ : ℝ × ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ) (Z₁ Z₂ : Set ℝ),
    ¬ IsNonInteractiveAlphaCut2 μJ μ₁ μ₂ Z₁ Z₂ :=
  ⟨_, _, _, _, _, mt (isNonInteractiveMembership2_iff_isNonInteractiveAlphaCut2
    (isUnitIntervalValued_prodJointMembership2 isUnitIntervalValued_tentMembership
      isUnitIntervalValued_tentMembership) isUnitIntervalValued_tentMembership
      isUnitIntervalValued_tentMembership).mpr prod_tent_not_nonInteractive⟩

lemma exists_isInteractiveFuzzyFamily : ∃ (μJ : (Fin 2 → ℝ) → ℝ) (μ : Fin 2 → ℝ → ℝ)
    (Z : Fin 2 → Set ℝ), IsInteractiveFuzzyFamily μJ μ Z :=
  ⟨_, _, _, prod_tent_fam_not_nonInteractive⟩

lemma exists_not_isInteractiveFuzzyFamily : ∃ (μJ : (Fin 2 → ℝ) → ℝ) (μ : Fin 2 → ℝ → ℝ)
    (Z : Fin 2 → Set ℝ), ¬ IsInteractiveFuzzyFamily μJ μ Z :=
  ⟨fun v ↦ min (tentMembership (v 0)) (tentMembership (v 1)), fun _ ↦ tentMembership,
    fun _ ↦ Set.univ, not_not.mpr fun _ _ ↦ by simp [Fin.univ_succ]⟩

lemma exists_isInteractiveFuzzyPair : ∃ (μJ : ℝ × ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ) (Z₁ Z₂ : Set ℝ),
    IsInteractiveFuzzyPair μJ μ₁ μ₂ Z₁ Z₂ := exists_not_isNonInteractiveMembership2

lemma exists_not_isInteractiveFuzzyPair : ∃ (μJ : ℝ × ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ) (Z₁ Z₂ : Set ℝ),
    ¬ IsInteractiveFuzzyPair μJ μ₁ μ₂ Z₁ Z₂ :=
  let ⟨μJ, μ₁, μ₂, Z₁, Z₂, h⟩ := exists_isNonInteractiveMembership2
  ⟨μJ, μ₁, μ₂, Z₁, Z₂, not_not.mpr h⟩

lemma exists_isCompletelyInteractiveFuzzyPair : ∃ (μJ : ℝ × ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ) (Z₁ Z₂ : Set ℝ),
    IsCompletelyInteractiveFuzzyPair μJ μ₁ μ₂ Z₁ Z₂ :=
  ⟨_, _, _, _, _, isCompletelyInteractiveFuzzyPair_diagonalJointMembership_tent⟩

lemma exists_not_isCompletelyInteractiveFuzzyPair : ∃ (μJ : ℝ × ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ)
    (Z₁ Z₂ : Set ℝ), ¬ IsCompletelyInteractiveFuzzyPair μJ μ₁ μ₂ Z₁ Z₂ :=
  ⟨_, _, _, _, _, prod_tent_not_completelyInteractive⟩

lemma exists_isPartiallyInteractiveFuzzyPair : ∃ (μJ : ℝ × ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ) (Z₁ Z₂ : Set ℝ),
    IsPartiallyInteractiveFuzzyPair μJ μ₁ μ₂ Z₁ Z₂ :=
  ⟨_, _, _, _, _, isPartiallyInteractiveFuzzyPair_prodJointMembership2_tent⟩

lemma exists_not_isPartiallyInteractiveFuzzyPair : ∃ (μJ : ℝ × ℝ → ℝ) (μ₁ μ₂ : ℝ → ℝ)
    (Z₁ Z₂ : Set ℝ), ¬ IsPartiallyInteractiveFuzzyPair μJ μ₁ μ₂ Z₁ Z₂ :=
  ⟨_, _, _, _, _, fun h ↦ h.2 isCompletelyInteractiveFuzzyPair_diagonalJointMembership_tent⟩

lemma exists_isCompletelyInteractiveFuzzyFamily : ∃ (μJ : (Fin 2 → ℝ) → ℝ) (μ : Fin 2 → ℝ → ℝ)
    (Z : Fin 2 → Set ℝ), IsCompletelyInteractiveFuzzyFamily μJ μ Z := by
  let μJ : (Fin 2 → ℝ) → ℝ := fun v ↦ diagonalJointMembership tentMembership (v 0, v 1)
  refine ⟨μJ, fun _ ↦ tentMembership, fun _ ↦ Set.univ, fun a ha0 ha1 ↦ ?_⟩
  have hle : a - 1 ≤ 1 - a := by linarith
  have hcut := alphaCut_tentMembership_eq_Icc ha0
  let e : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ :=
    { toFun := fun v ↦ (v 0, v 1), invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
      continuous_invFun := continuous_pi fun i ↦ by
        fin_cases i <;> [simpa using continuous_fst; simpa using continuous_snd] }
  have he_cut : alphaCut μJ (Set.pi Set.univ fun _ : Fin 2 ↦ (Set.univ : Set ℝ)) a =
      e ⁻¹' alphaCut (diagonalJointMembership tentMembership) (Set.univ ×ˢ Set.univ) a := by
    by_cases ha : 0 < a
    · ext v; simp [mem_alphaCut_of_pos ha, μJ, e]
    · rw [alphaCut_of_nonpos (not_lt.mp ha), alphaCut_of_nonpos (not_lt.mp ha), e.preimage_closure]
      congr 1; ext v; simp [mem_fuzzySupport, μJ, e]
  rw [he_cut, alphaCut_diagonalJointMembership]
  ext v; simp only [Set.mem_preimage, Set.mem_image, mem_hyperrectangleMainDiagonal_iff, e, hcut,
    csInf_Icc hle, csSup_Icc hle]
  refine ⟨fun ⟨z, hz, hp⟩ ↦ ?_, fun ⟨t, ⟨ht0, ht1⟩, hv⟩ ↦
    ⟨v 0, by rw [hv 0]; exact ⟨by nlinarith, by nlinarith⟩,
      Prod.ext rfl ((hv 0).trans (hv 1).symm)⟩⟩
  rcases Prod.mk.inj hp with ⟨h0, h1⟩
  obtain ⟨t, ht, ht1, -⟩ := mem_rectangleMainDiagonal_iff.mp
    ((rectangleMainDiagonal_self_eq_image_diag hle).symm.subset ⟨z, hz, rfl⟩)
  exact ⟨t, ht, fun i ↦ by fin_cases i <;> [exact h0.symm.trans ht1; exact h1.symm.trans ht1]⟩

lemma exists_not_isCompletelyInteractiveFuzzyFamily : ∃ (μJ : (Fin 2 → ℝ) → ℝ) (μ : Fin 2 → ℝ → ℝ)
    (Z : Fin 2 → Set ℝ), ¬ IsCompletelyInteractiveFuzzyFamily μJ μ Z :=
  ⟨_, _, _, prod_tent_fam_not_completelyInteractive⟩

lemma exists_isPartiallyInteractiveFuzzyFamily : ∃ (μJ : (Fin 2 → ℝ) → ℝ) (μ : Fin 2 → ℝ → ℝ)
    (Z : Fin 2 → Set ℝ), IsPartiallyInteractiveFuzzyFamily μJ μ Z :=
  ⟨_, _, _, prod_tent_fam_not_nonInteractive, prod_tent_fam_not_completelyInteractive⟩

lemma exists_not_isPartiallyInteractiveFuzzyFamily : ∃ (μJ : (Fin 2 → ℝ) → ℝ) (μ : Fin 2 → ℝ → ℝ)
    (Z : Fin 2 → Set ℝ), ¬ IsPartiallyInteractiveFuzzyFamily μJ μ Z :=
  let ⟨μJ, μ, Z, h⟩ := exists_isCompletelyInteractiveFuzzyFamily
  ⟨μJ, μ, Z, fun hp ↦ hp.2 h⟩

end NonVacuityWitnesses

end FuzzySet

module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection

/-!
# Set-Valued Operations, Linear Openness, Metric Regularity, and Ioffe's Equivalence Theorem

This module develops set-valued image, pointwise inverse, and codomain restriction operations
extending `SetValuedMap` (`PaperLib.MeasureTheory.Constructions.MeasurableSelection`),
Ioffe's $\gamma$-linear openness and $\gamma$-metric regularity with extended-real moduli
$\mathrm{sur}_\gamma$ and $\mathrm{reg}_\gamma$, Ioffe's equivalence theorem
($\mathrm{sur}_\gamma \cdot \mathrm{reg}_\gamma = 1$ under $0 \cdot \infty = 1$), Milyutin
regularity via $m_U(x) = \mathrm{infEDist}(x, U^c)$, and restricted regularity on
$F^V(x) = F(x) \cap V$.

## Main declarations

- `SetValuedMap.image`, `SetValuedMap.inv`, `SetValuedMap.restrictCodomain`,
  `SetValuedMap.isComplete_graph_restrictCodomain_of_isClosed`: multivalued operations and graph
  completeness under closed codomain restriction.
- `VariationalAnalysis.IsGammaLinearlyOpenAtRate`, `VariationalAnalysis.IsGammaLinearlyOpen`,
  `VariationalAnalysis.surModulus`, `VariationalAnalysis.IsGammaMetricallyRegularWithConstant`,
  `VariationalAnalysis.IsGammaMetricallyRegular`, `VariationalAnalysis.regModulus`:
  $\gamma$-linear openness and $\gamma$-metric regularity (`Metric.infEDist`).
- `VariationalAnalysis.mulWithZeroTopOne`, `VariationalAnalysis.IsGammaRegular`,
  `VariationalAnalysis.isGammaLinearlyOpen_iff_isGammaMetricallyRegular`,
  `VariationalAnalysis.regModulus_eq_inv_surModulus`,
  `VariationalAnalysis.mulWithZeroTopOne_surModulus_regModulus`: Ioffe's equivalence theorem.
- `VariationalAnalysis.milyutinRadius`, `VariationalAnalysis.IsMilyutinRegular`,
  `VariationalAnalysis.milyutinSurModulus`, `VariationalAnalysis.milyutinRegModulus`: Milyutin
  regularity and closed-ball characterization.
- `VariationalAnalysis.IsRestrictedGammaLinearlyOpenAtRate`,
  `VariationalAnalysis.IsRestrictedGammaRegular`, `VariationalAnalysis.restrictedSurModulus`,
  `VariationalAnalysis.restrictedRegModulus`, `VariationalAnalysis.IsRestrictedMilyutinRegular`,
  `VariationalAnalysis.restrictedMilyutinSurModulus`: restricted regularity on $F^V$.
-/

@[expose] public section

open scoped ENNReal

namespace SetValuedMap

section Operations

variable {X Y : Type*}

/-- Image $F(S) = \bigcup_{x \in S} F(x)$ of `S : Set X` under `F : X → Set Y`. -/
def image (F : X → Set Y) (S : Set X) : Set Y := ⋃ x ∈ S, F x

lemma image_def (F : X → Set Y) (S : Set X) : image F S = ⋃ x ∈ S, F x := rfl

@[simp, grind =] lemma mem_image_iff {F : X → Set Y} {S : Set X} {y : Y} :
    y ∈ image F S ↔ ∃ x ∈ S, y ∈ F x := by simp only [image_def, Set.mem_iUnion, exists_prop]

@[simp, grind =] lemma image_empty (F : X → Set Y) : image F ∅ = ∅ := by ext y; simp

@[simp, grind =] lemma image_singleton (F : X → Set Y) (x : X) : image F {x} = F x := by ext y; simp

/-- Set-valued image is monotone with respect to subset inclusion. -/
lemma image_mono {F : X → Set Y} {S T : Set X} (hST : S ⊆ T) : image F S ⊆ image F T :=
  fun _ hy ↦ let ⟨x, hx, hyx⟩ := mem_image_iff.mp hy; mem_image_iff.mpr ⟨x, hST hx, hyx⟩

/-- For `t ≥ 0`, `F x ⊆ SetValuedMap.image F (Metric.closedBall x t)`. -/
lemma subset_image_closedBall_self [PseudoMetricSpace X] (F : X → Set Y) {x : X} {t : ℝ}
    (ht : 0 ≤ t) : F x ⊆ image F (Metric.closedBall x t) :=
  fun _ hy ↦ mem_image_iff.mpr ⟨x, Metric.mem_closedBall_self ht, hy⟩

/-- Pointwise inverse $F^{-1}(y) = \{x \in X \mid y \in F(x)\}$ of `F : X → Set Y`. -/
def inv (F : X → Set Y) : Y → Set X := fun y ↦ {x | y ∈ F x}

lemma inv_def (F : X → Set Y) : inv F = fun y ↦ {x | y ∈ F x} := rfl

@[simp, grind =] lemma mem_inv_iff {F : X → Set Y} {y : Y} {x : X} : x ∈ inv F y ↔ y ∈ F x :=
  Iff.rfl

@[simp, grind =] lemma inv_inv (F : X → Set Y) : inv (inv F) = F := rfl

/-- Pointwise inverse at `y` coincides with `preimage F {y}`. -/
lemma inv_eq_preimage_singleton (F : X → Set Y) (y : Y) : inv F y = preimage F {y} := by
  ext x; simp [Set.Nonempty]

/-- Membership in `SetValuedMap.image F S` expressed via `SetValuedMap.inv`. -/
lemma mem_image_iff_exists_mem_inv {F : X → Set Y} {S : Set X} {y : Y} :
    y ∈ image F S ↔ ∃ x ∈ S, x ∈ inv F y := by simp only [mem_image_iff, mem_inv_iff]

/-- Codomain restriction $F^V(x) = F(x) \cap V$ of `F : X → Set Y` to `V : Set Y`. -/
def restrictCodomain (F : X → Set Y) (V : Set Y) : X → Set Y := fun x ↦ F x ∩ V

lemma restrictCodomain_def (F : X → Set Y) (V : Set Y) :
    restrictCodomain F V = fun x ↦ F x ∩ V := rfl

@[simp, grind =] lemma restrictCodomain_apply (F : X → Set Y) (V : Set Y) (x : X) :
    restrictCodomain F V x = F x ∩ V := rfl

lemma mem_restrictCodomain_iff {F : X → Set Y} {V : Set Y} {x : X} {y : Y} :
    y ∈ restrictCodomain F V x ↔ y ∈ F x ∧ y ∈ V := Iff.rfl

/-- Graph of `restrictCodomain F V` equals `graph F ∩ (Set.univ ×ˢ V)`. -/
lemma graph_restrictCodomain (F : X → Set Y) (V : Set Y) :
    graph (restrictCodomain F V) = graph F ∩ (Set.univ ×ˢ V) := by
  ext ⟨x, y⟩; simp [mem_graph_iff]

/-- Intersecting `graph (restrictCodomain F V)` with `U ×ˢ Set.univ` yields `graph F ∩ (U ×ˢ V)`. -/
lemma graph_restrictCodomain_inter_prod (F : X → Set Y) (U : Set X) (V : Set Y) :
    graph (restrictCodomain F V) ∩ (U ×ˢ Set.univ) = graph F ∩ (U ×ˢ V) := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, mem_graph_iff, restrictCodomain_apply, Set.mem_prod,
    Set.mem_univ, and_true]
  tauto

@[simp] lemma image_restrictCodomain (F : X → Set Y) (V : Set Y) (S : Set X) :
    image (restrictCodomain F V) S = image F S ∩ V := by
  ext y; simp only [mem_image_iff, restrictCodomain_apply, Set.mem_inter_iff]
  exact ⟨fun ⟨x, hx, h1, h2⟩ ↦ ⟨⟨x, hx, h1⟩, h2⟩, fun ⟨⟨x, hx, h1⟩, h2⟩ ↦ ⟨x, hx, h1, h2⟩⟩

/-- Pointwise inverse of `restrictCodomain F V` agrees with `inv F` on `V` and is `∅` off `V`. -/
lemma inv_restrictCodomain (F : X → Set Y) (V : Set Y) (y : Y) [Decidable (y ∈ V)] :
    inv (restrictCodomain F V) y = if y ∈ V then inv F y else ∅ := by
  ext x; split_ifs with hy <;> simp [hy]

lemma inv_restrictCodomain_of_mem {F : X → Set Y} {V : Set Y} {y : Y} (hy : y ∈ V) :
    inv (restrictCodomain F V) y = inv F y := by ext x; simp [hy]

lemma inv_restrictCodomain_of_notMem {F : X → Set Y} {V : Set Y} {y : Y} (hy : y ∉ V) :
    inv (restrictCodomain F V) y = ∅ := by ext x; simp [hy]

@[simp] lemma restrictCodomain_univ (F : X → Set Y) : restrictCodomain F Set.univ = F := by
  ext x y; simp

@[simp] lemma restrictCodomain_idem (F : X → Set Y) (V : Set Y) :
    restrictCodomain (restrictCodomain F V) V = restrictCodomain F V := by ext x y; simp

/-- Completeness of `graph F` in `X × Y` passes to `graph (restrictCodomain F V)` for closed `V`. -/
lemma isComplete_graph_restrictCodomain_of_isClosed [UniformSpace X] [UniformSpace Y]
    {F : X → Set Y} {V : Set Y} (hF : IsComplete (graph F)) (hV : IsClosed V) :
    IsComplete (graph (restrictCodomain F V)) := by
  rw [graph_restrictCodomain]; intro f hf hle; have hne : f.NeBot := hf.1
  obtain ⟨p, hpF, hp_lim⟩ := hF f hf (hle.trans (Filter.principal_mono.mpr Set.inter_subset_left))
  have hpV := (isClosed_univ.prod hV).mem_of_tendsto hp_lim
    (Filter.le_principal_iff.mp (hle.trans (Filter.principal_mono.mpr Set.inter_subset_right)))
  exact ⟨p, ⟨hpF, hpV⟩, hp_lim⟩

end Operations

end SetValuedMap

namespace VariationalAnalysis

open Metric Set
open SetValuedMap (restrictCodomain)

/-! ### $\gamma$-Linear Openness and Surjection Modulus -/

section GammaLinearOpenness

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A set-valued map `F : X → Set Y` is $\gamma$-linearly open at rate `r` on `(U, V)` if `0 < r`
and `closedBall v (r * t) ∩ V ⊆ SetValuedMap.image F (closedBall x t)` whenever `x ∈ U`,
`v ∈ F x`, and `ENNReal.ofReal t < γ x` (generalizes without requiring `γ > 0` on `U`). -/
def IsGammaLinearlyOpenAtRate (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y)
    (r : ℝ) : Prop :=
  0 < r ∧ ∀ x ∈ U, ∀ v ∈ F x, ∀ t : ℝ, ENNReal.ofReal t < γ x →
    closedBall v (r * t) ∩ V ⊆ SetValuedMap.image F (closedBall x t)

lemma isGammaLinearlyOpenAtRate_def (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y)
    (r : ℝ) : IsGammaLinearlyOpenAtRate γ F U V r =
      (0 < r ∧ ∀ x ∈ U, ∀ v ∈ F x, ∀ t : ℝ, ENNReal.ofReal t < γ x →
        closedBall v (r * t) ∩ V ⊆ SetValuedMap.image F (closedBall x t)) := rfl

@[simp, grind =] lemma isGammaLinearlyOpenAtRate_iff {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X}
    {V : Set Y} {r : ℝ} : IsGammaLinearlyOpenAtRate γ F U V r ↔
      0 < r ∧ ∀ x ∈ U, ∀ v ∈ F x, ∀ t : ℝ, ENNReal.ofReal t < γ x →
        closedBall v (r * t) ∩ V ⊆ SetValuedMap.image F (closedBall x t) := Iff.rfl

section
variable {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X} {V : Set Y} {r : ℝ}

/-- Point-centered vs. union-of-balls equivalence for `IsGammaLinearlyOpenAtRate`. -/
theorem isGammaLinearlyOpenAtRate_iff_iUnion_closedBall : IsGammaLinearlyOpenAtRate γ F U V r ↔
    0 < r ∧ ∀ x ∈ U, ∀ t : ℝ, ENNReal.ofReal t < γ x →
      (⋃ v ∈ F x, closedBall v (r * t)) ∩ V ⊆ SetValuedMap.image F (closedBall x t) := by
  simp only [isGammaLinearlyOpenAtRate_iff, and_congr_right_iff]
  exact fun _ ↦ ⟨fun h x hx t ht y ⟨hyU, hyV⟩ ↦
    let ⟨v, hv, hyv⟩ := mem_iUnion₂.mp hyU; h x hx v hv t ht ⟨hyv, hyV⟩,
    fun h x hx v hv t ht y ⟨hyv, hyV⟩ ↦ h x hx t ht ⟨mem_iUnion₂.mpr ⟨v, hv, hyv⟩, hyV⟩⟩

/-- Equivalence restricting `t` in `IsGammaLinearlyOpenAtRate` to `0 ≤ t`. -/
theorem isGammaLinearlyOpenAtRate_iff_nonneg_radius : IsGammaLinearlyOpenAtRate γ F U V r ↔
    0 < r ∧ ∀ x ∈ U, ∀ v ∈ F x, ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < γ x →
      closedBall v (r * t) ∩ V ⊆ SetValuedMap.image F (closedBall x t) := by
  refine ⟨fun ⟨hr, h⟩ ↦ ⟨hr, fun x hx v hv t _ ↦ h x hx v hv t⟩,
    fun ⟨hr, h⟩ ↦ ⟨hr, fun x hx v hv t htγ ↦ ?_⟩⟩
  rcases lt_or_ge t 0 with ht | ht
  · rw [closedBall_eq_empty.mpr (mul_neg_of_pos_of_neg hr ht), empty_inter]; exact empty_subset _
  · exact h x hx v hv t ht htγ

lemma IsGammaLinearlyOpenAtRate.pos (h : IsGammaLinearlyOpenAtRate γ F U V r) : 0 < r := h.1

/-- Decreasing a positive rate preserves `IsGammaLinearlyOpenAtRate`. -/
theorem IsGammaLinearlyOpenAtRate.mono_rate (h : IsGammaLinearlyOpenAtRate γ F U V r) {r' : ℝ}
    (hr' : 0 < r') (hrr' : r' ≤ r) : IsGammaLinearlyOpenAtRate γ F U V r' := by
  refine ⟨hr', fun x hx v hv t htγ ↦ ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · rw [closedBall_eq_empty.mpr (mul_neg_of_pos_of_neg hr' ht), empty_inter]; exact empty_subset _
  · exact (inter_subset_inter_left V
      (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hrr' ht))).trans
      (h.2 x hx v hv t htγ)
end

/-- `F` is $\gamma$-linearly open on `(U, V)` if some `r : ℝ` satisfies
`IsGammaLinearlyOpenAtRate γ F U V r`. -/
def IsGammaLinearlyOpen (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) : Prop :=
  ∃ r : ℝ, IsGammaLinearlyOpenAtRate γ F U V r

lemma isGammaLinearlyOpen_def (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    IsGammaLinearlyOpen γ F U V = ∃ r : ℝ, IsGammaLinearlyOpenAtRate γ F U V r := rfl

@[simp, grind =] lemma isGammaLinearlyOpen_iff {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X}
    {V : Set Y} : IsGammaLinearlyOpen γ F U V ↔ ∃ r : ℝ, IsGammaLinearlyOpenAtRate γ F U V r :=
  Iff.rfl

/-- Modulus of $\gamma$-surjection $\mathrm{sur}_\gamma F(U \mid V) \in [0, \infty]$. -/
noncomputable def surModulus (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) : ℝ≥0∞ :=
  sSup {q : ℝ≥0∞ | ∃ r : ℝ, IsGammaLinearlyOpenAtRate γ F U V r ∧ q = ENNReal.ofReal r}

lemma surModulus_def (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    surModulus γ F U V =
      sSup {q : ℝ≥0∞ | ∃ r : ℝ, IsGammaLinearlyOpenAtRate γ F U V r ∧ q = ENNReal.ofReal r} := rfl

section
variable {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X} {V : Set Y}

lemma ofReal_le_surModulus_of_isGammaLinearlyOpenAtRate {r : ℝ}
    (h : IsGammaLinearlyOpenAtRate γ F U V r) : ENNReal.ofReal r ≤ surModulus γ F U V :=
  le_sSup ⟨r, h, rfl⟩

/-- The surjection modulus vanishes iff `F` is not $\gamma$-linearly open on `(U, V)`. -/
theorem surModulus_eq_zero_iff : surModulus γ F U V = 0 ↔ ¬ IsGammaLinearlyOpen γ F U V := by
  refine ⟨fun h0 ⟨r, hr⟩ ↦ (ENNReal.ofReal_pos.mpr hr.pos).not_ge
      (h0 ▸ ofReal_le_surModulus_of_isGammaLinearlyOpenAtRate hr), fun hnot ↦ ?_⟩
  rw [surModulus, show {q : ℝ≥0∞ |
      ∃ r, IsGammaLinearlyOpenAtRate γ F U V r ∧ q = ENNReal.ofReal r} = ∅ from
    eq_empty_iff_forall_notMem.mpr fun _ ⟨r, hr, _⟩ ↦ hnot ⟨r, hr⟩, sSup_empty, bot_eq_zero]

/-- The surjection modulus is positive iff `F` is $\gamma$-linearly open on `(U, V)`. -/
theorem surModulus_pos_iff : 0 < surModulus γ F U V ↔ IsGammaLinearlyOpen γ F U V :=
  pos_iff_ne_zero.trans surModulus_eq_zero_iff.not_left

/-- Any positive `r` strictly below `surModulus γ F U V` witnesses `IsGammaLinearlyOpenAtRate`. -/
theorem isGammaLinearlyOpenAtRate_of_lt_surModulus {r : ℝ} (hr : 0 < r)
    (hlt : ENNReal.ofReal r < surModulus γ F U V) : IsGammaLinearlyOpenAtRate γ F U V r := by
  obtain ⟨_, ⟨r', hr', rfl⟩, hqr⟩ := lt_sSup_iff.mp hlt
  exact hr'.mono_rate hr ((ENNReal.ofReal_lt_ofReal_iff hr'.pos).mp hqr).le
end

end GammaLinearOpenness

section GammaLinearOpennessMetric

variable {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]

/-- When `Y` is a metric space (`closedBall v 0 = {v}`), `IsGammaLinearlyOpenAtRate` is
equivalent to its restriction to strictly positive radii `0 < t`. -/
theorem isGammaLinearlyOpenAtRate_iff_pos_radius {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X}
    {V : Set Y} {r : ℝ} : IsGammaLinearlyOpenAtRate γ F U V r ↔
      0 < r ∧ ∀ x ∈ U, ∀ v ∈ F x, ∀ t : ℝ, 0 < t → ENNReal.ofReal t < γ x →
        closedBall v (r * t) ∩ V ⊆ SetValuedMap.image F (closedBall x t) := by
  rw [isGammaLinearlyOpenAtRate_iff_nonneg_radius]
  refine ⟨fun ⟨hr, h⟩ ↦ ⟨hr, fun x hx v hv t ht ↦ h x hx v hv t ht.le⟩,
    fun ⟨hr, h⟩ ↦ ⟨hr, fun x hx v hv t ht htγ ↦ ?_⟩⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [mul_zero, closedBall_zero]
    exact inter_subset_left.trans
      (singleton_subset_iff.mpr (SetValuedMap.subset_image_closedBall_self F le_rfl hv))
  · exact h x hx v hv t ht_pos htγ

end GammaLinearOpennessMetric

/-! ### $\gamma$-Metric Regularity and Regularity Modulus -/

section GammaMetricRegularity

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- `F : X → Set Y` is $\gamma$-metrically regular with constant `κ` on `(U, V)` if `0 < κ` and
`infEDist x (SetValuedMap.inv F y) ≤ ENNReal.ofReal κ * infEDist y (F x)` whenever `x ∈ U`,
`y ∈ V`, and `ENNReal.ofReal κ * infEDist y (F x) < γ x` (valid without `γ > 0` on `U`). -/
def IsGammaMetricallyRegularWithConstant (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X)
    (V : Set Y) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ x ∈ U, ∀ y ∈ V, ENNReal.ofReal κ * infEDist y (F x) < γ x →
    infEDist x (SetValuedMap.inv F y) ≤ ENNReal.ofReal κ * infEDist y (F x)

lemma isGammaMetricallyRegularWithConstant_def (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X)
    (V : Set Y) (κ : ℝ) : IsGammaMetricallyRegularWithConstant γ F U V κ =
      (0 < κ ∧ ∀ x ∈ U, ∀ y ∈ V, ENNReal.ofReal κ * infEDist y (F x) < γ x →
        infEDist x (SetValuedMap.inv F y) ≤ ENNReal.ofReal κ * infEDist y (F x)) := rfl

@[simp, grind =] lemma isGammaMetricallyRegularWithConstant_iff {γ : X → ℝ≥0∞} {F : X → Set Y}
    {U : Set X} {V : Set Y} {κ : ℝ} : IsGammaMetricallyRegularWithConstant γ F U V κ ↔
      0 < κ ∧ ∀ x ∈ U, ∀ y ∈ V, ENNReal.ofReal κ * infEDist y (F x) < γ x →
        infEDist x (SetValuedMap.inv F y) ≤ ENNReal.ofReal κ * infEDist y (F x) := Iff.rfl

section
variable {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X} {V : Set Y} {κ : ℝ}

lemma IsGammaMetricallyRegularWithConstant.pos
    (h : IsGammaMetricallyRegularWithConstant γ F U V κ) : 0 < κ := h.1

/-- Increasing the constant preserves `IsGammaMetricallyRegularWithConstant`. -/
theorem IsGammaMetricallyRegularWithConstant.mono_const_top
    (h : IsGammaMetricallyRegularWithConstant γ F U V κ) {κ' : ℝ} (hκ' : κ ≤ κ') :
    IsGammaMetricallyRegularWithConstant γ F U V κ' := by
  refine ⟨lt_of_lt_of_le h.pos hκ', fun x hx y hy hlt ↦ ?_⟩
  have hle : ENNReal.ofReal κ * infEDist y (F x) ≤ ENNReal.ofReal κ' * infEDist y (F x) :=
    mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hκ') zero_le
  exact (h.2 x hx y hy (hle.trans_lt hlt)).trans hle

/-- Real `Metric.infDist` inequality implied by `IsGammaMetricallyRegularWithConstant` when both
`F x` and `SetValuedMap.inv F y` are nonempty. -/
theorem IsGammaMetricallyRegularWithConstant.infDist_le_mul_infDist
    (h : IsGammaMetricallyRegularWithConstant γ F U V κ) {x : X} (hx : x ∈ U) {y : Y} (hy : y ∈ V)
    (hFx : (F x).Nonempty) (hFy : (SetValuedMap.inv F y).Nonempty)
    (hlt : ENNReal.ofReal (κ * infDist y (F x)) < γ x) :
    infDist x (SetValuedMap.inv F y) ≤ κ * infDist y (F x) := by
  have hmul : ENNReal.ofReal (κ * infDist y (F x)) = ENNReal.ofReal κ * infEDist y (F x) := by
    rw [ENNReal.ofReal_mul h.pos.le, infDist, ENNReal.ofReal_toReal (infEDist_ne_top hFx)]
  have hreg := h.2 x hx y hy (hmul ▸ hlt)
  rw [← hmul] at hreg
  exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hFy)
    (mul_nonneg h.pos.le infDist_nonneg)).mp hreg
end

/-- `F` is $\gamma$-metrically regular on `(U, V)` if some `κ : ℝ` witnesses regularity. -/
def IsGammaMetricallyRegular (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) : Prop :=
  ∃ κ : ℝ, IsGammaMetricallyRegularWithConstant γ F U V κ

lemma isGammaMetricallyRegular_def (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    IsGammaMetricallyRegular γ F U V =
      ∃ κ : ℝ, IsGammaMetricallyRegularWithConstant γ F U V κ := rfl

@[simp, grind =] lemma isGammaMetricallyRegular_iff {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X}
    {V : Set Y} : IsGammaMetricallyRegular γ F U V ↔
      ∃ κ : ℝ, IsGammaMetricallyRegularWithConstant γ F U V κ := Iff.rfl

/-- Modulus of $\gamma$-metric regularity $\mathrm{reg}_\gamma F(U \mid V) \in [0, \infty]$. -/
noncomputable def regModulus (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) : ℝ≥0∞ :=
  sInf {q : ℝ≥0∞ | ∃ κ : ℝ, IsGammaMetricallyRegularWithConstant γ F U V κ ∧ q = ENNReal.ofReal κ}

lemma regModulus_def (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    regModulus γ F U V = sInf {q : ℝ≥0∞ |
      ∃ κ : ℝ, IsGammaMetricallyRegularWithConstant γ F U V κ ∧ q = ENNReal.ofReal κ} := rfl

section
variable {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X} {V : Set Y}

lemma regModulus_le_ofReal {κ : ℝ} (h : IsGammaMetricallyRegularWithConstant γ F U V κ) :
    regModulus γ F U V ≤ ENNReal.ofReal κ := sInf_le ⟨κ, h, rfl⟩

/-- The regularity modulus equals `⊤` iff `F` is not $\gamma$-metrically regular on `(U, V)`. -/
theorem regModulus_eq_top_iff : regModulus γ F U V = ⊤ ↔ ¬ IsGammaMetricallyRegular γ F U V := by
  refine ⟨fun htop ⟨κ, hκ⟩ ↦ (htop ▸ regModulus_le_ofReal hκ).not_gt ENNReal.ofReal_lt_top,
    fun hnot ↦ ?_⟩
  rw [regModulus, show {q : ℝ≥0∞ |
      ∃ κ, IsGammaMetricallyRegularWithConstant γ F U V κ ∧ q = ENNReal.ofReal κ} = ∅ from
    eq_empty_iff_forall_notMem.mpr fun _ ⟨κ, hκ, _⟩ ↦ hnot ⟨κ, hκ⟩, sInf_empty]

/-- The regularity modulus is finite iff `F` is $\gamma$-metrically regular on `(U, V)`. -/
theorem regModulus_lt_top_iff : regModulus γ F U V < ⊤ ↔ IsGammaMetricallyRegular γ F U V :=
  lt_top_iff_ne_top.trans regModulus_eq_top_iff.not_left
end

end GammaMetricRegularity

/-! ### Ioffe's Equivalence Theorem and $\gamma$-Regularity -/

section MulWithZeroTopOne

/-- Extended-real multiplication modified by the convention `0 * ⊤ = 1` and `⊤ * 0 = 1`. -/
noncomputable def mulWithZeroTopOne (a b : ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact if (a = 0 ∧ b = ⊤) ∨ (a = ⊤ ∧ b = 0) then 1 else a * b

lemma mulWithZeroTopOne_def (a b : ℝ≥0∞) : mulWithZeroTopOne a b = by
    classical
    exact if (a = 0 ∧ b = ⊤) ∨ (a = ⊤ ∧ b = 0) then 1 else a * b := rfl

@[simp] lemma mulWithZeroTopOne_zero_top : mulWithZeroTopOne 0 ⊤ = 1 := by
  rw [mulWithZeroTopOne_def]; simp

@[simp] lemma mulWithZeroTopOne_top_zero : mulWithZeroTopOne ⊤ 0 = 1 := by
  rw [mulWithZeroTopOne_def]; simp

@[simp] lemma mulWithZeroTopOne_zero_zero : mulWithZeroTopOne 0 0 = 0 := by
  rw [mulWithZeroTopOne_def]; simp

@[simp] lemma mulWithZeroTopOne_top_top : mulWithZeroTopOne ⊤ ⊤ = ⊤ := by
  rw [mulWithZeroTopOne_def]; simp

lemma mulWithZeroTopOne_eq_mul {a b : ℝ≥0∞} (h1 : ¬ (a = 0 ∧ b = ⊤))
    (h2 : ¬ (a = ⊤ ∧ b = 0)) : mulWithZeroTopOne a b = a * b := by
  rw [mulWithZeroTopOne_def]; simp [h1, h2]

@[simp] lemma mulWithZeroTopOne_one_left (b : ℝ≥0∞) : mulWithZeroTopOne 1 b = b := by
  rw [mulWithZeroTopOne_eq_mul (by simp) (by simp), one_mul]

@[simp] lemma mulWithZeroTopOne_one_right (a : ℝ≥0∞) : mulWithZeroTopOne a 1 = a := by
  rw [mulWithZeroTopOne_eq_mul (by simp) (by simp), mul_one]

lemma mulWithZeroTopOne_eq_mul_of_ne_zero {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) :
    mulWithZeroTopOne a b = a * b :=
  mulWithZeroTopOne_eq_mul (fun ⟨h, _⟩ ↦ ha h) (fun ⟨_, h⟩ ↦ hb h)

lemma mulWithZeroTopOne_eq_mul_of_ne_top {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    mulWithZeroTopOne a b = a * b :=
  mulWithZeroTopOne_eq_mul (fun ⟨_, h⟩ ↦ hb h) (fun ⟨h, _⟩ ↦ ha h)

@[simp] lemma mulWithZeroTopOne_self_inv (a : ℝ≥0∞) : mulWithZeroTopOne a a⁻¹ = 1 := by
  rcases eq_or_ne a 0 with rfl | ha0; · simp
  rcases eq_or_ne a ⊤ with rfl | hatop; · simp
  rw [mulWithZeroTopOne_eq_mul (by simp [ha0]) (by simp [hatop]), ENNReal.mul_inv_cancel ha0 hatop]

lemma mulWithZeroTopOne_comm (a b : ℝ≥0∞) : mulWithZeroTopOne a b = mulWithZeroTopOne b a := by
  classical
  simp only [mulWithZeroTopOne_def, mul_comm]
  exact if_congr (by tauto) rfl rfl

@[simp] lemma mulWithZeroTopOne_inv_self (a : ℝ≥0∞) : mulWithZeroTopOne a⁻¹ a = 1 := by
  rw [mulWithZeroTopOne_comm, mulWithZeroTopOne_self_inv]

end MulWithZeroTopOne

section IoffeEquivalenceForward

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Forward quantitative implication of Ioffe's equivalence theorem: $\gamma$-linear openness at
rate `r` implies $\gamma$-metric regularity with constant `r⁻¹`. -/
theorem IsGammaLinearlyOpenAtRate.isGammaMetricallyRegularWithConstant_inv
    {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X} {V : Set Y} {r : ℝ}
    (h : IsGammaLinearlyOpenAtRate γ F U V r) :
    IsGammaMetricallyRegularWithConstant γ F U V r⁻¹ := by
  refine ⟨inv_pos.mpr h.pos, fun x hx y hy hlt ↦ le_of_forall_gt_imp_ge_of_dense fun c hdc ↦ ?_⟩
  obtain ⟨t, _, hdt, ht_min⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_min hdc hlt)
  have ht_pos : 0 < t := ENNReal.ofReal_pos.mp (bot_le.trans_lt hdt)
  have h_inf_lt : infEDist y (F x) < ENNReal.ofReal (r * t) := by
    have hmul := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr h.pos).ne'
      ENNReal.ofReal_ne_top hdt
    rwa [← mul_assoc, ← ENNReal.ofReal_mul h.pos.le, mul_inv_cancel₀ h.pos.ne', ENNReal.ofReal_one,
      one_mul, ← ENNReal.ofReal_mul h.pos.le] at hmul
  obtain ⟨v, hv, hdyv⟩ := infEDist_lt_iff.mp h_inf_lt
  have hyB : y ∈ closedBall v (r * t) := by
    rw [mem_closedBall]
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (mul_pos h.pos ht_pos)] at hdyv
    exact hdyv.le
  obtain ⟨u, huB, hyu⟩ := SetValuedMap.mem_image_iff.mp
    (h.2 x hx v hv t (lt_of_lt_of_le ht_min (min_le_right c (γ x))) ⟨hyB, hy⟩)
  have hux : edist x u ≤ ENNReal.ofReal t := by
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff ht_pos.le, dist_comm]; exact mem_closedBall.mp huB
  exact (infEDist_le_edist_of_mem (SetValuedMap.mem_inv_iff.mpr hyu)).trans
    (hux.trans (lt_of_lt_of_le ht_min (min_le_left c (γ x))).le)

end IoffeEquivalenceForward

section IoffeEquivalenceConverse

variable {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]

/-- Converse quantitative implication of Ioffe's equivalence theorem: $\gamma$-metric regularity
with constant `κ` implies $\gamma$-linear openness at every rate `0 < r < κ⁻¹`. -/
theorem IsGammaMetricallyRegularWithConstant.isGammaLinearlyOpenAtRate_of_lt_inv
    {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X} {V : Set Y} {κ r : ℝ}
    (h : IsGammaMetricallyRegularWithConstant γ F U V κ) (hr : 0 < r) (hrκ : r < κ⁻¹) :
    IsGammaLinearlyOpenAtRate γ F U V r := by
  rw [isGammaLinearlyOpenAtRate_iff_pos_radius]
  refine ⟨hr, fun x hx v hv t ht htγ y ⟨hyB, hyV⟩ ↦ ?_⟩
  have hκr : κ * r < 1 := (mul_lt_mul_of_pos_left hrκ h.pos).trans_eq (mul_inv_cancel₀ h.pos.ne')
  have h_inf_y : infEDist y (F x) ≤ ENNReal.ofReal (r * t) := by
    refine (infEDist_le_edist_of_mem hv).trans ?_
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (mul_pos hr ht).le]; exact mem_closedBall.mp hyB
  have h_mul_lt : ENNReal.ofReal κ * infEDist y (F x) < ENNReal.ofReal t := calc
    ENNReal.ofReal κ * infEDist y (F x) ≤ ENNReal.ofReal κ * ENNReal.ofReal (r * t) :=
      mul_le_mul_of_nonneg_left h_inf_y zero_le
    _ = ENNReal.ofReal (κ * r * t) := by rw [← ENNReal.ofReal_mul h.pos.le, mul_assoc]
    _ < ENNReal.ofReal t := (ENNReal.ofReal_lt_ofReal_iff ht).mpr (by nlinarith)
  obtain ⟨u, hu, hxu⟩ :=
    infEDist_lt_iff.mp ((h.2 x hx y hyV (h_mul_lt.trans htγ)).trans_lt h_mul_lt)
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff ht, dist_comm] at hxu
  exact SetValuedMap.mem_image_iff.mpr
    ⟨u, mem_closedBall.mpr hxu.le, SetValuedMap.mem_inv_iff.mp hu⟩

/-- **Ioffe's equivalence theorem** (qualitative form, generalized without `γ > 0` on `U`):
`F` is $\gamma$-linearly open on `(U, V)` iff `F` is $\gamma$-metrically regular on `(U, V)`. -/
theorem isGammaLinearlyOpen_iff_isGammaMetricallyRegular {γ : X → ℝ≥0∞} {F : X → Set Y}
    {U : Set X} {V : Set Y} : IsGammaLinearlyOpen γ F U V ↔ IsGammaMetricallyRegular γ F U V :=
  ⟨fun ⟨r, hr⟩ ↦ ⟨r⁻¹, hr.isGammaMetricallyRegularWithConstant_inv⟩, fun ⟨κ, hκ⟩ ↦ ⟨(2 * κ)⁻¹,
    hκ.isGammaLinearlyOpenAtRate_of_lt_inv (inv_pos.mpr (mul_pos zero_lt_two hκ.pos))
      (inv_strictAnti₀ hκ.pos (by linarith [hκ.pos]))⟩⟩

/-- **Ioffe's equivalence theorem** (regularity modulus reciprocal formula). -/
theorem regModulus_eq_inv_surModulus (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    regModulus γ F U V = (surModulus γ F U V)⁻¹ := by
  refine le_antisymm ?_ ?_
  · rw [ENNReal.le_inv_iff_le_inv]; refine sSup_le ?_; rintro q ⟨r, hr, rfl⟩
    rw [ENNReal.le_inv_iff_le_inv, ← ENNReal.ofReal_inv_of_pos hr.pos]
    exact regModulus_le_ofReal hr.isGammaMetricallyRegularWithConstant_inv
  · refine le_sInf ?_; rintro q ⟨κ, hκ, rfl⟩
    rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos hκ.pos]
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    rcases eq_or_ne c 0 with rfl | hc0; · exact zero_le
    have hc_lt : c.toReal < κ⁻¹ := (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hκ.pos)).mp
      (by rwa [ENNReal.ofReal_toReal hc.ne_top])
    rw [← ENNReal.ofReal_toReal hc.ne_top]
    exact ofReal_le_surModulus_of_isGammaLinearlyOpenAtRate
      (hκ.isGammaLinearlyOpenAtRate_of_lt_inv (ENNReal.toReal_pos hc0 hc.ne_top) hc_lt)

/-- **Ioffe's equivalence theorem** (surjection modulus reciprocal formula). -/
theorem surModulus_eq_inv_regModulus (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    surModulus γ F U V = (regModulus γ F U V)⁻¹ := by rw [regModulus_eq_inv_surModulus, inv_inv]

/-- **Ioffe's equivalence theorem** (product identity under $0 \cdot \infty = 1$). -/
theorem mulWithZeroTopOne_surModulus_regModulus (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X)
    (V : Set Y) : mulWithZeroTopOne (surModulus γ F U V) (regModulus γ F U V) = 1 := by
  rw [regModulus_eq_inv_surModulus, mulWithZeroTopOne_self_inv]

/-- **Ioffe's equivalence theorem** (`surModulus * regModulus = 1` for `0 < surModulus < ⊤`). -/
theorem surModulus_mul_regModulus_eq_one {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X} {V : Set Y}
    (h0 : 0 < surModulus γ F U V) (htop : surModulus γ F U V < ⊤) :
    surModulus γ F U V * regModulus γ F U V = 1 := by
  rw [regModulus_eq_inv_surModulus, ENNReal.mul_inv_cancel h0.ne' htop.ne]

end IoffeEquivalenceConverse

section GammaRegular

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A set-valued map `F : X → Set Y` is $\gamma$-regular on `(U, V)` if it is both
$\gamma$-linearly open and $\gamma$-metrically regular on `(U, V)`. -/
def IsGammaRegular (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) : Prop :=
  IsGammaLinearlyOpen γ F U V ∧ IsGammaMetricallyRegular γ F U V

lemma isGammaRegular_def (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    IsGammaRegular γ F U V = (IsGammaLinearlyOpen γ F U V ∧ IsGammaMetricallyRegular γ F U V) :=
  rfl

@[simp, grind =] lemma isGammaRegular_iff {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X} {V : Set Y} :
    IsGammaRegular γ F U V ↔ IsGammaLinearlyOpen γ F U V ∧ IsGammaMetricallyRegular γ F U V :=
  Iff.rfl

end GammaRegular

section GammaRegularEquiv

variable {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
variable {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X} {V : Set Y}

/-- Equivalence between `IsGammaRegular` and `IsGammaLinearlyOpen`. -/
theorem isGammaRegular_iff_isGammaLinearlyOpen :
    IsGammaRegular γ F U V ↔ IsGammaLinearlyOpen γ F U V := by
  simp only [isGammaRegular_iff, isGammaLinearlyOpen_iff_isGammaMetricallyRegular, and_self]

/-- Equivalence between `IsGammaRegular` and `IsGammaMetricallyRegular`. -/
theorem isGammaRegular_iff_isGammaMetricallyRegular :
    IsGammaRegular γ F U V ↔ IsGammaMetricallyRegular γ F U V := by
  simp only [isGammaRegular_iff, ← isGammaLinearlyOpen_iff_isGammaMetricallyRegular, and_self]

/-- A map is $\gamma$-regular on `(U, V)` iff its surjection modulus is positive. -/
theorem isGammaRegular_iff_surModulus_pos : IsGammaRegular γ F U V ↔ 0 < surModulus γ F U V :=
  isGammaRegular_iff_isGammaLinearlyOpen.trans surModulus_pos_iff.symm

/-- A map is $\gamma$-regular on `(U, V)` iff its regularity modulus is finite. -/
theorem isGammaRegular_iff_regModulus_lt_top : IsGammaRegular γ F U V ↔ regModulus γ F U V < ⊤ :=
  isGammaRegular_iff_isGammaMetricallyRegular.trans regModulus_lt_top_iff.symm

end GammaRegularEquiv

/-! ### Milyutin Radius and Milyutin Regularity -/

section MilyutinRadius

variable {X : Type*} [PseudoMetricSpace X]

/-- The Milyutin boundary radius $m_U(x) := \mathrm{infEDist}(x, U^c) \in [0, \infty]$. -/
noncomputable def milyutinRadius (U : Set X) (x : X) : ℝ≥0∞ := infEDist x Uᶜ

lemma milyutinRadius_def (U : Set X) (x : X) : milyutinRadius U x = infEDist x Uᶜ := rfl

@[simp] lemma milyutinRadius_univ (x : X) : milyutinRadius (univ : Set X) x = ⊤ := by
  simp [milyutinRadius]

/-- At any point `x` of an open set `U`, `0 < milyutinRadius U x`. -/
lemma milyutinRadius_pos_of_isOpen {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    0 < milyutinRadius U x := by
  rw [milyutinRadius, infEDist_pos_iff_notMem_closure, hU.isClosed_compl.closure_eq]
  exact notMem_compl_iff.mpr hx

/-- Any closed ball around `x` of radius strictly smaller than `milyutinRadius U x` lies in `U`. -/
lemma closedBall_subset_of_lt_milyutinRadius {U : Set X} {x : X} {t : ℝ}
    (ht : ENNReal.ofReal t < milyutinRadius U x) : closedBall x t ⊆ U := by
  intro z hz; by_contra hzU
  have hdz : edist x z ≤ ENNReal.ofReal t := by
    rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal (mem_closedBall.mp hz)
  exact ((infEDist_le_edist_of_mem (mem_compl hzU)).trans hdz).not_gt ht

/-- If `closedBall x t ⊆ U`, then `ENNReal.ofReal t ≤ milyutinRadius U x`. -/
lemma le_milyutinRadius_of_closedBall_subset {U : Set X} {x : X} {t : ℝ}
    (hsub : closedBall x t ⊆ U) : ENNReal.ofReal t ≤ milyutinRadius U x := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ENNReal.ofReal_eq_zero.mpr ht]
  · refine le_infEDist.mpr fun y hy ↦ ?_
    have hyB : y ∉ closedBall x t := fun hyB ↦ hy (hsub hyB)
    rw [mem_closedBall, dist_comm, not_le] at hyB
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hyB.le

/-- If `0 < t'`, `t < t'`, and `closedBall x t' ⊆ U`, then
`ENNReal.ofReal t < milyutinRadius U x`. -/
lemma lt_milyutinRadius_of_closedBall_subset_of_lt {U : Set X} {x : X} {t t' : ℝ}
    (ht' : 0 < t') (htt' : t < t') (hsub : closedBall x t' ⊆ U) :
    ENNReal.ofReal t < milyutinRadius U x :=
  ((ENNReal.ofReal_lt_ofReal_iff ht').mpr htt').trans_le
    (le_milyutinRadius_of_closedBall_subset hsub)

end MilyutinRadius

section MilyutinDefs

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Milyutin linear openness at rate `r` on `(U, V)`. -/
def IsMilyutinLinearlyOpenAtRate (F : X → Set Y) (U : Set X) (V : Set Y) (r : ℝ) : Prop :=
  IsGammaLinearlyOpenAtRate (milyutinRadius U) F U V r

lemma isMilyutinLinearlyOpenAtRate_def (F : X → Set Y) (U : Set X) (V : Set Y) (r : ℝ) :
    IsMilyutinLinearlyOpenAtRate F U V r =
      IsGammaLinearlyOpenAtRate (milyutinRadius U) F U V r := rfl

@[simp, grind =] lemma isMilyutinLinearlyOpenAtRate_iff {F : X → Set Y} {U : Set X} {V : Set Y}
    {r : ℝ} : IsMilyutinLinearlyOpenAtRate F U V r ↔
      IsGammaLinearlyOpenAtRate (milyutinRadius U) F U V r := Iff.rfl

/-- Milyutin linear openness on `(U, V)`. -/
def IsMilyutinLinearlyOpen (F : X → Set Y) (U : Set X) (V : Set Y) : Prop :=
  IsGammaLinearlyOpen (milyutinRadius U) F U V

lemma isMilyutinLinearlyOpen_def (F : X → Set Y) (U : Set X) (V : Set Y) :
    IsMilyutinLinearlyOpen F U V = IsGammaLinearlyOpen (milyutinRadius U) F U V := rfl

@[simp, grind =] lemma isMilyutinLinearlyOpen_iff {F : X → Set Y} {U : Set X} {V : Set Y} :
    IsMilyutinLinearlyOpen F U V ↔ IsGammaLinearlyOpen (milyutinRadius U) F U V := Iff.rfl

/-- Milyutin metric regularity on `(U, V)`. -/
def IsMilyutinMetricallyRegular (F : X → Set Y) (U : Set X) (V : Set Y) : Prop :=
  IsGammaMetricallyRegular (milyutinRadius U) F U V

lemma isMilyutinMetricallyRegular_def (F : X → Set Y) (U : Set X) (V : Set Y) :
    IsMilyutinMetricallyRegular F U V = IsGammaMetricallyRegular (milyutinRadius U) F U V := rfl

@[simp, grind =] lemma isMilyutinMetricallyRegular_iff {F : X → Set Y} {U : Set X} {V : Set Y} :
    IsMilyutinMetricallyRegular F U V ↔
      IsGammaMetricallyRegular (milyutinRadius U) F U V := Iff.rfl

/-- Milyutin regularity on `(U, V)`. -/
def IsMilyutinRegular (F : X → Set Y) (U : Set X) (V : Set Y) : Prop :=
  IsGammaRegular (milyutinRadius U) F U V

lemma isMilyutinRegular_def (F : X → Set Y) (U : Set X) (V : Set Y) :
    IsMilyutinRegular F U V = IsGammaRegular (milyutinRadius U) F U V := rfl

@[simp, grind =] lemma isMilyutinRegular_iff {F : X → Set Y} {U : Set X} {V : Set Y} :
    IsMilyutinRegular F U V ↔ IsGammaRegular (milyutinRadius U) F U V := Iff.rfl

/-- Milyutin surjection modulus $\mathrm{sur}_m F(U \mid V)$. -/
noncomputable def milyutinSurModulus (F : X → Set Y) (U : Set X) (V : Set Y) : ℝ≥0∞ :=
  surModulus (milyutinRadius U) F U V

lemma milyutinSurModulus_def (F : X → Set Y) (U : Set X) (V : Set Y) :
    milyutinSurModulus F U V = surModulus (milyutinRadius U) F U V := rfl

@[simp, grind =] lemma milyutinSurModulus_eq (F : X → Set Y) (U : Set X) (V : Set Y) :
    milyutinSurModulus F U V = surModulus (milyutinRadius U) F U V := rfl

/-- Milyutin metric regularity modulus $\mathrm{reg}_m F(U \mid V)$. -/
noncomputable def milyutinRegModulus (F : X → Set Y) (U : Set X) (V : Set Y) : ℝ≥0∞ :=
  regModulus (milyutinRadius U) F U V

lemma milyutinRegModulus_def (F : X → Set Y) (U : Set X) (V : Set Y) :
    milyutinRegModulus F U V = regModulus (milyutinRadius U) F U V := rfl

@[simp, grind =] lemma milyutinRegModulus_eq (F : X → Set Y) (U : Set X) (V : Set Y) :
    milyutinRegModulus F U V = regModulus (milyutinRadius U) F U V := rfl

end MilyutinDefs

section MilyutinEquiv

variable {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]

/-- Equivalence between Milyutin linear openness and Milyutin metric regularity. -/
theorem isMilyutinLinearlyOpen_iff_isMilyutinMetricallyRegular {F : X → Set Y} {U : Set X}
    {V : Set Y} : IsMilyutinLinearlyOpen F U V ↔ IsMilyutinMetricallyRegular F U V :=
  isGammaLinearlyOpen_iff_isGammaMetricallyRegular

/-- Equivalence between `IsMilyutinRegular` and `IsMilyutinLinearlyOpen`. -/
theorem isMilyutinRegular_iff_isMilyutinLinearlyOpen {F : X → Set Y} {U : Set X} {V : Set Y} :
    IsMilyutinRegular F U V ↔ IsMilyutinLinearlyOpen F U V :=
  isGammaRegular_iff_isGammaLinearlyOpen

/-- Equivalence between `IsMilyutinRegular` and `IsMilyutinMetricallyRegular`. -/
theorem isMilyutinRegular_iff_isMilyutinMetricallyRegular {F : X → Set Y} {U : Set X} {V : Set Y} :
    IsMilyutinRegular F U V ↔ IsMilyutinMetricallyRegular F U V :=
  isGammaRegular_iff_isGammaMetricallyRegular

/-- The Milyutin regularity modulus equals `(milyutinSurModulus F U V)⁻¹`. -/
theorem milyutinRegModulus_eq_inv_milyutinSurModulus (F : X → Set Y) (U : Set X) (V : Set Y) :
    milyutinRegModulus F U V = (milyutinSurModulus F U V)⁻¹ := regModulus_eq_inv_surModulus _ F U V

/-- Milyutin product identity under $0 \cdot \infty = 1$. -/
theorem mulWithZeroTopOne_milyutinSurModulus_milyutinRegModulus (F : X → Set Y) (U : Set X)
    (V : Set Y) : mulWithZeroTopOne (milyutinSurModulus F U V) (milyutinRegModulus F U V) = 1 :=
  mulWithZeroTopOne_surModulus_regModulus _ F U V

/-- Extended-real product identity `milyutinSurModulus * milyutinRegModulus = 1`. -/
theorem milyutinSurModulus_mul_milyutinRegModulus_eq_one {F : X → Set Y} {U : Set X} {V : Set Y}
    (h0 : 0 < milyutinSurModulus F U V) (htop : milyutinSurModulus F U V < ⊤) :
    milyutinSurModulus F U V * milyutinRegModulus F U V = 1 :=
  surModulus_mul_regModulus_eq_one h0 htop

/-- Closed-ball inclusion characterization of `milyutinSurModulus F U V`. -/
theorem milyutinSurModulus_eq_sSup_closedBall_subset (F : X → Set Y) (U : Set X) (V : Set Y) :
    milyutinSurModulus F U V =
      sSup {q : ℝ≥0∞ | ∃ r : ℝ, 0 < r ∧
        (∀ x ∈ U, ∀ v ∈ F x, ∀ t : ℝ, 0 ≤ t → closedBall x t ⊆ U →
          closedBall v (r * t) ∩ V ⊆ SetValuedMap.image F (closedBall x t)) ∧
        q = ENNReal.ofReal r} := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro q ⟨r, hr_open, rfl⟩; refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    rcases eq_or_ne c 0 with rfl | hc0; · exact zero_le
    have hr'_lt : c.toReal < r :=
      (ENNReal.ofReal_lt_ofReal_iff hr_open.pos).mp (by rwa [ENNReal.ofReal_toReal hc.ne_top])
    rw [← ENNReal.ofReal_toReal hc.ne_top]
    refine le_sSup ⟨c.toReal, ENNReal.toReal_pos hc0 hc.ne_top, fun x hx v hv t ht hsub ↦ ?_, rfl⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [mul_zero, closedBall_zero]
      exact inter_subset_left.trans
        (singleton_subset_iff.mpr (SetValuedMap.subset_image_closedBall_self F le_rfl hv))
    · have hs_lt : c.toReal / r * t < t := by
        simpa only [one_mul] using
          mul_lt_mul_of_pos_right ((div_lt_one hr_open.pos).mpr hr'_lt) ht_pos
      have hinc := hr_open.2 x hx v hv (c.toReal / r * t)
        (lt_milyutinRadius_of_closedBall_subset_of_lt ht_pos hs_lt hsub)
      rw [← mul_assoc, mul_div_cancel₀ _ hr_open.pos.ne'] at hinc
      exact hinc.trans (SetValuedMap.image_mono (closedBall_subset_closedBall hs_lt.le))
  · rintro q ⟨r, hr, hball, rfl⟩; refine ofReal_le_surModulus_of_isGammaLinearlyOpenAtRate ?_
    rw [isGammaLinearlyOpenAtRate_iff_nonneg_radius]
    exact ⟨hr, fun x hx v hv t ht htγ ↦
      hball x hx v hv t ht (closedBall_subset_of_lt_milyutinRadius htγ)⟩

end MilyutinEquiv

/-! ### Restricted Regularity on $F^V$ -/

section RestrictedGammaDefs

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Restricted $\gamma$-linear openness at rate `r` on `(U, V)`. -/
def IsRestrictedGammaLinearlyOpenAtRate (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y)
    (r : ℝ) : Prop := IsGammaLinearlyOpenAtRate γ (restrictCodomain F V) U V r

lemma isRestrictedGammaLinearlyOpenAtRate_def (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X)
    (V : Set Y) (r : ℝ) : IsRestrictedGammaLinearlyOpenAtRate γ F U V r =
      IsGammaLinearlyOpenAtRate γ (restrictCodomain F V) U V r := rfl

@[simp, grind =] lemma isRestrictedGammaLinearlyOpenAtRate_iff {γ : X → ℝ≥0∞} {F : X → Set Y}
    {U : Set X} {V : Set Y} {r : ℝ} : IsRestrictedGammaLinearlyOpenAtRate γ F U V r ↔
      0 < r ∧ ∀ x ∈ U, ∀ v ∈ F x ∩ V, ∀ t : ℝ, ENNReal.ofReal t < γ x →
        closedBall v (r * t) ∩ V ⊆ SetValuedMap.image F (closedBall x t) := by
  simp only [IsRestrictedGammaLinearlyOpenAtRate, isGammaLinearlyOpenAtRate_iff,
    SetValuedMap.restrictCodomain_apply, SetValuedMap.image_restrictCodomain, subset_inter_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    forall₂_congr fun _ _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, inter_subset_right⟩⟩

/-- Restricted $\gamma$-linear openness on `(U, V)`. -/
def IsRestrictedGammaLinearlyOpen (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    Prop := IsGammaLinearlyOpen γ (restrictCodomain F V) U V

lemma isRestrictedGammaLinearlyOpen_def (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    IsRestrictedGammaLinearlyOpen γ F U V =
      IsGammaLinearlyOpen γ (restrictCodomain F V) U V := rfl

@[simp, grind =] lemma isRestrictedGammaLinearlyOpen_iff {γ : X → ℝ≥0∞} {F : X → Set Y}
    {U : Set X} {V : Set Y} : IsRestrictedGammaLinearlyOpen γ F U V ↔
      ∃ r : ℝ, IsRestrictedGammaLinearlyOpenAtRate γ F U V r := Iff.rfl

/-- Restricted $\gamma$-metric regularity on `(U, V)`. -/
def IsRestrictedGammaMetricallyRegular (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    Prop := IsGammaMetricallyRegular γ (restrictCodomain F V) U V

lemma isRestrictedGammaMetricallyRegular_def (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X)
    (V : Set Y) : IsRestrictedGammaMetricallyRegular γ F U V =
      IsGammaMetricallyRegular γ (restrictCodomain F V) U V := rfl

@[simp, grind =] lemma isRestrictedGammaMetricallyRegular_iff {γ : X → ℝ≥0∞} {F : X → Set Y}
    {U : Set X} {V : Set Y} : IsRestrictedGammaMetricallyRegular γ F U V ↔
      IsGammaMetricallyRegular γ (restrictCodomain F V) U V := Iff.rfl

/-- Restricted $\gamma$-regularity on `(U, V)`. -/
def IsRestrictedGammaRegular (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) : Prop :=
  IsGammaRegular γ (restrictCodomain F V) U V

lemma isRestrictedGammaRegular_def (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    IsRestrictedGammaRegular γ F U V = IsGammaRegular γ (restrictCodomain F V) U V := rfl

@[simp, grind =] lemma isRestrictedGammaRegular_iff {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X}
    {V : Set Y} : IsRestrictedGammaRegular γ F U V ↔
      IsRestrictedGammaLinearlyOpen γ F U V ∧ IsRestrictedGammaMetricallyRegular γ F U V := Iff.rfl

/-- Restricted $\gamma$-surjection modulus $\mathrm{sur}_\gamma F^V(U \mid V)$. -/
noncomputable def restrictedSurModulus (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    ℝ≥0∞ := surModulus γ (restrictCodomain F V) U V

lemma restrictedSurModulus_def (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    restrictedSurModulus γ F U V = surModulus γ (restrictCodomain F V) U V := rfl

@[simp, grind =] lemma restrictedSurModulus_eq (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X)
    (V : Set Y) : restrictedSurModulus γ F U V = surModulus γ (restrictCodomain F V) U V := rfl

/-- Restricted $\gamma$-metric regularity modulus $\mathrm{reg}_\gamma F^V(U \mid V)$. -/
noncomputable def restrictedRegModulus (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    ℝ≥0∞ := regModulus γ (restrictCodomain F V) U V

lemma restrictedRegModulus_def (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X) (V : Set Y) :
    restrictedRegModulus γ F U V = regModulus γ (restrictCodomain F V) U V := rfl

@[simp, grind =] lemma restrictedRegModulus_eq (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X)
    (V : Set Y) : restrictedRegModulus γ F U V = regModulus γ (restrictCodomain F V) U V := rfl

/-- Unrestricted $\gamma$-linear openness at rate `r` implies restricted openness at rate `r`. -/
theorem IsGammaLinearlyOpenAtRate.isRestrictedGammaLinearlyOpenAtRate {γ : X → ℝ≥0∞}
    {F : X → Set Y} {U : Set X} {V : Set Y} {r : ℝ} (h : IsGammaLinearlyOpenAtRate γ F U V r) :
    IsRestrictedGammaLinearlyOpenAtRate γ F U V r :=
  isRestrictedGammaLinearlyOpenAtRate_iff.mpr ⟨h.pos, fun x hx v hv t htγ ↦ h.2 x hx v hv.1 t htγ⟩

/-- Unrestricted surjection modulus is bounded above by the restricted surjection modulus. -/
theorem surModulus_le_restrictedSurModulus (γ : X → ℝ≥0∞) (F : X → Set Y) (U : Set X)
    (V : Set Y) : surModulus γ F U V ≤ restrictedSurModulus γ F U V := by
  refine sSup_le ?_; rintro q ⟨r, hr, rfl⟩
  exact ofReal_le_surModulus_of_isGammaLinearlyOpenAtRate hr.isRestrictedGammaLinearlyOpenAtRate

/-- When `SetValuedMap.image F U ⊆ V`, restricted and unrestricted $\gamma$-openness coincide. -/
theorem isRestrictedGammaLinearlyOpenAtRate_iff_of_image_subset {γ : X → ℝ≥0∞} {F : X → Set Y}
    {U : Set X} {V : Set Y} (hUV : SetValuedMap.image F U ⊆ V) {r : ℝ} :
    IsRestrictedGammaLinearlyOpenAtRate γ F U V r ↔ IsGammaLinearlyOpenAtRate γ F U V r :=
  ⟨fun h ↦ let h' := isRestrictedGammaLinearlyOpenAtRate_iff.mp h; ⟨h'.1, fun x hx v hv t htγ ↦
    h'.2 x hx v ⟨hv, hUV (SetValuedMap.mem_image_iff.mpr ⟨x, hx, hv⟩)⟩ t htγ⟩,
    IsGammaLinearlyOpenAtRate.isRestrictedGammaLinearlyOpenAtRate⟩

end RestrictedGammaDefs

section RestrictedGammaEquiv

variable {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
variable {γ : X → ℝ≥0∞} {F : X → Set Y} {U : Set X} {V : Set Y}

/-- Restricted Ioffe equivalence: `IsRestrictedGammaLinearlyOpen` iff
`IsRestrictedGammaMetricallyRegular`. -/
theorem isRestrictedGammaLinearlyOpen_iff_isRestrictedGammaMetricallyRegular :
    IsRestrictedGammaLinearlyOpen γ F U V ↔ IsRestrictedGammaMetricallyRegular γ F U V :=
  isGammaLinearlyOpen_iff_isGammaMetricallyRegular

/-- Equivalence between `IsRestrictedGammaRegular` and `IsRestrictedGammaLinearlyOpen`. -/
theorem isRestrictedGammaRegular_iff_isRestrictedGammaLinearlyOpen :
    IsRestrictedGammaRegular γ F U V ↔ IsRestrictedGammaLinearlyOpen γ F U V :=
  isGammaRegular_iff_isGammaLinearlyOpen

/-- Equivalence between `IsRestrictedGammaRegular` and `IsRestrictedGammaMetricallyRegular`. -/
theorem isRestrictedGammaRegular_iff_isRestrictedGammaMetricallyRegular :
    IsRestrictedGammaRegular γ F U V ↔ IsRestrictedGammaMetricallyRegular γ F U V :=
  isGammaRegular_iff_isGammaMetricallyRegular

/-- The restricted regularity modulus equals `(restrictedSurModulus γ F U V)⁻¹`. -/
theorem restrictedRegModulus_eq_inv_restrictedSurModulus (γ : X → ℝ≥0∞) (F : X → Set Y)
    (U : Set X) (V : Set Y) : restrictedRegModulus γ F U V = (restrictedSurModulus γ F U V)⁻¹ :=
  regModulus_eq_inv_surModulus _ _ U V

/-- Restricted Ioffe product identity under $0 \cdot \infty = 1$. -/
theorem mulWithZeroTopOne_restrictedSurModulus_restrictedRegModulus (γ : X → ℝ≥0∞) (F : X → Set Y)
    (U : Set X) (V : Set Y) :
    mulWithZeroTopOne (restrictedSurModulus γ F U V) (restrictedRegModulus γ F U V) = 1 :=
  mulWithZeroTopOne_surModulus_regModulus _ _ U V

/-- Extended-real product identity `restrictedSurModulus * restrictedRegModulus = 1`. -/
theorem restrictedSurModulus_mul_restrictedRegModulus_eq_one
    (h0 : 0 < restrictedSurModulus γ F U V) (htop : restrictedSurModulus γ F U V < ⊤) :
    restrictedSurModulus γ F U V * restrictedRegModulus γ F U V = 1 :=
  surModulus_mul_regModulus_eq_one h0 htop

end RestrictedGammaEquiv

section RestrictedMilyutinDefs

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Restricted Milyutin linear openness at rate `r` on `(U, V)`. -/
def IsRestrictedMilyutinLinearlyOpenAtRate (F : X → Set Y) (U : Set X) (V : Set Y) (r : ℝ) :
    Prop := IsRestrictedGammaLinearlyOpenAtRate (milyutinRadius U) F U V r

lemma isRestrictedMilyutinLinearlyOpenAtRate_def (F : X → Set Y) (U : Set X) (V : Set Y)
    (r : ℝ) : IsRestrictedMilyutinLinearlyOpenAtRate F U V r =
      IsRestrictedGammaLinearlyOpenAtRate (milyutinRadius U) F U V r := rfl

@[simp, grind =] lemma isRestrictedMilyutinLinearlyOpenAtRate_iff {F : X → Set Y} {U : Set X}
    {V : Set Y} {r : ℝ} : IsRestrictedMilyutinLinearlyOpenAtRate F U V r ↔
      IsRestrictedGammaLinearlyOpenAtRate (milyutinRadius U) F U V r := Iff.rfl

/-- Restricted Milyutin regularity on `(U, V)`. -/
def IsRestrictedMilyutinRegular (F : X → Set Y) (U : Set X) (V : Set Y) : Prop :=
  IsRestrictedGammaRegular (milyutinRadius U) F U V

lemma isRestrictedMilyutinRegular_def (F : X → Set Y) (U : Set X) (V : Set Y) :
    IsRestrictedMilyutinRegular F U V = IsRestrictedGammaRegular (milyutinRadius U) F U V := rfl

@[simp, grind =] lemma isRestrictedMilyutinRegular_iff {F : X → Set Y} {U : Set X} {V : Set Y} :
    IsRestrictedMilyutinRegular F U V ↔
      IsRestrictedGammaRegular (milyutinRadius U) F U V := Iff.rfl

/-- Restricted Milyutin surjection modulus $\mathrm{sur}_m F^V(U \mid V)$. -/
noncomputable def restrictedMilyutinSurModulus (F : X → Set Y) (U : Set X) (V : Set Y) :
    ℝ≥0∞ := restrictedSurModulus (milyutinRadius U) F U V

lemma restrictedMilyutinSurModulus_def (F : X → Set Y) (U : Set X) (V : Set Y) :
    restrictedMilyutinSurModulus F U V = restrictedSurModulus (milyutinRadius U) F U V := rfl

@[simp, grind =] lemma restrictedMilyutinSurModulus_eq (F : X → Set Y) (U : Set X) (V : Set Y) :
    restrictedMilyutinSurModulus F U V = restrictedSurModulus (milyutinRadius U) F U V := rfl

/-- Restricted Milyutin metric regularity modulus $\mathrm{reg}_m F^V(U \mid V)$. -/
noncomputable def restrictedMilyutinRegModulus (F : X → Set Y) (U : Set X) (V : Set Y) :
    ℝ≥0∞ := restrictedRegModulus (milyutinRadius U) F U V

lemma restrictedMilyutinRegModulus_def (F : X → Set Y) (U : Set X) (V : Set Y) :
    restrictedMilyutinRegModulus F U V = restrictedRegModulus (milyutinRadius U) F U V := rfl

@[simp, grind =] lemma restrictedMilyutinRegModulus_eq (F : X → Set Y) (U : Set X) (V : Set Y) :
    restrictedMilyutinRegModulus F U V = restrictedRegModulus (milyutinRadius U) F U V := rfl

/-- Unrestricted Milyutin linear openness at rate `r` implies restricted openness at rate `r`. -/
theorem IsMilyutinLinearlyOpenAtRate.isRestrictedMilyutinLinearlyOpenAtRate {F : X → Set Y}
    {U : Set X} {V : Set Y} {r : ℝ} (h : IsMilyutinLinearlyOpenAtRate F U V r) :
    IsRestrictedMilyutinLinearlyOpenAtRate F U V r :=
  IsGammaLinearlyOpenAtRate.isRestrictedGammaLinearlyOpenAtRate h

/-- Unrestricted Milyutin surjection modulus is bounded above by the restricted modulus. -/
theorem milyutinSurModulus_le_restrictedMilyutinSurModulus (F : X → Set Y) (U : Set X)
    (V : Set Y) : milyutinSurModulus F U V ≤ restrictedMilyutinSurModulus F U V :=
  surModulus_le_restrictedSurModulus _ F U V

/-- When `SetValuedMap.image F U ⊆ V`, restricted and unrestricted Milyutin openness coincide. -/
theorem isRestrictedMilyutinLinearlyOpenAtRate_iff_of_image_subset {F : X → Set Y} {U : Set X}
    {V : Set Y} (hUV : SetValuedMap.image F U ⊆ V) {r : ℝ} :
    IsRestrictedMilyutinLinearlyOpenAtRate F U V r ↔ IsMilyutinLinearlyOpenAtRate F U V r :=
  isRestrictedGammaLinearlyOpenAtRate_iff_of_image_subset hUV

end RestrictedMilyutinDefs

section RestrictedMilyutinEquiv

variable {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]

/-- Equivalence between `IsRestrictedMilyutinRegular` and existence of a restricted rate. -/
theorem isRestrictedMilyutinRegular_iff_exists_rate {F : X → Set Y} {U : Set X} {V : Set Y} :
    IsRestrictedMilyutinRegular F U V ↔ ∃ r : ℝ, IsRestrictedMilyutinLinearlyOpenAtRate F U V r :=
  isRestrictedGammaRegular_iff_isRestrictedGammaLinearlyOpen

/-- The restricted Milyutin regularity modulus equals `(restrictedMilyutinSurModulus F U V)⁻¹`. -/
theorem restrictedMilyutinRegModulus_eq_inv_restrictedMilyutinSurModulus (F : X → Set Y)
    (U : Set X) (V : Set Y) :
    restrictedMilyutinRegModulus F U V = (restrictedMilyutinSurModulus F U V)⁻¹ :=
  restrictedRegModulus_eq_inv_restrictedSurModulus _ F U V

/-- Restricted Milyutin product identity under $0 \cdot \infty = 1$. -/
theorem mulWithZeroTopOne_restrictedMilyutinSurModulus_regModulus (F : X → Set Y) (U : Set X)
    (V : Set Y) :
    mulWithZeroTopOne (restrictedMilyutinSurModulus F U V) (restrictedMilyutinRegModulus F U V) =
      1 := mulWithZeroTopOne_restrictedSurModulus_restrictedRegModulus _ F U V

/-- Extended-real product identity for restricted Milyutin moduli. -/
theorem restrictedMilyutinSurModulus_mul_restrictedMilyutinRegModulus_eq_one {F : X → Set Y}
    {U : Set X} {V : Set Y} (h0 : 0 < restrictedMilyutinSurModulus F U V)
    (htop : restrictedMilyutinSurModulus F U V < ⊤) :
    restrictedMilyutinSurModulus F U V * restrictedMilyutinRegModulus F U V = 1 :=
  restrictedSurModulus_mul_restrictedRegModulus_eq_one h0 htop

/-- Closed-ball inclusion characterization of `restrictedMilyutinSurModulus F U V`. -/
theorem restrictedMilyutinSurModulus_eq_sSup_closedBall_subset (F : X → Set Y) (U : Set X)
    (V : Set Y) : restrictedMilyutinSurModulus F U V =
      sSup {q : ℝ≥0∞ | ∃ r : ℝ, 0 < r ∧
        (∀ x ∈ U, ∀ v ∈ F x ∩ V, ∀ t : ℝ, 0 ≤ t → closedBall x t ⊆ U →
          closedBall v (r * t) ∩ V ⊆ SetValuedMap.image F (closedBall x t)) ∧
        q = ENNReal.ofReal r} := by
  rw [restrictedMilyutinSurModulus, restrictedSurModulus, ← milyutinSurModulus_def,
    milyutinSurModulus_eq_sSup_closedBall_subset]
  congr 1; ext q
  simp only [mem_ofPred_eq, SetValuedMap.restrictCodomain_apply,
    SetValuedMap.image_restrictCodomain, subset_inter_iff]
  exact ⟨fun ⟨r, hr, h, hq⟩ ↦ ⟨r, hr, fun x hx v hv t ht hs ↦ (h x hx v hv t ht hs).1, hq⟩,
    fun ⟨r, hr, h, hq⟩ ↦
      ⟨r, hr, fun x hx v hv t ht hs ↦ ⟨h x hx v hv t ht hs, inter_subset_right⟩, hq⟩⟩

end RestrictedMilyutinEquiv

/-! ### Non-Vacuity and Non-Tautology Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- On `ℝ`, `x ↦ {x}` is `γ`-linearly open at rate `1` on `(U, V)`. -/
theorem isGammaLinearlyOpenAtRate_idSingleton_real (γ : ℝ → ℝ≥0∞) (U V : Set ℝ) :
    IsGammaLinearlyOpenAtRate γ (fun x : ℝ ↦ ({x} : Set ℝ)) U V 1 := by
  refine ⟨zero_lt_one, fun x _ v hv t _ y ⟨hyB, _⟩ ↦ ?_⟩
  rw [mem_singleton_iff.mp hv, one_mul] at hyB; exact SetValuedMap.mem_image_iff.mpr ⟨y, hyB, rfl⟩

/-- On `ℝ`, `x ↦ {x}` is Milyutin linearly open at rate `1` on `(U, V)`. -/
theorem isMilyutinLinearlyOpenAtRate_idSingleton_real (U V : Set ℝ) :
    IsMilyutinLinearlyOpenAtRate (fun x : ℝ ↦ ({x} : Set ℝ)) U V 1 :=
  isGammaLinearlyOpenAtRate_idSingleton_real _ U V

/-- On `ℝ`, `x ↦ {x}` has exact surjection modulus `1` on `(univ, univ)`. -/
theorem surModulus_top_idSingleton_real :
    surModulus (fun _ : ℝ ↦ ⊤) (fun x : ℝ ↦ ({x} : Set ℝ)) univ univ = 1 := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro q ⟨r, hr, rfl⟩; by_contra! hgt
    have hr1 : 1 < r := by simpa using hgt
    obtain ⟨u, huB, hur⟩ := SetValuedMap.mem_image_iff.mp (hr.2 0 (mem_univ 0) 0 rfl 1
      ENNReal.ofReal_lt_top ⟨by rw [mem_closedBall, Real.dist_eq, sub_zero,
        abs_of_pos (zero_lt_one.trans hr1), mul_one], mem_univ r⟩)
    rw [← mem_singleton_iff.mp hur, mem_closedBall, Real.dist_eq, sub_zero,
      abs_of_pos (zero_lt_one.trans hr1)] at huB
    exact hr1.not_ge huB
  · simpa using ofReal_le_surModulus_of_isGammaLinearlyOpenAtRate
      (isGammaLinearlyOpenAtRate_idSingleton_real (fun _ ↦ ⊤) univ univ)

/-- On `ℝ`, `x ↦ {x}` has exact regularity modulus `1` on `(univ, univ)`. -/
theorem regModulus_top_idSingleton_real :
    regModulus (fun _ : ℝ ↦ ⊤) (fun x : ℝ ↦ ({x} : Set ℝ)) univ univ = 1 := by
  rw [regModulus_eq_inv_surModulus, surModulus_top_idSingleton_real, inv_one]

/-- Positive witness on `ℝ` for `IsGammaLinearlyOpen`. -/
theorem exists_isGammaLinearlyOpen_real :
    ∃ F : ℝ → Set ℝ, IsGammaLinearlyOpen (fun _ ↦ ⊤) F univ univ :=
  ⟨fun x ↦ {x}, 1, isGammaLinearlyOpenAtRate_idSingleton_real _ univ univ⟩

/-- Positive witness on `ℝ` for `IsGammaMetricallyRegular`. -/
theorem exists_isGammaMetricallyRegular_real :
    ∃ F : ℝ → Set ℝ, IsGammaMetricallyRegular (fun _ ↦ ⊤) F univ univ :=
  let ⟨F, hF⟩ := exists_isGammaLinearlyOpen_real
  ⟨F, isGammaLinearlyOpen_iff_isGammaMetricallyRegular.mp hF⟩

/-- Positive witness on `ℝ` for `IsMilyutinRegular`. -/
theorem exists_isMilyutinRegular_real : ∃ F : ℝ → Set ℝ, IsMilyutinRegular F univ univ :=
  ⟨fun x ↦ {x}, isMilyutinRegular_iff_isMilyutinLinearlyOpen.mpr
    ⟨1, isMilyutinLinearlyOpenAtRate_idSingleton_real univ univ⟩⟩

/-- Positive witness on `ℝ` for `IsRestrictedMilyutinRegular`. -/
theorem exists_isRestrictedMilyutinRegular_real :
    ∃ F : ℝ → Set ℝ, IsRestrictedMilyutinRegular F univ univ :=
  ⟨fun x ↦ {x}, isRestrictedMilyutinRegular_iff_exists_rate.mpr
    ⟨1, (isMilyutinLinearlyOpenAtRate_idSingleton_real univ univ
      ).isRestrictedMilyutinLinearlyOpenAtRate⟩⟩

/-- Negative witness on `ℝ`: `x ↦ {0}` is not `γ`-linearly open on `(univ, univ)`. -/
theorem not_isGammaLinearlyOpen_constZero_real :
    ¬ IsGammaLinearlyOpen (fun _ : ℝ ↦ ⊤) (fun _ : ℝ ↦ ({0} : Set ℝ)) univ univ := by
  rintro ⟨r, hr⟩
  obtain ⟨u, _, hu0⟩ := SetValuedMap.mem_image_iff.mp (hr.2 0 (mem_univ 0) 0 rfl r⁻¹
    ENNReal.ofReal_lt_top ⟨by rw [mul_inv_cancel₀ hr.pos.ne', mem_closedBall, Real.dist_eq,
      sub_zero, abs_one], mem_univ 1⟩)
  exact one_ne_zero (mem_singleton_iff.mp hu0)

/-- Negative witness on `ℝ`: `x ↦ {0}` is not `γ`-metrically regular on `(univ, univ)`. -/
theorem not_isGammaMetricallyRegular_constZero_real :
    ¬ IsGammaMetricallyRegular (fun _ : ℝ ↦ ⊤) (fun _ : ℝ ↦ ({0} : Set ℝ)) univ univ :=
  isGammaLinearlyOpen_iff_isGammaMetricallyRegular.not.mp not_isGammaLinearlyOpen_constZero_real

/-- Negative witness on `ℝ`: `x ↦ {0}` is not Milyutin regular on `(univ, univ)`. -/
theorem not_isMilyutinRegular_constZero_real :
    ¬ IsMilyutinRegular (fun _ : ℝ ↦ ({0} : Set ℝ)) univ univ := by
  intro h
  rw [isMilyutinRegular_iff_isMilyutinLinearlyOpen, isMilyutinLinearlyOpen_iff,
    show milyutinRadius (univ : Set ℝ) = fun _ ↦ ⊤ from funext milyutinRadius_univ] at h
  exact not_isGammaLinearlyOpen_constZero_real h

/-- Negative witness on `ℝ`: `x ↦ {0}` is not restrictedly Milyutin regular on `(univ, univ)`. -/
theorem not_isRestrictedMilyutinRegular_constZero_real :
    ¬ IsRestrictedMilyutinRegular (fun _ : ℝ ↦ ({0} : Set ℝ)) univ univ := by
  rintro h; obtain ⟨r, hr⟩ := isRestrictedMilyutinRegular_iff_exists_rate.mp h
  exact not_isMilyutinRegular_constZero_real (isMilyutinRegular_iff_isMilyutinLinearlyOpen.mpr
    ⟨r, (isRestrictedMilyutinLinearlyOpenAtRate_iff_of_image_subset (subset_univ _)).mp hr⟩)

/-- Negative existential witness on `ℝ` for `IsGammaLinearlyOpen`. -/
theorem exists_not_isGammaLinearlyOpen_real :
    ∃ F : ℝ → Set ℝ, ¬ IsGammaLinearlyOpen (fun _ ↦ ⊤) F univ univ :=
  ⟨fun _ ↦ {0}, not_isGammaLinearlyOpen_constZero_real⟩

/-- Negative existential witness on `ℝ` for `IsGammaMetricallyRegular`. -/
theorem exists_not_isGammaMetricallyRegular_real :
    ∃ F : ℝ → Set ℝ, ¬ IsGammaMetricallyRegular (fun _ ↦ ⊤) F univ univ :=
  ⟨fun _ ↦ {0}, not_isGammaMetricallyRegular_constZero_real⟩

/-- Negative existential witness on `ℝ` for `IsMilyutinRegular`. -/
theorem exists_not_isMilyutinRegular_real : ∃ F : ℝ → Set ℝ, ¬ IsMilyutinRegular F univ univ :=
  ⟨fun _ ↦ {0}, not_isMilyutinRegular_constZero_real⟩

/-- Negative existential witness on `ℝ` for `IsRestrictedMilyutinRegular`. -/
theorem exists_not_isRestrictedMilyutinRegular_real :
    ∃ F : ℝ → Set ℝ, ¬ IsRestrictedMilyutinRegular F univ univ :=
  ⟨fun _ ↦ {0}, not_isRestrictedMilyutinRegular_constZero_real⟩

end Witnesses

end VariationalAnalysis

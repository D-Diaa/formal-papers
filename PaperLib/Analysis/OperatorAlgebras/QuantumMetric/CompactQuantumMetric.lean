module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.LipNorm

import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Metric Equivalence, Quantum Metric Spaces, and Rieffel's Criterion

This module develops topological and bi-Lipschitz metric equivalence of pseudometric structures
(`PaperLib.Metric.TopologicalEquivalent`, `PaperLib.Metric.MetricEquivalent`), extends
`CStarAlgebra.ExtendedLipSeminorm` from
`PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.LipNorm` with Rieffel's $L$-seminorm
predicate (`PaperLib.CStarAlgebra.ExtendedLipSeminorm.IsLSeminorm`), the real-valued
Monge--Kantorovich metric on `TauCeti.stateSpace A`
(`PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist`,
`PaperLib.CStarAlgebra.ExtendedLipSeminorm.stateSpaceMetricSpace`), automatic finiteness from
metrization of the weak-$*$ topology, Rieffel's finite-dimensional criterion
(`PaperLib.CStarAlgebra.ExtendedLipSeminorm.isLSeminorm_of_finiteDimensional`). All
results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Metric.TopologicalEquivalent`, `PaperLib.Metric.MetricEquivalent`: topological and
  bi-Lipschitz metric equivalence on pseudometric spaces.
* `PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist`,
  `PaperLib.CStarAlgebra.ExtendedLipSeminorm.stateSpaceMetricSpace`: real-valued Monge--Kantorovich
  distance and genuine `MetricSpace` realization on `TauCeti.stateSpace A`.
* `PaperLib.CStarAlgebra.ExtendedLipSeminorm.IsLSeminorm`,
  `PaperLib.CStarAlgebra.ExtendedLipSeminorm.IsLSeminorm.metricSpace`: Rieffel's $L$-seminorm
  predicate on unital $C^*$-algebras and its induced `MetricSpace` on `TauCeti.stateSpace A`.

## Main results

* `PaperLib.Metric.MetricEquivalent.topologicalEquivalent`,
  `PaperLib.Metric.metricEquivalent_iff_div`: bi-Lipschitz equivalence implies topological
  equivalence and admits a ratio characterization on metric spaces.
* `PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist_eq_sSup`,
  `PaperLib.CStarAlgebra.ExtendedLipSeminorm.stateSpaceMetricSpace_topologicalSpace_eq`: supremum
  formula and weak-$*$ topological compatibility for the real-valued Monge--Kantorovich metric.
* Automatic finiteness and finite-dimensional compact quantum metric criterion:
`PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichEDist_lt_top_of_stateSpaceMetricTopology`
  and `PaperLib.CStarAlgebra.ExtendedLipSeminorm.isLSeminorm_of_finiteDimensional`.

## References

* M. A. Rieffel, *Metrics on states from actions of compact groups*, Doc. Math. 3 (1998),
  215–230, doi:10.4171/dm/41.
* M. A. Rieffel, *Metrics on state spaces*, Doc. Math. 4 (1999), 559–600, doi:10.4171/dm/68.
* Y. A. Abramovich and C. D. Aliprantis, *An Invitation to Operator Theory*, Graduate Studies in
  Mathematics 50, Amer. Math. Soc., 2002, doi:10.1090/gsm/050.
-/

public section

open scoped ENNReal NNReal Topology ComplexOrder
open CStarAlgebra Filter WeakDual

namespace PaperLib

namespace Metric

section Equivalence

variable {X : Type*}

/-- Two pseudometric structures on `X` are **topologically equivalent** if they induce the same
topology on `X`. -/
@[expose]
def TopologicalEquivalent (m₁ m₂ : PseudoMetricSpace X) : Prop :=
  m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace

/-- Definitional unfolding of `PaperLib.Metric.TopologicalEquivalent`. -/
lemma topologicalEquivalent_def (m₁ m₂ : PseudoMetricSpace X) :
    TopologicalEquivalent m₁ m₂ =
      (m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace) :=
  rfl

/-- Characterization of `PaperLib.Metric.TopologicalEquivalent`. -/
@[simp, grind =]
lemma topologicalEquivalent_iff {m₁ m₂ : PseudoMetricSpace X} :
    TopologicalEquivalent m₁ m₂ ↔
      m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace :=
  Iff.rfl

/-- Reflexivity of topological equivalence on pseudometric spaces. -/
@[refl]
lemma TopologicalEquivalent.refl (m : PseudoMetricSpace X) : TopologicalEquivalent m m :=
  rfl

/-- Symmetry of topological equivalence on pseudometric spaces. -/
lemma TopologicalEquivalent.symm {m₁ m₂ : PseudoMetricSpace X}
    (h : TopologicalEquivalent m₁ m₂) : TopologicalEquivalent m₂ m₁ :=
  Eq.symm h

/-- Transitivity of topological equivalence on pseudometric spaces. -/
lemma TopologicalEquivalent.trans {m₁ m₂ m₃ : PseudoMetricSpace X}
    (h₁₂ : TopologicalEquivalent m₁ m₂) (h₂₃ : TopologicalEquivalent m₂ m₃) :
    TopologicalEquivalent m₁ m₃ :=
  Eq.trans h₁₂ h₂₃

/-- Topological equivalence gives continuity of `id : (X, m₁) → (X, m₂)`. -/
theorem TopologicalEquivalent.continuous_id {m₁ m₂ : PseudoMetricSpace X}
    (h : TopologicalEquivalent m₁ m₂) :
    @Continuous X X
      m₁.toUniformSpace.toTopologicalSpace m₂.toUniformSpace.toTopologicalSpace id := by
  rw [h]
  exact @_root_.continuous_id X m₂.toUniformSpace.toTopologicalSpace

/-- Topological equivalence gives continuity of `id : (X, m₂) → (X, m₁)`. -/
theorem TopologicalEquivalent.continuous_id_symm {m₁ m₂ : PseudoMetricSpace X}
    (h : TopologicalEquivalent m₁ m₂) :
    @Continuous X X
      m₂.toUniformSpace.toTopologicalSpace m₁.toUniformSpace.toTopologicalSpace id :=
  h.symm.continuous_id

/-- Topological equivalence holds if and only if the identity map is continuous in both
directions. -/
theorem topologicalEquivalent_iff_continuous_id {m₁ m₂ : PseudoMetricSpace X} :
    TopologicalEquivalent m₁ m₂ ↔
      @Continuous X X m₁.toUniformSpace.toTopologicalSpace
        m₂.toUniformSpace.toTopologicalSpace id ∧
      @Continuous X X m₂.toUniformSpace.toTopologicalSpace
        m₁.toUniformSpace.toTopologicalSpace id := by
  constructor
  · intro h
    exact ⟨h.continuous_id, h.continuous_id_symm⟩
  · rintro ⟨h₁₂, h₂₁⟩
    refine TopologicalSpace.ext_iff.mpr fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · exact @IsOpen.preimage X X m₂.toUniformSpace.toTopologicalSpace
        m₁.toUniformSpace.toTopologicalSpace id h₂₁ s hs
    · exact @IsOpen.preimage X X m₁.toUniformSpace.toTopologicalSpace
        m₂.toUniformSpace.toTopologicalSpace id h₁₂ s hs

/-- Two pseudometric structures `m₁, m₂` on `X` are **metric equivalent** if there exist
`α, β > 0` such that `α * d₁ x y ≤ d₂ x y ≤ β * d₁ x y` for all `x, y : X`. -/
@[expose]
def MetricEquivalent (m₁ m₂ : PseudoMetricSpace X) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ x y : X,
    α * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y ∧
      @dist X m₂.toDist x y ≤ β * @dist X m₁.toDist x y

/-- Definitional unfolding of `PaperLib.Metric.MetricEquivalent`. -/
lemma metricEquivalent_def (m₁ m₂ : PseudoMetricSpace X) :
    MetricEquivalent m₁ m₂ =
      (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ x y : X,
        α * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y ∧
          @dist X m₂.toDist x y ≤ β * @dist X m₁.toDist x y) :=
  rfl

/-- Defining equivalence for `PaperLib.Metric.MetricEquivalent`. -/
@[grind =]
lemma metricEquivalent_iff {m₁ m₂ : PseudoMetricSpace X} :
    MetricEquivalent m₁ m₂ ↔
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ x y : X,
        α * @dist X m₁.toDist x y ≤ @dist X m₂.toDist x y ∧
          @dist X m₂.toDist x y ≤ β * @dist X m₁.toDist x y :=
  Iff.rfl

/-- Reflexivity of metric equivalence on pseudometric spaces. -/
@[refl]
theorem MetricEquivalent.refl (m : PseudoMetricSpace X) : MetricEquivalent m m :=
  ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ ↦ by rw [one_mul]; exact ⟨le_rfl, le_rfl⟩⟩

/-- Symmetry of metric equivalence on pseudometric spaces. -/
theorem MetricEquivalent.symm {m₁ m₂ : PseudoMetricSpace X} (h : MetricEquivalent m₁ m₂) :
    MetricEquivalent m₂ m₁ := by
  obtain ⟨α, β, hα, hβ, hbd⟩ := h
  refine ⟨β⁻¹, α⁻¹, inv_pos.mpr hβ, inv_pos.mpr hα, fun x y ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hβ]
    exact (hbd x y).2
  · rw [le_inv_mul_iff₀ hα]
    exact (hbd x y).1

/-- Transitivity of metric equivalence on pseudometric spaces. -/
theorem MetricEquivalent.trans {m₁ m₂ m₃ : PseudoMetricSpace X}
    (h₁₂ : MetricEquivalent m₁ m₂) (h₂₃ : MetricEquivalent m₂ m₃) :
    MetricEquivalent m₁ m₃ := by
  obtain ⟨α₁, β₁, hα₁, hβ₁, h12⟩ := h₁₂
  obtain ⟨α₂, β₂, hα₂, hβ₂, h23⟩ := h₂₃
  refine ⟨α₂ * α₁, β₂ * β₁, mul_pos hα₂ hα₁, mul_pos hβ₂ hβ₁, fun x y ↦ ⟨?_, ?_⟩⟩
  · calc α₂ * α₁ * @dist X m₁.toDist x y
      _ = α₂ * (α₁ * @dist X m₁.toDist x y) := mul_assoc _ _ _
      _ ≤ α₂ * @dist X m₂.toDist x y := by gcongr; exact (h12 x y).1
      _ ≤ @dist X m₃.toDist x y := (h23 x y).1
  · calc @dist X m₃.toDist x y
      _ ≤ β₂ * @dist X m₂.toDist x y := (h23 x y).2
      _ ≤ β₂ * (β₁ * @dist X m₁.toDist x y) := by gcongr; exact (h12 x y).2
      _ = β₂ * β₁ * @dist X m₁.toDist x y := (mul_assoc _ _ _).symm

/-- Metric equivalence implies topological equivalence. -/
theorem MetricEquivalent.topologicalEquivalent {m₁ m₂ : PseudoMetricSpace X}
    (h : MetricEquivalent m₁ m₂) : TopologicalEquivalent m₁ m₂ := by
  obtain ⟨α, β, hα, hβ, hbd⟩ := h
  refine topologicalEquivalent_iff_continuous_id.mpr ⟨?_, ?_⟩
  · refine @_root_.Metric.continuous_iff X X m₁ m₂ id |>.mpr
      fun x ε hε ↦ ⟨ε / β, div_pos hε hβ, ?_⟩
    intro y hy
    calc @dist X m₂.toDist y x ≤ β * @dist X m₁.toDist y x := (hbd y x).2
      _ < β * (ε / β) := by gcongr
      _ = ε := mul_div_cancel₀ ε hβ.ne'
  · refine @_root_.Metric.continuous_iff X X m₂ m₁ id |>.mpr
      fun x ε hε ↦ ⟨α * ε, mul_pos hα hε, ?_⟩
    intro y hy
    have hlt : α * @dist X m₁.toDist y x < α * ε := (hbd y x).1.trans_lt hy
    exact (mul_lt_mul_iff_right₀ hα).mp hlt

/-- Ratio characterization of metric equivalence for genuine metrics on `X`:
`α ≤ d₂ x y / d₁ x y ≤ β` for all `x ≠ y`. -/
theorem metricEquivalent_iff_div (m₁ m₂ : MetricSpace X) :
    MetricEquivalent m₁.toPseudoMetricSpace m₂.toPseudoMetricSpace ↔
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ x y : X, x ≠ y →
        α ≤ @dist X m₂.toDist x y / @dist X m₁.toDist x y ∧
          @dist X m₂.toDist x y / @dist X m₁.toDist x y ≤ β := by
  constructor
  · rintro ⟨α, β, hα, hβ, hbd⟩
    refine ⟨α, β, hα, hβ, fun x y hxy ↦ ?_⟩
    have hd : 0 < @dist X m₁.toDist x y := @dist_pos X m₁ x y |>.mpr hxy
    exact ⟨(le_div_iff₀ hd).mpr (hbd x y).1, (div_le_iff₀ hd).mpr (hbd x y).2⟩
  · rintro ⟨α, β, hα, hβ, hdiv⟩
    refine ⟨α, β, hα, hβ, fun x y ↦ ?_⟩
    rcases eq_or_ne x y with rfl | hxy
    · simp only [@dist_self X m₁.toPseudoMetricSpace, @dist_self X m₂.toPseudoMetricSpace,
        mul_zero, le_rfl, and_self]
    · have hd : 0 < @dist X m₁.toDist x y := @dist_pos X m₁ x y |>.mpr hxy
      exact ⟨(le_div_iff₀ hd).mp (hdiv x y hxy).1, (div_le_iff₀ hd).mp (hdiv x y hxy).2⟩

end Equivalence

end Metric

namespace CStarAlgebra

namespace ExtendedLipSeminorm

section MongeKantorovichReal

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- The real-valued Monge--Kantorovich distance `(L.mongeKantorovichEDist φ.1 ψ.1).toReal` on
`TauCeti.stateSpace A`. -/
noncomputable def mongeKantorovichDist (L : ExtendedLipSeminorm A)
    (φ ψ : TauCeti.stateSpace A) : ℝ :=
  (L.mongeKantorovichEDist φ.1 ψ.1).toReal

/-- Definitional unfolding of `PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist`. -/
lemma mongeKantorovichDist_def (L : ExtendedLipSeminorm A) (φ ψ : TauCeti.stateSpace A) :
    mongeKantorovichDist L φ ψ = (L.mongeKantorovichEDist φ.1 ψ.1).toReal := by
  rfl

/-- Reflexivity of the real-valued Monge--Kantorovich distance on states. -/
@[simp]
lemma mongeKantorovichDist_self (L : ExtendedLipSeminorm A) (φ : TauCeti.stateSpace A) :
    mongeKantorovichDist L φ φ = 0 := by
  simp [mongeKantorovichDist_def]

/-- Symmetry of the real-valued Monge--Kantorovich distance on states. -/
lemma mongeKantorovichDist_comm (L : ExtendedLipSeminorm A) (φ ψ : TauCeti.stateSpace A) :
    mongeKantorovichDist L φ ψ = mongeKantorovichDist L ψ φ := by
  simp only [mongeKantorovichDist_def, L.mongeKantorovichEDist_comm]

/-- Nonnegativity of the real-valued Monge--Kantorovich distance on states. -/
theorem mongeKantorovichDist_nonneg (L : ExtendedLipSeminorm A) (φ ψ : TauCeti.stateSpace A) :
    0 ≤ mongeKantorovichDist L φ ψ := by
  exact ENNReal.toReal_nonneg

/-- Real-valued supremum formula for `mongeKantorovichDist L φ ψ` when `L.mongeKantorovichEDist`
is finite at `(φ, ψ)`. -/
theorem mongeKantorovichDist_eq_sSup (L : ExtendedLipSeminorm A) {φ ψ : TauCeti.stateSpace A}
    (hlt : L.mongeKantorovichEDist φ.1 ψ.1 < ⊤) :
    BddAbove {r : ℝ | ∃ a : A, L a ≤ 1 ∧
        r = ‖(φ.1 : WeakDual ℂ A) a - (ψ.1 : WeakDual ℂ A) a‖} ∧
      mongeKantorovichDist L φ ψ =
        sSup {r : ℝ | ∃ a : A, L a ≤ 1 ∧
          r = ‖(φ.1 : WeakDual ℂ A) a - (ψ.1 : WeakDual ℂ A) a‖} := by
  have hbdd : BddAbove {r : ℝ | ∃ a : A, L a ≤ 1 ∧
      r = ‖(φ.1 : WeakDual ℂ A) a - (ψ.1 : WeakDual ℂ A) a‖} := by
    refine ⟨mongeKantorovichDist L φ ψ, ?_⟩
    rintro r ⟨a, ha, rfl⟩
    have hle : (‖(φ.1 : WeakDual ℂ A) a - (ψ.1 : WeakDual ℂ A) a‖₊ : ℝ≥0∞) ≤
        L.mongeKantorovichEDist φ.1 ψ.1 :=
      L.nnnorm_sub_apply_le_mongeKantorovichEDist ha
    rw [mongeKantorovichDist_def, ← ENNReal.ofReal_le_iff_le_toReal hlt.ne]
    simpa [ENNReal.coe_nnreal_eq] using hle
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · have hle_e : L.mongeKantorovichEDist φ.1 ψ.1 ≤
        ENNReal.ofReal (sSup {r : ℝ | ∃ a : A, L a ≤ 1 ∧
          r = ‖(φ.1 : WeakDual ℂ A) a - (ψ.1 : WeakDual ℂ A) a‖}) := by
      rw [L.mongeKantorovichEDist_def]
      refine sSup_le ?_
      rintro _ ⟨a, ha, rfl⟩
      have ha' : L a ≤ 1 := ha
      have hmem : ‖(φ.1 : WeakDual ℂ A) a - (ψ.1 : WeakDual ℂ A) a‖ ∈
          {r : ℝ | ∃ b : A, L b ≤ 1 ∧ r = ‖(φ.1 : WeakDual ℂ A) b - (ψ.1 : WeakDual ℂ A) b‖} :=
        ⟨a, ha', rfl⟩
      have hreal : ‖(φ.1 : WeakDual ℂ A) a - (ψ.1 : WeakDual ℂ A) a‖ ≤
          sSup {r : ℝ | ∃ b : A, L b ≤ 1 ∧
            r = ‖(φ.1 : WeakDual ℂ A) b - (ψ.1 : WeakDual ℂ A) b‖} :=
        le_csSup hbdd hmem
      simpa [ENNReal.coe_nnreal_eq] using ENNReal.ofReal_le_ofReal hreal
    rw [mongeKantorovichDist_def]
    exact ENNReal.toReal_le_of_le_ofReal
      (Real.sSup_nonneg (by rintro r ⟨a, _, rfl⟩; exact norm_nonneg _)) hle_e
  · refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
    rintro r ⟨a, ha, rfl⟩
    have hle : (‖(φ.1 : WeakDual ℂ A) a - (ψ.1 : WeakDual ℂ A) a‖₊ : ℝ≥0∞) ≤
        L.mongeKantorovichEDist φ.1 ψ.1 :=
      L.nnnorm_sub_apply_le_mongeKantorovichEDist ha
    rw [mongeKantorovichDist_def, ← ENNReal.ofReal_le_iff_le_toReal hlt.ne]
    simpa [ENNReal.coe_nnreal_eq] using hle

/-- Whenever the Monge--Kantorovich topology on `TauCeti.stateSpace A` equals the weak-$*$
topology, `L.mongeKantorovichEDist` is automatically finite on all pairs of states (since
`TauCeti.stateSpace A` is convex, hence connected). -/
theorem mongeKantorovichEDist_lt_top_of_stateSpaceMetricTopology [StarOrderedRing A]
    (L : ExtendedLipSeminorm A)
    (htop :
      L.stateSpaceMetricTopology = (inferInstance : TopologicalSpace (TauCeti.stateSpace A)))
    (φ ψ : TauCeti.stateSpace A) :
    L.mongeKantorovichEDist φ.1 ψ.1 < ⊤ := by
  let S : Set (TauCeti.stateSpace A) := {χ | L.mongeKantorovichEDist φ.1 χ.1 < ⊤}
  have hopen_S : @IsOpen _ L.stateSpaceMetricTopology S := by
    rw [@EMetric.isOpen_iff (TauCeti.stateSpace A) S L.stateSpacePseudoEMetric]
    intro χ hχ
    refine ⟨1, zero_lt_one, fun ω hω ↦ ?_⟩
    have hω' : L.mongeKantorovichEDist χ.1 ω.1 < 1 :=
      L.mongeKantorovichEDist_comm ω.1 χ.1 ▸
        (@_root_.Metric.mem_eball _ L.stateSpacePseudoEMetric.toEDist χ ω 1).mp hω
    exact (L.mongeKantorovichEDist_triangle φ.1 χ.1 ω.1).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hχ, hω'.trans ENNReal.one_lt_top⟩)
  have hopen_Sc : @IsOpen _ L.stateSpaceMetricTopology Sᶜ := by
    rw [@EMetric.isOpen_iff (TauCeti.stateSpace A) Sᶜ L.stateSpacePseudoEMetric]
    intro χ hχ
    refine ⟨1, zero_lt_one, fun ω hω ↦ ?_⟩
    intro hlt
    apply hχ
    have hω' : L.mongeKantorovichEDist ω.1 χ.1 < 1 :=
      (@_root_.Metric.mem_eball _ L.stateSpacePseudoEMetric.toEDist χ ω 1).mp hω
    have htri : L.mongeKantorovichEDist φ.1 χ.1 ≤
        L.mongeKantorovichEDist φ.1 ω.1 + L.mongeKantorovichEDist ω.1 χ.1 :=
      L.mongeKantorovichEDist_triangle φ.1 ω.1 χ.1
    exact htri.trans_lt (ENNReal.add_lt_top.mpr ⟨hlt, hω'.trans ENNReal.one_lt_top⟩)
  have hclopen_m : @IsClopen (TauCeti.stateSpace A) L.stateSpaceMetricTopology S :=
    ⟨@IsClosed.mk _ L.stateSpaceMetricTopology S hopen_Sc, hopen_S⟩
  have hclopen : IsClopen S :=
    @Eq.ndrec (TopologicalSpace (TauCeti.stateSpace A)) L.stateSpaceMetricTopology
      (fun t ↦ @IsClopen (TauCeti.stateSpace A) t S) hclopen_m _ htop
  let γ : Set.Icc (0 : ℝ) 1 → TauCeti.stateSpace A := fun t ↦
    ⟨(1 - (t : ℝ)) • φ.1 + (t : ℝ) • ψ.1,
      TauCeti.convex_stateSpace φ.2 ψ.2 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    have hfn : (fun t : Set.Icc (0 : ℝ) 1 ↦ (1 - (t : ℝ)) • φ.1 + (t : ℝ) • ψ.1) =
        fun t : Set.Icc (0 : ℝ) 1 ↦
          ((1 - (t : ℝ) : ℝ) : ℂ) • φ.1 + ((t : ℝ) : ℂ) • ψ.1 := by
      funext t
      exact congrArg₂ (· + ·) (WeakDual.real_smul_eq_coe_smul _ _)
        (WeakDual.real_smul_eq_coe_smul _ _)
    rw [hfn]
    fun_prop
  have h0_mem : ⟨(0 : ℝ), le_rfl, zero_le_one⟩ ∈ γ ⁻¹' S := by
    have hγ0 : γ ⟨(0 : ℝ), le_rfl, zero_le_one⟩ = φ := by
      refine Subtype.ext (DFunLike.ext _ _ fun a ↦ ?_)
      change (((1 - (0 : ℝ)) • φ.1 + (0 : ℝ) • ψ.1) a) = φ.1 a
      simp
    rw [Set.mem_preimage, hγ0]
    simp [S]
  have hsub : γ ⁻¹' S = Set.univ := (hclopen.preimage hγ_cont).eq_univ ⟨_, h0_mem⟩
  have h1_mem : ⟨(1 : ℝ), zero_le_one, le_rfl⟩ ∈ γ ⁻¹' S := hsub ▸ Set.mem_univ _
  have hγ1 : γ ⟨(1 : ℝ), zero_le_one, le_rfl⟩ = ψ := by
    refine Subtype.ext (DFunLike.ext _ _ fun a ↦ ?_)
    change (((1 - (1 : ℝ)) • φ.1 + (1 : ℝ) • ψ.1) a) = ψ.1 a
    simp
  rw [Set.mem_preimage, hγ1] at h1_mem
  exact h1_mem

/-- The genuine `MetricSpace` on `TauCeti.stateSpace A` induced by `mongeKantorovichDist L` when
`L.IsCompactQuantumMetric` holds and `L.lipschitzSubmodule` is norm-dense in `A`, compatible with
the weak-$*$ subspace topology. -/
@[expose, instance_reducible]
noncomputable def stateSpaceMetricSpace (L : ExtendedLipSeminorm A)
    (hcqms : L.IsCompactQuantumMetric) (hdense : Dense (L.lipschitzSubmodule : Set A)) :
    MetricSpace (TauCeti.stateSpace A) :=
  @MetricSpace.ofDistTopology (TauCeti.stateSpace A) inferInstance (mongeKantorovichDist L)
    (fun φ ↦ mongeKantorovichDist_self L φ)
    (fun φ ψ ↦ mongeKantorovichDist_comm L φ ψ)
    (fun φ ψ χ ↦ by
      simp only [mongeKantorovichDist_def]
      exact (ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr
          ⟨(hcqms.1 φ.1 φ.2 ψ.1 ψ.2).ne, (hcqms.1 ψ.1 ψ.2 χ.1 χ.2).ne⟩)
        (L.mongeKantorovichEDist_triangle φ.1 ψ.1 χ.1)).trans_eq
        (ENNReal.toReal_add (hcqms.1 φ.1 φ.2 ψ.1 ψ.2).ne (hcqms.1 ψ.1 ψ.2 χ.1 χ.2).ne))
    (fun s ↦ by
      have heq := @EMetric.isOpen_iff (TauCeti.stateSpace A) s L.stateSpacePseudoEMetric
      change @IsOpen (TauCeti.stateSpace A) L.stateSpaceMetricTopology s ↔ _ at heq
      rw [hcqms.2] at heq
      rw [heq]
      constructor
      · intro hs x hx
        obtain ⟨ε, hε, hball⟩ := hs x hx
        obtain ⟨r : ℝ≥0, hr0, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
        have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr0)
        refine ⟨r, hr_pos, fun y hy ↦ hball ?_⟩
        rw [@_root_.Metric.mem_eball _ L.stateSpacePseudoEMetric.toEDist]
        change L.mongeKantorovichEDist y.1 x.1 < ε
        have hlt_r : mongeKantorovichDist L y x < r := by
          rwa [mongeKantorovichDist_comm L]
        rw [mongeKantorovichDist_def, ← ENNReal.ofReal_lt_ofReal_iff hr_pos,
          ENNReal.ofReal_toReal (hcqms.1 y.1 y.2 x.1 x.2).ne] at hlt_r
        exact hlt_r.trans (by simpa [ENNReal.ofReal_coe_nnreal] using hrε)
      · intro hs x hx
        obtain ⟨ε, hε, hball⟩ := hs x hx
        refine ⟨ENNReal.ofReal ε, ENNReal.ofReal_pos.mpr hε, fun y hy ↦ hball y ?_⟩
        rw [@_root_.Metric.mem_eball _ L.stateSpacePseudoEMetric.toEDist] at hy
        change L.mongeKantorovichEDist y.1 x.1 < ENNReal.ofReal ε at hy
        rw [mongeKantorovichDist_def, L.mongeKantorovichEDist_comm]
        exact ENNReal.toReal_lt_of_lt_ofReal hy)
    (fun {φ ψ} h0 ↦ by
      refine Subtype.ext ((L.mongeKantorovichEDist_eq_zero_iff hdense).mp ?_)
      exact (ENNReal.toReal_eq_zero_iff (L.mongeKantorovichEDist φ.1 ψ.1)).mp h0 |>.resolve_right
        (hcqms.1 φ.1 φ.2 ψ.1 ψ.2).ne)

/-- Distance formula for `stateSpaceMetricSpace`. -/
@[simp]
lemma stateSpaceMetricSpace_dist (L : ExtendedLipSeminorm A)
    (hcqms : L.IsCompactQuantumMetric) (hdense : Dense (L.lipschitzSubmodule : Set A))
    (φ ψ : TauCeti.stateSpace A) :
    @dist _ (stateSpaceMetricSpace L hcqms hdense).toDist φ ψ = mongeKantorovichDist L φ ψ :=
  rfl

/-- The `MetricSpace` `stateSpaceMetricSpace L` induces the weak-$*$ subspace topology on
`TauCeti.stateSpace A`. -/
theorem stateSpaceMetricSpace_topologicalSpace_eq (L : ExtendedLipSeminorm A)
    (hcqms : L.IsCompactQuantumMetric) (hdense : Dense (L.lipschitzSubmodule : Set A)) :
    (stateSpaceMetricSpace L hcqms hdense).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (TauCeti.stateSpace A)) := by
  refine TopologicalSpace.ext_iff.mpr fun s ↦ ?_
  rfl

end MongeKantorovichReal

section LSeminorm

variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- An extended Lip-seminorm `L : ExtendedLipSeminorm A` on a unital $C^*$-algebra `A` is an
**$L$-seminorm** (making `(A, L)` a compact quantum metric space in Rieffel's sense) if:
1. `dom(L) = {a ∈ A | L a < ⊤}` is dense in `A`,
2. `L a = 0` if and only if `a ∈ ℂ • 1`, and
3. `(A, L)` is a compact quantum metric space (`L.IsCompactQuantumMetric`, i.e., `mk_L` is finite on
   states and metrizes the weak-$*$ topology on `TauCeti.stateSpace A`). -/
@[expose]
def IsLSeminorm (L : ExtendedLipSeminorm A) : Prop :=
  Dense (L.lipschitzSubmodule : Set A) ∧
    (∀ a : A, L a = 0 ↔ ∃ c : ℂ, a = c • (1 : A)) ∧
    L.IsCompactQuantumMetric

/-- Definitional unfolding of `PaperLib.CStarAlgebra.ExtendedLipSeminorm.IsLSeminorm`. -/
lemma isLSeminorm_def (L : ExtendedLipSeminorm A) :
    IsLSeminorm L =
      (Dense (L.lipschitzSubmodule : Set A) ∧
        (∀ a : A, L a = 0 ↔ ∃ c : ℂ, a = c • (1 : A)) ∧
        L.IsCompactQuantumMetric) :=
  rfl

/-- Characterization of `PaperLib.CStarAlgebra.ExtendedLipSeminorm.IsLSeminorm`. -/
@[grind =]
lemma isLSeminorm_iff {L : ExtendedLipSeminorm A} :
    IsLSeminorm L ↔
      Dense (L.lipschitzSubmodule : Set A) ∧
        (∀ a : A, L a = 0 ↔ ∃ c : ℂ, a = c • (1 : A)) ∧
        L.IsCompactQuantumMetric :=
  Iff.rfl

/-- An $L$-seminorm has norm-dense Lipschitz domain. -/
lemma IsLSeminorm.dense_lipschitzSubmodule {L : ExtendedLipSeminorm A} (hL : IsLSeminorm L) :
    Dense (L.lipschitzSubmodule : Set A) :=
  hL.1

/-- An $L$-seminorm vanishes exactly on scalar multiples of the unit. -/
lemma IsLSeminorm.eq_zero_iff {L : ExtendedLipSeminorm A} (hL : IsLSeminorm L) (a : A) :
    L a = 0 ↔ ∃ c : ℂ, a = c • (1 : A) :=
  hL.2.1 a

/-- An $L$-seminorm induces a compact quantum metric space structure. -/
lemma IsLSeminorm.isCompactQuantumMetric {L : ExtendedLipSeminorm A} (hL : IsLSeminorm L) :
    L.IsCompactQuantumMetric :=
  hL.2.2

/-- The genuine `MetricSpace` on `TauCeti.stateSpace A` associated to an $L$-seminorm `L`. -/
@[expose, instance_reducible]
noncomputable def IsLSeminorm.metricSpace {L : ExtendedLipSeminorm A} (hL : IsLSeminorm L) :
    MetricSpace (TauCeti.stateSpace A) :=
  stateSpaceMetricSpace L hL.isCompactQuantumMetric hL.dense_lipschitzSubmodule

end LSeminorm

section FiniteDimensional

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- **Rieffel's finite-dimensional criterion** (Rieffel 1998, Proposition 1.6): on a
finite-dimensional unital $C^*$-algebra `A`, any `L : ExtendedLipSeminorm A` with dense domain and
scalar kernel `L a = 0 ↔ a ∈ ℂ • 1` satisfies `IsLSeminorm L`. -/
theorem isLSeminorm_of_finiteDimensional (L : ExtendedLipSeminorm A)
    (hdense : Dense (L.lipschitzSubmodule : Set A))
    (hker : ∀ a : A, L a = 0 ↔ ∃ c : ℂ, a = c • (1 : A)) :
    IsLSeminorm L := by
  refine ⟨hdense, hker, ?_⟩
  rcases subsingleton_or_nontrivial A with hA | hA
  · refine ⟨fun φ hφ ↦ ?_, TopologicalSpace.ext_iff.mpr fun s ↦ ?_⟩
    · exact absurd (TauCeti.norm_toStrongDual_of_mem_stateSpace hφ)
        (by simp [Subsingleton.elim (toStrongDual φ) 0])
    · have hemp : IsEmpty (TauCeti.stateSpace A) := ⟨fun φ ↦
        absurd (TauCeti.norm_toStrongDual_of_mem_stateSpace φ.2)
          (by simp [Subsingleton.elim (toStrongDual φ.1) 0])⟩
      simp [Set.eq_empty_of_isEmpty s]
  obtain ⟨μ, hμ⟩ := TauCeti.stateSpace_nonempty (A := A)
  have hdom_eq : (L.lipschitzSubmodule : Set A) = Set.univ := by
    have hclosed : IsClosed (L.lipschitzSubmodule : Set A) :=
      Submodule.isClosed_of_finiteDimensional L.lipschitzSubmodule
    exact hclosed.closure_eq ▸ hdense.closure_eq
  have hfin : ∀ a : A, L a < ⊤ := fun a ↦ by
    have : a ∈ (L.lipschitzSubmodule : Set A) := hdom_eq.symm ▸ Set.mem_univ a
    exact this
  let S : Submodule ℂ A := Submodule.span ℂ {(1 : A)}
  have hS_mem_iff : ∀ a : A, a ∈ S ↔ ∃ c : ℂ, a = c • (1 : A) := fun a ↦ by
    simp [S, Submodule.mem_span_singleton, eq_comm]
  have hL_cong : ∀ a b : A, Submodule.Quotient.mk (p := S) a = Submodule.Quotient.mk b →
      L a = L b := by
    intro a b hab
    have hsub : a - b ∈ S := (Submodule.Quotient.eq S).mp hab
    have hL0 : L (a - b) = 0 := (hker (a - b)).mpr ((hS_mem_iff _).mp hsub)
    have hL0' : L (b - a) = 0 := by rw [L.map_sub_rev, hL0]
    refine le_antisymm ?_ ?_
    · calc L a = L (b + (a - b)) := by rw [add_sub_cancel]
        _ ≤ L b + L (a - b) := L.map_add_le _ _
        _ = L b := by rw [hL0, add_zero]
    · calc L b = L (a + (b - a)) := by rw [add_sub_cancel]
        _ ≤ L a + L (b - a) := L.map_add_le _ _
        _ = L a := by rw [hL0', add_zero]
  let Lq : A ⧸ S → ℝ := Quotient.lift (fun a : A ↦ (L a).toReal)
    fun a b hab ↦ congrArg ENNReal.toReal (hL_cong a b (Quotient.sound hab))
  have hLq_mk : ∀ a : A, Lq (Submodule.Quotient.mk a) = (L a).toReal := fun _ ↦ rfl
  have hLq_nonneg : ∀ q : A ⧸ S, 0 ≤ Lq q := Quotient.ind fun _ ↦ ENNReal.toReal_nonneg
  have hLq_zero : ∀ q : A ⧸ S, Lq q = 0 ↔ q = 0 := by
    refine Quotient.ind fun a ↦ ?_
    change Lq (Submodule.Quotient.mk (p := S) a) = 0 ↔ Submodule.Quotient.mk (p := S) a = 0
    rw [hLq_mk, ENNReal.toReal_eq_zero_iff, or_iff_left (hfin a).ne, hker,
      ← hS_mem_iff, Submodule.Quotient.mk_eq_zero]
  have hLq_add : ∀ q₁ q₂ : A ⧸ S, Lq (q₁ + q₂) ≤ Lq q₁ + Lq q₂ := by
    refine Quotient.ind₂ fun a b ↦ ?_
    change (L (a + b)).toReal ≤ (L a).toReal + (L b).toReal
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hfin a).ne, (hfin b).ne⟩)
      (L.map_add_le a b)).trans_eq (ENNReal.toReal_add (hfin a).ne (hfin b).ne)
  have hLq_smul : ∀ (c : ℂ) (q : A ⧸ S), Lq (c • q) = ‖c‖ * Lq q := by
    intro c
    refine Quotient.ind fun a ↦ ?_
    change (L (c • a)).toReal = ‖c‖ * (L a).toReal
    rw [L.map_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm]
  have hLq_sub : ∀ q₁ q₂ : A ⧸ S, |Lq q₁ - Lq q₂| ≤ Lq (q₁ - q₂) := by
    intro q₁ q₂
    rw [abs_sub_le_iff]
    have h1 : Lq q₁ ≤ Lq q₂ + Lq (q₁ - q₂) := by
      simpa only [add_sub_cancel] using hLq_add q₂ (q₁ - q₂)
    have h2 : Lq q₂ ≤ Lq q₁ + Lq (q₂ - q₁) := by
      simpa only [add_sub_cancel] using hLq_add q₁ (q₂ - q₁)
    have hneg : Lq (q₂ - q₁) = Lq (q₁ - q₂) := by
      rw [show q₂ - q₁ = (-1 : ℂ) • (q₁ - q₂) by simp, hLq_smul, norm_neg, norm_one, one_mul]
    exact ⟨by linarith, by linarith⟩
  have hS_closed : IsClosed (S : Set A) := Submodule.isClosed_of_finiteDimensional S
  have : Fact (IsClosed (S : Set A)) := ⟨hS_closed⟩
  let _ : NormedAddCommGroup (A ⧸ S) := Submodule.Quotient.normedAddCommGroup S
  let _ : NormedSpace ℂ (A ⧸ S) := Submodule.Quotient.normedSpace S ℂ
  set n : ℕ := Module.finrank ℂ (A ⧸ S)
  let b : Module.Basis (Fin n) ℂ (A ⧸ S) := Module.finBasis ℂ (A ⧸ S)
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (A ⧸ S) := b.equivFun.symm
  have h_quot_le : ∃ C : ℝ, 0 < C ∧ ∀ q : A ⧸ S, ‖q‖ ≤ C * Lq q := by
    have hsum_single : ∀ x : Fin n → ℂ, x = ∑ i : Fin n, x i • Pi.single i (1 : ℂ) := by
      intro x; ext j; simp [Pi.single_apply]
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · refine ⟨1, zero_lt_one, fun q ↦ ?_⟩
      have : Subsingleton (Fin n → ℂ) := by
        rw [hn0]; exact inferInstance
      have hq0 : q = 0 := by
        rw [← e.apply_symm_apply q, Subsingleton.elim (e.symm q) 0]
        exact e.map_zero
      simp [hq0, hLq_nonneg 0]
    · let K : ℝ := ∑ i : Fin n, Lq (e (Pi.single i 1))
      have hK_nonneg : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ hLq_nonneg _
      have hf_lip : ∀ v w : Fin n → ℂ, |Lq (e v) - Lq (e w)| ≤ K * ‖v - w‖ := fun v w ↦ by
        have hdecomp : e (v - w) = ∑ i : Fin n, (v i - w i) • e (Pi.single i 1) := by
          conv_lhs => rw [hsum_single (v - w)]
          simp [map_sum]
        have hLq_sum : Lq (e (v - w)) ≤ ∑ i : Fin n, ‖v i - w i‖ * Lq (e (Pi.single i 1)) := by
          rw [hdecomp]
          clear hdecomp
          induction (Finset.univ : Finset (Fin n)) using Finset.induction with
          | empty => simp [(hLq_zero 0).mpr rfl]
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi]
            exact (hLq_add _ _).trans (add_le_add (by rw [hLq_smul]) ih)
        calc |Lq (e v) - Lq (e w)|
          _ ≤ Lq (e v - e w) := hLq_sub _ _
          _ = Lq (e (v - w)) := by rw [map_sub]
          _ ≤ ∑ i : Fin n, ‖v i - w i‖ * Lq (e (Pi.single i 1)) := hLq_sum
          _ ≤ ∑ i : Fin n, ‖v - w‖ * Lq (e (Pi.single i 1)) := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hLq_nonneg _)
              exact (norm_le_pi_norm (v - w) i)
          _ = K * ‖v - w‖ := by rw [← Finset.mul_sum, mul_comm]
      have hf_cont : Continuous (fun v : Fin n → ℂ ↦ Lq (e v)) :=
        continuous_iff_continuousAt.mpr fun v ↦
          _root_.Metric.continuousAt_iff.mpr fun ε hε ↦
            ⟨ε / (K + 1), div_pos hε (by linarith), fun {w} hw ↦ by
              rw [Real.dist_eq]
              calc |Lq (e w) - Lq (e v)|
                _ ≤ K * ‖w - v‖ := hf_lip w v
                _ < (K + 1) * (ε / (K + 1)) := by
                    nlinarith [dist_eq_norm w v, norm_nonneg (w - v)]
                _ = ε := mul_div_cancel₀ ε (by linarith)⟩
      let i0 : Fin n := ⟨0, hn_pos⟩
      have hne_sph : (_root_.Metric.sphere (0 : Fin n → ℂ) 1).Nonempty :=
        ⟨Pi.single i0 1, by simp [Pi.norm_single]⟩
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
        (isCompact_sphere (0 : Fin n → ℂ) 1).exists_isMinOn hne_sph hf_cont.continuousOn
      have hv₀_norm : ‖v₀‖ = 1 := by simpa using hv₀_mem
      have hv₀_ne : v₀ ≠ 0 := by intro h0; simp [h0] at hv₀_norm
      set m : ℝ := Lq (e v₀)
      have hm_pos : 0 < m := lt_of_le_of_ne (hLq_nonneg _) (Ne.symm fun hm0 ↦ by
        have he0 : e v₀ = 0 := (hLq_zero _).mp hm0
        exact hv₀_ne (e.injective (by simpa using he0)))
      have hv_bound : ∀ v : Fin n → ℂ, ‖v‖ ≤ m⁻¹ * Lq (e v) := fun v ↦ by
        rcases eq_or_ne v 0 with rfl | hv0
        · simp [(hLq_zero 0).mpr rfl]
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let u : Fin n → ℂ := (‖v‖⁻¹ : ℝ) • v
          have hu_mem : u ∈ _root_.Metric.sphere (0 : Fin n → ℂ) 1 := by
            simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
          have hm_le : m ≤ Lq (e u) := hv₀_min hu_mem
          have hLu : Lq (e u) = ‖v‖⁻¹ * Lq (e v) := by
            have hu' : e u = ((‖v‖⁻¹ : ℝ) : ℂ) • e v := by
              rw [← e.map_smul, Complex.coe_smul]
            rw [hu', hLq_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
          rw [hLu, le_inv_mul_iff₀ hv_pos] at hm_le
          rw [inv_mul_eq_div, le_div_iff₀ hm_pos]
          exact hm_le
      let M : ℝ := ∑ i : Fin n, ‖e (Pi.single i 1)‖
      have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
      have he_le : ∀ v : Fin n → ℂ, ‖e v‖ ≤ M * ‖v‖ := fun v ↦ by
        have hdecomp : e v = ∑ i : Fin n, v i • e (Pi.single i 1) := by
          conv_lhs => rw [hsum_single v]
          simp [map_sum]
        calc ‖e v‖
          _ ≤ ∑ i : Fin n, ‖v i • e (Pi.single i 1)‖ := by rw [hdecomp]; exact norm_sum_le _ _
          _ = ∑ i : Fin n, ‖v i‖ * ‖e (Pi.single i 1)‖ := by simp [norm_smul]
          _ ≤ ∑ i : Fin n, ‖v‖ * ‖e (Pi.single i 1)‖ :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (norm_le_pi_norm v i)
                (norm_nonneg _)
          _ = M * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
      refine ⟨(M + 1) * m⁻¹, mul_pos (by linarith) (inv_pos.mpr hm_pos), fun q ↦ ?_⟩
      let v := e.symm q
      have hqv : q = e v := (e.apply_symm_apply q).symm
      rw [hqv]
      calc ‖e v‖ ≤ M * ‖v‖ := he_le v
        _ ≤ (M + 1) * ‖v‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (norm_nonneg _)
        _ ≤ (M + 1) * (m⁻¹ * Lq (e v)) := mul_le_mul_of_nonneg_left (hv_bound v) (by linarith)
        _ = (M + 1) * m⁻¹ * Lq (e v) := by ring
  obtain ⟨C₂, hC₂, hquot_le⟩ := h_quot_le
  have htb : TotallyBounded (L.centeredSelfAdjointUnitBall μ) := by
    have : ProperSpace A := FiniteDimensional.proper ℂ A
    refine (isCompact_closedBall (0 : A) (2 * (C₂ + 1))).totallyBounded.subset ?_
    rintro b ⟨a, ⟨_, ha_le⟩, rfl⟩
    rw [_root_.Metric.mem_closedBall, dist_zero_right]
    have ha_real : (L a).toReal ≤ 1 := by
      have : L a ≤ ENNReal.ofReal 1 := by simpa using ha_le
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one this
    have hq_le : ‖Submodule.Quotient.mk (p := S) a‖ ≤ C₂ :=
      (hquot_le (Submodule.Quotient.mk a)).trans
        (by simpa [hLq_mk] using mul_le_mul_of_nonneg_left ha_real hC₂.le)
    obtain ⟨m, hm_eq, hm_lt⟩ :=
      Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk (p := S) a) zero_lt_one
    have hsub : a - m ∈ S := (Submodule.Quotient.eq S).mp hm_eq.symm
    obtain ⟨c, hc⟩ := (hS_mem_iff (a - m)).mp hsub
    have ha_eq : a = m + c • (1 : A) := by rw [← hc, add_sub_cancel]
    have hb_eq : a - μ a • (1 : A) = m - μ m • (1 : A) := by
      rw [ha_eq, map_add, _root_.map_smul, smul_eq_mul, TauCeti.map_one_of_mem_stateSpace hμ,
        mul_one, add_smul]
      abel
    dsimp only
    rw [hb_eq]
    calc ‖m - μ m • (1 : A)‖
      _ ≤ ‖m‖ + ‖μ m • (1 : A)‖ := norm_sub_le _ _
      _ = ‖m‖ + ‖μ m‖ * ‖(1 : A)‖ := by rw [norm_smul]
      _ ≤ ‖m‖ + ‖m‖ * 1 := by
          gcongr
          · exact TauCeti.norm_apply_le_of_mem_stateSpace hμ m
          · exact norm_one.le
      _ = 2 * ‖m‖ := by ring
      _ ≤ 2 * (C₂ + 1) := by linarith [hm_lt, hq_le]
  exact (L.isCompactQuantumMetric_of_totallyBounded hdense htb).1

end FiniteDimensional

end ExtendedLipSeminorm

section Witnesses

/-- `twoPointLipSeminorm` from `PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.LipNorm`
is an $L$-seminorm on `ℂ × ℂ`. -/
example : ExtendedLipSeminorm.IsLSeminorm twoPointLipSeminorm := by
  refine ⟨dense_lipschitzSubmodule_twoPointLipSeminorm, ?_,
    isCompactQuantumMetric_twoPointLipSeminorm⟩
  intro p
  simp only [twoPointLipSeminorm_apply, ENNReal.coe_eq_zero, nnNorm_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨p.1, Prod.ext (by simp) (by simp [h])⟩
  · rintro ⟨c, rfl⟩
    simp

/-- Negative witness: the zero extended Lip-seminorm on `ℂ × ℂ` is not an $L$-seminorm. -/
example : ¬ ExtendedLipSeminorm.IsLSeminorm (0 : ExtendedLipSeminorm (ℂ × ℂ)) := by
  intro h
  obtain ⟨c, hc⟩ := (h.eq_zero_iff ((1 : ℂ), (0 : ℂ))).mp rfl
  have h1 : (1 : ℂ) = c := by simpa using congrArg Prod.fst hc
  have h2 : (0 : ℂ) = c := by simpa using congrArg Prod.snd hc
  exact one_ne_zero (h1.trans h2.symm)

end Witnesses

end CStarAlgebra

end PaperLib

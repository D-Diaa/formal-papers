module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.OpenSubgroup

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Edwards–Hewitt $D'$-Sequences and Haar Averaging Operators

This module defines Edwards–Hewitt $D'$-sequences (`MeasureTheory.IsDPrimeSequence`) on a
topological group $G$ equipped with a left-invariant measure $\mu$, together with the associated
Haar averaging operators

$$A_{U_k}(f)(x) := \frac{1}{\mu(x \cdot U_k)} \int_{x \cdot U_k} f(y) \, d\mu(y)$$

(`MeasureTheory.haarAverage`). A sequence $\{U_k\}_{k \ge 0}$ of measurable neighborhoods of the
identity with compact closures is a $D'$-sequence for $(G, \mu)$ if it is antitone, shrinks into
every neighborhood of the identity, and satisfies the uniform Vitali doubling bound
$\mu(U_k U_k^{-1}) \le C \, \mu(U_k)$ for a finite constant $C \ge 0$.

## Main declarations

- `MeasureTheory.IsDPrimeSequence`, `MeasureTheory.isDPrimeSequence_iff`: predicate for an
  Edwards–Hewitt $D'$-sequence on a topological group.
- `MeasureTheory.IsDPrimeSequence.of_isOpen`, `MeasureTheory.IsDPrimeSequence.of_symmetric`,
  `MeasureTheory.IsDPrimeSequence.of_openSubgroup`, `MeasureTheory.IsDPrimeSequence.shift`,
  `MeasureTheory.IsDPrimeSequence.of_eventually`, `MeasureTheory.IsDPrimeSequence.prod`,
  `MeasureTheory.IsDPrimeSequence.smul_measure`,
  `MeasureTheory.isDPrimeSequence_iff_of_isHaarMeasure`: constructors, stability under shifts,
  products, and Haar-measure rescaling / uniqueness.
- `MeasureTheory.tendsto_nhds_one_iff_iInter_closure_eq_singleton`: equivalence between shrinking
  into every identity neighborhood and $\bigcap_k \overline{U_k} = \{1\}$ for antitone relatively
  compact neighborhood sequences in a Hausdorff topological group.
- `MeasureTheory.IsDPrimeSequence.measure_pos`, `MeasureTheory.IsDPrimeSequence.measure_lt_top`,
  `MeasureTheory.IsDPrimeSequence.measureReal_pos`, `MeasureTheory.IsDPrimeSequence.measure_smul`,
  `MeasureTheory.IsDPrimeSequence.integrableOn_smul`,
  `MeasureTheory.IsDPrimeSequence.one_le_doubling_const`: basic measure and local integrability
  properties for left Haar measures.
- `MeasureTheory.haarAverage`, `MeasureTheory.haarAverage_def`,
  `MeasureTheory.haarAverage_eq_smul_setIntegral`,
  `MeasureTheory.haarAverage_eq_smul_integral_mul_left`,
  `MeasureTheory.haarAverage_complex_eq_div`, `MeasureTheory.haarAverage_const`,
  `MeasureTheory.haarAverage_add`, `MeasureTheory.haarAverage_sub`,
  `MeasureTheory.haarAverage_smul`, `MeasureTheory.haarAverage_congr_ae`,
  `MeasureTheory.norm_haarAverage_le`, `MeasureTheory.norm_haarAverage_sub_le`,
  `MeasureTheory.tendsto_haarAverage_norm_sub_of_continuousAt`,
  `MeasureTheory.tendsto_haarAverage_of_continuousAt`,
  `MeasureTheory.tendsto_setLAverage_enorm_sub_of_continuousAt`: Haar averaging operators and
  pointwise convergence at points of continuity.

## References

- R. E. Edwards and E. Hewitt, *Pointwise limits for sequences of convolution operators*,
  Acta Math. **113** (1965), 181–218, §2.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### Edwards–Hewitt $D'$-Sequences -/

section Defs

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- An **Edwards–Hewitt $D'$-sequence** for a measure `μ` on a topological group `G`: a decreasing
sequence `U : ℕ → Set G` of measurable, relatively compact neighborhoods of the identity `1`
that shrinks into every neighborhood of `1` and satisfies the uniform doubling bound
`μ (U k * (U k)⁻¹) ≤ C * μ (U k)` for some finite constant `C : ℝ≥0`. -/
structure IsDPrimeSequence (μ : Measure G) (U : ℕ → Set G) : Prop where
  /-- Each set `U k` is measurable. -/
  measurableSet : ∀ k, MeasurableSet (U k)
  /-- Each set `U k` is a neighborhood of `1`. -/
  mem_nhds_one : ∀ k, U k ∈ 𝓝 (1 : G)
  /-- Each set `U k` has compact closure. -/
  isCompact_closure : ∀ k, IsCompact (closure (U k))
  /-- The sequence is antitone: `i ≤ j → U j ⊆ U i`. -/
  antitone : Antitone U
  /-- Every neighborhood of `1` eventually contains `U k`. -/
  tendsto_nhds_one : ∀ V ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, U k ⊆ V
  /-- Uniform Vitali doubling bound `μ (U k * (U k)⁻¹) ≤ C * μ (U k)`. -/
  exists_doubling : ∃ C : ℝ≥0, ∀ k, μ (U k * (U k)⁻¹) ≤ C * μ (U k)

/-- Field-level characterization of `MeasureTheory.IsDPrimeSequence`. -/
@[simp, grind =]
theorem isDPrimeSequence_iff {μ : Measure G} {U : ℕ → Set G} :
    IsDPrimeSequence μ U ↔
      (∀ k, MeasurableSet (U k)) ∧
      (∀ k, U k ∈ 𝓝 (1 : G)) ∧
      (∀ k, IsCompact (closure (U k))) ∧
      Antitone U ∧
      (∀ V ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, U k ⊆ V) ∧
      ∃ C : ℝ≥0, ∀ k, μ (U k * (U k)⁻¹) ≤ C * μ (U k) :=
  ⟨fun h ↦ ⟨h.measurableSet, h.mem_nhds_one, h.isCompact_closure, h.antitone,
      h.tendsto_nhds_one, h.exists_doubling⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsDPrimeSequence

variable {μ : Measure G} {U : ℕ → Set G}

/-- Constructor for a $D'$-sequence of open neighborhoods of `1`. -/
theorem of_isOpen [OpensMeasurableSpace G]
    (hopen : ∀ k, IsOpen (U k))
    (hone : ∀ k, (1 : G) ∈ U k)
    (hcomp : ∀ k, IsCompact (closure (U k)))
    (hanti : Antitone U)
    (htend : ∀ V ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, U k ⊆ V)
    (hdoub : ∃ C : ℝ≥0, ∀ k, μ (U k * (U k)⁻¹) ≤ C * μ (U k)) :
    IsDPrimeSequence μ U where
  measurableSet k := (hopen k).measurableSet
  mem_nhds_one k := (hopen k).mem_nhds (hone k)
  isCompact_closure := hcomp
  antitone := hanti
  tendsto_nhds_one := htend
  exists_doubling := hdoub

/-- Constructor for a symmetric $D'$-sequence where `(U k)⁻¹ = U k` and
`μ (U k * U k) ≤ C * μ (U k)`. -/
theorem of_symmetric
    (hmeas : ∀ k, MeasurableSet (U k))
    (hnhds : ∀ k, U k ∈ 𝓝 (1 : G))
    (hcomp : ∀ k, IsCompact (closure (U k)))
    (hanti : Antitone U)
    (htend : ∀ V ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, U k ⊆ V)
    (hsym : ∀ k, (U k)⁻¹ = U k)
    (hdoub : ∃ C : ℝ≥0, ∀ k, μ (U k * U k) ≤ C * μ (U k)) :
    IsDPrimeSequence μ U where
  measurableSet := hmeas
  mem_nhds_one := hnhds
  isCompact_closure := hcomp
  antitone := hanti
  tendsto_nhds_one := htend
  exists_doubling := by
    obtain ⟨C, hC⟩ := hdoub
    exact ⟨C, fun k ↦ by simpa only [hsym k] using hC k⟩

/-- A decreasing neighborhood basis of compact open subgroups is a $D'$-sequence with doubling
constant `1` for every measure `μ`. -/
theorem of_openSubgroup [OpensMeasurableSpace G] [IsTopologicalGroup G]
    (H : ℕ → OpenSubgroup G)
    (hcomp : ∀ k, IsCompact (H k : Set G))
    (hanti : Antitone fun k ↦ (H k : Set G))
    (htend : ∀ V ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, (H k : Set G) ⊆ V) :
    IsDPrimeSequence μ (fun k ↦ (H k : Set G)) where
  measurableSet k := (H k).isOpen.measurableSet
  mem_nhds_one k := (H k).isOpen.mem_nhds (H k).one_mem
  isCompact_closure k := by
    rw [(H k).isClosed.closure_eq]
    exact hcomp k
  antitone := hanti
  tendsto_nhds_one := htend
  exists_doubling := ⟨1, fun k ↦ by
    have hmul : (H k : Set G) * (H k : Set G)⁻¹ ⊆ (H k : Set G) := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have hb' : b ∈ (H k : Set G) := inv_inv b ▸ (H k).inv_mem (Set.mem_inv.mp hb)
      exact (H k).mul_mem ha hb'
    simpa only [ENNReal.coe_one, one_mul] using measure_mono hmul⟩

/-- Shifting a $D'$-sequence by a tail offset `k₀` yields a $D'$-sequence. -/
theorem shift (hU : IsDPrimeSequence μ U) (k₀ : ℕ) :
    IsDPrimeSequence μ (fun k ↦ U (k + k₀)) where
  measurableSet k := hU.measurableSet (k + k₀)
  mem_nhds_one k := hU.mem_nhds_one (k + k₀)
  isCompact_closure k := hU.isCompact_closure (k + k₀)
  antitone _ _ h := hU.antitone (Nat.add_le_add_right h k₀)
  tendsto_nhds_one V hV := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hU.tendsto_nhds_one V hV)
    exact eventually_atTop.mpr ⟨N, fun k hk ↦ hN (k + k₀) (le_trans hk (Nat.le_add_right k k₀))⟩
  exists_doubling := by
    obtain ⟨C, hC⟩ := hU.exists_doubling
    exact ⟨C, fun k ↦ hC (k + k₀)⟩

/-- Building a $D'$-sequence on the tail `k ↦ U (k + k₀)` when the defining properties hold from
index `k₀` onward. -/
theorem of_eventually (k₀ : ℕ)
    (hmeas : ∀ k ≥ k₀, MeasurableSet (U k))
    (hnhds : ∀ k ≥ k₀, U k ∈ 𝓝 (1 : G))
    (hcomp : ∀ k ≥ k₀, IsCompact (closure (U k)))
    (hanti : ∀ ⦃i j⦄, k₀ ≤ i → i ≤ j → U j ⊆ U i)
    (htend : ∀ V ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, U k ⊆ V)
    (hdoub : ∃ C : ℝ≥0, ∀ k ≥ k₀, μ (U k * (U k)⁻¹) ≤ C * μ (U k)) :
    IsDPrimeSequence μ (fun k ↦ U (k + k₀)) where
  measurableSet k := hmeas (k + k₀) (Nat.le_add_left k₀ k)
  mem_nhds_one k := hnhds (k + k₀) (Nat.le_add_left k₀ k)
  isCompact_closure k := hcomp (k + k₀) (Nat.le_add_left k₀ k)
  antitone _ _ h := hanti (Nat.le_add_left k₀ _) (Nat.add_le_add_right h k₀)
  tendsto_nhds_one V hV := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend V hV)
    exact eventually_atTop.mpr ⟨N, fun k hk ↦ hN (k + k₀) (le_trans hk (Nat.le_add_right k k₀))⟩
  exists_doubling := by
    obtain ⟨C, hC⟩ := hdoub
    exact ⟨C, fun k ↦ hC (k + k₀) (Nat.le_add_left k₀ k)⟩

/-- Scalar rescaling of the measure preserves $D'$-sequences. -/
theorem smul_measure (hU : IsDPrimeSequence μ U) (c : ℝ≥0∞) :
    IsDPrimeSequence (c • μ) U where
  measurableSet := hU.measurableSet
  mem_nhds_one := hU.mem_nhds_one
  isCompact_closure := hU.isCompact_closure
  antitone := hU.antitone
  tendsto_nhds_one := hU.tendsto_nhds_one
  exists_doubling := by
    obtain ⟨C, hC⟩ := hU.exists_doubling
    refine ⟨C, fun k ↦ ?_⟩
    simp only [smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    exact mul_le_mul_right (hC k) c

/-- Each set in a $D'$-sequence contains the identity `1`. -/
theorem one_mem (hU : IsDPrimeSequence μ U) (k : ℕ) : (1 : G) ∈ U k :=
  mem_of_mem_nhds (hU.mem_nhds_one k)

/-- Each set in a $D'$-sequence has nonempty interior. -/
theorem nonempty_interior (hU : IsDPrimeSequence μ U) (k : ℕ) : (interior (U k)).Nonempty :=
  ⟨1, mem_interior_iff_mem_nhds.mpr (hU.mem_nhds_one k)⟩

/-- Each set in a $D'$-sequence is nonempty. -/
theorem nonempty (hU : IsDPrimeSequence μ U) (k : ℕ) : (U k).Nonempty :=
  ⟨1, hU.one_mem k⟩

/-- Every set `U k` is contained in `U k * (U k)⁻¹`. -/
theorem subset_mul_inv (hU : IsDPrimeSequence μ U) (k : ℕ) : U k ⊆ U k * (U k)⁻¹ := by
  intro x hx
  exact ⟨x, hx, 1, Set.mem_inv.mpr (by simpa using hU.one_mem k), mul_one x⟩

end IsDPrimeSequence

end Defs

/-! ### Topological Characterization of Shrinking to `1` -/

section TopologicalChar

variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]

/-- For an antitone sequence of relatively compact neighborhoods of `1` in a Hausdorff
topological group, shrinking into every neighborhood of `1` is equivalent to
`⋂ k, closure (U k) = {1}`. -/
theorem tendsto_nhds_one_iff_iInter_closure_eq_singleton {U : ℕ → Set G}
    (hnhds : ∀ k, U k ∈ 𝓝 (1 : G))
    (hcomp : ∀ k, IsCompact (closure (U k)))
    (hanti : Antitone U) :
    (∀ V ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, U k ⊆ V) ↔ (⋂ k, closure (U k)) = {(1 : G)} := by
  constructor
  · intro htend
    ext x
    simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      obtain ⟨W₁, W₂, hW₁, hW₂, h1W₁, hxW₂, hdisj⟩ := t2_separation (Ne.symm hne)
      have hxW₁ : x ∉ closure W₁ := by
        intro hxcl
        obtain ⟨y, hyW₂, hyW₁⟩ := mem_closure_iff_nhds.mp hxcl W₂ (hW₂.mem_nhds hxW₂)
        exact Set.disjoint_left.mp hdisj hyW₁ hyW₂
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htend W₁ (hW₁.mem_nhds h1W₁))
      exact hxW₁ (closure_mono (hN N le_rfl) (hx N))
    · rintro rfl k
      exact subset_closure (mem_of_mem_nhds (hnhds k))
  · intro hiInter V hV
    have hdir : Directed (· ⊇ ·) (fun k ↦ closure (U k)) :=
      fun i j ↦ ⟨max i j, closure_mono (hanti (le_max_left i j)),
        closure_mono (hanti (le_max_right i j))⟩
    have hV' : V ∈ 𝓝ˢ (⋂ k, closure (U k)) := by
      rw [hiInter, nhdsSet_singleton]
      exact hV
    obtain ⟨N, hN⟩ := exists_subset_nhds_of_isCompact' hdir hcomp (fun _ ↦ isClosed_closure) hV'
    exact eventually_atTop.mpr ⟨N, fun k hk ↦
      subset_closure.trans ((closure_mono (hanti hk)).trans hN)⟩

end TopologicalChar

/-! ### Product Stability of $D'$-Sequences -/

section Product

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]
  [TopologicalSpace G₁] [TopologicalSpace G₂]
  [MeasurableSpace G₁] [MeasurableSpace G₂]

/-- The componentwise product of two $D'$-sequences on `G₁` and `G₂` is a $D'$-sequence for the
product measure `μ₁.prod μ₂` on `G₁ × G₂`, with doubling constant `C₁ * C₂`. -/
theorem IsDPrimeSequence.prod {μ₁ : Measure G₁} {μ₂ : Measure G₂} [SigmaFinite μ₂]
    {U₁ : ℕ → Set G₁} {U₂ : ℕ → Set G₂}
    (h₁ : IsDPrimeSequence μ₁ U₁) (h₂ : IsDPrimeSequence μ₂ U₂) :
    IsDPrimeSequence (μ₁.prod μ₂) (fun k ↦ U₁ k ×ˢ U₂ k) where
  measurableSet k := (h₁.measurableSet k).prod (h₂.measurableSet k)
  mem_nhds_one k := by
    rw [show (1 : G₁ × G₂) = (1, 1) from rfl, nhds_prod_eq]
    exact Filter.prod_mem_prod (h₁.mem_nhds_one k) (h₂.mem_nhds_one k)
  isCompact_closure k := by
    rw [closure_prod_eq]
    exact (h₁.isCompact_closure k).prod (h₂.isCompact_closure k)
  antitone _ _ h := Set.prod_mono (h₁.antitone h) (h₂.antitone h)
  tendsto_nhds_one V hV := by
    rw [show (1 : G₁ × G₂) = (1, 1) from rfl, nhds_prod_eq] at hV
    obtain ⟨V₁, hV₁, V₂, hV₂, hsub⟩ := Filter.mem_prod_iff.mp hV
    filter_upwards [h₁.tendsto_nhds_one V₁ hV₁, h₂.tendsto_nhds_one V₂ hV₂] with k hk₁ hk₂
    exact (Set.prod_mono hk₁ hk₂).trans hsub
  exists_doubling := by
    obtain ⟨C₁, hC₁⟩ := h₁.exists_doubling
    obtain ⟨C₂, hC₂⟩ := h₂.exists_doubling
    refine ⟨C₁ * C₂, fun k ↦ ?_⟩
    have hmul : (U₁ k ×ˢ U₂ k) * (U₁ k ×ˢ U₂ k)⁻¹ ⊆
        (U₁ k * (U₁ k)⁻¹) ×ˢ (U₂ k * (U₂ k)⁻¹) := by
      rintro ⟨x₁, x₂⟩ ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, ⟨b₁, b₂⟩, hb, hEq⟩
      have hb' : (b₁⁻¹, b₂⁻¹) ∈ U₁ k ×ˢ U₂ k := Set.mem_inv.mp hb
      have h1 : a₁ * b₁ = x₁ := congrArg Prod.fst hEq
      have h2 : a₂ * b₂ = x₂ := congrArg Prod.snd hEq
      exact ⟨⟨a₁, ha₁, b₁, Set.mem_inv.mpr hb'.1, h1⟩,
        ⟨a₂, ha₂, b₂, Set.mem_inv.mpr hb'.2, h2⟩⟩
    calc
      (μ₁.prod μ₂) ((U₁ k ×ˢ U₂ k) * (U₁ k ×ˢ U₂ k)⁻¹)
          ≤ (μ₁.prod μ₂) ((U₁ k * (U₁ k)⁻¹) ×ˢ (U₂ k * (U₂ k)⁻¹)) := measure_mono hmul
      _ = μ₁ (U₁ k * (U₁ k)⁻¹) * μ₂ (U₂ k * (U₂ k)⁻¹) := Measure.prod_prod _ _
      _ ≤ (C₁ * μ₁ (U₁ k)) * (C₂ * μ₂ (U₂ k)) := mul_le_mul' (hC₁ k) (hC₂ k)
      _ = ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * (μ₁ (U₁ k) * μ₂ (U₂ k)) := by
          rw [ENNReal.coe_mul]; ring
      _ = ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * (μ₁.prod μ₂) (U₁ k ×ˢ U₂ k) := by
          rw [Measure.prod_prod]

end Product

/-! ### Measure and Haar Uniqueness Properties -/

section HaarUniqueness

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- In a second-countable locally compact topological group, the $D'$-sequence property is
independent of the choice of left Haar measure. -/
theorem isDPrimeSequence_iff_of_isHaarMeasure [LocallyCompactSpace G]
    [SecondCountableTopology G] (μ ν : Measure G) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    {U : ℕ → Set G} :
    IsDPrimeSequence μ U ↔ IsDPrimeSequence ν U := by
  have hbridge (μ₁ μ₂ : Measure G) [μ₁.IsHaarMeasure] [μ₂.IsHaarMeasure]
      (h : IsDPrimeSequence μ₁ U) : IsDPrimeSequence μ₂ U := by
    rw [Measure.isMulLeftInvariant_eq_smul μ₂ μ₁]
    exact h.smul_measure _
  exact ⟨hbridge μ ν, hbridge ν μ⟩

end HaarUniqueness

section MeasureProps

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {μ : Measure G} {U : ℕ → Set G}

namespace IsDPrimeSequence

/-- Every set in a $D'$-sequence has strictly positive measure for any open-positive measure. -/
theorem measure_pos [μ.IsOpenPosMeasure] (hU : IsDPrimeSequence μ U) (k : ℕ) : 0 < μ (U k) :=
  lt_of_lt_of_le (isOpen_interior.measure_pos μ (hU.nonempty_interior k))
    (measure_mono interior_subset)

/-- Every set in a $D'$-sequence has nonzero measure for any open-positive measure. -/
theorem measure_ne_zero [μ.IsOpenPosMeasure] (hU : IsDPrimeSequence μ U) (k : ℕ) :
    μ (U k) ≠ 0 :=
  (hU.measure_pos k).ne'

/-- Every set in a $D'$-sequence has finite measure for any measure finite on compacts. -/
theorem measure_lt_top [IsFiniteMeasureOnCompacts μ] (hU : IsDPrimeSequence μ U) (k : ℕ) :
    μ (U k) < ∞ :=
  lt_of_le_of_lt (measure_mono subset_closure) (hU.isCompact_closure k).measure_lt_top

/-- Every set in a $D'$-sequence has non-infinite measure for any measure finite on compacts. -/
theorem measure_ne_top [IsFiniteMeasureOnCompacts μ] (hU : IsDPrimeSequence μ U) (k : ℕ) :
    μ (U k) ≠ ∞ :=
  (hU.measure_lt_top k).ne

/-- Every set in a $D'$-sequence has strictly positive real measure. -/
theorem measureReal_pos [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (hU : IsDPrimeSequence μ U) (k : ℕ) : 0 < μ.real (U k) :=
  ENNReal.toReal_pos (hU.measure_ne_zero k) (hU.measure_ne_top k)

/-- Every set in a $D'$-sequence has nonzero real measure. -/
theorem measureReal_ne_zero [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (hU : IsDPrimeSequence μ U) (k : ℕ) : μ.real (U k) ≠ 0 :=
  (hU.measureReal_pos k).ne'

/-- Left translation preserves the measure of `U k` under a left-invariant measure. -/
theorem measure_smul [MeasurableMul G] [μ.IsMulLeftInvariant] (_hU : IsDPrimeSequence μ U)
    (x : G) (k : ℕ) : μ (x • U k) = μ (U k) := by
  have hpre : x • U k = (fun y ↦ x⁻¹ * y) ⁻¹' (U k) := by
    ext y
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [hpre, MeasureTheory.measure_preimage_mul]

/-- Left translation preserves the real measure of `U k` under a left-invariant measure. -/
theorem measureReal_smul [MeasurableMul G] [μ.IsMulLeftInvariant] (hU : IsDPrimeSequence μ U)
    (x : G) (k : ℕ) : μ.real (x • U k) = μ.real (U k) := by
  simp only [measureReal_def, hU.measure_smul]

/-- Left translates `x • U k` of a $D'$-sequence are measurable. -/
theorem measurableSet_smul [MeasurableMul G] (hU : IsDPrimeSequence μ U) (x : G) (k : ℕ) :
    MeasurableSet (x • U k) :=
  (hU.measurableSet k).const_smul x

/-- Left translates `x • U k` have compact closure in a topological group. -/
theorem isCompact_closure_smul [IsTopologicalGroup G] (hU : IsDPrimeSequence μ U)
    (x : G) (k : ℕ) : IsCompact (closure (x • U k)) := by
  have hsmul : x • U k = (Homeomorph.mulLeft x) '' U k := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  rw [hsmul, ← (Homeomorph.mulLeft x).image_closure]
  exact (hU.isCompact_closure k).image (continuous_const_mul x)

/-- Every locally integrable function is integrable on every left translate `x • U k`. -/
theorem integrableOn_smul [IsTopologicalGroup G] {E : Type*} [NormedAddCommGroup E]
    (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) (x : G) (k : ℕ) :
    IntegrableOn f (x • U k) μ :=
  (hf.integrableOn_isCompact (hU.isCompact_closure_smul x k)).mono_set subset_closure

/-- Any doubling constant `C` for a $D'$-sequence satisfies `1 ≤ C`. -/
theorem one_le_doubling_const [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (hU : IsDPrimeSequence μ U) {C : ℝ≥0}
    (hC : ∀ k, μ (U k * (U k)⁻¹) ≤ C * μ (U k)) : (1 : ℝ≥0) ≤ C := by
  have h0 : μ (U 0) ≤ (C : ℝ≥0∞) * μ (U 0) :=
    (measure_mono (hU.subset_mul_inv 0)).trans (hC 0)
  have h1 : (1 : ℝ≥0∞) * μ (U 0) ≤ (C : ℝ≥0∞) * μ (U 0) := by simpa using h0
  have hle : (1 : ℝ≥0∞) ≤ C :=
    (ENNReal.mul_le_mul_iff_left (hU.measure_ne_zero 0) (hU.measure_ne_top 0)).mp h1
  exact_mod_cast hle

end IsDPrimeSequence

end MeasureProps

/-! ### Haar Averaging Operators -/

section HaarAverage

variable {G E : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Haar averaging operator** along a sequence `U : ℕ → Set G`:
`haarAverage μ U k f x = ⨍ y in x • U k, f y ∂μ`. -/
noncomputable def haarAverage (μ : Measure G) (U : ℕ → Set G) (k : ℕ) (f : G → E) (x : G) : E :=
  ⨍ y in x • U k, f y ∂μ

theorem haarAverage_def (μ : Measure G) (U : ℕ → Set G) (k : ℕ) (f : G → E) (x : G) :
    haarAverage μ U k f x = ⨍ y in x • U k, f y ∂μ :=
  rfl

/-- Rewriting `haarAverage` as `(μ.real (U k))⁻¹ • ∫ y in x • U k, f y ∂μ` via left invariance. -/
theorem haarAverage_eq_smul_setIntegral [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    (U : ℕ → Set G) (k : ℕ) (f : G → E) (x : G) :
    haarAverage μ U k f x = (μ.real (U k))⁻¹ • ∫ y in x • U k, f y ∂μ := by
  rw [haarAverage_def, setAverage_eq]
  have hpre : x • U k = (fun y ↦ x⁻¹ * y) ⁻¹' (U k) := by
    ext y; simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [measureReal_def, hpre, MeasureTheory.measure_preimage_mul, ← measureReal_def]

/-- Change-of-variables identity:
`haarAverage μ U k f x = (μ.real (U k))⁻¹ • ∫ y in U k, f (x * y) ∂μ`. -/
theorem haarAverage_eq_smul_integral_mul_left [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] {U : ℕ → Set G} (hU : ∀ k, MeasurableSet (U k))
    (k : ℕ) (f : G → E) (x : G) :
    haarAverage μ U k f x = (μ.real (U k))⁻¹ • ∫ y in U k, f (x * y) ∂μ := by
  rw [haarAverage_eq_smul_setIntegral]
  congr 1
  have hind : ∫ y in x • U k, f y ∂μ = ∫ y, (x • U k).indicator f y ∂μ :=
    (integral_indicator ((hU k).const_smul x)).symm
  rw [hind, ← integral_mul_left_eq_self (fun y ↦ (x • U k).indicator f y) x,
    ← integral_indicator (hU k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ U k
  · have hxy : x * y ∈ x • U k := ⟨y, hy, rfl⟩
    simp [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
  · have hxy : x * y ∉ x • U k := by
      rintro ⟨z, hz, hEq⟩
      exact hy (mul_left_cancel hEq ▸ hz)
    simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hxy]

/-- Complex scalar formula:
`haarAverage μ U k f x = (∫ y in x • U k, f y ∂μ) / (μ.real (U k) : ℂ)`. -/
theorem haarAverage_complex_eq_div [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    (U : ℕ → Set G) (k : ℕ) (f : G → ℂ) (x : G) :
    haarAverage μ U k f x = (∫ y in x • U k, f y ∂μ) / (μ.real (U k) : ℂ) := by
  rw [haarAverage_eq_smul_setIntegral, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]

/-- The Haar average of the zero function is zero. -/
@[simp]
theorem haarAverage_zero (μ : Measure G) (U : ℕ → Set G) (k : ℕ) (x : G) :
    haarAverage μ U k (fun _ ↦ (0 : E)) x = 0 := by
  simp [haarAverage_def]

/-- The Haar average of a constant function on a set of positive finite Haar measure is that
constant. -/
theorem haarAverage_const [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [CompleteSpace E] {μ : Measure G} [μ.IsHaarMeasure] {U : ℕ → Set G}
    (hU : IsDPrimeSequence μ U) (k : ℕ) (c : E) (x : G) :
    haarAverage μ U k (fun _ ↦ c) x = c := by
  rw [haarAverage_def, setAverage_const]
  · rw [hU.measure_smul]; exact hU.measure_ne_zero k
  · rw [hU.measure_smul]; exact hU.measure_ne_top k

/-- Linearity under negation. -/
@[simp]
theorem haarAverage_neg (μ : Measure G) (U : ℕ → Set G) (k : ℕ) (f : G → E) (x : G) :
    haarAverage μ U k (fun y ↦ -f y) x = -haarAverage μ U k f x := by
  simp [haarAverage_def, setAverage_eq]

/-- Linearity under scalar multiplication by any normed field `𝕜` acting compatibly with `ℝ`. -/
theorem haarAverage_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (μ : Measure G) (U : ℕ → Set G) (k : ℕ) (c : 𝕜) (f : G → E) (x : G) :
    haarAverage μ U k (fun y ↦ c • f y) x = c • haarAverage μ U k f x := by
  simp [haarAverage_def, setAverage_eq, integral_smul, smul_comm]

/-- Linearity under addition of functions integrable on `x • U k`. -/
theorem haarAverage_add {μ : Measure G} {U : ℕ → Set G} {k : ℕ} {f g : G → E} {x : G}
    (hf : IntegrableOn f (x • U k) μ) (hg : IntegrableOn g (x • U k) μ) :
    haarAverage μ U k (fun y ↦ f y + g y) x =
      haarAverage μ U k f x + haarAverage μ U k g x := by
  simp only [haarAverage_def, setAverage_eq, ← smul_add, integral_add hf hg]

/-- Linearity under subtraction of functions integrable on `x • U k`. -/
theorem haarAverage_sub {μ : Measure G} {U : ℕ → Set G} {k : ℕ} {f g : G → E} {x : G}
    (hf : IntegrableOn f (x • U k) μ) (hg : IntegrableOn g (x • U k) μ) :
    haarAverage μ U k (fun y ↦ f y - g y) x =
      haarAverage μ U k f x - haarAverage μ U k g x := by
  simp only [haarAverage_def, setAverage_eq, ← smul_sub, integral_sub hf hg]

/-- Almost everywhere equal functions have identically equal Haar averages everywhere. -/
theorem haarAverage_congr_ae {μ : Measure G} {U : ℕ → Set G} {k : ℕ} {f g : G → E}
    (h : f =ᵐ[μ] g) (x : G) :
    haarAverage μ U k f x = haarAverage μ U k g x := by
  simp only [haarAverage_def, setAverage_eq]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae h)

/-- Norm bound `‖haarAverage μ U k f x‖ ≤ ⨍ y in x • U k, ‖f y‖ ∂μ`. -/
theorem norm_haarAverage_le (μ : Measure G) (U : ℕ → Set G) (k : ℕ) (f : G → E) (x : G) :
    ‖haarAverage μ U k f x‖ ≤ ⨍ y in x • U k, ‖f y‖ ∂μ := by
  rw [haarAverage_def, setAverage_eq, setAverage_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.mpr measureReal_nonneg)

/-- Norm bound for the deviation of `haarAverage μ U k f x` from `f x`. -/
theorem norm_haarAverage_sub_le [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [CompleteSpace E] {μ : Measure G} [μ.IsHaarMeasure] {U : ℕ → Set G}
    (hU : IsDPrimeSequence μ U) (x : G) (k : ℕ) {f : G → E} (hf : IntegrableOn f (x • U k) μ) :
    ‖haarAverage μ U k f x - f x‖ ≤ ⨍ y in x • U k, ‖f y - f x‖ ∂μ := by
  have hc : IntegrableOn (fun _ : G ↦ f x) (x • U k) μ :=
    integrableOn_const (by rw [hU.measure_smul]; exact hU.measure_ne_top k)
  nth_rw 1 [← haarAverage_const hU k (f x) x]
  rw [← haarAverage_sub hf hc]
  exact norm_haarAverage_le μ U k (fun y ↦ f y - f x) x

end HaarAverage

section ContinuityOscillation

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E]

/-- Pointwise $L^1$-oscillation convergence at every point of continuity of `f` along a
$D'$-sequence. -/
theorem tendsto_haarAverage_norm_sub_of_continuousAt {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} {x : G} (hfx : ContinuousAt f x) :
    Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - f x‖ ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnhds : f ⁻¹' Metric.ball (f x) (ε / 2) ∈ 𝓝 x :=
    hfx.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε))
  have hmul : (fun u : G ↦ x * u) ⁻¹' (f ⁻¹' Metric.ball (f x) (ε / 2)) ∈ 𝓝 (1 : G) := by
    have hcont : ContinuousAt (fun u : G ↦ x * u) 1 := (continuous_const_mul x).continuousAt
    exact hcont.preimage_mem_nhds (by simpa [mul_one] using hnhds)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hU.tendsto_nhds_one _ hmul)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · have hbound : ∀ y ∈ x • U k, ‖f y - f x‖ ≤ ε / 2 := by
      rintro y ⟨u, hu, rfl⟩
      have hmem : f (x * u) ∈ Metric.ball (f x) (ε / 2) := hN k hk hu
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hmem).le
    have hμpos : 0 < μ.real (x • U k) := by rw [hU.measureReal_smul]; exact hU.measureReal_pos k
    have hμfin : μ (x • U k) ≠ ∞ := by rw [hU.measure_smul]; exact hU.measure_ne_top k
    have hint_le : ∫ y in x • U k, ‖f y - f x‖ ∂μ ≤ ∫ _ in x • U k, (ε / 2) ∂μ := by
      by_cases hint : IntegrableOn (fun y ↦ ‖f y - f x‖) (x • U k) μ
      · exact setIntegral_mono_on hint (integrableOn_const hμfin)
          (hU.measurableSet_smul x k) hbound
      · rw [integral_undef hint]
        exact setIntegral_nonneg (hU.measurableSet_smul x k) (fun _ _ ↦ (half_pos hε).le)
    have hconst : ∫ _ in x • U k, (ε / 2) ∂μ = μ.real (x • U k) * (ε / 2) := by
      rw [setIntegral_const, smul_eq_mul]
    rw [setAverage_eq, smul_eq_mul]
    calc
      (μ.real (x • U k))⁻¹ * ∫ y in x • U k, ‖f y - f x‖ ∂μ
          ≤ (μ.real (x • U k))⁻¹ * (μ.real (x • U k) * (ε / 2)) :=
            mul_le_mul_of_nonneg_left (hint_le.trans_eq hconst) (inv_nonneg.mpr hμpos.le)
      _ = ε / 2 := by field_simp [hμpos.ne']
      _ < ε := half_lt_self hε
  · rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg (hU.measurableSet_smul x k) (fun _ _ ↦ norm_nonneg _))

/-- Pointwise convergence `haarAverage μ U k f x → f x` at every point of continuity of a locally
integrable function `f` along a $D'$-sequence. -/
theorem tendsto_haarAverage_of_continuousAt [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure G}
    [μ.IsHaarMeasure] {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E}
    (hf : LocallyIntegrable f μ) {x : G} (hfx : ContinuousAt f x) :
    Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 (f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_haarAverage_sub_le hU x k (hU.integrableOn_smul hf x k))
    (tendsto_haarAverage_norm_sub_of_continuousAt hU hfx)

/-- Extended-norm $L^1$-oscillation convergence at every point of continuity of `f` along a
$D'$-sequence. -/
theorem tendsto_setLAverage_enorm_sub_of_continuousAt {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} {x : G} (hfx : ContinuousAt f x) :
    Tendsto (fun k ↦ ⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | hεtop
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' hεtop), ?_⟩
      calc
        ENNReal.ofReal (ε.toReal / 2)
            ≤ ENNReal.ofReal ε.toReal :=
              ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
        _ = ε := ENNReal.ofReal_toReal hεtop
  have hnhds : f ⁻¹' Metric.ball (f x) δ ∈ 𝓝 x :=
    hfx.preimage_mem_nhds (Metric.ball_mem_nhds _ hδpos)
  have hmul : (fun u : G ↦ x * u) ⁻¹' (f ⁻¹' Metric.ball (f x) δ) ∈ 𝓝 (1 : G) := by
    have hcont : ContinuousAt (fun u : G ↦ x * u) 1 := (continuous_const_mul x).continuousAt
    exact hcont.preimage_mem_nhds (by simpa [mul_one] using hnhds)
  filter_upwards [hU.tendsto_nhds_one _ hmul] with k hk
  have hμ0 : μ (x • U k) ≠ 0 := by rw [hU.measure_smul]; exact hU.measure_ne_zero k
  have hμtop : μ (x • U k) ≠ ∞ := by rw [hU.measure_smul]; exact hU.measure_ne_top k
  calc
    ⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ
        ≤ ⨍⁻ _ in x • U k, ENNReal.ofReal δ ∂μ := by
          rw [setLAverage_eq, setLAverage_eq]
          refine ENNReal.div_le_div_right (setLIntegral_mono' (hU.measurableSet_smul x k) ?_) _
          rintro y ⟨u, hu, rfl⟩
          have hmem : f (x * u) ∈ Metric.ball (f x) δ := hk hu
          have hle : ‖f (x * u) - f x‖ ≤ δ := by
            rw [← dist_eq_norm]
            exact (Metric.mem_ball.mp hmem).le
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal δ := setLAverage_const hμ0 hμtop _
    _ ≤ ε := hδle

end ContinuityOscillation

end MeasureTheory

module

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Algebraic Interiors, Convex Domain Qualifications, and Dual-Pair Monotonicity

Algebraic interiors (radial cores) capture line-by-line radial internality in modules over ordered
semirings and real vector spaces without requiring an ambient topology. In infinite-dimensional
convex analysis, continuity of a convex functional `f` at a point of the effective domain of `g`
places `0` in the topological interior—and hence in the algebraic interior—of `effDom f - effDom g`
and suffices to establish the Moreau–Rockafellar subdifferential sum rule on any real topological
vector space without completeness or lower semicontinuity. Conversely, empty subdifferentials
(arising either from discontinuous linear functionals or from lower semicontinuous convex
functionals on incomplete normed spaces) obstruct both the sum rule against singleton indicators
and maximal monotonicity of the subdifferential on real dual pairs.

## Main declarations

* `ConvexAnalysis.algebraicInterior`: the radial core `core_𝕜(s)` of `s : Set E` over a partially
  ordered semiring `𝕜`, with inclusion `ConvexAnalysis.algebraicInterior_subset`, monotonicity
  `ConvexAnalysis.algebraicInterior_mono`, binary intersections
  `ConvexAnalysis.algebraicInterior_inter`, translation invariance
  `ConvexAnalysis.vadd_algebraicInterior` and `ConvexAnalysis.image_add_left_algebraicInterior`,
  two-sided real interval characterizations `ConvexAnalysis.mem_algebraicInterior_real_iff_Ioo` and
  `ConvexAnalysis.mem_algebraicInterior_real_iff_Icc`, convexity preservation
  `Convex.algebraicInterior`, radial absorption equivalence
  `ConvexAnalysis.zero_mem_algebraicInterior_iff_forall_absorbs`, and topological interior inclusion
  `ConvexAnalysis.interior_subset_algebraicInterior`.
* `ConvexAnalysis.parabolicCuspComplement`,
  `ConvexAnalysis.zero_mem_algebraicInterior_parabolicCuspComplement`,
  `ConvexAnalysis.zero_notMem_interior_parabolicCuspComplement`,
  `ConvexAnalysis.interior_ssubset_algebraicInterior_parabolicCuspComplement`: planar witness on
  `ℝ × ℝ` exhibiting `interior s ⊂ algebraicInterior ℝ s`.
* `ConvexAnalysis.effDom`, `ConvexAnalysis.subdiffDom`, `ConvexAnalysis.contDom`: effective,
  subdifferential, and continuity domains of `f : E → EReal`, with
  `ConvexAnalysis.contDom_coe_eq_setOf_continuousAt` and
  `ConvexAnalysis.contDom_subset_interior_effDom`.
* `ConvexAnalysis.zero_mem_algebraicInterior_sub_of_contDom_inter_effDom_nonempty`,
  `ConvexAnalysis.subdifferential_add_eq_of_contDom_inter_effDom_nonempty`: Moreau–Rockafellar
  domain qualification implies the Rockafellar–Robinson algebraic-interior condition and yields the
  exact subdifferential sum rule on arbitrary real topological vector spaces.
* `ConvexAnalysis.subdifferential_erealIndicator_singleton_self`,
  `ConvexAnalysis.subdifferential_add_erealIndicator_singleton_self`,
  `ConvexAnalysis.subdifferential_add_erealIndicator_singleton_ne`,
  `ConvexAnalysis.subdifferential_linearMap_eq_empty_of_not_continuous`,
  `ConvexAnalysis.subdiffDom_linearMap_eq_empty_of_not_continuous`,
  `ConvexAnalysis.not_dense_subdiffDom_linearMap_of_not_continuous`: singleton-indicator sum rule
  failure and subdifferential emptiness for discontinuous linear functionals.
* `ConvexAnalysis.IsDualMonotone`, `ConvexAnalysis.IsMaximalDualMonotone`,
  `ConvexAnalysis.isDualMonotone_subdifferential`,
  `ConvexAnalysis.isMaximalDualMonotone_iff_forall_subset`,
  `ConvexAnalysis.not_isMaximalDualMonotone_of_forall_eq_empty`,
  `ConvexAnalysis.isDualMonotone_innerₗ_iff`, `ConvexAnalysis.isMaximalDualMonotone_innerₗ_iff`:
  monotone and maximally monotone set-valued operators on real dual pairs and equivalence with
  inner-product monotonicity.
-/

public section

open Filter Set Topology TauCeti
open scoped Pointwise RealInnerProductSpace

namespace ConvexAnalysis

/-! ### Algebraic interior over ordered semirings and real vector spaces -/

section AlgebraicInteriorSemiring

/-- The *algebraic interior* (radial core) `core_𝕜(s)` of a subset `s` of a `𝕜`-module `E`,
consisting of all points `x : E` from which every direction `v : E` remains in `s` on some forward
scalar segment `[0, δ]` with `0 < δ`. -/
def algebraicInterior (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] (s : Set E) : Set E :=
  {x : E | ∀ v : E, ∃ δ : 𝕜, 0 < δ ∧ ∀ t : 𝕜, 0 ≤ t → t ≤ δ → x + t • v ∈ s}

/-- Definitional set-comprehension of `ConvexAnalysis.algebraicInterior`. -/
theorem algebraicInterior_def (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] (s : Set E) :
    algebraicInterior 𝕜 s =
      {x : E | ∀ v : E, ∃ δ : 𝕜, 0 < δ ∧ ∀ t : 𝕜, 0 ≤ t → t ≤ δ → x + t • v ∈ s} := by rfl

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- Membership characterization for `ConvexAnalysis.algebraicInterior`. -/
@[simp, grind =]
theorem mem_algebraicInterior_iff {s : Set E} {x : E} :
    x ∈ algebraicInterior 𝕜 s ↔
      ∀ v : E, ∃ δ : 𝕜, 0 < δ ∧ ∀ t : 𝕜, 0 ≤ t → t ≤ δ → x + t • v ∈ s := Iff.rfl

/-- Every point of the algebraic interior of `s` belongs to `s` (evaluating at `v = 0`, `t = 0`). -/
theorem algebraicInterior_subset (s : Set E) : algebraicInterior 𝕜 s ⊆ s := fun x hx ↦ by
  obtain ⟨δ, hδ, ht⟩ := hx 0
  simpa using ht 0 le_rfl hδ.le

/-- The algebraic interior of the empty set is unconditionally empty. -/
@[simp]
theorem algebraicInterior_empty : algebraicInterior 𝕜 (∅ : Set E) = ∅ :=
  subset_empty_iff.mp (algebraicInterior_subset ∅)

/-- Whenever `𝕜` admits a strictly positive scalar, the algebraic interior of `Set.univ` is
`Set.univ`. -/
theorem algebraicInterior_univ_of_exists_pos (hpos : ∃ δ : 𝕜, 0 < δ) :
    algebraicInterior 𝕜 (univ : Set E) = univ := by
  obtain ⟨δ, hδ⟩ := hpos
  exact eq_univ_of_forall fun _ _ ↦ ⟨δ, hδ, fun _ _ _ ↦ mem_univ _⟩

/-- Over any nontrivial partially ordered semiring with `0 ≤ 1`, the algebraic interior of
`Set.univ` is `Set.univ`. -/
@[simp]
theorem algebraicInterior_univ [ZeroLEOneClass 𝕜] [Nontrivial 𝕜] :
    algebraicInterior 𝕜 (univ : Set E) = univ :=
  algebraicInterior_univ_of_exists_pos ⟨1, zero_lt_one⟩

/-- Monotonicity of the algebraic interior with respect to set inclusion. -/
@[gcongr]
theorem algebraicInterior_mono {s t : Set E} (hst : s ⊆ t) :
    algebraicInterior 𝕜 s ⊆ algebraicInterior 𝕜 t :=
  fun _ hx v ↦ let ⟨δ, hδ, ht⟩ := hx v; ⟨δ, hδ, fun r hr0 hrδ ↦ hst (ht r hr0 hrδ)⟩

end AlgebraicInteriorSemiring

section AlgebraicInteriorLinearOrder

variable {𝕜 E : Type*} [Semiring 𝕜] [LinearOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- Over a linearly ordered semiring, the algebraic interior commutes with binary intersections. -/
theorem algebraicInterior_inter (s t : Set E) :
    algebraicInterior 𝕜 (s ∩ t) = algebraicInterior 𝕜 s ∩ algebraicInterior 𝕜 t := by
  refine Subset.antisymm
    (subset_inter (algebraicInterior_mono inter_subset_left)
      (algebraicInterior_mono inter_subset_right)) ?_
  rintro x ⟨hxs, hxt⟩ v
  obtain ⟨δ₁, hδ₁, hs₁⟩ := hxs v
  obtain ⟨δ₂, hδ₂, ht₂⟩ := hxt v
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr0 hr ↦
    ⟨hs₁ r hr0 (hr.trans (min_le_left _ _)), ht₂ r hr0 (hr.trans (min_le_right _ _))⟩⟩

end AlgebraicInteriorLinearOrder

section AlgebraicInteriorGroup

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Pointwise translation covariance of `ConvexAnalysis.algebraicInterior` under `+ᵥ`. -/
theorem vadd_algebraicInterior (a : E) (s : Set E) :
    a +ᵥ algebraicInterior 𝕜 s = algebraicInterior 𝕜 (a +ᵥ s) := by
  have hsub (b : E) (u : Set E) : b +ᵥ algebraicInterior 𝕜 u ⊆ algebraicInterior 𝕜 (b +ᵥ u) := by
    rintro _ ⟨x, hx, rfl⟩ v
    obtain ⟨δ, hδ, ht⟩ := hx v
    exact ⟨δ, hδ, fun r hr0 hrδ ↦ ⟨x + r • v, ht r hr0 hrδ, by simp [vadd_eq_add, add_assoc]⟩⟩
  refine Subset.antisymm (hsub a s) fun y hy ↦ ?_
  have hmem : -a +ᵥ y ∈ algebraicInterior 𝕜 s := by
    simpa [vadd_vadd] using hsub (-a) (a +ᵥ s) (mem_vadd_set_iff_neg_vadd_mem.mpr (by simpa))
  exact ⟨-a +ᵥ y, hmem, vadd_neg_vadd a y⟩

/-- Left-addition image invariance of `ConvexAnalysis.algebraicInterior`. -/
theorem image_add_left_algebraicInterior (a : E) (s : Set E) :
    (a + ·) '' algebraicInterior 𝕜 s = algebraicInterior 𝕜 ((a + ·) '' s) := by
  have hvadd (u : Set E) : (a + ·) '' u = a +ᵥ u := by
    ext z; simp only [mem_image, mem_vadd_set, vadd_eq_add]
  rw [hvadd, hvadd, vadd_algebraicInterior]

/-- Membership in `algebraicInterior 𝕜 s` at `x` reduces to membership of `0` in the translated
set `-x +ᵥ s`. -/
theorem mem_algebraicInterior_iff_zero_mem_vadd {s : Set E} {x : E} :
    x ∈ algebraicInterior 𝕜 s ↔ (0 : E) ∈ algebraicInterior 𝕜 (-x +ᵥ s) := by
  rw [← vadd_algebraicInterior (-x) s, mem_vadd_set]
  exact ⟨fun hx ↦ ⟨x, hx, neg_add_cancel x⟩,
    fun ⟨y, hy, hxy⟩ ↦ (eq_of_neg_add_eq_zero hxy).symm ▸ hy⟩

end AlgebraicInteriorGroup

section AlgebraicInteriorReal

variable {E : Type*}

/-- Two-sided open-interval characterization of `algebraicInterior ℝ s` on a real vector space. -/
theorem mem_algebraicInterior_real_iff_Ioo [AddCommGroup E] [Module ℝ E] {s : Set E} {x : E} :
    x ∈ algebraicInterior ℝ s ↔ ∀ v : E, ∃ δ > (0 : ℝ), ∀ t ∈ Ioo (-δ) δ, x + t • v ∈ s := by
  constructor
  · intro hx v
    obtain ⟨δ₁, hδ₁, h₁⟩ := hx v
    obtain ⟨δ₂, hδ₂, h₂⟩ := hx (-v)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
    rcases le_or_gt 0 t with ht0 | ht0
    · exact h₁ t ht0 (ht.2.le.trans (min_le_left _ _))
    · have hle : -t ≤ min δ₁ δ₂ := by linarith [ht.1]
      have hneg := h₂ (-t) (by linarith) (hle.trans (min_le_right _ _))
      simpa [neg_smul, smul_neg] using hneg
  · intro h v
    obtain ⟨δ₀, hδ₀, ht₀⟩ := h v
    have hpos : (0 : ℝ) < δ₀ := hδ₀
    exact ⟨δ₀ / 2, half_pos hpos, fun t ht0 htδ ↦ ht₀ t ⟨by linarith, by linarith⟩⟩

/-- Two-sided closed-interval characterization of `algebraicInterior ℝ s` on a real vector space. -/
theorem mem_algebraicInterior_real_iff_Icc [AddCommGroup E] [Module ℝ E] {s : Set E} {x : E} :
    x ∈ algebraicInterior ℝ s ↔ ∀ v : E, ∃ δ > (0 : ℝ), ∀ t ∈ Icc (-δ) δ, x + t • v ∈ s := by
  rw [mem_algebraicInterior_real_iff_Ioo]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨δ₀, hδ₀, ht₀⟩ := h v
    have hpos : (0 : ℝ) < δ₀ := hδ₀
    exact ⟨δ₀ / 2, half_pos hpos, fun t ht ↦ ht₀ t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  · obtain ⟨δ, hδ, ht⟩ := h v
    exact ⟨δ, hδ, fun t ht' ↦ ht t ⟨ht'.1.le, ht'.2.le⟩⟩

/-- In a real vector space, `0 ∈ algebraicInterior ℝ s` holds if and only if `s` absorbs every
singleton `{v}`. -/
theorem zero_mem_algebraicInterior_iff_forall_absorbs [AddCommGroup E] [Module ℝ E] {s : Set E} :
    (0 : E) ∈ algebraicInterior ℝ s ↔ ∀ v : E, Absorbs ℝ s {v} := by
  constructor
  · intro h0 v
    have h0_mem : (0 : E) ∈ s := algebraicInterior_subset s h0
    obtain ⟨δ, hδ, ht⟩ := (mem_algebraicInterior_real_iff_Ioo.mp h0) v
    have hδ_pos : (0 : ℝ) < δ := hδ
    rw [absorbs_iff_eventually_nhds_zero h0_mem]
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos] with c hc
    rw [mapsTo_singleton]
    simpa using ht c hc
  · intro habs
    have h0_mem : (0 : E) ∈ s := Absorbent.zero_mem habs
    rw [mem_algebraicInterior_iff]
    intro v
    obtain ⟨r, hr_pos, hr⟩ := (habs v).exists_pos
    refine ⟨r⁻¹, inv_pos.mpr hr_pos, fun t ht0 ht ↦ ?_⟩
    rw [zero_add]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa using h0_mem
    · have hnorm : r ≤ ‖t⁻¹‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
        exact (le_inv_comm₀ ht_pos hr_pos).mp ht
      obtain ⟨y, hy, hy_eq⟩ := hr t⁻¹ hnorm (mem_singleton v)
      have htv : t • v = y := by rw [← hy_eq, smul_inv_smul₀ ht_pos.ne']
      exact htv ▸ hy

/-- Reformulation of `zero_mem_algebraicInterior_iff_forall_absorbs` via `Absorbent ℝ s`. -/
theorem zero_mem_algebraicInterior_iff_absorbent [AddCommGroup E] [Module ℝ E] {s : Set E} :
    (0 : E) ∈ algebraicInterior ℝ s ↔ Absorbent ℝ s :=
  zero_mem_algebraicInterior_iff_forall_absorbs

/-- In any real module with continuous addition and continuous scalar multiplication, the
topological interior is contained in the algebraic interior. -/
theorem interior_subset_algebraicInterior [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (s : Set E) :
    interior s ⊆ algebraicInterior ℝ s := by
  intro x hx v
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhds : (fun t : ℝ ↦ x + t • v) ⁻¹' interior s ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hx)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨ε / 2, half_pos hε, fun t ht0 ht ↦ interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg ht0]
  linarith

end AlgebraicInteriorReal

/-! ### Punctured-parabola complement witness (`interior s ⊂ algebraicInterior ℝ s`) -/

section ParabolicWitness

/-- Complement in `ℝ × ℝ` of the punctured standard parabola `{(u, u ^ 2) | u ≠ 0}`: its radial
core contains `(0, 0)`, whereas every topological neighborhood of `(0, 0)` meets the parabola. -/
def parabolicCuspComplement : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 = p.1 ^ 2 → p.1 = 0}

/-- Definitional set-comprehension of `ConvexAnalysis.parabolicCuspComplement`. -/
theorem parabolicCuspComplement_def :
    parabolicCuspComplement = {p : ℝ × ℝ | p.2 = p.1 ^ 2 → p.1 = 0} := by rfl

/-- Membership characterization for `ConvexAnalysis.parabolicCuspComplement`. -/
@[simp, grind =]
theorem mem_parabolicCuspComplement_iff {p : ℝ × ℝ} :
    p ∈ parabolicCuspComplement ↔ (p.2 = p.1 ^ 2 → p.1 = 0) := Iff.rfl

/-- The origin `(0, 0)` belongs to the algebraic interior of `parabolicCuspComplement`. -/
theorem zero_mem_algebraicInterior_parabolicCuspComplement :
    (0 : ℝ × ℝ) ∈ algebraicInterior ℝ parabolicCuspComplement := by
  rw [mem_algebraicInterior_iff]
  intro v
  by_cases hv1 : v.1 = 0
  · refine ⟨1, zero_lt_one, fun t _ _ ↦ ?_⟩
    simp [hv1]
  · rcases le_or_gt v.2 0 with hv2 | hv2
    · refine ⟨1, zero_lt_one, fun t ht0 _ heq ↦ ?_⟩
      simp only [zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at heq ⊢
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp
      · exfalso
        have hpos : 0 < (t * v.1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ht_pos.ne' hv1)
        have hnonpos : t * v.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hv2
        linarith
    · have hv1_sq : 0 < v.1 ^ 2 := sq_pos_of_ne_zero hv1
      refine ⟨v.2 / (2 * v.1 ^ 2), div_pos hv2 (by positivity), fun t ht0 ht heq ↦ ?_⟩
      simp only [zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at heq ⊢
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp
      · exfalso
        have hmul : t * v.1 ^ 2 ≤ v.2 / 2 := by
          have h := mul_le_mul_of_nonneg_right ht hv1_sq.le
          have hrhs : v.2 / (2 * v.1 ^ 2) * v.1 ^ 2 = v.2 / 2 := by
            field_simp [hv1_sq.ne']
          rwa [hrhs] at h
        nlinarith

/-- The origin `(0, 0)` does not belong to the topological interior of `parabolicCuspComplement`. -/
theorem zero_notMem_interior_parabolicCuspComplement :
    (0 : ℝ × ℝ) ∉ interior parabolicCuspComplement := by
  intro h0
  have h0' : ((0 : ℝ), (0 : ℝ)) ∈ interior parabolicCuspComplement := h0
  have hcont : Continuous (fun u : ℝ ↦ ((u, u ^ 2) : ℝ × ℝ)) :=
    continuous_id.prodMk (continuous_pow 2)
  have hnhds : (fun u : ℝ ↦ ((u, u ^ 2) : ℝ × ℝ)) ⁻¹' interior parabolicCuspComplement ∈
      𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds h0')
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hhalf_pos : 0 < ε / 2 := half_pos hε
  have hmem : ((ε / 2, (ε / 2) ^ 2) : ℝ × ℝ) ∈ parabolicCuspComplement := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hhalf_pos]
    linarith
  exact hhalf_pos.ne' (mem_parabolicCuspComplement_iff.mp hmem rfl)

/-- Strict inclusion `interior s ⊂ algebraicInterior ℝ s` witnessed by `parabolicCuspComplement` on
`ℝ × ℝ`. -/
theorem interior_ssubset_algebraicInterior_parabolicCuspComplement :
    interior parabolicCuspComplement ⊂ algebraicInterior ℝ parabolicCuspComplement :=
  ssubset_of_subset_not_subset (interior_subset_algebraicInterior parabolicCuspComplement)
    fun hsub ↦ zero_notMem_interior_parabolicCuspComplement
      (hsub zero_mem_algebraicInterior_parabolicCuspComplement)

end ParabolicWitness

/-! ### Convex-analytic domains and subdifferential sum qualifications -/

section DomainsBasic

/-- The *effective domain* `dom(f) = {x : E | f x ≠ ⊤}` of an extended-real function
`f : E → EReal`. -/
def effDom {E : Type*} (f : E → EReal) : Set E := {x : E | f x ≠ ⊤}

/-- Definitional set-comprehension of `ConvexAnalysis.effDom`. -/
theorem effDom_def {E : Type*} (f : E → EReal) : effDom f = {x : E | f x ≠ ⊤} := by rfl

/-- Membership characterization for `ConvexAnalysis.effDom`. -/
@[simp, grind =]
theorem mem_effDom_iff {E : Type*} {f : E → EReal} {x : E} : x ∈ effDom f ↔ f x ≠ ⊤ := Iff.rfl

/-- Any real-valued function coerced into `EReal` has effective domain `Set.univ`. -/
@[simp]
theorem effDom_coe {E : Type*} (u : E → ℝ) : effDom (fun x ↦ (u x : EReal)) = univ :=
  eq_univ_of_forall fun x ↦ EReal.coe_ne_top (u x)

/-- The effective domain of the indicator functional `erealIndicator s` is `s`. -/
@[simp]
theorem effDom_erealIndicator {E : Type*} (s : Set E) : effDom (erealIndicator s) = s := by
  ext x; simp

/-- The effective domain of the identically zero extended-real functional is `Set.univ`. -/
@[simp]
theorem effDom_zero {E : Type*} : effDom (0 : E → EReal) = univ :=
  eq_univ_of_forall fun _ ↦ EReal.zero_ne_top

/-- The effective domain of the constant `⊤` functional is empty. -/
@[simp]
theorem effDom_top {E : Type*} : effDom (fun _ : E ↦ (⊤ : EReal)) = ∅ := by
  ext x; simp

/-- If `f : E → EReal` has a convex real epigraph, its effective domain `effDom f` is convex. -/
theorem convex_effDom {E : Type*} [AddCommMonoid E] [SMul ℝ E] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) : Convex ℝ (effDom f) :=
  convex_setOf_ne_top hf

/-- Every proper extended-real function has nonempty effective domain. -/
theorem IsProper.effDom_nonempty {E : Type*} {f : E → EReal} (hf : IsProper f) :
    (effDom f).Nonempty :=
  hf.exists_ne_top

/-- The *subdifferential domain* `dom(∂_B f) = {x : E | (subdifferential B f x).Nonempty}` of
`f : E → EReal` with respect to a real bilinear pairing `B`. -/
def subdiffDom {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) : Set E :=
  {x : E | (subdifferential B f x).Nonempty}

/-- Definitional set-comprehension of `ConvexAnalysis.subdiffDom`. -/
theorem subdiffDom_def {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) :
    subdiffDom B f = {x : E | (subdifferential B f x).Nonempty} := by rfl

/-- Membership characterization for `ConvexAnalysis.subdiffDom`. -/
@[simp, grind =]
theorem mem_subdiffDom_iff {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F]
    [Module ℝ F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → EReal} {x : E} :
    x ∈ subdiffDom B f ↔ (subdifferential B f x).Nonempty := Iff.rfl

/-- Every point at which `f` has a subgradient lies in the effective domain of `f`. -/
theorem subdiffDom_subset_effDom {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F]
    [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) :
    subdiffDom B f ⊆ effDom f :=
  fun _ ⟨_, hy⟩ ↦ ne_top_of_mem_subdifferential B hy

/-- Characterization of global emptiness of `subdiffDom B f`. -/
theorem subdiffDom_eq_empty_iff {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F]
    [Module ℝ F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → EReal} :
    subdiffDom B f = ∅ ↔ ∀ x : E, subdifferential B f x = ∅ := by
  simp [Set.eq_empty_iff_forall_notMem, Set.not_nonempty_iff_eq_empty]

/-- The *continuity domain* `cont(f)` of `f : E → EReal` on a topological space `E`, consisting of
all points `x : E` at which `f x` is finite (`≠ ⊥` and `≠ ⊤`) and `f` is continuous at `x`. -/
def contDom {E : Type*} [TopologicalSpace E] (f : E → EReal) : Set E :=
  {x : E | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ContinuousAt f x}

/-- Definitional set-comprehension of `ConvexAnalysis.contDom`. -/
theorem contDom_def {E : Type*} [TopologicalSpace E] (f : E → EReal) :
    contDom f = {x : E | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ContinuousAt f x} := by rfl

/-- Membership characterization for `ConvexAnalysis.contDom`. -/
@[simp, grind =]
theorem mem_contDom_iff {E : Type*} [TopologicalSpace E] {f : E → EReal} {x : E} :
    x ∈ contDom f ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ContinuousAt f x := Iff.rfl

/-- Every point of `contDom f` lies in `effDom f`. -/
theorem contDom_subset_effDom {E : Type*} [TopologicalSpace E] (f : E → EReal) :
    contDom f ⊆ effDom f :=
  fun _ hx ↦ hx.2.1

/-- For a real-valued function `u : E → ℝ` coerced into `EReal`, `contDom` is precisely the set of
continuity points of `u`. -/
theorem contDom_coe_eq_setOf_continuousAt {E : Type*} [TopologicalSpace E] (u : E → ℝ) :
    contDom (fun x ↦ (u x : EReal)) = {x : E | ContinuousAt u x} := by
  ext x
  simp only [mem_contDom_iff, ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top,
    true_and, mem_ofPred_eq]
  exact EReal.isEmbedding_coe.continuousAt_iff.symm

/-- On any topological space, `contDom f` is contained in the topological interior of `effDom f`. -/
theorem contDom_subset_interior_effDom {E : Type*} [TopologicalSpace E] (f : E → EReal) :
    contDom f ⊆ interior (effDom f) := by
  intro x ⟨_, hfx_top, hf_cont⟩
  rw [mem_interior_iff_mem_nhds]
  have hopen : Iio (⊤ : EReal) ∈ 𝓝 (f x) := isOpen_Iio.mem_nhds (lt_top_iff_ne_top.mpr hfx_top)
  have hpre : f ⁻¹' Iio (⊤ : EReal) = effDom f := by
    ext z; simp [lt_top_iff_ne_top]
  exact hpre ▸ hf_cont.preimage_mem_nhds hopen

end DomainsBasic

section MoreauRockafellarQualification

/-- When `(contDom f ∩ effDom g).Nonempty`, `0` belongs to the topological interior of
`effDom f - effDom g`. -/
theorem zero_mem_interior_sub_of_contDom_inter_effDom_nonempty {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [ContinuousAdd E] {f g : E → EReal}
    (h : (contDom f ∩ effDom g).Nonempty) :
    (0 : E) ∈ interior (effDom f - effDom g) := by
  obtain ⟨x₀, hx₀f, hx₀g⟩ := h
  have hnhds_x₀ : effDom f ∈ 𝓝 x₀ :=
    mem_interior_iff_mem_nhds.mp (contDom_subset_interior_effDom f hx₀f)
  have hcont : Continuous (fun z : E ↦ x₀ + z) := continuous_const.add continuous_id
  have hnhds_0 : (fun z : E ↦ x₀ + z) ⁻¹' effDom f ∈ 𝓝 (0 : E) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hnhds_x₀)
  rw [mem_interior_iff_mem_nhds]
  refine mem_of_superset hnhds_0 fun z hz ↦ ?_
  have hmem : (x₀ + z) - x₀ ∈ effDom f - effDom g := Set.sub_mem_sub hz hx₀g
  simpa using hmem

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- **Moreau–Rockafellar implies Rockafellar–Robinson**: on any real topological vector space `E`,
if `(contDom f ∩ effDom g).Nonempty`, then `(0 : E) ∈ algebraicInterior ℝ (effDom f - effDom g)`. -/
theorem zero_mem_algebraicInterior_sub_of_contDom_inter_effDom_nonempty {f g : E → EReal}
    (h : (contDom f ∩ effDom g).Nonempty) :
    (0 : E) ∈ algebraicInterior ℝ (effDom f - effDom g) :=
  interior_subset_algebraicInterior _ (zero_mem_interior_sub_of_contDom_inter_effDom_nonempty h)

/-- **Moreau–Rockafellar subdifferential sum rule under `(contDom f ∩ effDom g).Nonempty`** on any
real topological vector space `E` (requiring neither completeness of `E` nor lower semicontinuity
of `f` or `g`): if `f, g : E → EReal` have convex real epigraphs and never take `⊥`, then
`∂(f + g)(x) = ∂f(x) + ∂g(x)` at every `x : E`. -/
theorem subdifferential_add_eq_of_contDom_inter_effDom_nonempty {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ z, g z ≠ ⊥)
    (hqual : (contDom f ∩ effDom g).Nonempty) (x : E) :
    subdifferential (topDualPairing ℝ E).flip (f + g) x =
      subdifferential (topDualPairing ℝ E).flip f x +
        subdifferential (topDualPairing ℝ E).flip g x := by
  obtain ⟨x₀, ⟨hfx₀_bot, hfx₀_top, hf_cont⟩, hgx₀⟩ := hqual
  let M : ℝ := (f x₀).toReal + 1
  have hlt : f x₀ < (M : EReal) := by
    rw [← EReal.coe_toReal hfx₀_top hfx₀_bot, EReal.coe_lt_coe_iff]
    exact lt_add_one _
  have hM : ∀ᶠ w in 𝓝 x₀, f w ≤ (M : EReal) :=
    (hf_cont.eventually (isOpen_Iio.mem_nhds hlt)).mono fun _ hw ↦ hw.le
  have hgf := subdifferential_add_eq (f := g) (g := f) hg hf hg_bot hf_bot
    ⟨x₀, hgx₀, hfx₀_top, M, hM⟩ x
  rwa [add_comm g f, add_comm (subdifferential (topDualPairing ℝ E).flip g x)] at hgf

end MoreauRockafellarQualification

/-! ### Singleton-indicator sum breakdown and discontinuous linear functionals -/

section IndicatorAndDiscontinuousLinear

/-- On any real dual pair `(E, F, B)`, the subdifferential of the singleton indicator
`erealIndicator {x}` at `x` is all of `F`. -/
@[simp]
theorem subdifferential_erealIndicator_singleton_self {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (x : E) :
    subdifferential B (erealIndicator {x}) x = univ := by
  ext y
  simp only [mem_subdifferential_iff, erealIndicator_of_mem (mem_singleton x), ne_eq,
    EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add, true_and, mem_univ,
    iff_true]
  intro x'
  by_cases hx' : x' = x
  · subst hx'; simp
  · rw [erealIndicator_of_notMem (by simpa using hx')]; exact le_top

/-- Adding the singleton indicator `erealIndicator {x}` to any functional `f : E → EReal` that
never takes `⊥` and is finite at `x` yields `∂_B(f + ι_{x})(x) = Set.univ`. -/
theorem subdifferential_add_erealIndicator_singleton_self {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {x : E}
    (hf_bot : ∀ z, f z ≠ ⊥) (hf_top : f x ≠ ⊤) :
    subdifferential B (f + erealIndicator {x}) x = univ := by
  ext y
  simp only [mem_subdifferential_iff, Pi.add_apply, erealIndicator_of_mem (mem_singleton x),
    add_zero, mem_univ, iff_true]
  refine ⟨hf_bot x, hf_top, fun x' ↦ ?_⟩
  by_cases hx' : x' = x
  · subst hx'; simp
  · rw [erealIndicator_of_notMem (by simpa using hx'), EReal.add_top_of_ne_bot (hf_bot x')]
    exact le_top

/-- Coerced real-function specialization of `subdifferential_add_erealIndicator_singleton_self`. -/
theorem subdifferential_coe_add_erealIndicator_singleton_self {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (u : E → ℝ) (x : E) :
    subdifferential B ((fun z ↦ (u z : EReal)) + erealIndicator {x}) x = univ :=
  subdifferential_add_erealIndicator_singleton_self B (fun z ↦ EReal.coe_ne_bot (u z))
    (EReal.coe_ne_top (u x))

/-- Whenever `f` never takes `⊥`, is finite at `x`, and has empty subdifferential `∂_B f(x) = ∅`,
the subdifferential sum rule fails against `erealIndicator {x}` at `x`. -/
theorem subdifferential_add_erealIndicator_singleton_ne {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {x : E}
    (hf_bot : ∀ z, f z ≠ ⊥) (hf_top : f x ≠ ⊤) (hempty : subdifferential B f x = ∅) :
    subdifferential B (f + erealIndicator {x}) x ≠
      subdifferential B f x + subdifferential B (erealIndicator {x}) x := by
  rw [subdifferential_add_erealIndicator_singleton_self B hf_bot hf_top, hempty, empty_add]
  exact univ_nonempty.ne_empty

/-- Coerced real-function specialization of `subdifferential_add_erealIndicator_singleton_ne`. -/
theorem subdifferential_coe_add_erealIndicator_singleton_ne {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {u : E → ℝ} {x : E}
    (hempty : subdifferential B (fun z ↦ (u z : EReal)) x = ∅) :
    subdifferential B ((fun z ↦ (u z : EReal)) + erealIndicator {x}) x ≠
      subdifferential B (fun z ↦ (u z : EReal)) x +
        subdifferential B (erealIndicator {x}) x :=
  subdifferential_add_erealIndicator_singleton_ne B (fun z ↦ EReal.coe_ne_bot (u z))
    (EReal.coe_ne_top (u x)) hempty

/-- Any discontinuous linear functional `φ : E →ₗ[ℝ] ℝ` has empty continuous subdifferential at
every point `x : E`. -/
theorem subdifferential_linearMap_eq_empty_of_not_continuous {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {φ : E →ₗ[ℝ] ℝ} (hφ : ¬ Continuous φ) (x : E) :
    subdifferential (topDualPairing ℝ E).flip (fun z ↦ (φ z : EReal)) x = ∅ := by
  refine eq_empty_of_forall_notMem fun ℓ hℓ ↦ hφ ?_
  rw [mem_subdifferential_coe_iff] at hℓ
  have heq : (φ : E → ℝ) = ℓ := funext fun v ↦ by
    have h₁ := hℓ (x + v)
    have h₂ := hℓ (x - v)
    simp only [LinearMap.flip_apply, topDualPairing_apply, add_sub_cancel_left, sub_sub_cancel_left,
      map_add, map_sub, map_neg, LinearMap.neg_apply] at h₁ h₂
    linarith
  exact heq ▸ ℓ.continuous

/-- The subdifferential domain of a discontinuous linear functional `φ : E →ₗ[ℝ] ℝ` is empty. -/
theorem subdiffDom_linearMap_eq_empty_of_not_continuous {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {φ : E →ₗ[ℝ] ℝ} (hφ : ¬ Continuous φ) :
    subdiffDom (topDualPairing ℝ E).flip (fun z ↦ (φ z : EReal)) = ∅ :=
  subdiffDom_eq_empty_iff.mpr (subdifferential_linearMap_eq_empty_of_not_continuous hφ)

/-- For any discontinuous linear functional `φ : E →ₗ[ℝ] ℝ`, `subdiffDom` fails to be dense in `E`
(showing lower semicontinuity is indispensable in the Brøndsted–Rockafellar theorem). -/
theorem not_dense_subdiffDom_linearMap_of_not_continuous {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {φ : E →ₗ[ℝ] ℝ} (hφ : ¬ Continuous φ) :
    ¬ Dense (subdiffDom (topDualPairing ℝ E).flip (fun z ↦ (φ z : EReal))) := by
  rw [subdiffDom_linearMap_eq_empty_of_not_continuous hφ]
  intro hd
  have hmem : (0 : E) ∈ closure (∅ : Set E) := hd 0
  simp at hmem

end IndicatorAndDiscontinuousLinear

/-! ### Monotone and maximally monotone set-valued operators on real dual pairs -/

section DualMonotone

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A set-valued operator `T : E → Set F` on a real dual pair `(E, F, B)` is *`B`-monotone* if
`0 ≤ B (x₂ - x₁) (y₂ - y₁)` whenever `y₁ ∈ T x₁` and `y₂ ∈ T x₂`. -/
def IsDualMonotone (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (T : E → Set F) : Prop :=
  ∀ ⦃x₁ x₂ : E⦄ ⦃y₁ y₂ : F⦄, y₁ ∈ T x₁ → y₂ ∈ T x₂ → 0 ≤ B (x₂ - x₁) (y₂ - y₁)

/-- Definitional unfolding of `ConvexAnalysis.IsDualMonotone`. -/
theorem isDualMonotone_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (T : E → Set F) :
    IsDualMonotone B T ↔
      ∀ ⦃x₁ x₂ : E⦄ ⦃y₁ y₂ : F⦄, y₁ ∈ T x₁ → y₂ ∈ T x₂ → 0 ≤ B (x₂ - x₁) (y₂ - y₁) := Iff.rfl

/-- Unfolding characterization of `ConvexAnalysis.IsDualMonotone`. -/
@[simp, grind =]
theorem isDualMonotone_iff {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {T : E → Set F} :
    IsDualMonotone B T ↔
      ∀ ⦃x₁ x₂ : E⦄ ⦃y₁ y₂ : F⦄, y₁ ∈ T x₁ → y₂ ∈ T x₂ → 0 ≤ B (x₂ - x₁) (y₂ - y₁) := Iff.rfl

/-- A set-valued operator `T : E → Set F` on a real dual pair `(E, F, B)` is *maximally
`B`-monotone* if it is `B`-monotone and every pair `(x, y) : E × F` monotonically related to the
graph of `T` satisfies `y ∈ T x`. -/
def IsMaximalDualMonotone (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (T : E → Set F) : Prop :=
  IsDualMonotone B T ∧
    ∀ ⦃x : E⦄ ⦃y : F⦄, (∀ ⦃x' : E⦄ ⦃y' : F⦄, y' ∈ T x' → 0 ≤ B (x - x') (y - y')) → y ∈ T x

/-- Definitional unfolding of `ConvexAnalysis.IsMaximalDualMonotone`. -/
theorem isMaximalDualMonotone_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (T : E → Set F) :
    IsMaximalDualMonotone B T ↔ IsDualMonotone B T ∧
      ∀ ⦃x : E⦄ ⦃y : F⦄, (∀ ⦃x' : E⦄ ⦃y' : F⦄, y' ∈ T x' → 0 ≤ B (x - x') (y - y')) → y ∈ T x :=
  Iff.rfl

/-- Unfolding characterization of `ConvexAnalysis.IsMaximalDualMonotone`. -/
@[grind =]
theorem isMaximalDualMonotone_iff {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {T : E → Set F} :
    IsMaximalDualMonotone B T ↔ IsDualMonotone B T ∧
      ∀ ⦃x : E⦄ ⦃y : F⦄, (∀ ⦃x' : E⦄ ⦃y' : F⦄, y' ∈ T x' → 0 ≤ B (x - x') (y - y')) → y ∈ T x :=
  Iff.rfl

/-- Every maximally `B`-monotone operator is `B`-monotone. -/
theorem IsMaximalDualMonotone.isDualMonotone {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {T : E → Set F}
    (hT : IsMaximalDualMonotone B T) : IsDualMonotone B T := hT.1

/-- Maximality criterion for `ConvexAnalysis.IsMaximalDualMonotone`. -/
theorem IsMaximalDualMonotone.mem_of_monotone {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {T : E → Set F}
    (hT : IsMaximalDualMonotone B T) {x : E} {y : F}
    (h : ∀ ⦃x' : E⦄ ⦃y' : F⦄, y' ∈ T x' → 0 ≤ B (x - x') (y - y')) : y ∈ T x :=
  hT.2 h

/-- On any real dual pair `(E, F, B)`, the subdifferential `subdifferential B f` of every
extended-real function `f : E → EReal` is `B`-monotone. -/
theorem isDualMonotone_subdifferential (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) :
    IsDualMonotone B (subdifferential B f) := fun _ _ _ _ hy₁ hy₂ ↦ by
  rw [map_sub]
  exact sub_nonneg.mpr (apply_le_apply_of_mem_subdifferential B hy₁ hy₂)

/-- Graph-extension characterization of maximal `B`-monotonicity: `T` is maximally `B`-monotone if
and only if `T` is `B`-monotone and admits no proper `B`-monotone graph extension. -/
theorem isMaximalDualMonotone_iff_forall_subset (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (T : E → Set F) :
    IsMaximalDualMonotone B T ↔
      IsDualMonotone B T ∧ ∀ S : E → Set F, IsDualMonotone B S → (∀ z, T z ⊆ S z) → S = T := by
  refine ⟨fun ⟨hmono, hmax⟩ ↦ ⟨hmono, fun S hS hsub ↦ funext fun x ↦
    Subset.antisymm (fun y hy ↦ hmax fun x' y' hy' ↦ hS (hsub x' hy') hy) (hsub x)⟩, ?_⟩
  rintro ⟨hmono, hext⟩
  refine ⟨hmono, fun {x y} hrel ↦ ?_⟩
  let S : E → Set F := fun z ↦ T z ∪ {w : F | z = x ∧ w = y}
  have hS_mono : IsDualMonotone B S := by
    rintro z₁ z₂ w₁ w₂ (hw₁ | ⟨rfl, rfl⟩) (hw₂ | ⟨rfl, rfl⟩)
    · exact hmono hw₁ hw₂
    · exact hrel hw₁
    · have h := hrel hw₂
      have hsym : B (z₂ - z₁) (w₂ - w₁) = B (z₁ - z₂) (w₁ - w₂) := by
        rw [← neg_sub z₁ z₂, ← neg_sub w₁ w₂, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
      rwa [hsym]
    · simp
  have hST : S = T := hext S hS_mono fun _ ↦ subset_union_left
  have hyS : y ∈ S x := Or.inr ⟨rfl, rfl⟩
  exact hST ▸ hyS

/-- No everywhere-empty set-valued operator `T : E → Set F` is maximally `B`-monotone. -/
theorem not_isMaximalDualMonotone_of_forall_eq_empty (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {T : E → Set F}
    (hT : ∀ x, T x = ∅) : ¬ IsMaximalDualMonotone B T := by
  intro hmax
  have h0 : (0 : F) ∈ T 0 := hmax.mem_of_monotone fun x' _ hy' ↦ by simp [hT x'] at hy'
  simp [hT 0] at h0

/-- Whenever `subdiffDom B f = ∅`, the subdifferential `subdifferential B f` is not maximally
`B`-monotone. -/
theorem not_isMaximalDualMonotone_subdifferential_of_subdiffDom_eq_empty
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} (hdom : subdiffDom B f = ∅) :
    ¬ IsMaximalDualMonotone B (subdifferential B f) :=
  not_isMaximalDualMonotone_of_forall_eq_empty B (subdiffDom_eq_empty_iff.mp hdom)

/-- Transfer of `IsDualMonotone` across a linear equivalence `e : F₁ ≃ₗ[ℝ] F₂` intertwining two
dual pairings with `E`. -/
theorem isDualMonotone_image_iff {F₁ F₂ : Type*} [AddCommGroup F₁] [Module ℝ F₁]
    [AddCommGroup F₂] [Module ℝ F₂] (B₁ : E →ₗ[ℝ] F₁ →ₗ[ℝ] ℝ) (B₂ : E →ₗ[ℝ] F₂ →ₗ[ℝ] ℝ)
    (e : F₁ ≃ₗ[ℝ] F₂) (hadj : ∀ x y, B₂ x (e y) = B₁ x y) (T : E → Set F₁) :
    IsDualMonotone B₂ (fun x ↦ e '' T x) ↔ IsDualMonotone B₁ T := by
  constructor
  · intro h x₁ x₂ y₁ y₂ hy₁ hy₂
    have hineq := h (mem_image_of_mem e hy₁) (mem_image_of_mem e hy₂)
    rwa [← map_sub, hadj] at hineq
  · rintro h x₁ x₂ _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
    rw [← map_sub, hadj]
    exact h hy₁ hy₂

/-- Transfer of `IsMaximalDualMonotone` across a linear equivalence `e : F₁ ≃ₗ[ℝ] F₂` intertwining
two dual pairings with `E`. -/
theorem isMaximalDualMonotone_image_iff {F₁ F₂ : Type*} [AddCommGroup F₁] [Module ℝ F₁]
    [AddCommGroup F₂] [Module ℝ F₂] (B₁ : E →ₗ[ℝ] F₁ →ₗ[ℝ] ℝ) (B₂ : E →ₗ[ℝ] F₂ →ₗ[ℝ] ℝ)
    (e : F₁ ≃ₗ[ℝ] F₂) (hadj : ∀ x y, B₂ x (e y) = B₁ x y) (T : E → Set F₁) :
    IsMaximalDualMonotone B₂ (fun x ↦ e '' T x) ↔ IsMaximalDualMonotone B₁ T := by
  rw [isMaximalDualMonotone_iff, isMaximalDualMonotone_iff,
    isDualMonotone_image_iff B₁ B₂ e hadj T]
  refine and_congr_right fun _ ↦ ⟨fun hmax x y hrel ↦ ?_, fun hmax x y hrel ↦ ?_⟩
  · obtain ⟨w, hw, hwe⟩ := hmax (x := x) (y := e y) (by
      rintro x' _ ⟨y', hy', rfl⟩
      rw [← map_sub, hadj]; exact hrel hy')
    exact e.injective hwe ▸ hw
  · refine ⟨e.symm y, hmax fun x' y' hy' ↦ ?_, e.apply_symm_apply y⟩
    have hineq := hrel (mem_image_of_mem e hy')
    rwa [← e.apply_symm_apply y, ← map_sub, hadj] at hineq

end DualMonotone

section InnerProductMonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equivalence between dual-pair monotonicity for `innerₗ H` and `MonotoneOperator.IsSetMonotone`
on any real inner product space `H`. -/
theorem isDualMonotone_innerₗ_iff {T : H → Set H} :
    IsDualMonotone (innerₗ H) T ↔ MonotoneOperator.IsSetMonotone T := by
  simp only [isDualMonotone_iff, MonotoneOperator.isSetMonotone_iff, innerₗ_apply_apply]
  exact ⟨fun h _ _ _ _ hu hv ↦ h hv hu, fun h _ _ _ _ hy₁ hy₂ ↦ h hy₂ hy₁⟩

/-- Equivalence between maximal dual-pair monotonicity for `innerₗ H` and
`MonotoneOperator.IsMaximalMonotone` on any real inner product space `H`. -/
theorem isMaximalDualMonotone_innerₗ_iff {T : H → Set H} :
    IsMaximalDualMonotone (innerₗ H) T ↔ MonotoneOperator.IsMaximalMonotone T := by
  simp only [isMaximalDualMonotone_iff, MonotoneOperator.isMaximalMonotone_iff,
    isDualMonotone_innerₗ_iff, innerₗ_apply_apply]

end InnerProductMonotone

end ConvexAnalysis

namespace Convex

/-- The algebraic interior of a convex set over `ℝ` is convex. -/
theorem algebraicInterior {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) : Convex ℝ (ConvexAnalysis.algebraicInterior ℝ s) := by
  intro x hx y hy a b ha hb hab v
  obtain ⟨δ₁, hδ₁, hx₁⟩ := hx v
  obtain ⟨δ₂, hδ₂, hy₂⟩ := hy v
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht0 ht ↦ ?_⟩
  have hmem := hs (hx₁ t ht0 (ht.trans (min_le_left _ _)))
    (hy₂ t ht0 (ht.trans (min_le_right _ _))) ha hb hab
  have hlin : a • (x + t • v) + b • (y + t • v) = (a • x + b • y) + t • v := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  rwa [hlin] at hmem

end Convex

end

module

public import PaperLib.Geometry.Metric.CATNegOne

import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Flat $\mathrm{CAT}(0)$ Spaces and Lurie's Hilbert Space Embedding Theorem

This module develops the theory of flat $\mathrm{CAT}(0)$ spaces — geodesic spaces whose geodesic
triangles satisfy exact Euclidean comparison equalities — and proves Lurie's embedding theorem
(J. Lurie, *Notes on the Theory of Hadamard Spaces*, Theorem 7.2): every nonempty flat complete
$\mathrm{CAT}(0)$ metric space embeds isometrically as a nonempty closed convex subset of a real
Hilbert space.

## Main declarations

- `Metric.IsFlatCATZeroSpace`: typeclass extending `TauCeti.IsCATZeroSpace` by exact Euclidean
  squared-distance equality along every constant-speed minimizing geodesic segment.
- `Metric.isFlatCATZeroSpace_def`, `Metric.isFlatCATZeroSpace_iff`,
  `Metric.isFlatCATZeroSpace_iff_midpoint`: definitional and Bruhat–Tits midpoint characterizations
  of flat $\mathrm{CAT}(0)$ pseudometric spaces.
- `Metric.IsFlatCATZeroSpace.toIsCBBZeroSpace`,
  `Metric.IsFlatCATZeroSpace.dist_sq_catZeroGeodesic_eq`,
  `Metric.IsFlatCATZeroSpace.of_isometry`, `Metric.IsFlatCATZeroSpace.of_normedAddTorsor`,
  `Metric.instIsFlatCATZeroSpace`: structural properties, isometry pullback, and Euclidean models.
- `Metric.exists_isometry_closed_convex_hilbertSpace`: Lurie's embedding theorem showing every
  nonempty flat complete $\mathrm{CAT}(0)$ metric space is isometric to a nonempty closed convex
  subset of a real Hilbert space.
- `Metric.instIsFlatCATZeroSpaceIcc`, `Metric.instIsFlatCATZeroSpaceReal`,
  `Metric.instIsFlatCATZeroSpaceIccZeroOne`,
  `Metric.not_isFlatCATZeroSpace_hyperboloidSpace_fin_two`: closed intervals $[a, b]$, positive
  witnesses ($\mathbb{R}$ and $[0, 1]$), and a negative $\mathrm{CAT}(0)$ witness
  (`HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`).
-/

public section
open PaperLib.Geometry.Hyperbolic

open Set
open scoped InnerProductSpace

namespace Metric

/-! ### Flat $\mathrm{CAT}(0)$ spaces -/

/-- A *flat $\mathrm{CAT}(0)$ space* is a $\mathrm{CAT}(0)$ pseudometric space in which the
Euclidean quadratic comparison along every constant-speed minimizing geodesic segment holds with
equality:
$d(z, \gamma(t))^2 = (1 - t)\, d(z, x)^2 + t\, d(z, y)^2 - t(1 - t)\, d(x, y)^2$. -/
class IsFlatCATZeroSpace (X : Type*) [PseudoMetricSpace X] : Prop extends
    TauCeti.IsCATZeroSpace X where
  /-- Exact Euclidean squared-distance identity along every constant-speed minimizing geodesic
  segment. -/
  dist_sq_eq_of_isGeodesicSegment {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (z : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist z (γ t) ^ 2 =
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- Definitional unfolding of `Metric.IsFlatCATZeroSpace` over a `TauCeti.IsCATZeroSpace`. -/
theorem isFlatCATZeroSpace_def [TauCeti.IsCATZeroSpace X] :
    IsFlatCATZeroSpace X =
      (∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y → ∀ (z : X) ⦃t : ℝ⦄,
        t ∈ Icc (0 : ℝ) 1 →
          dist z (γ t) ^ 2 =
            (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2) :=
  propext ⟨fun h _ _ _ hγ z _ ht ↦ h.dist_sq_eq_of_isGeodesicSegment hγ z ht,
    fun h ↦ { dist_sq_eq_of_isGeodesicSegment := fun {_ _ _} hγ z {_} ht ↦ h hγ z ht }⟩

/-- Segment characterization of `Metric.IsFlatCATZeroSpace` for a $\mathrm{CAT}(0)$ pseudometric
space. -/
theorem isFlatCATZeroSpace_iff [TauCeti.IsCATZeroSpace X] :
    IsFlatCATZeroSpace X ↔
      ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y → ∀ (z : X) ⦃t : ℝ⦄,
        t ∈ Icc (0 : ℝ) 1 →
          dist z (γ t) ^ 2 =
            (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  ⟨fun h _ _ _ hγ z _ ht ↦ h.dist_sq_eq_of_isGeodesicSegment hγ z ht,
    fun h ↦ { dist_sq_eq_of_isGeodesicSegment := fun {_ _ _} hγ z {_} ht ↦ h hγ z ht }⟩

/-- Every flat $\mathrm{CAT}(0)$ pseudometric space is a $\mathrm{CBB}(0)$ space. -/
theorem IsFlatCATZeroSpace.toIsCBBZeroSpace [IsFlatCATZeroSpace X] : TauCeti.IsCBBZeroSpace X where
  toIsGeodesicSpace := inferInstance
  le_dist_sq_of_dist_eq_half {x y m} hx hy z := by
    obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x m
    obtain ⟨γ₂, hγ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment m y
    let γ : ℝ → X := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
    have hγ : TauCeti.IsGeodesicSegment γ x y := by
      refine TauCeti.isGeodesicSegment_of_dist_le ?_ ?_ fun s hs t ht hst ↦ ?_
      · dsimp only [γ]
        have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
        simp only [h0, ite_true, mul_zero, hγ₁.source]
      · dsimp only [γ]
        have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
        simp only [h1, ite_false]
        norm_num [hγ₂.target]
      · by_cases ht_half : t ≤ 1 / 2
        · have hs_half : s ≤ 1 / 2 := hst.trans ht_half
          dsimp only [γ]
          simp only [hs_half, ht_half, ite_true]
          rw [hγ₁.dist_eq (2 * s) ⟨by linarith [hs.1], by linarith⟩
            (2 * t) ⟨by linarith [ht.1], by linarith⟩, hx, abs_of_nonpos (by linarith)]
          ring_nf
          exact le_rfl
        · push Not at ht_half
          by_cases hs_half : s ≤ 1 / 2
          · dsimp only [γ]
            have hnt : ¬ (t ≤ 1 / 2) := not_le.2 ht_half
            simp only [hs_half, hnt, ite_true, ite_false]
            have h1 : dist (γ₁ (2 * s)) m = (1 - 2 * s) * (dist x y / 2) := by
              simpa only [hx] using
                hγ₁.dist_apply_target (t := 2 * s) ⟨by linarith [hs.1], by linarith⟩
            have h2 : dist m (γ₂ (2 * t - 1)) = (2 * t - 1) * (dist x y / 2) := by
              simpa only [hy] using
                hγ₂.dist_source_apply (t := 2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
            calc dist (γ₁ (2 * s)) (γ₂ (2 * t - 1))
                ≤ dist (γ₁ (2 * s)) m + dist m (γ₂ (2 * t - 1)) := dist_triangle _ _ _
              _ = (t - s) * dist x y := by rw [h1, h2]; ring
          · dsimp only [γ]
            have hnt : ¬ (t ≤ 1 / 2) := not_le.2 ht_half
            simp only [hs_half, hnt, ite_false]
            push Not at hs_half
            rw [hγ₂.dist_eq (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
              (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩, hy, abs_of_nonpos (by linarith)]
            ring_nf
            exact le_rfl
    have hmid : γ (1 / 2) = m := by
      dsimp only [γ]
      simp only [le_rfl, ite_true]
      norm_num [hγ₁.target]
    have heq := IsFlatCATZeroSpace.dist_sq_eq_of_isGeodesicSegment hγ z (t := 1 / 2)
      ⟨by norm_num, by norm_num⟩
    rw [hmid] at heq
    linarith

/-- A geodesic pseudometric space is flat $\mathrm{CAT}(0)$ if and only if every metric midpoint
$m$ of $x, y \in X$ satisfies Apollonius's midpoint identity
$d(z, m)^2 = (d(z, x)^2 + d(z, y)^2) / 2 - d(x, y)^2 / 4$ for all $z \in X$. -/
theorem isFlatCATZeroSpace_iff_midpoint [TauCeti.IsGeodesicSpace X] :
    IsFlatCATZeroSpace X ↔
      ∀ ⦃x y m : X⦄, dist x m = dist x y / 2 → dist m y = dist x y / 2 → ∀ z : X,
        dist z m ^ 2 = (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  constructor
  · intro hflat x y m hx hy z
    let _ : TauCeti.IsCBBZeroSpace X := hflat.toIsCBBZeroSpace
    exact le_antisymm (TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half hx hy z)
      (TauCeti.IsCBBZeroSpace.le_dist_sq_of_dist_eq_half hx hy z)
  · intro hmid
    have hcat : TauCeti.IsCATZeroSpace X :=
      { toIsGeodesicSpace := ‹_›
        dist_sq_le_of_dist_eq_half := fun hx hy z ↦ (hmid hx hy z).le }
    have hcbb : TauCeti.IsCBBZeroSpace X :=
      { toIsGeodesicSpace := ‹_›
        le_dist_sq_of_dist_eq_half := fun hx hy z ↦ (hmid hx hy z).ge }
    let _ : TauCeti.IsCATZeroSpace X := hcat
    let _ : TauCeti.IsCBBZeroSpace X := hcbb
    exact
      { toIsCATZeroSpace := hcat
        dist_sq_eq_of_isGeodesicSegment := fun {_ _ _} hγ z {_} ht ↦ hγ.dist_sq_eq z ht }

/-- A geodesic pseudometric space embedding isometrically into a flat $\mathrm{CAT}(0)$ space is
flat $\mathrm{CAT}(0)$. -/
theorem IsFlatCATZeroSpace.of_isometry {Y : Type*} [PseudoMetricSpace Y]
    [TauCeti.IsGeodesicSpace Y] [IsFlatCATZeroSpace X] {f : Y → X} (hf : Isometry f) :
    IsFlatCATZeroSpace Y where
  toIsCATZeroSpace := TauCeti.IsCATZeroSpace.of_isometry hf
  dist_sq_eq_of_isGeodesicSegment {γ x y} hγ z {t} ht := by
    have h := IsFlatCATZeroSpace.dist_sq_eq_of_isGeodesicSegment (hγ.comp_isometry hf) (f z) ht
    simpa only [Function.comp_apply, hf.dist_eq] using h

/-- A Euclidean affine space (a metric torsor over a real inner product space) is flat
$\mathrm{CAT}(0)$. -/
theorem IsFlatCATZeroSpace.of_normedAddTorsor {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] : IsFlatCATZeroSpace P := by
  let _ : TauCeti.IsCATZeroSpace P := TauCeti.IsCATZeroSpace.of_normedAddTorsor (V := V)
  let _ : TauCeti.IsCBBZeroSpace P := TauCeti.IsCBBZeroSpace.of_normedAddTorsor (V := V)
  exact { dist_sq_eq_of_isGeodesicSegment := fun {_ _ _} hγ z {_} ht ↦ hγ.dist_sq_eq z ht }

/-- Every real inner product space is a flat $\mathrm{CAT}(0)$ space. -/
instance instIsFlatCATZeroSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsFlatCATZeroSpace E :=
  IsFlatCATZeroSpace.of_normedAddTorsor (V := E)

/-- Every closed interval $[a, b] \subseteq \mathbb{R}$ is a flat $\mathrm{CAT}(0)$ space. -/
instance instIsFlatCATZeroSpaceIcc (a b : ℝ) : IsFlatCATZeroSpace (Icc a b) := by
  let _ : TauCeti.IsGeodesicSpace (Icc a b) :=
    { exists_isGeodesicSegment := fun x y ↦ by
        let γ : ℝ → Icc a b := fun t ↦
          ⟨AffineMap.lineMap (x : ℝ) (y : ℝ) (projIcc (0 : ℝ) 1 zero_le_one t : ℝ), by
            have ht := (projIcc (0 : ℝ) 1 zero_le_one t).2
            rw [AffineMap.lineMap_apply_ring']
            exact ⟨by nlinarith [x.2.1, y.2.1, ht.1, ht.2],
              by nlinarith [x.2.2, y.2.2, ht.1, ht.2]⟩⟩
        refine ⟨γ, ?_, ?_, fun s hs t ht ↦ ?_⟩
        · apply Subtype.ext
          dsimp only [γ]
          rw [projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one),
            AffineMap.lineMap_apply_zero]
        · apply Subtype.ext
          dsimp only [γ]
          rw [projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one),
            AffineMap.lineMap_apply_one]
        · change dist (γ s : ℝ) (γ t : ℝ) = |s - t| * dist (x : ℝ) (y : ℝ)
          dsimp only [γ]
          rw [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht,
            dist_lineMap_lineMap, Real.dist_eq] }
  exact IsFlatCATZeroSpace.of_isometry (f := ((↑) : Icc a b → ℝ)) isometry_subtype_coe

end PseudoMetricSpace

section MetricSpace

variable {X : Type*} [MetricSpace X] [IsFlatCATZeroSpace X]

/-- In a flat $\mathrm{CAT}(0)$ metric space, the canonical geodesic bicombing
`TauCeti.catZeroGeodesic` satisfies the exact Euclidean squared-distance identity on $[0, 1]$. -/
theorem IsFlatCATZeroSpace.dist_sq_catZeroGeodesic_eq (x y z : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist z (TauCeti.catZeroGeodesic x y t) ^ 2 =
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  IsFlatCATZeroSpace.dist_sq_eq_of_isGeodesicSegment
    (TauCeti.isGeodesicSegment_catZeroGeodesic x y) z ht

end MetricSpace

/-! ### Lurie's Hilbert Space Embedding Theorem -/

section LurieEmbedding

private noncomputable def flatKernel {X : Type*} [MetricSpace X] (x₀ : X) (x y : X) : ℝ :=
  (dist x x₀ ^ 2 + dist y x₀ ^ 2 - dist x y ^ 2) / 2

private lemma flatKernel_comm {X : Type*} [MetricSpace X] (x₀ x y : X) :
    flatKernel x₀ x y = flatKernel x₀ y x := by
  simp only [flatKernel, dist_comm x y]
  ring

private lemma flatKernel_self {X : Type*} [MetricSpace X] (x₀ x : X) :
    flatKernel x₀ x x = dist x x₀ ^ 2 := by
  simp only [flatKernel, dist_self]
  ring

private lemma flatKernel_zero_left {X : Type*} [MetricSpace X] (x₀ y : X) :
    flatKernel x₀ x₀ y = 0 := by
  simp only [flatKernel, dist_self, dist_comm x₀ y]
  ring

private lemma flatKernel_zero_right {X : Type*} [MetricSpace X] (x₀ x : X) :
    flatKernel x₀ x x₀ = 0 := by
  rw [flatKernel_comm, flatKernel_zero_left]

private lemma dist_sq_eq_flatKernel {X : Type*} [MetricSpace X] (x₀ x y : X) :
    dist x y ^ 2 = flatKernel x₀ x x + flatKernel x₀ y y - 2 * flatKernel x₀ x y := by
  simp only [flatKernel, dist_self]
  ring

private lemma flatKernel_catZeroGeodesic {X : Type*} [MetricSpace X] [IsFlatCATZeroSpace X]
    (x₀ x y z : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    flatKernel x₀ (TauCeti.catZeroGeodesic x y t) z =
      (1 - t) * flatKernel x₀ x z + t * flatKernel x₀ y z := by
  have hz := IsFlatCATZeroSpace.dist_sq_catZeroGeodesic_eq x y z ht
  have hx0 := IsFlatCATZeroSpace.dist_sq_catZeroGeodesic_eq x y x₀ ht
  simp only [flatKernel]
  rw [dist_comm (TauCeti.catZeroGeodesic x y t) x₀, dist_comm (TauCeti.catZeroGeodesic x y t) z,
    dist_comm x x₀, dist_comm y x₀, dist_comm x z, dist_comm y z]
  linarith

private lemma exists_flatKernel_barycenter {X : Type*} [MetricSpace X] [IsFlatCATZeroSpace X]
    (x₀ : X) :
    ∀ (s : Finset X) (p : X → ℝ), (∀ x ∈ s, 0 ≤ p x) → (∑ x ∈ s, p x = 1) →
      ∃ b : X, ∀ z : X, flatKernel x₀ b z = ∑ x ∈ s, p x * flatKernel x₀ x z := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro p _ hsum
    simp at hsum
  | @insert a t hat ih =>
    intro p hp hsum
    rw [Finset.sum_insert hat] at hsum
    have ha : 0 ≤ p a := hp a (Finset.mem_insert_self a t)
    have ht_nonneg : ∀ x ∈ t, 0 ≤ p x := fun x hx ↦ hp x (Finset.mem_insert_of_mem hx)
    set r : ℝ := ∑ x ∈ t, p x
    have hr_nonneg : 0 ≤ r := Finset.sum_nonneg ht_nonneg
    rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
    · have hpa : p a = 1 := by linarith
      have ht0 : ∀ x ∈ t, p x = 0 := (Finset.sum_eq_zero_iff_of_nonneg ht_nonneg).1 hr0.symm
      refine ⟨a, fun z ↦ ?_⟩
      rw [Finset.sum_insert hat, hpa, one_mul,
        Finset.sum_eq_zero fun x hx ↦ by rw [ht0 x hx, zero_mul], add_zero]
    · set q : X → ℝ := fun x ↦ p x / r
      have hq_nonneg : ∀ x ∈ t, 0 ≤ q x := fun x hx ↦ div_nonneg (ht_nonneg x hx) hr_pos.le
      have hq_sum : ∑ x ∈ t, q x = 1 := by
        simp only [q, ← Finset.sum_div]
        exact div_self hr_pos.ne'
      obtain ⟨b', hb'⟩ := ih q hq_nonneg hq_sum
      have hr_le : r ≤ 1 := by linarith
      refine ⟨TauCeti.catZeroGeodesic a b' r, fun z ↦ ?_⟩
      rw [flatKernel_catZeroGeodesic x₀ a b' z ⟨hr_pos.le, hr_le⟩, hb' z, Finset.sum_insert hat]
      have hpa : 1 - r = p a := by linarith
      rw [hpa, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [q]
      field_simp [hr_pos.ne']

private noncomputable def flatBilin {X : Type*} [MetricSpace X] (x₀ : X) (c₁ c₂ : X →₀ ℝ) : ℝ :=
  c₁.sum fun x a ↦ c₂.sum fun y b ↦ a * b * flatKernel x₀ x y

private lemma flatBilin_eq_sum {X : Type*} [MetricSpace X] (x₀ : X) (c₁ c₂ : X →₀ ℝ)
    {s₁ s₂ : Finset X} (h₁ : c₁.support ⊆ s₁) (h₂ : c₂.support ⊆ s₂) :
    flatBilin x₀ c₁ c₂ = ∑ x ∈ s₁, ∑ y ∈ s₂, c₁ x * c₂ y * flatKernel x₀ x y := by
  unfold flatBilin
  rw [Finsupp.sum_of_support_subset _ h₁ _ (fun x _ ↦ by
    simp [Finsupp.sum])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact Finsupp.sum_of_support_subset _ h₂ _ (fun y _ ↦ by ring)

private lemma flatBilin_comm {X : Type*} [MetricSpace X] (x₀ : X) (c₁ c₂ : X →₀ ℝ) :
    flatBilin x₀ c₁ c₂ = flatBilin x₀ c₂ c₁ := by
  rw [flatBilin_eq_sum x₀ c₁ c₂ Subset.rfl Subset.rfl,
    flatBilin_eq_sum x₀ c₂ c₁ Subset.rfl Subset.rfl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [flatKernel_comm]
  ring

private lemma flatBilin_add_left {X : Type*} [MetricSpace X] (x₀ : X) (c₁ c₂ c₃ : X →₀ ℝ) :
    flatBilin x₀ (c₁ + c₂) c₃ = flatBilin x₀ c₁ c₃ + flatBilin x₀ c₂ c₃ := by
  classical
  set s := c₁.support ∪ c₂.support
  have h12 : (c₁ + c₂).support ⊆ s := Finsupp.support_add
  rw [flatBilin_eq_sum x₀ (c₁ + c₂) c₃ h12 Subset.rfl,
    flatBilin_eq_sum x₀ c₁ c₃ Finset.subset_union_left Subset.rfl,
    flatBilin_eq_sum x₀ c₂ c₃ Finset.subset_union_right Subset.rfl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Finsupp.add_apply]
  ring

private lemma flatBilin_smul_left {X : Type*} [MetricSpace X] (x₀ : X) (r : ℝ)
    (c₁ c₂ : X →₀ ℝ) : flatBilin x₀ (r • c₁) c₂ = r * flatBilin x₀ c₁ c₂ := by
  rw [flatBilin_eq_sum x₀ (r • c₁) c₂ Finsupp.support_smul Subset.rfl,
    flatBilin_eq_sum x₀ c₁ c₂ Subset.rfl Subset.rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

private lemma flatBilin_single_single {X : Type*} [MetricSpace X] (x₀ x y : X) :
    flatBilin x₀ (Finsupp.single x (1 : ℝ)) (Finsupp.single y (1 : ℝ)) = flatKernel x₀ x y := by
  classical
  rw [flatBilin_eq_sum x₀ (Finsupp.single x 1) (Finsupp.single y 1)
    Finsupp.support_single_subset Finsupp.support_single_subset]
  simp

private lemma flatBilin_self_nonneg {X : Type*} [MetricSpace X] [IsFlatCATZeroSpace X]
    (x₀ : X) (c : X →₀ ℝ) : 0 ≤ flatBilin x₀ c c := by
  classical
  set s : Finset X := insert x₀ c.support
  have hc_sub : c.support ⊆ s := Finset.subset_insert x₀ c.support
  set wPos : X → ℝ := fun x ↦ max (c x) 0
  set wNeg : X → ℝ := fun x ↦ max (-c x) 0
  have hwPos_nn (x : X) : 0 ≤ wPos x := le_max_right _ _
  have hwNeg_nn (x : X) : 0 ≤ wNeg x := le_max_right _ _
  have hdiff (x : X) : c x = wPos x - wNeg x := by
    simp only [wPos, wNeg]
    rcases le_total 0 (c x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  set SPos : ℝ := ∑ x ∈ s, wPos x
  set SNeg : ℝ := ∑ x ∈ s, wNeg x
  set S : ℝ := max SPos SNeg
  have hSPos_nn : 0 ≤ SPos := Finset.sum_nonneg fun x _ ↦ hwPos_nn x
  have hSNeg_nn : 0 ≤ SNeg := Finset.sum_nonneg fun x _ ↦ hwNeg_nn x
  have hS_nn : 0 ≤ S := hSPos_nn.trans (le_max_left _ _)
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hSPos0 : SPos = 0 := le_antisymm ((le_max_left _ _).trans hS0.symm.le) hSPos_nn
    have hSNeg0 : SNeg = 0 := le_antisymm ((le_max_right _ _).trans hS0.symm.le) hSNeg_nn
    have hwP0 : ∀ x ∈ s, wPos x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hwPos_nn x).1 hSPos0
    have hwN0 : ∀ x ∈ s, wNeg x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hwNeg_nn x).1 hSNeg0
    rw [flatBilin_eq_sum x₀ c c hc_sub hc_sub]
    have hsum0 : ∑ x ∈ s, ∑ y ∈ s, c x * c y * flatKernel x₀ x y = 0 :=
      Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ by
        rw [hdiff x, hwP0 x hx, hwN0 x hx, sub_self, zero_mul, zero_mul]
    linarith
  · set p : X → ℝ := fun x ↦ (wPos x + if x = x₀ then S - SPos else 0) / S
    set q : X → ℝ := fun x ↦ (wNeg x + if x = x₀ then S - SNeg else 0) / S
    have hp_nn : ∀ x ∈ s, 0 ≤ p x := fun x _ ↦ by
      refine div_nonneg (add_nonneg (hwPos_nn x) ?_) hS_pos.le
      split_ifs
      · exact sub_nonneg.2 (le_max_left _ _)
      · exact le_rfl
    have hq_nn : ∀ x ∈ s, 0 ≤ q x := fun x _ ↦ by
      refine div_nonneg (add_nonneg (hwNeg_nn x) ?_) hS_pos.le
      split_ifs
      · exact sub_nonneg.2 (le_max_right _ _)
      · exact le_rfl
    have hx0s : x₀ ∈ s := Finset.mem_insert_self x₀ c.support
    have hp_sum : ∑ x ∈ s, p x = 1 := by
      simp only [p, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq', hx0s, ite_true]
      have hnum : SPos + (S - SPos) = S := add_sub_cancel SPos S
      rw [hnum, div_self hS_pos.ne']
    have hq_sum : ∑ x ∈ s, q x = 1 := by
      simp only [q, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq', hx0s, ite_true]
      have hnum : SNeg + (S - SNeg) = S := add_sub_cancel SNeg S
      rw [hnum, div_self hS_pos.ne']
    obtain ⟨bp, hbp⟩ := exists_flatKernel_barycenter x₀ s p hp_nn hp_sum
    obtain ⟨bq, hbq⟩ := exists_flatKernel_barycenter x₀ s q hq_nn hq_sum
    have hlin (z : X) :
        ∑ x ∈ s, c x * flatKernel x₀ x z = S * (flatKernel x₀ bp z - flatKernel x₀ bq z) := by
      rw [hbp z, hbq z, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x = x₀
      · subst hx
        simp only [flatKernel_zero_left, mul_zero]
        ring
      · simp only [p, q, hx, ite_false, add_zero, hdiff x]
        field_simp [hS_pos.ne']
    have hquad : flatBilin x₀ c c = S ^ 2 * dist bp bq ^ 2 := by
      rw [flatBilin_eq_sum x₀ c c hc_sub hc_sub]
      have h1 : ∑ x ∈ s, ∑ y ∈ s, c x * c y * flatKernel x₀ x y =
          ∑ y ∈ s, c y * (∑ x ∈ s, c x * flatKernel x₀ x y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      rw [h1]
      have h2 : ∑ y ∈ s, c y * (∑ x ∈ s, c x * flatKernel x₀ x y) =
          S * (∑ y ∈ s, c y * flatKernel x₀ y bp - ∑ y ∈ s, c y * flatKernel x₀ y bq) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hlin y, flatKernel_comm x₀ y bp, flatKernel_comm x₀ y bq]
        ring
      rw [h2, hlin bp, hlin bq, dist_sq_eq_flatKernel x₀ bp bq, flatKernel_comm x₀ bq bp]
      ring
    rw [hquad]
    positivity

@[instance_reducible]
private noncomputable def flatPreCore {X : Type*} [MetricSpace X] [IsFlatCATZeroSpace X]
    (x₀ : X) : PreInnerProductSpace.Core ℝ (X →₀ ℝ) where
  inner := flatBilin x₀
  conj_inner_symm x y := by simpa using flatBilin_comm x₀ y x
  re_inner_nonneg x := by simpa using flatBilin_self_nonneg x₀ x
  add_left x y z := flatBilin_add_left x₀ x y z
  smul_left x y r := by simpa using flatBilin_smul_left x₀ r x y

/-- **Lurie's Hilbert space embedding theorem** (J. Lurie, *Notes on the Theory of Hadamard Spaces*,
Theorem 7.2): every nonempty flat complete $\mathrm{CAT}(0)$ metric space embeds isometrically as
a nonempty closed convex subset of a real Hilbert space. -/
theorem exists_isometry_closed_convex_hilbertSpace.{u} {X : Type u} [MetricSpace X]
    [CompleteSpace X] [IsFlatCATZeroSpace X] [Nonempty X] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (Φ : X → H), Isometry Φ ∧ IsClosed (Set.range Φ) ∧ Convex ℝ (Set.range Φ) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let core : PreInnerProductSpace.Core ℝ (X →₀ ℝ) := flatPreCore x₀
  let _ : PreInnerProductSpace.Core ℝ (X →₀ ℝ) := core
  let _ : SeminormedAddCommGroup (X →₀ ℝ) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (F := X →₀ ℝ)
  let _ : InnerProductSpace ℝ (X →₀ ℝ) := InnerProductSpace.ofCore core
  let H : Type u := UniformSpace.Completion (X →₀ ℝ)
  let Φ : X → H := fun x ↦ ((Finsupp.single x (1 : ℝ) : X →₀ ℝ) : H)
  have hinner_single (x y : X) : ⟪Φ x, Φ y⟫_ℝ = flatKernel x₀ x y := by
    change ⟪((Finsupp.single x (1 : ℝ) : X →₀ ℝ) : H),
      ((Finsupp.single y (1 : ℝ) : X →₀ ℝ) : H)⟫_ℝ = flatKernel x₀ x y
    rw [UniformSpace.Completion.inner_coe]
    exact flatBilin_single_single x₀ x y
  have hnorm_sub_sq (u v : H) :
      ‖u - v‖ ^ 2 = ⟪u, u⟫_ℝ + ⟪v, v⟫_ℝ - 2 * ⟪u, v⟫_ℝ := by
    rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hiso : Isometry Φ := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    have hsq : dist (Φ x) (Φ y) ^ 2 = dist x y ^ 2 := by
      rw [dist_eq_norm, hnorm_sub_sq, hinner_single x x, hinner_single y y, hinner_single x y,
        dist_sq_eq_flatKernel x₀ x y]
    nlinarith [dist_nonneg (x := Φ x) (y := Φ y), dist_nonneg (x := x) (y := y)]
  have hclosed : IsClosed (Set.range Φ) := by
    have hcomp : IsComplete (Set.range Φ) := by
      rw [← Set.image_univ, isComplete_image_iff hiso.isUniformInducing]
      exact completeSpace_iff_isComplete_univ.1 ‹CompleteSpace X›
    exact hcomp.isClosed
  have hconv : Convex ℝ (Set.range Φ) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
    have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have ha_eq : a = 1 - b := by linarith
    refine ⟨TauCeti.catZeroGeodesic x y b, ?_⟩
    set w := TauCeti.catZeroGeodesic x y b
    have hkw (z : X) : flatKernel x₀ w z = a * flatKernel x₀ x z + b * flatKernel x₀ y z := by
      rw [ha_eq]
      exact flatKernel_catZeroGeodesic x₀ x y z hbI
    have hww : flatKernel x₀ w w =
        a ^ 2 * flatKernel x₀ x x + 2 * a * b * flatKernel x₀ x y + b ^ 2 * flatKernel x₀ y y := by
      rw [hkw w, flatKernel_comm x₀ x w, flatKernel_comm x₀ y w, hkw x, hkw y,
        flatKernel_comm x₀ y x]
      ring
    have hnorm0 : ‖Φ w - (a • Φ x + b • Φ y)‖ ^ 2 = 0 := by
      rw [hnorm_sub_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hinner_single, hww, hkw, flatKernel_comm x₀ y x]
      ring
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hnorm0))
  exact ⟨H, inferInstance, inferInstance, inferInstance, Φ, hiso, hclosed, hconv⟩

end LurieEmbedding

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- The real line $\mathbb{R}$ is a flat $\mathrm{CAT}(0)$ space. -/
instance instIsFlatCATZeroSpaceReal : IsFlatCATZeroSpace ℝ := inferInstance

/-- The compact interval $[0, 1] \subseteq \mathbb{R}$ is a geodesic metric space. -/
local instance instIsGeodesicSpaceIccZeroOne : TauCeti.IsGeodesicSpace (Icc (0 : ℝ) 1) where
  exists_isGeodesicSegment x y := by
    let γ : ℝ → Icc (0 : ℝ) 1 := fun t ↦
      ⟨AffineMap.lineMap (x : ℝ) (y : ℝ) (projIcc (0 : ℝ) 1 zero_le_one t : ℝ), by
        have ht := (projIcc (0 : ℝ) 1 zero_le_one t).2
        rw [AffineMap.lineMap_apply_ring']
        exact ⟨by nlinarith [x.2.1, y.2.1, ht.1, ht.2],
          by nlinarith [x.2.2, y.2.2, ht.1, ht.2]⟩⟩
    refine ⟨γ, ?_, ?_, fun s hs t ht ↦ ?_⟩
    · apply Subtype.ext
      dsimp only [γ]
      rw [projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one), AffineMap.lineMap_apply_zero]
    · apply Subtype.ext
      dsimp only [γ]
      rw [projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one), AffineMap.lineMap_apply_one]
    · change dist (γ s : ℝ) (γ t : ℝ) = |s - t| * dist (x : ℝ) (y : ℝ)
      dsimp only [γ]
      rw [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht,
        dist_lineMap_lineMap, Real.dist_eq]

/-- The bounded closed interval $[0, 1] \subseteq \mathbb{R}$ is a flat $\mathrm{CAT}(0)$ space. -/
instance instIsFlatCATZeroSpaceIccZeroOne : IsFlatCATZeroSpace (Icc (0 : ℝ) 1) :=
  IsFlatCATZeroSpace.of_isometry (f := ((↑) : Icc (0 : ℝ) 1 → ℝ)) isometry_subtype_coe

/-- The hyperbolic plane `HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` is a
$\mathrm{CAT}(0)$ metric space that is not flat $\mathrm{CAT}(0)$. -/
theorem not_isFlatCATZeroSpace_hyperboloidSpace_fin_two :
    ¬ IsFlatCATZeroSpace (HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) := by
  intro hflat
  set E := EuclideanSpace ℝ (Fin 2)
  let e0 : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have horth : Orthonormal ℝ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  have he0_norm : ‖e0‖ = 1 := horth.1 0
  have he1_norm : ‖e1‖ = 1 := horth.1 1
  have he10_inner : ⟪e1, e0⟫_ℝ = 0 := horth.2 (by decide : (1 : Fin 2) ≠ 0)
  have hp_mem : (Real.cosh 1, Real.sinh 1 • e0) ∈ TauCeti.hyperboloid E := by
    rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, norm_smul, he0_norm, mul_one,
      Real.norm_eq_abs, sq_abs]
    exact ⟨Real.cosh_pos 1, Real.cosh_sq_sub_sinh_sq 1⟩
  have hq_mem : (Real.cosh 1, (-Real.sinh 1) • e0) ∈ TauCeti.hyperboloid E := by
    rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, norm_smul, he0_norm, mul_one,
      Real.norm_eq_abs, sq_abs, neg_sq]
    exact ⟨Real.cosh_pos 1, Real.cosh_sq_sub_sinh_sq 1⟩
  have hz_mem : (Real.cosh 1, Real.sinh 1 • e1) ∈ TauCeti.hyperboloid E := by
    rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, norm_smul, he1_norm, mul_one,
      Real.norm_eq_abs, sq_abs]
    exact ⟨Real.cosh_pos 1, Real.cosh_sq_sub_sinh_sq 1⟩
  let x : HyperboloidSpace E := HyperboloidSpace.ofHyperboloid ⟨_, hp_mem⟩
  let y : HyperboloidSpace E := HyperboloidSpace.ofHyperboloid ⟨_, hq_mem⟩
  let z : HyperboloidSpace E := HyperboloidSpace.ofHyperboloid ⟨_, hz_mem⟩
  let o : HyperboloidSpace E := HyperboloidSpace.origin
  have hxo : dist x o = 1 := by
    apply Real.cosh_injOn dist_nonneg zero_le_one
    rw [HyperboloidSpace.cosh_dist_origin_right]
    rfl
  have hoy : dist o y = 1 := by
    apply Real.cosh_injOn dist_nonneg zero_le_one
    rw [HyperboloidSpace.cosh_dist_origin_left]
    rfl
  have hzo : dist z o = 1 := by
    apply Real.cosh_injOn dist_nonneg zero_le_one
    rw [HyperboloidSpace.cosh_dist_origin_right]
    rfl
  have hxy : dist x y = 2 := by
    apply Real.cosh_injOn dist_nonneg (by norm_num)
    rw [HyperboloidSpace.cosh_dist, TauCeti.lorentzForm_apply]
    change -(⟪Real.sinh 1 • e0, (-Real.sinh 1) • e0⟫_ℝ -
      Real.cosh 1 * Real.cosh 1) = Real.cosh 2
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he0_norm]
    have h2 : Real.cosh 2 = Real.cosh 1 ^ 2 + Real.sinh 1 ^ 2 := by
      have hc := Real.cosh_add (1 : ℝ) 1
      norm_num at hc
      linarith
    linarith
  have hmid := (isFlatCATZeroSpace_iff_midpoint.1 hflat)
    (x := x) (y := y) (m := o) (by rw [hxo, hxy]; norm_num) (by rw [hoy, hxy]; norm_num) z
  have hzx_eq_zy : dist z x = dist z y := by
    apply Real.cosh_injOn dist_nonneg dist_nonneg
    rw [HyperboloidSpace.cosh_dist, HyperboloidSpace.cosh_dist,
      TauCeti.lorentzForm_apply, TauCeti.lorentzForm_apply]
    change -(⟪Real.sinh 1 • e1, Real.sinh 1 • e0⟫_ℝ - Real.cosh 1 * Real.cosh 1) =
      -(⟪Real.sinh 1 • e1, (-Real.sinh 1) • e0⟫_ℝ - Real.cosh 1 * Real.cosh 1)
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, he10_inner]
    ring
  have hcosh_zx : Real.cosh (dist z x) = Real.cosh 1 ^ 2 := by
    rw [HyperboloidSpace.cosh_dist, TauCeti.lorentzForm_apply]
    change -(⟪Real.sinh 1 • e1, Real.sinh 1 • e0⟫_ℝ - Real.cosh 1 * Real.cosh 1) =
      Real.cosh 1 ^ 2
    rw [real_inner_smul_left, real_inner_smul_right, he10_inner]
    ring
  have hzx_sq : dist z x ^ 2 = 2 := by
    rw [hzo, hxy, ← hzx_eq_zy] at hmid
    linarith
  have hzx_eq : dist z x = Real.sqrt 2 := by
    rw [← Real.sqrt_sq dist_nonneg, hzx_sq]
  rw [hzx_eq] at hcosh_zx
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hcosh_lt : Real.cosh (Real.sqrt 2) < Real.cosh (3 / 2) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_nonneg (by norm_num)]
    exact hsqrt2_lt
  set u := Real.exp (1 / 2)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_gt : (8 / 5 : ℝ) < u := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    linarith
  have hcosh_32 : Real.cosh (3 / 2) = (u ^ 3 + u⁻¹ ^ 3) / 2 := by
    have h3 : (3 / 2 : ℝ) = (3 : ℕ) * (1 / 2 : ℝ) := by norm_num
    have hneg3 : -(3 / 2 : ℝ) = -((3 : ℕ) * (1 / 2 : ℝ)) := by norm_num
    rw [Real.cosh_eq, hneg3, h3, Real.exp_neg, Real.exp_nat_mul, inv_pow]
  have hcosh_1 : Real.cosh 1 = (u ^ 2 + u⁻¹ ^ 2) / 2 := by
    have hu2 : Real.exp 1 = u ^ 2 := by
      rw [show (1 : ℝ) = (2 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.exp_nat_mul]
    rw [Real.cosh_eq, Real.exp_neg, hu2, inv_pow]
  have hpoly : 0 < u ^ 8 - 2 * u ^ 7 + 2 * u ^ 4 - 2 * u + 1 := by
    have h1 : (0 : ℝ) < u - 8 / 5 := sub_pos.2 hu_gt
    set d := u - 8 / 5
    have hu_eq : u = d + 8 / 5 := by ring
    rw [hu_eq]
    have hpow_nonneg : ∀ k : ℕ, 0 ≤ d ^ k := fun k ↦ pow_nonneg h1.le k
    nlinarith [hpow_nonneg 1, hpow_nonneg 2, hpow_nonneg 3, hpow_nonneg 4,
      hpow_nonneg 5, hpow_nonneg 6, hpow_nonneg 7, hpow_nonneg 8]
  have hcosh_32_lt : Real.cosh (3 / 2) < Real.cosh 1 ^ 2 := by
    rw [hcosh_32, hcosh_1]
    have hden : (0 : ℝ) < 4 * u ^ 4 := by positivity
    have hdiff : (u ^ 2 + u⁻¹ ^ 2) / 2 * ((u ^ 2 + u⁻¹ ^ 2) / 2) - (u ^ 3 + u⁻¹ ^ 3) / 2 =
        (u ^ 8 - 2 * u ^ 7 + 2 * u ^ 4 - 2 * u + 1) / (4 * u ^ 4) := by
      field_simp [hu_pos.ne']
      ring
    have hpos : 0 < (u ^ 8 - 2 * u ^ 7 + 2 * u ^ 4 - 2 * u + 1) / (4 * u ^ 4) :=
      div_pos hpoly hden
    nlinarith
  linarith

end Witnesses

end Metric

module

public import PaperLib.Geometry.Sphere.Cap

import PaperLib.Geometry.Sphere.Covering
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Spherical Hitting Sets and Polar Grid Discretizations

In a real inner product space `V`, a subset `s : Set V` is a spherical `τ`-hitting set
(`Metric.IsSphericalHittingSet τ s`) if `s ⊆ Metric.sphere (0 : V) 1` and every unit vector
`x ∈ Metric.sphere (0 : V) 1` has `τ ≤ ⟪x, a⟫` for some `a ∈ s`, equivalently meaning that the
closed spherical caps `Metric.closedSphericalCap a τ` for `a ∈ s` cover the entire unit sphere.

Positive-threshold hitting sets control the dual norm (`‖y‖ ≤ M / τ` when
`∀ a ∈ s, ⟪y, a⟫ ≤ M`, in any real inner product space without finite-dimensionality), span
finite-dimensional spaces (`Submodule.span ℝ s = ⊤`), and in nontrivial finite-dimensional spaces
contain `Metric.closedBall (0 : V) τ` inside `convexHull ℝ (s : Set V)` for finite `s`.

On `EuclideanSpace ℝ (Fin n)`, hyperspherical polar coordinates `EuclideanSpace.polarSphere`
parametrize `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` surjectively for `2 ≤ n` and satisfy
the cosine-difference inner-product bound
`1 - ⟪polarSphere φ, polarSphere θ⟫ ≤ ∑ k, (1 - Real.cos (φ k - θ k))`.
Discretizing the first `n - 2` colatitudes on `{kπ / m : k = 0, ..., m}` and the final azimuth on
`{kπ / m : k = 0, ..., 2m - 1}` produces the explicit polar grid `Metric.polarGridHittingSet n m`
of cardinality at most `2 * m * (m + 1) ^ (n - 2)` and hitting threshold
`1 - Real.pi ^ 2 * ((n : ℝ) - 1) / (8 * (m : ℝ) ^ 2)`.

## Main declarations

* `Metric.IsSphericalHittingSet`, `Metric.isSphericalHittingSet_def`,
  `Metric.isSphericalHittingSet_iff`, `Metric.IsSphericalHittingSet.subset_sphere`,
  `Metric.IsSphericalHittingSet.exists_inner_ge`,
  `Metric.isSphericalHittingSet_iff_iUnion_closedSphericalCap`,
  `Metric.IsSphericalHittingSet.mono_tau`, `Metric.IsSphericalHittingSet.mono_set`,
  `Metric.isSphericalHittingSet_image_linearIsometryEquiv`: spherical `τ`-hitting set predicate
  and basic API.
* `Metric.IsSphericalHittingSet.mul_norm_le_of_forall_inner_le`,
  `Metric.IsSphericalHittingSet.norm_le_of_forall_inner_le`: dual norm bounds in arbitrary real
  inner product spaces.
* `Metric.IsSphericalHittingSet.span_eq_top`,
  `Metric.IsSphericalHittingSet.closedBall_subset_convexHull_of_nonempty`,
  `Metric.IsSphericalHittingSet.closedBall_subset_convexHull`,
  `Metric.IsSphericalHittingSet.smul_mem_convexHull_of_mem_sphere`: spanning and primal
  ball-in-convex-hull inclusion in finite-dimensional spaces.
* `Metric.exists_finset_isSphericalHittingSet_of_lt_one`: existence of finite `τ`-hitting sets on
  `EuclideanSpace ℝ (Fin n)` for every `τ < 1` from `Metric.exists_finset_closedSphericalCap_cover`.
* `EuclideanSpace.polarSphere`, `EuclideanSpace.polarSphere_def`,
  `EuclideanSpace.polarSphere_apply_lt`, `EuclideanSpace.polarSphere_apply_last`,
  `EuclideanSpace.norm_polarSphere_eq_one`, `EuclideanSpace.polarSphere_mem_sphere`,
  `EuclideanSpace.exists_polarSphere_eq_of_mem_sphere`,
  `EuclideanSpace.one_sub_inner_polarSphere_le`,
  `EuclideanSpace.one_sub_inner_polarSphere_le_sq`: hyperspherical polar coordinates, surjectivity,
  and inner-product cosine bounds.
* `Metric.polarGridHittingSet`, `Metric.polarGridHittingSet_def`,
  `Metric.mem_polarGridHittingSet`, `Metric.card_polarGridHittingSet_le`,
  `Metric.isSphericalHittingSet_polarGridHittingSet`,
  `Metric.exists_polarGridHittingSet_of_lt_one`: explicit Hu–Jiang–Li polar grid construction.
* `Metric.isSphericalHittingSet_polarGridHittingSet_two_two`,
  `Metric.span_polarGridHittingSet_two_two`,
  `Metric.closedBall_subset_convexHull_polarGridHittingSet_two_two`,
  `Metric.not_isSphericalHittingSet_polarGridHittingSet_two_two`,
  `Metric.isSphericalHittingSet_empty_fin_zero`,
  `Metric.not_closedBall_subset_convexHull_empty_fin_zero`: concrete nontrivial witnesses and
  sharpness examples.
-/

public section

open scoped RealInnerProductSpace

/-! ### Spherical `τ`-Hitting Sets -/

namespace Metric

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A subset `s : Set V` is a spherical `τ`-hitting set on `sphere (0 : V) 1` if every element
of `s` is a unit vector and every unit vector `x ∈ sphere (0 : V) 1` satisfies `τ ≤ ⟪x, a⟫`
for some `a ∈ s`. -/
def IsSphericalHittingSet (τ : ℝ) (s : Set V) : Prop :=
  s ⊆ sphere (0 : V) 1 ∧ ∀ x ∈ sphere (0 : V) 1, ∃ a ∈ s, τ ≤ ⟪x, a⟫

/-- Definitional unfolding of `Metric.IsSphericalHittingSet`. -/
theorem isSphericalHittingSet_def (τ : ℝ) (s : Set V) :
    IsSphericalHittingSet τ s =
      (s ⊆ sphere (0 : V) 1 ∧ ∀ x ∈ sphere (0 : V) 1, ∃ a ∈ s, τ ≤ ⟪x, a⟫) :=
  (rfl)

/-- Logical characterization of `Metric.IsSphericalHittingSet`. -/
theorem isSphericalHittingSet_iff {τ : ℝ} {s : Set V} :
    IsSphericalHittingSet τ s ↔
      s ⊆ sphere (0 : V) 1 ∧ ∀ x ∈ sphere (0 : V) 1, ∃ a ∈ s, τ ≤ ⟪x, a⟫ :=
  Iff.rfl

/-- Every element of a spherical `τ`-hitting set lies on `sphere (0 : V) 1`. -/
theorem IsSphericalHittingSet.subset_sphere {τ : ℝ} {s : Set V}
    (hs : IsSphericalHittingSet τ s) : s ⊆ sphere (0 : V) 1 :=
  hs.1

/-- Every unit vector `x ∈ sphere (0 : V) 1` admits a witness `a ∈ s` with `τ ≤ ⟪x, a⟫`. -/
theorem IsSphericalHittingSet.exists_inner_ge {τ : ℝ} {s : Set V}
    (hs : IsSphericalHittingSet τ s) {x : V} (hx : x ∈ sphere (0 : V) 1) :
    ∃ a ∈ s, τ ≤ ⟪x, a⟫ :=
  hs.2 x hx

/-- A set `s` is a spherical `τ`-hitting set if and only if `s ⊆ sphere (0 : V) 1` and the
closed spherical caps `closedSphericalCap a τ` for `a ∈ s` cover `sphere (0 : V) 1`. -/
theorem isSphericalHittingSet_iff_iUnion_closedSphericalCap {τ : ℝ} {s : Set V} :
    IsSphericalHittingSet τ s ↔
      s ⊆ sphere (0 : V) 1 ∧ (⋃ a ∈ s, closedSphericalCap a τ) = Set.univ := by
  rw [isSphericalHittingSet_iff, Set.eq_univ_iff_forall]
  refine and_congr_right fun _ ↦ ?_
  simp only [Set.mem_iUnion, mem_closedSphericalCap, exists_prop, Subtype.forall,
    mem_sphere_zero_iff_norm]

/-- A spherical `τ₂`-hitting set is also a `τ₁`-hitting set whenever `τ₁ ≤ τ₂`. -/
theorem IsSphericalHittingSet.mono_tau {τ₁ τ₂ : ℝ} {s : Set V} (hτ : τ₁ ≤ τ₂)
    (hs : IsSphericalHittingSet τ₂ s) : IsSphericalHittingSet τ₁ s :=
  ⟨hs.subset_sphere, fun _ hx ↦
    let ⟨a, has, ha⟩ := hs.exists_inner_ge hx
    ⟨a, has, hτ.trans ha⟩⟩

/-- Enlarging a spherical `τ`-hitting set inside `sphere (0 : V) 1` preserves the hitting
property. -/
theorem IsSphericalHittingSet.mono_set {τ : ℝ} {s₁ s₂ : Set V} (hs₁₂ : s₁ ⊆ s₂)
    (hs₂ : s₂ ⊆ sphere (0 : V) 1) (hs₁ : IsSphericalHittingSet τ s₁) :
    IsSphericalHittingSet τ s₂ :=
  ⟨hs₂, fun _ hx ↦
    let ⟨a, has₁, ha⟩ := hs₁.exists_inner_ge hx
    ⟨a, hs₁₂ has₁, ha⟩⟩

/-- Linear isometric equivalences preserve spherical `τ`-hitting sets. -/
theorem isSphericalHittingSet_image_linearIsometryEquiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (e : V ≃ₗᵢ[ℝ] W) (τ : ℝ) (s : Set V) :
    IsSphericalHittingSet τ (e '' s) ↔ IsSphericalHittingSet τ s := by
  rw [isSphericalHittingSet_iff, isSphericalHittingSet_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro hs a ha
      simpa only [mem_sphere_zero_iff_norm, norm_map] using hs (Set.mem_image_of_mem e ha)
    · rintro hs _ ⟨a, ha, rfl⟩
      simpa only [mem_sphere_zero_iff_norm, norm_map] using hs ha
  · constructor
    · intro h x hx
      have hex : e x ∈ sphere (0 : W) 1 := by
        simpa only [mem_sphere_zero_iff_norm, norm_map] using hx
      obtain ⟨_, ⟨a, has, rfl⟩, ha⟩ := h (e x) hex
      exact ⟨a, has, by simpa only [e.inner_map_map] using ha⟩
    · intro h y hy
      have hsy : e.symm y ∈ sphere (0 : V) 1 := by
        simpa only [mem_sphere_zero_iff_norm, norm_map] using hy
      obtain ⟨a, has, ha⟩ := h (e.symm y) hsy
      refine ⟨e a, Set.mem_image_of_mem e has, ?_⟩
      have he_inner : ⟪y, e a⟫ = ⟪e.symm y, a⟫ := by
        conv_lhs => rw [← e.apply_symm_apply y]
        exact e.inner_map_map (e.symm y) a
      exact he_inner ▸ ha

/-- Dual norm product bound in an arbitrary real inner product space: if `s` is a `τ`-hitting set
and `0 ≤ M`, and `⟪y, a⟫ ≤ M` for all `a ∈ s`, then `τ * ‖y‖ ≤ M`. -/
theorem IsSphericalHittingSet.mul_norm_le_of_forall_inner_le {τ M : ℝ} {s : Set V} {y : V}
    (hs : IsSphericalHittingSet τ s) (hM : 0 ≤ M)
    (hy : ∀ a ∈ s, ⟪y, a⟫ ≤ M) : τ * ‖y‖ ≤ M := by
  by_cases hy0 : y = 0
  · subst hy0
    simpa only [norm_zero, mul_zero] using hM
  · have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hunit : ‖y‖⁻¹ • y ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn.ne']
    obtain ⟨a, has, ha⟩ := hs.exists_inner_ge hunit
    rw [real_inner_smul_left] at ha
    have hmul : τ * ‖y‖ ≤ (‖y‖⁻¹ * ⟪y, a⟫) * ‖y‖ := mul_le_mul_of_nonneg_right ha hyn.le
    have hcancel : (‖y‖⁻¹ * ⟪y, a⟫) * ‖y‖ = ⟪y, a⟫ := by field_simp
    calc
      τ * ‖y‖ ≤ (‖y‖⁻¹ * ⟪y, a⟫) * ‖y‖ := hmul
      _ = ⟪y, a⟫ := hcancel
      _ ≤ M := hy a has

/-- Dual norm bound in an arbitrary real inner product space: if `s` is a `τ`-hitting set with
`0 < τ` and `0 ≤ M`, and `⟪y, a⟫ ≤ M` for all `a ∈ s`, then `‖y‖ ≤ M / τ`. -/
theorem IsSphericalHittingSet.norm_le_of_forall_inner_le {τ M : ℝ} {s : Set V} {y : V}
    (hs : IsSphericalHittingSet τ s) (hτ : 0 < τ) (hM : 0 ≤ M)
    (hy : ∀ a ∈ s, ⟪y, a⟫ ≤ M) : ‖y‖ ≤ M / τ :=
  (le_div_iff₀' hτ).2 (hs.mul_norm_le_of_forall_inner_le hM hy)

/-- In a finite-dimensional real inner product space, every spherical `τ`-hitting set with `0 < τ`
spans the ambient space. -/
theorem IsSphericalHittingSet.span_eq_top [FiniteDimensional ℝ V] {τ : ℝ} {s : Set V}
    (hs : IsSphericalHittingSet τ s) (hτ : 0 < τ) : Submodule.span ℝ s = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro y hy
  have hy_inner : ∀ a ∈ s, ⟪y, a⟫ ≤ 0 := fun a ha ↦ by
    have h0 : ⟪a, y⟫ = 0 :=
      (Submodule.mem_orthogonal _ y).1 hy a (Submodule.subset_span ha)
    rw [real_inner_comm] at h0
    exact h0.le
  have hnorm : ‖y‖ ≤ 0 := by
    simpa only [zero_div] using hs.norm_le_of_forall_inner_le hτ le_rfl hy_inner
  exact norm_eq_zero.1 (le_antisymm hnorm (norm_nonneg y))

/-- In a finite-dimensional real inner product space, for a nonempty finite `τ`-hitting set `s`,
the closed ball of radius `τ` around the origin is contained in `convexHull ℝ s`. -/
theorem IsSphericalHittingSet.closedBall_subset_convexHull_of_nonempty [FiniteDimensional ℝ V]
    {τ : ℝ} {s : Finset V} (hs : IsSphericalHittingSet τ (s : Set V))
    (hne : s.Nonempty) : closedBall (0 : V) τ ⊆ convexHull ℝ (s : Set V) := by
  intro z hz
  by_contra hz_not
  have hKconv : Convex ℝ (convexHull ℝ (s : Set V)) := convex_convexHull ℝ (s : Set V)
  have hKcomp : IsCompact (convexHull ℝ (s : Set V)) := s.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨f, u, v, hfu, huv, hvz⟩ :=
    geometric_hahn_banach_compact_closed hKconv hKcomp (convex_singleton z) isClosed_singleton
      (Set.disjoint_singleton_right.2 hz_not)
  have hcomplete : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let y : V := (InnerProductSpace.toDual ℝ V).symm f
  have hy_apply : ∀ w : V, ⟪y, w⟫ = f w := fun w ↦ InnerProductSpace.toDual_symm_apply
  have hfz : v < ⟪y, z⟫ := (hy_apply z).symm ▸ hvz z (Set.mem_singleton z)
  have hy_ne : y ≠ 0 := by
    intro hy0
    obtain ⟨a, ha⟩ := hne
    have hfa : ⟪y, a⟫ < u := (hy_apply a).symm ▸ hfu a (subset_convexHull ℝ (s : Set V) ha)
    rw [hy0, inner_zero_left] at hfa hfz
    linarith
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
  have hunit : ‖y‖⁻¹ • y ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn.ne']
  obtain ⟨a, has, ha⟩ := hs.exists_inner_ge hunit
  rw [real_inner_smul_left] at ha
  have hya : τ * ‖y‖ ≤ ⟪y, a⟫ := by
    have hmul : τ * ‖y‖ ≤ (‖y‖⁻¹ * ⟪y, a⟫) * ‖y‖ := mul_le_mul_of_nonneg_right ha hyn.le
    have hcancel : (‖y‖⁻¹ * ⟪y, a⟫) * ‖y‖ = ⟪y, a⟫ := by field_simp
    exact hmul.trans_eq hcancel
  have hfa : ⟪y, a⟫ < u := (hy_apply a).symm ▸ hfu a (subset_convexHull ℝ (s : Set V) has)
  have hyz : ⟪y, z⟫ ≤ ‖y‖ * τ := by
    calc ⟪y, z⟫ ≤ ‖y‖ * ‖z‖ := real_inner_le_norm y z
      _ ≤ ‖y‖ * τ := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hyn.le
  linarith

/-- In a nontrivial finite-dimensional real inner product space, for any finite `τ`-hitting set
`s`, the closed ball of radius `τ` around the origin is contained in `convexHull ℝ s`. -/
theorem IsSphericalHittingSet.closedBall_subset_convexHull [FiniteDimensional ℝ V] [Nontrivial V]
    {τ : ℝ} {s : Finset V} (hs : IsSphericalHittingSet τ (s : Set V)) :
    closedBall (0 : V) τ ⊆ convexHull ℝ (s : Set V) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hunit : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  obtain ⟨a, has, _⟩ := hs.exists_inner_ge hunit
  exact hs.closedBall_subset_convexHull_of_nonempty ⟨a, has⟩

/-- In a finite-dimensional real inner product space, for any finite `τ`-hitting set `s` with
`0 < τ` and any unit vector `x ∈ sphere (0 : V) 1`, the scaled vector `τ • x` lies in
`convexHull ℝ s`. -/
theorem IsSphericalHittingSet.smul_mem_convexHull_of_mem_sphere [FiniteDimensional ℝ V]
    {τ : ℝ} {s : Finset V} (hs : IsSphericalHittingSet τ (s : Set V)) (hτ : 0 < τ)
    {x : V} (hx : x ∈ sphere (0 : V) 1) : τ • x ∈ convexHull ℝ (s : Set V) := by
  obtain ⟨a, has, _⟩ := hs.exists_inner_ge hx
  have hmem : τ • x ∈ closedBall (0 : V) τ := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hτ.le,
      mem_sphere_zero_iff_norm.1 hx, mul_one]
  exact hs.closedBall_subset_convexHull_of_nonempty ⟨a, has⟩ hmem

/-- For every dimension `n : ℕ` and threshold `τ < 1`, the constructive spherical cap covering
`Metric.exists_finset_closedSphericalCap_cover` yields a finite `τ`-hitting set on
`EuclideanSpace ℝ (Fin n)` with explicit polynomial cardinality bound. -/
theorem exists_finset_isSphericalHittingSet_of_lt_one {n : ℕ} {τ : ℝ} (hτ : τ < 1) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin n)),
      IsSphericalHittingSet τ (s : Set (EuclideanSpace ℝ (Fin n))) ∧
        (s.card : ℝ) ≤
          (2 * √(n : ℝ) + √(2 * (1 - τ))) ^ n * (√(2 * (1 - τ))) ^ (-(n : ℝ)) := by
  classical
  set ρ : ℝ := √(2 * (1 - τ))
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have hτ_eq : 1 - ρ ^ 2 / 2 = τ := by
    dsimp only [ρ]
    rw [Real.sq_sqrt (by linarith)]
    ring
  obtain ⟨C, _, hcov, hcard⟩ :=
    exists_finset_closedSphericalCap_cover
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) hρ
  refine ⟨C.image Subtype.val, ?_, ?_⟩
  · rw [isSphericalHittingSet_iff_iUnion_closedSphericalCap]
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases Finset.mem_image.1 (Finset.mem_coe.1 ha) with ⟨ω, _, rfl⟩
      exact ω.2
    · refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
      have hx := hcov (Set.mem_univ x)
      rw [hτ_eq] at hx
      rcases Set.mem_iUnion₂.1 hx with ⟨ω, hω, hcap⟩
      exact Set.mem_iUnion₂.2
        ⟨(ω : EuclideanSpace ℝ (Fin n)), Finset.mem_coe.2 (Finset.mem_image_of_mem _ hω), hcap⟩
  · have hle : ((C.image Subtype.val).card : ℝ) ≤ (C.card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    exact hle.trans hcard

end InnerProductSpace

end Metric

/-! ### Hyperspherical Polar Coordinates -/

namespace EuclideanSpace

/-- Hyperspherical polar coordinate parametrization on `EuclideanSpace ℝ (Fin n)` for an angle
vector `φ : Fin (n - 1) → ℝ`: coordinate `j` with `j.1 < n - 1` is
`(∏ k : Fin j.1, Real.sin (φ ⟨k.1, _⟩)) * Real.cos (φ ⟨j.1, _⟩)` and coordinate `n - 1` is
`∏ k : Fin (n - 1), Real.sin (φ k)`. -/
noncomputable def polarSphere {n : ℕ} (φ : Fin (n - 1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦
    if hj : j.1 < n - 1 then
      (∏ k : Fin j.1, Real.sin (φ ⟨k.1, by omega⟩)) * Real.cos (φ ⟨j.1, hj⟩)
    else
      ∏ k : Fin (n - 1), Real.sin (φ k)

/-- Definitional unfolding of `EuclideanSpace.polarSphere`. -/
theorem polarSphere_def {n : ℕ} (φ : Fin (n - 1) → ℝ) :
    polarSphere φ =
      WithLp.toLp 2 fun j : Fin n ↦
        if hj : j.1 < n - 1 then
          (∏ k : Fin j.1, Real.sin (φ ⟨k.1, by omega⟩)) * Real.cos (φ ⟨j.1, hj⟩)
        else
          ∏ k : Fin (n - 1), Real.sin (φ k) :=
  (rfl)

/-- Coordinate evaluation of `EuclideanSpace.polarSphere` at an index `j` with `j.1 + 1 < n`. -/
theorem polarSphere_apply_lt {n : ℕ} (φ : Fin (n - 1) → ℝ) {j : Fin n} (hj : j.1 + 1 < n) :
    polarSphere φ j =
      (∏ k : Fin j.1, Real.sin (φ ⟨k.1, by omega⟩)) * Real.cos (φ ⟨j.1, by omega⟩) := by
  rw [polarSphere_def]
  exact dite_eq_left (by omega)

/-- Coordinate evaluation of `EuclideanSpace.polarSphere` at the last coordinate `n - 1` when
`1 ≤ n`. -/
theorem polarSphere_apply_last {n : ℕ} (hn : 1 ≤ n) (φ : Fin (n - 1) → ℝ) :
    polarSphere φ ⟨n - 1, by omega⟩ = ∏ k : Fin (n - 1), Real.sin (φ k) := by
  rw [polarSphere_def]
  have hnot : ¬ (⟨n - 1, by omega⟩ : Fin n).1 < n - 1 := by simp
  exact dite_eq_right hnot

/-- Coordinate `0` of `EuclideanSpace.polarSphere φ` equals `Real.cos (φ 0)` when `2 ≤ n`. -/
theorem polarSphere_apply_zero {n : ℕ} (hn : 2 ≤ n) (φ : Fin (n - 1) → ℝ) :
    polarSphere φ ⟨0, by omega⟩ = Real.cos (φ ⟨0, by omega⟩) := by
  have hj : (⟨0, by omega⟩ : Fin n).1 + 1 < n := by simp; omega
  rw [polarSphere_apply_lt φ hj]
  simp

private lemma polarSphere_zero {m : ℕ} (φ : Fin (m + 1) → ℝ) :
    polarSphere (n := m + 2) φ 0 = Real.cos (φ 0) :=
  polarSphere_apply_zero (n := m + 2) (by omega) φ

private lemma prod_sin_fin_congr {n a b : ℕ} (hab : a = b) (ha : a ≤ n) (hb : b ≤ n)
    (φ : Fin n → ℝ) :
    (∏ k : Fin a, Real.sin (φ ⟨k.1, by omega⟩)) =
      ∏ k : Fin b, Real.sin (φ ⟨k.1, by omega⟩) := by
  subst hab
  rfl

private lemma polarSphere_succ {m : ℕ} (φ : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    polarSphere (n := m + 2) φ j.succ =
      Real.sin (φ 0) * polarSphere (n := m + 1) (Fin.tail φ) j := by
  by_cases hj : j.1 < m
  · have hj' : (j.succ : Fin (m + 2)).1 + 1 < m + 2 := by simp [Fin.val_succ]; omega
    have hj_sub : j.1 + 1 < m + 1 := by omega
    rw [polarSphere_apply_lt (n := m + 2) φ hj',
      polarSphere_apply_lt (n := m + 1) (Fin.tail φ) hj_sub]
    have hprod : (∏ k : Fin (j.succ : Fin (m + 2)).1, Real.sin (φ ⟨k.1, by omega⟩)) =
        Real.sin (φ 0) * ∏ k : Fin j.1, Real.sin (Fin.tail φ ⟨k.1, by omega⟩) := by
      rw [prod_sin_fin_congr (Fin.val_succ j) (by simp; omega) (by omega) φ,
        Fin.prod_univ_succ]
      congr 1
    have hcos : Real.cos (φ ⟨(j.succ : Fin (m + 2)).1, by omega⟩) =
        Real.cos (Fin.tail φ ⟨j.1, by omega⟩) := by
      simp [Fin.tail, Fin.succ]
    rw [hprod, hcos, mul_assoc]
  · have hj_lt := j.isLt
    have hj_last : j = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj_last]
    have hsucc_last : (⟨m, by omega⟩ : Fin (m + 1)).succ = ⟨(m + 2) - 1, by omega⟩ := by
      ext; simp
    have hm_last : (⟨m, by omega⟩ : Fin (m + 1)) = ⟨(m + 1) - 1, by omega⟩ := by
      ext; simp
    rw [hsucc_last, polarSphere_apply_last (n := m + 2) (by omega) φ]
    conv_rhs => rw [hm_last, polarSphere_apply_last (n := m + 1) (by omega) (Fin.tail φ)]
    change (∏ k : Fin (m + 1), Real.sin (φ k)) =
      Real.sin (φ 0) * ∏ k : Fin m, Real.sin (Fin.tail φ k)
    rw [Fin.prod_univ_succ]
    congr 1

private lemma norm_polarSphere_eq_one_aux (m : ℕ) (φ : Fin m → ℝ) :
    ‖polarSphere (n := m + 1) φ‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.real_norm_sq_eq]
  induction m with
  | zero =>
    rw [Fin.sum_univ_one]
    change (polarSphere (n := 1) φ ⟨1 - 1, by omega⟩) ^ 2 = 1
    rw [polarSphere_apply_last (n := 1) le_rfl φ]
    simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have h0 : polarSphere (n := m + 2) φ 0 = Real.cos (φ 0) := polarSphere_zero φ
    have htail : ∑ j : Fin (m + 1), (polarSphere (n := m + 2) φ j.succ) ^ 2 =
        Real.sin (φ 0) ^ 2 *
          ∑ j : Fin (m + 1), (polarSphere (n := m + 1) (Fin.tail φ) j) ^ 2 := by
      simp_rw [polarSphere_succ, mul_pow, ← Finset.mul_sum]
    rw [h0, htail, ih (Fin.tail φ), mul_one, Real.cos_sq_add_sin_sq]

/-- Every hyperspherical polar coordinate point lies at unit Euclidean norm whenever `1 ≤ n`. -/
theorem norm_polarSphere_eq_one {n : ℕ} (hn : 1 ≤ n) (φ : Fin (n - 1) → ℝ) :
    ‖polarSphere φ‖ = 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have hm' : n = m + 1 := by omega
  subst hm'
  exact norm_polarSphere_eq_one_aux m φ

/-- Every hyperspherical polar coordinate point belongs to
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` whenever `1 ≤ n`. -/
theorem polarSphere_mem_sphere {n : ℕ} (hn : 1 ≤ n) (φ : Fin (n - 1) → ℝ) :
    polarSphere φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  mem_sphere_zero_iff_norm.2 (norm_polarSphere_eq_one hn φ)

private lemma exists_angle_cos_sin {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ θ ∈ Set.Icc 0 (2 * Real.pi), Real.cos θ = a ∧ Real.sin θ = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hsin_sq : Real.sin (Real.arccos a) = |b| := by
    rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 b with hb | hb
  · refine ⟨Real.arccos a, ⟨Real.arccos_nonneg a, (Real.arccos_le_pi a).trans
      (by linarith [Real.pi_pos])⟩, Real.cos_arccos ha1 ha2, ?_⟩
    rw [hsin_sq, abs_of_nonneg hb]
  · refine ⟨2 * Real.pi - Real.arccos a, ⟨by linarith [Real.arccos_le_pi a, Real.pi_pos],
      by linarith [Real.arccos_nonneg a, Real.pi_pos]⟩, ?_, ?_⟩
    · rw [Real.cos_two_pi_sub, Real.cos_arccos ha1 ha2]
    · rw [Real.sin_two_pi_sub, hsin_sq, abs_of_neg hb, neg_neg]

private lemma exists_polarSphere_eq_aux (m : ℕ) {x : EuclideanSpace ℝ (Fin (m + 2))}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    ∃ φ : Fin (m + 1) → ℝ,
      (∀ k : Fin (m + 1), k.1 + 1 < m + 1 → φ k ∈ Set.Icc 0 Real.pi) ∧
        φ ⟨m, by omega⟩ ∈ Set.Icc 0 (2 * Real.pi) ∧
        polarSphere φ = x := by
  induction m with
  | zero =>
    have hnorm : (x 0) ^ 2 + (x 1) ^ 2 = 1 := by
      have hx1 := mem_sphere_zero_iff_norm.1 hx
      have hsq : ‖x‖ ^ 2 = 1 := by rw [hx1, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
      exact hsq
    obtain ⟨θ, hθ_mem, hcos, hsin⟩ := exists_angle_cos_sin hnorm
    refine ⟨fun _ ↦ θ, fun k hk ↦ by omega, hθ_mem, ?_⟩
    refine PiLp.ext fun j ↦ ?_
    fin_cases j
    · change polarSphere (n := 2) (fun _ ↦ θ) 0 = x 0
      rw [polarSphere_zero, hcos]
    · change polarSphere (n := 2) (fun _ ↦ θ) 1 = x 1
      rw [show (1 : Fin 2) = ⟨2 - 1, by omega⟩ from rfl, polarSphere_apply_last (n := 2) (by omega)]
      simpa using hsin
  | succ m ih =>
    let x' : EuclideanSpace ℝ (Fin (m + 2)) := WithLp.toLp 2 (fun j : Fin (m + 2) ↦ x j.succ)
    have hnorm_sum : (x 0) ^ 2 + ‖x'‖ ^ 2 = 1 := by
      have hx1 := mem_sphere_zero_iff_norm.1 hx
      have hsq : ‖x‖ ^ 2 = 1 := by rw [hx1, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] at hsq
      rw [EuclideanSpace.real_norm_sq_eq]
      exact hsq
    have hx0_mem : x 0 ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc]
      constructor <;> nlinarith [sq_nonneg ‖x'‖]
    set φ₀ : ℝ := Real.arccos (x 0)
    have hφ₀_mem : φ₀ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hcos₀ : Real.cos φ₀ = x 0 := Real.cos_arccos hx0_mem.1 hx0_mem.2
    have hsin₀ : Real.sin φ₀ = ‖x'‖ := by
      rw [Real.sin_arccos, show 1 - (x 0) ^ 2 = ‖x'‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
    have htail_eq : ∀ (ψ : Fin (m + 1) → ℝ),
        (Real.sin φ₀ • polarSphere ψ = x') →
        polarSphere (n := m + 3) (Fin.cons φ₀ ψ) = x := by
      intro ψ hrel
      refine PiLp.ext fun j ↦ ?_
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · change polarSphere (n := m + 3) (Fin.cons φ₀ ψ) 0 = x 0
        rw [polarSphere_zero, Fin.cons_zero, hcos₀]
      · change polarSphere (n := m + 3) (Fin.cons φ₀ ψ) i.succ = x i.succ
        rw [polarSphere_succ (Fin.cons φ₀ ψ) i, Fin.cons_zero, Fin.tail_cons]
        exact congrArg (fun v : EuclideanSpace ℝ (Fin (m + 2)) ↦ v i) hrel
    by_cases hx'0 : x' = 0
    · refine ⟨Fin.cons φ₀ (fun _ ↦ 0), fun k hk ↦ ?_, ?_, ?_⟩
      · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨_, rfl⟩
        · simpa using hφ₀_mem
        · simp [Real.pi_pos.le]
      · rw [show (⟨m + 1, by omega⟩ : Fin (m + 2)) =
            (⟨m, by omega⟩ : Fin (m + 1)).succ from by ext; simp, Fin.cons_succ]
        exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
      · exact htail_eq (fun _ ↦ 0) (by simp [hsin₀, hx'0])
    · have hx'n : 0 < ‖x'‖ := norm_pos_iff.2 hx'0
      let y' : EuclideanSpace ℝ (Fin (m + 2)) := ‖x'‖⁻¹ • x'
      have hy'_mem : y' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'n.ne']
      obtain ⟨ψ, hψ₁, hψ₂, hψ_eq⟩ := ih hy'_mem
      refine ⟨Fin.cons φ₀ ψ, fun k hk ↦ ?_, ?_, ?_⟩
      · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
        · simpa using hφ₀_mem
        · rw [Fin.cons_succ]
          exact hψ₁ i (by simpa [Fin.val_succ] using hk)
      · rw [show (⟨m + 1, by omega⟩ : Fin (m + 2)) =
            (⟨m, by omega⟩ : Fin (m + 1)).succ from by ext; simp, Fin.cons_succ]
        exact hψ₂
      · refine htail_eq ψ ?_
        rw [hψ_eq, hsin₀, smul_inv_smul₀ hx'n.ne']

/-- Surjectivity of hyperspherical polar coordinates onto
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` for `2 ≤ n`, with angles in `[0, π]` for the
first `n - 2` coordinates and in `[0, 2π]` for the final coordinate. -/
theorem exists_polarSphere_eq_of_mem_sphere {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ φ : Fin (n - 1) → ℝ,
      (∀ k : Fin (n - 1), k.1 + 1 < n - 1 → φ k ∈ Set.Icc 0 Real.pi) ∧
        φ ⟨n - 2, by omega⟩ ∈ Set.Icc 0 (2 * Real.pi) ∧
        polarSphere φ = x := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have hm' : n = m + 2 := by omega
  subst hm'
  exact exists_polarSphere_eq_aux m hx

private lemma one_sub_inner_polarSphere_le_aux (m : ℕ) {φ θ : Fin (m + 1) → ℝ}
    (hsin : ∀ k : Fin (m + 1), k.1 + 1 < m + 1 → 0 ≤ Real.sin (φ k) ∧ 0 ≤ Real.sin (θ k)) :
    1 - ⟪polarSphere (n := m + 2) φ, polarSphere (n := m + 2) θ⟫ ≤
      ∑ k : Fin (m + 1), (1 - Real.cos (φ k - θ k)) := by
  induction m with
  | zero =>
    rw [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    have hφ0 : polarSphere (n := 2) φ 0 = Real.cos (φ 0) := polarSphere_zero φ
    have hθ0 : polarSphere (n := 2) θ 0 = Real.cos (θ 0) := polarSphere_zero θ
    have hφ1 : polarSphere (n := 2) φ 1 = Real.sin (φ 0) := by
      rw [show (1 : Fin 2) = ⟨2 - 1, by omega⟩ from rfl, polarSphere_apply_last (n := 2) (by omega)]
      simp
    have hθ1 : polarSphere (n := 2) θ 1 = Real.sin (θ 0) := by
      rw [show (1 : Fin 2) = ⟨2 - 1, by omega⟩ from rfl, polarSphere_apply_last (n := 2) (by omega)]
      simp
    simp only [Real.inner_apply, hφ0, hθ0, hφ1, hθ1, Real.cos_sub]
    linarith
  | succ m ih =>
    have hsin_tail : ∀ k : Fin (m + 1), k.1 + 1 < m + 1 →
        0 ≤ Real.sin (Fin.tail φ k) ∧ 0 ≤ Real.sin (Fin.tail θ k) := fun k hk ↦ by
      simpa [Fin.tail, Fin.val_succ] using hsin k.succ (by simpa [Fin.val_succ] using hk)
    have hih := ih hsin_tail
    have hsin0 : 0 ≤ Real.sin (φ 0) ∧ 0 ≤ Real.sin (θ 0) := hsin 0 (by simp)
    have hprod_le_one : Real.sin (φ 0) * Real.sin (θ 0) ≤ 1 := by
      nlinarith [Real.sin_le_one (φ 0), Real.sin_le_one (θ 0), hsin0.1, hsin0.2]
    have hcs : ⟪polarSphere (n := m + 2) (Fin.tail φ), polarSphere (n := m + 2) (Fin.tail θ)⟫ ≤
        1 := by
      have h1 := real_inner_le_norm
        (polarSphere (n := m + 2) (Fin.tail φ)) (polarSphere (n := m + 2) (Fin.tail θ))
      rwa [norm_polarSphere_eq_one (by omega), norm_polarSphere_eq_one (by omega), mul_one] at h1
    have hinner : ⟪polarSphere (n := m + 3) φ, polarSphere (n := m + 3) θ⟫ =
        Real.cos (φ 0) * Real.cos (θ 0) +
          Real.sin (φ 0) * Real.sin (θ 0) *
            ⟪polarSphere (n := m + 2) (Fin.tail φ), polarSphere (n := m + 2) (Fin.tail θ)⟫ := by
      rw [PiLp.inner_apply, Fin.sum_univ_succ]
      simp only [Real.inner_apply]
      change polarSphere (n := m + 3) φ 0 * polarSphere (n := m + 3) θ 0 +
          ∑ j : Fin (m + 2),
            polarSphere (n := m + 3) φ j.succ * polarSphere (n := m + 3) θ j.succ = _
      rw [polarSphere_zero φ, polarSphere_zero θ]
      have hsum : ∑ j : Fin (m + 2),
          polarSphere (n := m + 3) φ j.succ * polarSphere (n := m + 3) θ j.succ =
          Real.sin (φ 0) * Real.sin (θ 0) *
            ⟪polarSphere (n := m + 2) (Fin.tail φ), polarSphere (n := m + 2) (Fin.tail θ)⟫ := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [polarSphere_succ φ j, polarSphere_succ θ j, Real.inner_apply]
        ring
      rw [hsum]
    have hdecomp : 1 - ⟪polarSphere (n := m + 3) φ, polarSphere (n := m + 3) θ⟫ =
        (1 - Real.cos (φ 0 - θ 0)) +
          Real.sin (φ 0) * Real.sin (θ 0) *
            (1 - ⟪polarSphere (n := m + 2) (Fin.tail φ),
              polarSphere (n := m + 2) (Fin.tail θ)⟫) := by
      rw [hinner, Real.cos_sub]
      ring
    rw [hdecomp, Fin.sum_univ_succ]
    have hmul_le : Real.sin (φ 0) * Real.sin (θ 0) *
        (1 - ⟪polarSphere (n := m + 2) (Fin.tail φ),
          polarSphere (n := m + 2) (Fin.tail θ)⟫) ≤
        1 - ⟪polarSphere (n := m + 2) (Fin.tail φ),
          polarSphere (n := m + 2) (Fin.tail θ)⟫ :=
      mul_le_of_le_one_left (sub_nonneg.2 hcs) hprod_le_one
    have htail_sum : ∑ k : Fin (m + 1), (1 - Real.cos (Fin.tail φ k - Fin.tail θ k)) =
        ∑ i : Fin (m + 1), (1 - Real.cos (φ i.succ - θ i.succ)) := rfl
    gcongr
    exact (hmul_le.trans hih).trans_eq htail_sum

/-- Cosine-difference inner-product lower bound in hyperspherical polar coordinates: for `2 ≤ n`
and angles `φ, θ` whose first `n - 2` coordinates have nonnegative sines,
`1 - ⟪polarSphere φ, polarSphere θ⟫ ≤ ∑ k, (1 - Real.cos (φ k - θ k))`. -/
theorem one_sub_inner_polarSphere_le {n : ℕ} (hn : 2 ≤ n) {φ θ : Fin (n - 1) → ℝ}
    (hsin : ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → 0 ≤ Real.sin (φ k) ∧ 0 ≤ Real.sin (θ k)) :
    1 - ⟪polarSphere φ, polarSphere θ⟫ ≤ ∑ k : Fin (n - 1), (1 - Real.cos (φ k - θ k)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have hm' : n = m + 2 := by omega
  subst hm'
  exact one_sub_inner_polarSphere_le_aux m hsin

/-- Quadratic angle-difference inner-product bound in hyperspherical polar coordinates: for
`2 ≤ n` and angles `φ, θ` whose first `n - 2` coordinates have nonnegative sines,
`1 - ⟪polarSphere φ, polarSphere θ⟫ ≤ (∑ k, (φ k - θ k) ^ 2) / 2`. -/
theorem one_sub_inner_polarSphere_le_sq {n : ℕ} (hn : 2 ≤ n) {φ θ : Fin (n - 1) → ℝ}
    (hsin : ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → 0 ≤ Real.sin (φ k) ∧ 0 ≤ Real.sin (θ k)) :
    1 - ⟪polarSphere φ, polarSphere θ⟫ ≤ (∑ k : Fin (n - 1), (φ k - θ k) ^ 2) / 2 := by
  refine (one_sub_inner_polarSphere_le hn hsin).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  linarith [Real.one_sub_sq_div_two_le_cos (x := φ k - θ k)]

end EuclideanSpace

/-! ### Hu–Jiang–Li Polar Grid Hitting Sets -/

namespace Metric

/-- Explicit Hu–Jiang–Li polar grid on `EuclideanSpace ℝ (Fin n)` with mesh parameter `m`,
discretizing the first `n - 2` colatitudes on `{kπ / m : k = 0, ..., m}` and the final azimuth on
`{kπ / m : k = 0, ..., 2m - 1}`. -/
noncomputable def polarGridHittingSet (n m : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  Finset.univ.image fun idx : (Fin (n - 2) → Fin (m + 1)) × Fin (2 * m) ↦
    EuclideanSpace.polarSphere fun k : Fin (n - 1) ↦
      if hk : k.1 < n - 2 then (idx.1 ⟨k.1, hk⟩ : ℝ) * Real.pi / (m : ℝ)
      else (idx.2 : ℝ) * Real.pi / (m : ℝ)

/-- Definitional unfolding of `Metric.polarGridHittingSet`. -/
theorem polarGridHittingSet_def (n m : ℕ) :
    polarGridHittingSet n m =
      Finset.univ.image fun idx : (Fin (n - 2) → Fin (m + 1)) × Fin (2 * m) ↦
        EuclideanSpace.polarSphere fun k : Fin (n - 1) ↦
          if hk : k.1 < n - 2 then (idx.1 ⟨k.1, hk⟩ : ℝ) * Real.pi / (m : ℝ)
          else (idx.2 : ℝ) * Real.pi / (m : ℝ) :=
  (rfl)

/-- Membership characterization for `Metric.polarGridHittingSet`. -/
@[simp, grind =]
theorem mem_polarGridHittingSet {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polarGridHittingSet n m ↔
      ∃ (a : Fin (n - 2) → Fin (m + 1)) (b : Fin (2 * m)),
        EuclideanSpace.polarSphere (fun k : Fin (n - 1) ↦
          if hk : k.1 < n - 2 then (a ⟨k.1, hk⟩ : ℝ) * Real.pi / (m : ℝ)
          else (b : ℝ) * Real.pi / (m : ℝ)) = x := by
  rw [polarGridHittingSet_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, _, rfl⟩
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨(a, b), Finset.mem_univ _, rfl⟩

/-- Upper bound `2 * m * (m + 1) ^ (n - 2)` on the cardinality of
`Metric.polarGridHittingSet n m`. -/
theorem card_polarGridHittingSet_le (n m : ℕ) :
    (polarGridHittingSet n m).card ≤ 2 * m * (m + 1) ^ (n - 2) := by
  rw [polarGridHittingSet_def]
  calc
    (Finset.univ.image _).card
        ≤ (Finset.univ : Finset ((Fin (n - 2) → Fin (m + 1)) × Fin (2 * m))).card :=
          Finset.card_image_le
    _ = (m + 1) ^ (n - 2) * (2 * m) := by simp
    _ = 2 * m * (m + 1) ^ (n - 2) := mul_comm _ _

private lemma exists_nearest_grid_nat {u : ℝ} {M : ℕ} (hu0 : 0 ≤ u) (huM : u ≤ M) :
    ∃ j : ℕ, j ≤ M ∧ |u - (j : ℝ)| ≤ 1 / 2 := by
  refine ⟨⌊u + 1 / 2⌋₊, ?_, ?_⟩
  · have hlt : (⌊u + 1 / 2⌋₊ : ℝ) < (M : ℝ) + 1 :=
      (Nat.floor_le (by linarith)).trans_lt (by linarith)
    have hnat : ⌊u + 1 / 2⌋₊ < M + 1 := by exact_mod_cast hlt
    omega
  · have hle : (⌊u + 1 / 2⌋₊ : ℝ) ≤ u + 1 / 2 := Nat.floor_le (by linarith)
    have hgt : u + 1 / 2 < (⌊u + 1 / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith

private lemma one_sub_cos_le_of_nearest {m j : ℕ} (hm : 0 < (m : ℝ)) {t : ℝ}
    (ht : |(m : ℝ) * t / Real.pi - (j : ℝ)| ≤ 1 / 2) :
    1 - Real.cos (t - (j : ℝ) * Real.pi / (m : ℝ)) ≤ Real.pi ^ 2 / (8 * (m : ℝ) ^ 2) := by
  have heq : t - (j : ℝ) * Real.pi / (m : ℝ) =
      (Real.pi / (m : ℝ)) * ((m : ℝ) * t / Real.pi - (j : ℝ)) := by
    field_simp
  have hdiff : |t - (j : ℝ) * Real.pi / (m : ℝ)| ≤ Real.pi / (2 * (m : ℝ)) := by
    rw [heq, abs_mul, abs_of_pos (div_pos Real.pi_pos hm)]
    calc
      Real.pi / (m : ℝ) * |(m : ℝ) * t / Real.pi - (j : ℝ)|
          ≤ Real.pi / (m : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left ht (div_pos Real.pi_pos hm).le
      _ = Real.pi / (2 * (m : ℝ)) := by ring
  have hsq : (t - (j : ℝ) * Real.pi / (m : ℝ)) ^ 2 ≤ (Real.pi / (2 * (m : ℝ))) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t - (j : ℝ) * Real.pi / (m : ℝ))
  have hdiv : (Real.pi / (2 * (m : ℝ))) ^ 2 / 2 = Real.pi ^ 2 / (8 * (m : ℝ) ^ 2) := by ring
  linarith

/-- For `2 ≤ n` and `1 ≤ m`, `Metric.polarGridHittingSet n m` is a spherical
`(1 - π ^ 2 * (n - 1) / (8 * m ^ 2))`-hitting set on `EuclideanSpace ℝ (Fin n)`. -/
theorem isSphericalHittingSet_polarGridHittingSet {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    IsSphericalHittingSet (1 - Real.pi ^ 2 * ((n : ℝ) - 1) / (8 * (m : ℝ) ^ 2))
      (polarGridHittingSet n m : Set (EuclideanSpace ℝ (Fin n))) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [isSphericalHittingSet_iff]
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases mem_polarGridHittingSet.1 (Finset.mem_coe.1 hg) with ⟨_, _, rfl⟩
    exact EuclideanSpace.polarSphere_mem_sphere (by omega) _
  · intro x hx
    obtain ⟨φ, hφ₁, hφ₂, rfl⟩ := EuclideanSpace.exists_polarSphere_eq_of_mem_sphere hn hx
    have hgrid₁ : ∀ k : Fin (n - 2), ∃ a : Fin (m + 1),
        1 - Real.cos (φ ⟨k.1, by omega⟩ - (a : ℝ) * Real.pi / (m : ℝ)) ≤
          Real.pi ^ 2 / (8 * (m : ℝ) ^ 2) := by
      intro k
      have hk := hφ₁ ⟨k.1, by omega⟩ (by simp; omega)
      have hu0 : 0 ≤ (m : ℝ) * φ ⟨k.1, by omega⟩ / Real.pi :=
        div_nonneg (mul_nonneg hmpos.le hk.1) Real.pi_pos.le
      have huM : (m : ℝ) * φ ⟨k.1, by omega⟩ / Real.pi ≤ (m : ℕ) := by
        rw [div_le_iff₀ Real.pi_pos]
        exact mul_le_mul_of_nonneg_left hk.2 hmpos.le
      obtain ⟨j, hjM, hj_dist⟩ := exists_nearest_grid_nat hu0 huM
      exact ⟨⟨j, Nat.lt_succ_of_le hjM⟩, one_sub_cos_le_of_nearest hmpos hj_dist⟩
    let a : Fin (n - 2) → Fin (m + 1) := fun k ↦ Classical.choose (hgrid₁ k)
    have ha_spec : ∀ k : Fin (n - 2),
        1 - Real.cos (φ ⟨k.1, by omega⟩ - (a k : ℝ) * Real.pi / (m : ℝ)) ≤
          Real.pi ^ 2 / (8 * (m : ℝ) ^ 2) := fun k ↦ Classical.choose_spec (hgrid₁ k)
    have hu0_last : 0 ≤ (m : ℝ) * φ ⟨n - 2, by omega⟩ / Real.pi :=
      div_nonneg (mul_nonneg hmpos.le hφ₂.1) Real.pi_pos.le
    have huM_last : (m : ℝ) * φ ⟨n - 2, by omega⟩ / Real.pi ≤ ((2 * m : ℕ) : ℝ) := by
      push_cast
      rw [div_le_iff₀ Real.pi_pos]
      linarith [mul_le_mul_of_nonneg_left hφ₂.2 hmpos.le]
    obtain ⟨j_last, hj_last_le, hj_last_dist⟩ := exists_nearest_grid_nat hu0_last huM_last
    have hb_exists : ∃ b : Fin (2 * m),
        1 - Real.cos (φ ⟨n - 2, by omega⟩ - (b : ℝ) * Real.pi / (m : ℝ)) ≤
          Real.pi ^ 2 / (8 * (m : ℝ) ^ 2) := by
      by_cases hjlt : j_last < 2 * m
      · exact ⟨⟨j_last, hjlt⟩, one_sub_cos_le_of_nearest hmpos hj_last_dist⟩
      · have hj_eq : j_last = 2 * m := by omega
        subst hj_eq
        refine ⟨⟨0, by omega⟩, ?_⟩
        have hbound := one_sub_cos_le_of_nearest hmpos hj_last_dist
        have harg : φ ⟨n - 2, by omega⟩ - ((2 * m : ℕ) : ℝ) * Real.pi / (m : ℝ) =
            φ ⟨n - 2, by omega⟩ - 2 * Real.pi := by
          push_cast; field_simp
        have hper : Real.cos (φ ⟨n - 2, by omega⟩ -
            ((⟨0, by omega⟩ : Fin (2 * m)) : ℝ) * Real.pi / (m : ℝ)) =
            Real.cos (φ ⟨n - 2, by omega⟩ - 2 * Real.pi) := by
          simp [Real.cos_sub_two_pi]
        rw [harg] at hbound
        rwa [hper]
    obtain ⟨b, hb_bound⟩ := hb_exists
    let θ : Fin (n - 1) → ℝ := fun k ↦
      if hk : k.1 < n - 2 then (a ⟨k.1, hk⟩ : ℝ) * Real.pi / (m : ℝ)
      else (b : ℝ) * Real.pi / (m : ℝ)
    refine ⟨EuclideanSpace.polarSphere θ,
      Finset.mem_coe.2 (mem_polarGridHittingSet.2 ⟨a, b, rfl⟩), ?_⟩
    have hsin : ∀ k : Fin (n - 1), k.1 + 1 < n - 1 →
        0 ≤ Real.sin (φ k) ∧ 0 ≤ Real.sin (θ k) := by
      intro k hk
      have hk_lt : k.1 < n - 2 := by omega
      refine ⟨?_, ?_⟩
      · have hmem := hφ₁ k hk
        exact Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 hmem.2
      · have hθk : θ k = (a ⟨k.1, hk_lt⟩ : ℝ) * Real.pi / (m : ℝ) := dite_eq_left hk_lt
        rw [hθk]
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · positivity
        · have ha_le : ((a ⟨k.1, hk_lt⟩ : ℕ) : ℝ) ≤ m := by
            exact_mod_cast Nat.le_of_lt_succ (a ⟨k.1, hk_lt⟩).isLt
          rw [div_le_iff₀ hmpos]
          nlinarith [Real.pi_pos]
    have hterm : ∀ k : Fin (n - 1),
        1 - Real.cos (φ k - θ k) ≤ Real.pi ^ 2 / (8 * (m : ℝ) ^ 2) := by
      intro k
      by_cases hk : k.1 < n - 2
      · have hθk : θ k = (a ⟨k.1, hk⟩ : ℝ) * Real.pi / (m : ℝ) := dite_eq_left hk
        rw [hθk]
        exact ha_spec ⟨k.1, hk⟩
      · have hk_lt := k.isLt
        have hk_last : k = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hθk : θ k = (b : ℝ) * Real.pi / (m : ℝ) := dite_eq_right hk
        rw [hθk, hk_last]
        exact hb_bound
    have hsum := (EuclideanSpace.one_sub_inner_polarSphere_le hn hsin).trans
      (Finset.sum_le_sum fun k _ ↦ hterm k)
    have hcard_sum : ∑ _k : Fin (n - 1), Real.pi ^ 2 / (8 * (m : ℝ) ^ 2) =
        Real.pi ^ 2 * ((n : ℝ) - 1) / (8 * (m : ℝ) ^ 2) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
      ring
    linarith

/-- For any dimension `n ≥ 2` and any threshold `τ < 1`, choosing a sufficiently fine mesh
`m ≥ 1` makes `Metric.polarGridHittingSet n m` a `τ`-hitting set. -/
theorem exists_polarGridHittingSet_of_lt_one {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : τ < 1) :
    ∃ m : ℕ, 1 ≤ m ∧
      IsSphericalHittingSet τ (polarGridHittingSet n m : Set (EuclideanSpace ℝ (Fin n))) := by
  let C : ℝ := Real.pi ^ 2 * ((n : ℝ) - 1) / (8 * (1 - τ))
  let m : ℕ := ⌈C⌉₊ + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ
  have hC_le : C ≤ (m : ℝ) ^ 2 := by
    have h1 : C ≤ (m : ℝ) :=
      (Nat.le_ceil C).trans (by exact_mod_cast Nat.le_succ ⌈C⌉₊)
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact h1.trans h2
  have hτ_le : τ ≤ 1 - Real.pi ^ 2 * ((n : ℝ) - 1) / (8 * (m : ℝ) ^ 2) := by
    have hmul : Real.pi ^ 2 * ((n : ℝ) - 1) ≤ 8 * (1 - τ) * (m : ℝ) ^ 2 := by
      have hdiv := (div_le_iff₀ (by positivity : 0 < 8 * (1 - τ))).1 hC_le
      linarith
    have hdiv2 : Real.pi ^ 2 * ((n : ℝ) - 1) / (8 * (m : ℝ) ^ 2) ≤ 1 - τ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  exact ⟨m, hm, (isSphericalHittingSet_polarGridHittingSet hn hm).mono_tau hτ_le⟩

/-! ### Concrete Nontrivial Witnesses and Sharpness Checks -/

private lemma inner_polarSphere_fin_two (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ⟪x, EuclideanSpace.polarSphere (n := 2) (fun _ ↦ θ)⟫ =
      x 0 * Real.cos θ + x 1 * Real.sin θ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  have h0 : EuclideanSpace.polarSphere (n := 2) (fun _ ↦ θ) 0 = Real.cos θ :=
    EuclideanSpace.polarSphere_apply_zero (n := 2) le_rfl _
  have h1 : EuclideanSpace.polarSphere (n := 2) (fun _ ↦ θ) 1 = Real.sin θ := by
    rw [show (1 : Fin 2) = ⟨2 - 1, by omega⟩ from rfl,
      EuclideanSpace.polarSphere_apply_last (n := 2) (by omega)]
    simp
  simp only [Real.inner_apply, h0, h1]

private lemma polarGridAngle_fin_two {m : ℕ} (a : Fin (2 - 2) → Fin (m + 1)) (b : Fin (2 * m)) :
    (fun k : Fin (2 - 1) ↦
      if hk : k.1 < 2 - 2 then (a ⟨k.1, hk⟩ : ℝ) * Real.pi / (m : ℝ)
      else (b : ℝ) * Real.pi / (m : ℝ)) =
      fun _ ↦ (b : ℝ) * Real.pi / (m : ℝ) := by
  funext k
  split_ifs with hk
  · exact absurd hk (by omega)
  · rfl

private lemma cos_fin4_two_two : Real.cos (((2 : Fin 4) : ℝ) * Real.pi / 2) = -1 := by
  have h2 : (((2 : Fin 4) : ℝ) * Real.pi / 2) = Real.pi := by norm_num
  rw [h2, Real.cos_pi]

private lemma sin_fin4_two_two : Real.sin (((2 : Fin 4) : ℝ) * Real.pi / 2) = 0 := by
  have h2 : (((2 : Fin 4) : ℝ) * Real.pi / 2) = Real.pi := by norm_num
  rw [h2, Real.sin_pi]

private lemma cos_fin4_three_two : Real.cos (((3 : Fin 4) : ℝ) * Real.pi / 2) = 0 := by
  have h3 : (((3 : Fin 4) : ℝ) * Real.pi / 2) = Real.pi / 2 + Real.pi := by norm_num; ring
  rw [h3, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

private lemma sin_fin4_three_two : Real.sin (((3 : Fin 4) : ℝ) * Real.pi / 2) = -1 := by
  have h3 : (((3 : Fin 4) : ℝ) * Real.pi / 2) = Real.pi / 2 + Real.pi := by norm_num; ring
  rw [h3, Real.sin_add_pi, Real.sin_pi_div_two]

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the 4-point polar grid
`Metric.polarGridHittingSet 2 2` is a `(√2 / 2)`-hitting set on the unit circle. -/
theorem isSphericalHittingSet_polarGridHittingSet_two_two :
    IsSphericalHittingSet (√2 / 2)
      (polarGridHittingSet 2 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [isSphericalHittingSet_iff]
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases mem_polarGridHittingSet.1 (Finset.mem_coe.1 hg) with ⟨_, _, rfl⟩
    exact EuclideanSpace.polarSphere_mem_sphere (by omega) _
  · intro x hx
    have hsq : (x 0) ^ 2 + (x 1) ^ 2 = 1 := by
      have hx1 := mem_sphere_zero_iff_norm.1 hx
      have h2 : ‖x‖ ^ 2 = 1 := by rw [hx1, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h2
      exact h2
    have hmem_pt : ∀ b : Fin 4,
        EuclideanSpace.polarSphere (n := 2) (fun _ ↦ (b : ℝ) * Real.pi / ((2 : ℕ) : ℝ)) ∈
          (polarGridHittingSet 2 2 : Set (EuclideanSpace ℝ (Fin 2))) := fun b ↦ by
      rw [Finset.mem_coe, mem_polarGridHittingSet]
      refine ⟨Fin.elim0, b, ?_⟩
      rw [polarGridAngle_fin_two (m := 2)]
    have hsqrt_le : ∀ {t : ℝ}, 1 / 2 ≤ t ^ 2 → √2 / 2 ≤ |t| := fun {t} ht ↦ by
      have hnonneg : (0 : ℝ) ≤ √2 / 2 := by positivity
      rw [← sq_le_sq₀ hnonneg (abs_nonneg t), sq_abs, div_pow, Real.sq_sqrt zero_le_two]
      linarith
    rcases le_or_gt (1 / 2 : ℝ) ((x 0) ^ 2) with hx0 | hx0
    · have hax0 := hsqrt_le hx0
      rcases le_or_gt 0 (x 0) with hsign | hsign
      · refine ⟨EuclideanSpace.polarSphere (n := 2)
            (fun _ ↦ ((0 : Fin 4) : ℝ) * Real.pi / ((2 : ℕ) : ℝ)), hmem_pt 0, ?_⟩
        rw [inner_polarSphere_fin_two]
        rw [abs_of_nonneg hsign] at hax0
        simpa using hax0
      · refine ⟨EuclideanSpace.polarSphere (n := 2)
            (fun _ ↦ ((2 : Fin 4) : ℝ) * Real.pi / ((2 : ℕ) : ℝ)), hmem_pt 2, ?_⟩
        rw [inner_polarSphere_fin_two]
        norm_num only [Nat.cast_ofNat]
        rw [cos_fin4_two_two, sin_fin4_two_two]
        rw [abs_of_neg hsign] at hax0
        linarith
    · have hx1 : 1 / 2 ≤ (x 1) ^ 2 := by linarith
      have hax1 := hsqrt_le hx1
      rcases le_or_gt 0 (x 1) with hsign | hsign
      · refine ⟨EuclideanSpace.polarSphere (n := 2)
            (fun _ ↦ ((1 : Fin 4) : ℝ) * Real.pi / ((2 : ℕ) : ℝ)), hmem_pt 1, ?_⟩
        rw [inner_polarSphere_fin_two]
        norm_num only [Nat.cast_ofNat]
        rw [abs_of_nonneg hsign] at hax1
        simpa using hax1
      · refine ⟨EuclideanSpace.polarSphere (n := 2)
            (fun _ ↦ ((3 : Fin 4) : ℝ) * Real.pi / ((2 : ℕ) : ℝ)), hmem_pt 3, ?_⟩
        rw [inner_polarSphere_fin_two]
        norm_num only [Nat.cast_ofNat]
        rw [cos_fin4_three_two, sin_fin4_three_two]
        rw [abs_of_neg hsign] at hax1
        linarith

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `Metric.polarGridHittingSet 2 2` spans `ℝ²`. -/
theorem span_polarGridHittingSet_two_two :
    Submodule.span ℝ (polarGridHittingSet 2 2 : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ :=
  isSphericalHittingSet_polarGridHittingSet_two_two.span_eq_top (by positivity)

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the closed ball of radius `√2 / 2` lies inside
`convexHull ℝ (Metric.polarGridHittingSet 2 2 : Set _)`. -/
theorem closedBall_subset_convexHull_polarGridHittingSet_two_two :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) (√2 / 2) ⊆
      convexHull ℝ (polarGridHittingSet 2 2 : Set (EuclideanSpace ℝ (Fin 2))) :=
  isSphericalHittingSet_polarGridHittingSet_two_two.closedBall_subset_convexHull

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: `Metric.polarGridHittingSet 2 2` is not a
`(9 / 10)`-hitting set (witnessed at `(√2 / 2, √2 / 2)`). -/
theorem not_isSphericalHittingSet_polarGridHittingSet_two_two :
    ¬ IsSphericalHittingSet (9 / 10)
      (polarGridHittingSet 2 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hhit
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![√2 / 2, √2 / 2]
  have hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (√2 / 2) ^ 2 + (√2 / 2) ^ 2 = 1
    rw [div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  obtain ⟨a, ha, hle⟩ := hhit.exists_inner_ge hx
  rcases mem_polarGridHittingSet.1 (Finset.mem_coe.1 ha) with ⟨a', b, rfl⟩
  have hlt : √2 / 2 < (9 / 10 : ℝ) := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity), div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  rw [polarGridAngle_fin_two (m := 2), inner_polarSphere_fin_two] at hle
  rcases b with ⟨b, hb⟩
  change (√2 / 2) * Real.cos ((b : ℝ) * Real.pi / ((2 : ℕ) : ℝ)) +
      (√2 / 2) * Real.sin ((b : ℝ) * Real.pi / ((2 : ℕ) : ℝ)) ≥ 9 / 10 at hle
  norm_num only [Nat.cast_ofNat] at hle
  interval_cases b
  · simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_one, Real.sin_zero,
      mul_zero, add_zero] at hle
    linarith
  · simp only [Nat.cast_one, one_mul, Real.cos_pi_div_two, mul_zero, Real.sin_pi_div_two,
      mul_one, zero_add] at hle
    linarith
  · norm_num only [Nat.cast_ofNat] at hle
    have hcos2 : Real.cos ((2 : ℝ) * Real.pi / 2) = -1 := by
      rw [show (2 : ℝ) * Real.pi / 2 = Real.pi by ring, Real.cos_pi]
    have hsin2 : Real.sin ((2 : ℝ) * Real.pi / 2) = 0 := by
      rw [show (2 : ℝ) * Real.pi / 2 = Real.pi by ring, Real.sin_pi]
    rw [hcos2, hsin2] at hle
    linarith [Real.sqrt_nonneg 2]
  · norm_num only [Nat.cast_ofNat] at hle
    have hcos3 : Real.cos ((3 : ℝ) * Real.pi / 2) = 0 := by
      rw [show (3 : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    have hsin3 : Real.sin ((3 : ℝ) * Real.pi / 2) = -1 := by
      rw [show (3 : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [hcos3, hsin3] at hle
    linarith [Real.sqrt_nonneg 2]

/-- Degenerate boundary witness in dimension `0`: the empty set is vacuously a `1`-hitting set on
`EuclideanSpace ℝ (Fin 0)` because the unit sphere in `ℝ⁰` is empty. -/
theorem isSphericalHittingSet_empty_fin_zero :
    IsSphericalHittingSet 1 (∅ : Set (EuclideanSpace ℝ (Fin 0))) := by
  rw [isSphericalHittingSet_iff]
  refine ⟨Set.empty_subset _, fun x hx ↦ ?_⟩
  rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero] at hx
  exact absurd hx zero_ne_one

/-- Sharpness of the nontriviality/nonemptiness hypothesis in
`Metric.IsSphericalHittingSet.closedBall_subset_convexHull`: in `EuclideanSpace ℝ (Fin 0)`,
the empty set is a `1`-hitting set, yet `0 ∈ closedBall 0 1` while `0 ∉ convexHull ℝ ∅`. -/
theorem not_closedBall_subset_convexHull_empty_fin_zero :
    ¬ closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 ⊆
      convexHull ℝ ((∅ : Finset (EuclideanSpace ℝ (Fin 0))) : Set (EuclideanSpace ℝ (Fin 0))) := by
  intro hsub
  have h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 :=
    mem_closedBall_self zero_le_one
  simpa using hsub h0

end Metric

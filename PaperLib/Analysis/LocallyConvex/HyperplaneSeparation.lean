module

public import PaperLib.Combinatorics.Polytope.CubeCover.AffineHyperplane

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Affine Level Sets, Closedness, and Closed Hyperplane Separation

Linear-functional characterizations of affine hyperplanes over division rings, closedness
criteria over nontrivially normed fields, closed hyperplane separation of nonempty affine
subspaces and disjoint nonempty open convex sets in real topological vector spaces, and examples
and sharpness counterexamples.

## Main declarations

- `AffineSubspace.levelSet`: the affine level set `{x : E | f x = c}` of a `K`-linear
  functional `f : E →ₗ[K] K` at scalar level `c : K`.
- `AffineSubspace.isHyperplane_levelSet`,
  `AffineSubspace.isHyperplane_iff_exists_linearMap_eq`: a nonzero linear functional defines an
  affine hyperplane, and every affine hyperplane over a division ring arises as a level set of a
  nonzero linear functional.
- `AffineSubspace.isClosed_iff_isClosed_direction`, `AffineSubspace.isClosed_levelSet_iff`,
  `AffineSubspace.isClosed_isHyperplane_iff_exists_strongDual_eq`: topological closedness of a
  nonempty affine subspace reduces to closedness of its direction submodule, and closed affine
  hyperplanes over a nontrivially normed field correspond to level sets of nonzero continuous
  linear functionals `f : StrongDual K E`.
- `AffineSubspace.exists_strongDual_hyperplane_superset_disjoint`,
  `AffineSubspace.exists_closed_hyperplane_superset_disjoint`: closed hyperplane separation of a
  nonempty affine subspace `M` from a disjoint nonempty open convex set `G` in a real
  topological vector space.
- `AffineSubspace.exists_euclideanFinTwo_closed_hyperplane_separation`,
  `AffineSubspace.exists_disjoint_empty_convex_no_hyperplane_superset`,
  `AffineSubspace.exists_disjoint_empty_affineSubspace_no_hyperplane_disjoint`,
  `AffineSubspace.exists_euclideanFinTwo_nonopen_convex_no_hyperplane_separation`:
  concrete planar separation example and sharpness counterexamples demonstrating necessity of
  nonemptiness of `G`, nonemptiness of `M`, and openness of `G`.
-/

public section

namespace AffineSubspace

open PaperLib.AffineSubspace (IsHyperplane)

/-! ### 1. Level-Set Hyperplanes Over Division Rings -/

section Ring

variable {K E : Type*} [Ring K] [AddCommGroup E] [Module K E]

/-- The affine level set `{x : E | f x = c}` of a `K`-linear functional `f : E →ₗ[K] K` at
scalar `c : K`. -/
def levelSet (f : E →ₗ[K] K) (c : K) : AffineSubspace K E where
  carrier := {x : E | f x = c}
  smul_vsub_vadd_mem' t p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    change f (t • (p₁ -ᵥ p₂) +ᵥ p₃) = c
    rw [vadd_eq_add, vsub_eq_sub, map_add, map_smul, map_sub]
    have h₁ : f p₁ = c := hp₁
    have h₂ : f p₂ = c := hp₂
    have h₃ : f p₃ = c := hp₃
    rw [h₁, h₂, h₃, sub_self, smul_zero, zero_add]

/-- Definitional unfolding of `AffineSubspace.levelSet`. -/
lemma levelSet_def (f : E →ₗ[K] K) (c : K) :
    (levelSet f c : Set E) = {x : E | f x = c} := by rfl

/-- Membership characterization for `AffineSubspace.levelSet`. -/
@[simp, grind =] lemma mem_levelSet_iff {f : E →ₗ[K] K} {c : K} {x : E} :
    x ∈ levelSet f c ↔ f x = c := Iff.rfl

end Ring

section DivisionRing

variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]

/-- Every level set of a nonzero linear functional `f : E →ₗ[K] K` is nonempty. -/
lemma levelSet_nonempty_of_ne_zero {f : E →ₗ[K] K} (hf : f ≠ 0) (c : K) :
    (levelSet f c : Set E).Nonempty := by
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_ne_zero hf c
  exact ⟨x, hx⟩

/-- For a nonzero linear functional `f : E →ₗ[K] K`, the direction submodule of `levelSet f c`
is `LinearMap.ker f`. -/
lemma direction_levelSet_of_ne_zero {f : E →ₗ[K] K} (hf : f ≠ 0) (c : K) :
    (levelSet f c).direction = LinearMap.ker f := by
  obtain ⟨p₀, hp₀⟩ := levelSet_nonempty_of_ne_zero hf c
  have hp₀' : p₀ ∈ levelSet f c := hp₀
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hv' : v +ᵥ p₀ ∈ levelSet f c := vadd_mem_of_mem_direction hv hp₀'
    rw [mem_levelSet_iff, vadd_eq_add, map_add, mem_levelSet_iff.mp hp₀'] at hv'
    exact add_eq_right.mp hv'
  · have hv0 : f v = 0 := hv
    have hpv : v +ᵥ p₀ ∈ levelSet f c := by
      rw [mem_levelSet_iff, vadd_eq_add, map_add, hv0, zero_add]
      exact hp₀'
    simpa [vsub_eq_sub] using vsub_mem_direction hpv hp₀'

/-- Every level set of a nonzero linear functional `f : E →ₗ[K] K` is an affine hyperplane. -/
theorem isHyperplane_levelSet {f : E →ₗ[K] K} (hf : f ≠ 0) (c : K) :
    IsHyperplane (levelSet f c) := by
  refine ⟨levelSet_nonempty_of_ne_zero hf c, ?_⟩
  rw [direction_levelSet_of_ne_zero hf c]
  exact LinearMap.isCoatom_ker_of_surjective (LinearMap.surjective_of_ne_zero hf)

/-- An affine subspace `H` over a division ring `K` is an affine hyperplane if and only if
`H = levelSet f c` for some nonzero linear functional `f : E →ₗ[K] K` and scalar `c : K`. -/
theorem isHyperplane_iff_exists_linearMap_eq {H : AffineSubspace K E} :
    IsHyperplane H ↔ ∃ (f : E →ₗ[K] K) (c : K), f ≠ 0 ∧ H = levelSet f c := by
  refine ⟨fun hH ↦ ?_, fun ⟨f, c, hf, hEq⟩ ↦ hEq ▸ isHyperplane_levelSet hf c⟩
  obtain ⟨p₀, hp₀⟩ := hH.nonempty
  have : IsSimpleModule K (E ⧸ H.direction) :=
    isSimpleModule_iff_isCoatom.mpr hH.isCoatom_direction
  have : Nontrivial (E ⧸ H.direction) := IsSimpleModule.nontrivial K (E ⧸ H.direction)
  obtain ⟨y, hy0⟩ := exists_ne (0 : E ⧸ H.direction)
  let φ : K →ₗ[K] E ⧸ H.direction := LinearMap.toSpanSingleton K (E ⧸ H.direction) y
  have hφ0 : φ ≠ 0 := by
    intro h0
    apply hy0
    have h1 := LinearMap.congr_fun h0 1
    simpa [φ] using h1
  let e : K ≃ₗ[K] E ⧸ H.direction :=
    LinearEquiv.ofBijective φ (LinearMap.bijective_of_ne_zero hφ0)
  let f : E →ₗ[K] K := e.symm.toLinearMap.comp H.direction.mkQ
  have hf_surj : Function.Surjective f :=
    e.symm.surjective.comp (Submodule.mkQ_surjective H.direction)
  have hf0 : f ≠ 0 := by
    obtain ⟨x, hx⟩ := hf_surj 1
    intro h0
    rw [h0, LinearMap.zero_apply] at hx
    exact zero_ne_one hx
  have hker : LinearMap.ker f = H.direction := by
    ext x
    simp [f]
  refine ⟨f, f p₀, hf0, ?_⟩
  ext x
  rw [mem_levelSet_iff, ← vsub_right_mem_direction_iff_mem hp₀, ← hker, LinearMap.mem_ker,
    vsub_eq_sub, map_sub, sub_eq_zero]

end DivisionRing

/-! ### 2. Closedness of Affine Subspaces and Hyperplanes -/

section TopologicalAffine

variable {K E : Type*} [Ring K] [AddCommGroup E] [Module K E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- A nonempty affine subspace in a topological additive group is closed if and only if its
direction submodule is closed. -/
theorem isClosed_iff_isClosed_direction {H : AffineSubspace K E} (hH : (H : Set E).Nonempty) :
    IsClosed (H : Set E) ↔ IsClosed (H.direction : Set E) := by
  obtain ⟨p₀, hp₀⟩ := hH
  refine ⟨fun hclosed ↦ ?_, fun hclosed ↦ ?_⟩
  · have hdir : (H.direction : Set E) = (fun v : E ↦ v + p₀) ⁻¹' (H : Set E) := by
      ext v
      refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
      · simpa [vadd_eq_add] using vadd_mem_of_mem_direction hv hp₀
      · simpa [vsub_eq_sub] using vsub_mem_direction hv hp₀
    rw [hdir]
    exact hclosed.preimage (continuous_id.add continuous_const)
  · have hset : (H : Set E) = (fun x : E ↦ x - p₀) ⁻¹' (H.direction : Set E) := by
      ext x
      rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, ← vsub_eq_sub]
      exact (vsub_right_mem_direction_iff_mem hp₀ x).symm
    rw [hset]
    exact hclosed.preimage (continuous_id.sub continuous_const)

end TopologicalAffine

section NormedFieldTVS

variable {K E : Type*} [NontriviallyNormedField K] [AddCommGroup E] [Module K E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul K E]

/-- Over a nontrivially normed field, a level set of a nonzero linear functional
`f : E →ₗ[K] K` is closed if and only if `f` is continuous. -/
theorem isClosed_levelSet_iff {f : E →ₗ[K] K} (hf : f ≠ 0) (c : K) :
    IsClosed (levelSet f c : Set E) ↔ Continuous f := by
  rw [isClosed_iff_isClosed_direction (levelSet_nonempty_of_ne_zero hf c),
    direction_levelSet_of_ne_zero hf c, ← LinearMap.continuous_iff_isClosed_ker]

/-- Over a nontrivially normed field, an affine subspace `H` is a closed affine hyperplane if
and only if `H = levelSet f.toLinearMap c` for some nonzero `f : StrongDual K E` and
`c : K`. -/
theorem isClosed_isHyperplane_iff_exists_strongDual_eq {H : AffineSubspace K E} :
    IsClosed (H : Set E) ∧ IsHyperplane H ↔
      ∃ (f : StrongDual K E) (c : K), f ≠ 0 ∧ H = levelSet f.toLinearMap c := by
  refine ⟨fun ⟨hclosed, hH⟩ ↦ ?_, fun ⟨f, c, hf0, hEq⟩ ↦ ?_⟩
  · obtain ⟨g, c, hg0, rfl⟩ := isHyperplane_iff_exists_linearMap_eq.mp hH
    have hg_cont : Continuous g := (isClosed_levelSet_iff hg0 c).mp hclosed
    refine ⟨⟨g, hg_cont⟩, c, fun h0 ↦ hg0 ?_, rfl⟩
    ext x
    have hx := DFunLike.congr_fun h0 x
    simpa using hx
  · subst hEq
    have hf_lin : f.toLinearMap ≠ 0 := by
      intro h0
      exact hf0 (ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h0 x)
    exact ⟨(isClosed_levelSet_iff hf_lin c).mpr f.continuous, isHyperplane_levelSet hf_lin c⟩

end NormedFieldTVS

/-! ### 3. Closed Hyperplane Separation in Real Topological Vector Spaces -/

section RealTVS

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- In a real topological vector space, a nonempty affine subspace `M` disjoint from a nonempty
open convex set `G` lies in a level set `levelSet f.toLinearMap c` of a nonzero continuous
linear functional `f : StrongDual ℝ E` satisfying `f a < c` for all `a ∈ G`. -/
theorem exists_strongDual_hyperplane_superset_disjoint
    (M : AffineSubspace ℝ E) (hM : (M : Set E).Nonempty)
    {G : Set E} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G) (hG_open : IsOpen G)
    (hdisj : Disjoint (M : Set E) G) :
    ∃ (f : StrongDual ℝ E) (c : ℝ),
      f ≠ 0 ∧ (M : Set E) ⊆ levelSet f.toLinearMap c ∧
      Disjoint (levelSet f.toLinearMap c : Set E) G ∧ ∀ a ∈ G, f a < c := by
  obtain ⟨f, u, hG_lt, hM_ge⟩ :=
    geometric_hahn_banach_open hG_conv hG_open M.convex hdisj.symm
  obtain ⟨x₀, hx₀⟩ := hM
  let c : ℝ := f x₀
  have huc : u ≤ c := hM_ge x₀ hx₀
  have hM_eq : ∀ b ∈ (M : Set E), f b = c := by
    intro b hb
    have hdiff0 : f (b - x₀) = 0 := by
      by_contra hne
      let t : ℝ := (u - c - 1) / f (b - x₀)
      have hmem : t • (b - x₀) + x₀ ∈ (M : Set E) := by
        simpa [vsub_eq_sub, vadd_eq_add] using M.smul_vsub_vadd_mem t hb hx₀ hx₀
      have hge := hM_ge _ hmem
      have hval : f (t • (b - x₀) + x₀) = u - 1 := by
        rw [map_add, map_smul, smul_eq_mul]
        dsimp only [t, c]
        rw [div_mul_cancel₀ _ hne]
        ring
      linarith
    rw [map_sub, sub_eq_zero] at hdiff0
    exact hdiff0
  have hM_sub : (M : Set E) ⊆ levelSet f.toLinearMap c := fun b hb ↦ by
    rw [SetLike.mem_coe, mem_levelSet_iff]
    exact hM_eq b hb
  have hG_strict : ∀ a ∈ G, f a < c := fun a ha ↦ (hG_lt a ha).trans_le huc
  have hdisj_lvl : Disjoint (levelSet f.toLinearMap c : Set E) G :=
    Set.disjoint_left.mpr fun a ha_lvl ha_G ↦ by
      have hfa : f a = c := mem_levelSet_iff.mp ha_lvl
      linarith [hG_strict a ha_G]
  obtain ⟨a₀, ha₀⟩ := hG_ne
  have hf0 : f ≠ 0 := by
    have ha₀_lt := hG_strict a₀ ha₀
    intro h0
    dsimp only [c] at ha₀_lt
    rw [h0] at ha₀_lt
    simp at ha₀_lt
  exact ⟨f, c, hf0, hM_sub, hdisj_lvl, hG_strict⟩

/-- In a real topological vector space, every nonempty affine subspace `M` disjoint from a
nonempty open convex set `G` is contained in a closed affine hyperplane `H₁` disjoint from
`G`. -/
theorem exists_closed_hyperplane_superset_disjoint
    (M : AffineSubspace ℝ E) (hM : (M : Set E).Nonempty)
    {G : Set E} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G) (hG_open : IsOpen G)
    (hdisj : Disjoint (M : Set E) G) :
    ∃ H₁ : AffineSubspace ℝ E,
      IsHyperplane H₁ ∧ IsClosed (H₁ : Set E) ∧ M ≤ H₁ ∧ Disjoint (H₁ : Set E) G := by
  obtain ⟨f, c, hf0, hM_sub, hdisj_lvl, _⟩ :=
    exists_strongDual_hyperplane_superset_disjoint M hM hG_ne hG_conv hG_open hdisj
  have hf_lin : f.toLinearMap ≠ 0 := fun h ↦
    hf0 (ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h x)
  exact ⟨levelSet f.toLinearMap c, isHyperplane_levelSet hf_lin c,
    (isClosed_levelSet_iff hf_lin c).mpr f.continuous,
    SetLike.coe_subset_coe.mp hM_sub, hdisj_lvl⟩

end RealTVS

/-! ### 4. Planar Separation Example and Hypothesis-Sharpness Counterexamples -/

section Examples

/-- Concrete separation example in `EuclideanSpace ℝ (Fin 2)`: the horizontal axis
`{x | x 1 = 0}` and the open upper half-plane `{x | 0 < x 1}` satisfy all hypotheses of
`exists_closed_hyperplane_superset_disjoint` and are separated by a closed affine hyperplane. -/
theorem exists_euclideanFinTwo_closed_hyperplane_separation :
    ∃ (M : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
      (G : Set (EuclideanSpace ℝ (Fin 2))),
      (M : Set (EuclideanSpace ℝ (Fin 2))) = {x | x 1 = 0} ∧
      G = {x | 0 < x 1} ∧
      (M : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      G.Nonempty ∧ Convex ℝ G ∧ IsOpen G ∧
      Disjoint (M : Set (EuclideanSpace ℝ (Fin 2))) G ∧
      ∃ H₁ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        IsHyperplane H₁ ∧ IsClosed (H₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧
        M ≤ H₁ ∧ Disjoint (H₁ : Set (EuclideanSpace ℝ (Fin 2))) G := by
  let p₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (1 : Fin 2)
  let M : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := levelSet p₁.toLinearMap 0
  let G : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 1}
  have hM_eq : (M : Set (EuclideanSpace ℝ (Fin 2))) = {x | x 1 = 0} := levelSet_def _ _
  have hM_ne : (M : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨0, by simp [M, p₁]⟩
  have hG_ne : G.Nonempty := ⟨WithLp.toLp 2 ![0, 1], by simp [G]⟩
  have hG_conv : Convex ℝ G := by
    intro x hx y hy a b ha hb hab
    have hx1 : 0 < x 1 := hx
    have hy1 : 0 < y 1 := hy
    change 0 < (a • x + b • y) 1
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]
      exact hy1
    · nlinarith
  have hG_open : IsOpen G := isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hdisj : Disjoint (M : Set (EuclideanSpace ℝ (Fin 2))) G :=
    Set.disjoint_left.mpr fun x hxM hxG ↦ by
      have hx0 : x 1 = 0 := mem_levelSet_iff.mp hxM
      have hxpos : 0 < x 1 := hxG
      linarith
  exact ⟨M, G, hM_eq, rfl, hM_ne, hG_ne, hG_conv, hG_open, hdisj,
    exists_closed_hyperplane_superset_disjoint M hM_ne hG_ne hG_conv hG_open hdisj⟩

/-- Sharpness of nonemptiness of `G`: taking `M = ⊤` and `G = ∅` satisfies every other
hypothesis of `exists_closed_hyperplane_superset_disjoint`, yet no affine hyperplane contains
`M`. -/
theorem exists_disjoint_empty_convex_no_hyperplane_superset
    (E : Type*) [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] :
    ∃ (M : AffineSubspace ℝ E) (G : Set E),
      M = ⊤ ∧ G = ∅ ∧
      (M : Set E).Nonempty ∧ ¬ G.Nonempty ∧ Convex ℝ G ∧ IsOpen G ∧
      Disjoint (M : Set E) G ∧
      ¬ ∃ H₁ : AffineSubspace ℝ E, IsHyperplane H₁ ∧ M ≤ H₁ := by
  refine ⟨⊤, ∅, rfl, rfl, ⟨0, trivial⟩, Set.not_nonempty_empty, convex_empty, isOpen_empty,
    Set.disjoint_empty _, ?_⟩
  rintro ⟨H₁, hH₁, htop⟩
  exact hH₁.ne_top (top_unique htop)

/-- Sharpness of nonemptiness of `M`: taking `M = ⊥` and `G = Set.univ` satisfies every other
hypothesis of `exists_closed_hyperplane_superset_disjoint`, yet no affine hyperplane is disjoint
from `G`. -/
theorem exists_disjoint_empty_affineSubspace_no_hyperplane_disjoint
    (E : Type*) [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] :
    ∃ (M : AffineSubspace ℝ E) (G : Set E),
      M = ⊥ ∧ G = Set.univ ∧
      ¬ (M : Set E).Nonempty ∧ G.Nonempty ∧ Convex ℝ G ∧ IsOpen G ∧
      Disjoint (M : Set E) G ∧
      ¬ ∃ H₁ : AffineSubspace ℝ E, IsHyperplane H₁ ∧ Disjoint (H₁ : Set E) G := by
  refine ⟨⊥, Set.univ, rfl, rfl, by simp, ⟨0, Set.mem_univ 0⟩, convex_univ, isOpen_univ,
    by simp, ?_⟩
  rintro ⟨H₁, hH₁, hdisj⟩
  obtain ⟨x, hx⟩ := hH₁.nonempty
  exact Set.disjoint_left.mp hdisj hx (Set.mem_univ x)

/-- Sharpness of openness of `G`: in `EuclideanSpace ℝ (Fin 2)`, the singleton `M = mk' 0 ⊥`
and the half-open convex cone `G = {x | 0 < x 1 ∨ (x 1 = 0 ∧ 0 < x 0)}` are nonempty disjoint
convex sets with `G` not open, yet no affine hyperplane containing `M` is disjoint from `G`. -/
theorem exists_euclideanFinTwo_nonopen_convex_no_hyperplane_separation :
    ∃ (M : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
      (G : Set (EuclideanSpace ℝ (Fin 2))),
      M = AffineSubspace.mk' 0 ⊥ ∧
      G = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1 ∨ (x 1 = 0 ∧ 0 < x 0)} ∧
      (M : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      G.Nonempty ∧ Convex ℝ G ∧ ¬ IsOpen G ∧
      Disjoint (M : Set (EuclideanSpace ℝ (Fin 2))) G ∧
      ¬ ∃ H₁ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        IsHyperplane H₁ ∧ M ≤ H₁ ∧ Disjoint (H₁ : Set (EuclideanSpace ℝ (Fin 2))) G := by
  let M : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := AffineSubspace.mk' 0 ⊥
  let G : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1 ∨ (x 1 = 0 ∧ 0 < x 0)}
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₀0 : e₀ 0 = 1 := rfl
  have he₀1 : e₀ 1 = 0 := rfl
  have he₁0 : e₁ 0 = 0 := rfl
  have he₁1 : e₁ 1 = 1 := rfl
  have he₀G : e₀ ∈ G := Or.inr ⟨he₀1, by simp [he₀0]⟩
  have hM_ne : (M : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, self_mem_mk' 0 ⊥⟩
  have hG_ne : G.Nonempty := ⟨e₀, he₀G⟩
  have hG_conv : Convex ℝ G := by
    intro x hx y hy a b ha hb hab
    have hx_nn : 0 ≤ x 1 := by
      rcases hx with hx1 | ⟨hx1, _⟩
      · exact hx1.le
      · exact hx1.ge
    have hy_nn : 0 ≤ y 1 := by
      rcases hy with hy1 | ⟨hy1, _⟩
      · exact hy1.le
      · exact hy1.ge
    change 0 < (a • x + b • y) 1 ∨ ((a • x + b • y) 1 = 0 ∧ 0 < (a • x + b • y) 0)
    have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
    have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
    rw [h1, h0]
    have hsum_nn : 0 ≤ a * x 1 + b * y 1 := by positivity
    rcases lt_or_eq_of_le hsum_nn with hpos | heq0
    · exact Or.inl hpos
    · refine Or.inr ⟨heq0.symm, ?_⟩
      have hax1 : a * x 1 = 0 := by nlinarith
      have hby1 : b * y 1 = 0 := by nlinarith
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1, one_mul] at hby1
        have hy0 : 0 < y 0 := by
          rcases hy with hy_pos | ⟨_, hy0⟩
          · linarith
          · exact hy0
        rw [hb1, zero_mul, zero_add, one_mul]
        exact hy0
      · have hx1 : x 1 = 0 := (mul_eq_zero.mp hax1).resolve_left ha_pos.ne'
        have hx0 : 0 < x 0 := by
          rcases hx with hx_pos | ⟨_, hx0⟩
          · linarith
          · exact hx0
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · rw [zero_mul, add_zero]
          exact mul_pos ha_pos hx0
        · have hy1 : y 1 = 0 := (mul_eq_zero.mp hby1).resolve_left hb_pos.ne'
          have hy0 : 0 < y 0 := by
            rcases hy with hy_pos | ⟨_, hy0⟩
            · linarith
            · exact hy0
          linarith [mul_pos ha_pos hx0, mul_pos hb_pos hy0]
  have hG_not_open : ¬ IsOpen G := by
    intro hopen
    have hcont : Continuous (fun t : ℝ ↦ e₀ + t • e₁) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hpre_open : IsOpen ((fun t : ℝ ↦ e₀ + t • e₁) ⁻¹' G) := hopen.preimage hcont
    have h0_mem : (0 : ℝ) ∈ (fun t : ℝ ↦ e₀ + t • e₁) ⁻¹' G := by simpa using he₀G
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
    have hmem : e₀ + (-(ε / 2)) • e₁ ∈ G := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
      linarith
    have hcoord1 : (e₀ + (-(ε / 2)) • e₁) 1 = -(ε / 2) := by
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀1, he₁1]
      ring
    rcases hmem with hpos | ⟨hz, _⟩ <;> linarith
  have hdisj : Disjoint (M : Set (EuclideanSpace ℝ (Fin 2))) G :=
    Set.disjoint_left.mpr fun x hxM hxG ↦ by
      have hx0 : x = 0 := by
        have hmem : x -ᵥ 0 ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
          (mem_mk'.mp hxM)
        simpa [Submodule.mem_bot, vsub_eq_sub] using hmem
      subst hx0
      rcases hxG with h1 | ⟨_, h0⟩
      · simp at h1
      · simp at h0
  refine ⟨M, G, rfl, rfl, hM_ne, hG_ne, hG_conv, hG_not_open, hdisj, ?_⟩
  rintro ⟨H₁, hH₁, hMH₁, hdisjH⟩
  obtain ⟨f, c, _, rfl⟩ := isHyperplane_iff_exists_linearMap_eq.mp hH₁
  have h0H : (0 : EuclideanSpace ℝ (Fin 2)) ∈ levelSet f c := hMH₁ (self_mem_mk' 0 ⊥)
  have hc : c = 0 := by
    rw [mem_levelSet_iff, map_zero] at h0H
    exact h0H.symm
  subst hc
  rcases lt_trichotomy (f e₀) 0 with hneg | hz | hpos
  · let v : EuclideanSpace ℝ (Fin 2) := f e₁ • e₀ - f e₀ • e₁
    have hvH : v ∈ levelSet f 0 := by
      rw [mem_levelSet_iff]
      dsimp only [v]
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hvG : v ∈ G := by
      refine Or.inl ?_
      dsimp only [v]
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        he₀1, he₁1]
      linarith
    exact Set.disjoint_left.mp hdisjH hvH hvG
  · have he₀H : e₀ ∈ levelSet f 0 := hz
    exact Set.disjoint_left.mp hdisjH he₀H he₀G
  · let v : EuclideanSpace ℝ (Fin 2) := f e₀ • e₁ - f e₁ • e₀
    have hvH : v ∈ levelSet f 0 := by
      rw [mem_levelSet_iff]
      dsimp only [v]
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hvG : v ∈ G := by
      refine Or.inl ?_
      dsimp only [v]
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        he₀1, he₁1]
      linarith
    exact Set.disjoint_left.mp hdisjH hvH hvG

end Examples

end AffineSubspace

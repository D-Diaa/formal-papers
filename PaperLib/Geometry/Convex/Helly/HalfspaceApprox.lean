module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Closed Halfspaces and Outer Polyhedral Approximation

This module defines closed halfspaces in real inner product spaces and proves outer polyhedral
approximation and halfspace family reduction lemmas in `EuclideanSpace ℝ (Fin d)`:

- **Closed halfspaces (`Convex.closedHalfspace`)**: `{x | ⟪a, x⟫_ℝ ≤ b}` with `closedHalfspace_def`,
  `mem_closedHalfspace_iff`, convexity, closedness, and Borel measurability.
- **Outer polyhedral approximation**: `Convex.volume_closure_eq_of_convex`,
  `Convex.exists_halfspace_cover_of_finite_family`,
  `Convex.exists_finset_closedHalfspace_inter_volume_le`,
  `Convex.volume_iInter_closure_inter_closedBall_le`,
  `Convex.exists_closedBall_radius_of_forall_lt`, and
  `Convex.exists_halfspace_family_reduction`.

## Main declarations

- `Convex.closedHalfspace`, `Convex.closedHalfspace_def`, `Convex.mem_closedHalfspace_iff`,
  `Convex.convex_closedHalfspace`, `Convex.isClosed_closedHalfspace`,
  `Convex.measurableSet_closedHalfspace`.
- `Convex.volume_closure_eq_of_convex`, `Convex.exists_halfspace_cover_of_finite_family`,
  `Convex.exists_finset_closedHalfspace_inter_volume_le`,
  `Convex.volume_iInter_closure_inter_closedBall_le`,
  `Convex.exists_closedBall_radius_of_forall_lt`,
  `Convex.exists_halfspace_family_reduction`.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal Finset InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex

/-! ### Closed halfspaces -/

section ClosedHalfspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed halfspace `{x | ⟪a, x⟫_ℝ ≤ b}` determined by a normal `a` and offset `b`. -/
def closedHalfspace (a : E) (b : ℝ) : Set E := {x | ⟪a, x⟫_ℝ ≤ b}

/-- Definitional characterization of `Convex.closedHalfspace`. -/
theorem closedHalfspace_def (a : E) (b : ℝ) : closedHalfspace a b = {x | ⟪a, x⟫_ℝ ≤ b} := rfl

/-- Membership characterization for `Convex.closedHalfspace`. -/
@[simp, grind =]
theorem mem_closedHalfspace_iff {a : E} {b : ℝ} {x : E} :
    x ∈ closedHalfspace a b ↔ ⟪a, x⟫_ℝ ≤ b := Iff.rfl

/-- Every closed halfspace is convex. -/
theorem convex_closedHalfspace (a : E) (b : ℝ) : Convex ℝ (closedHalfspace a b) := by
  intro x hx y hy c d hc hd hcd
  rw [mem_closedHalfspace_iff, inner_add_right, inner_smul_right, inner_smul_right]
  calc c * ⟪a, x⟫_ℝ + d * ⟪a, y⟫_ℝ ≤ c * b + d * b :=
        add_le_add (mul_le_mul_of_nonneg_left (mem_closedHalfspace_iff.mp hx) hc)
          (mul_le_mul_of_nonneg_left (mem_closedHalfspace_iff.mp hy) hd)
    _ = b := by rw [← add_mul, hcd, one_mul]

/-- Every closed halfspace is topologically closed. -/
theorem isClosed_closedHalfspace (a : E) (b : ℝ) : IsClosed (closedHalfspace a b) :=
  isClosed_le (by fun_prop) continuous_const

/-- Every closed halfspace is Borel measurable. -/
theorem measurableSet_closedHalfspace [MeasurableSpace E] [BorelSpace E] (a : E) (b : ℝ) :
    MeasurableSet (closedHalfspace a b) := (isClosed_closedHalfspace a b).measurableSet

end ClosedHalfspace

/-! ### Outer polyhedral approximation and halfspace reduction -/

section HalfspaceReduction

/-- The Lebesgue measure of the closure of any convex set in `EuclideanSpace ℝ (Fin d)` equals the
Lebesgue measure of the set itself. -/
theorem volume_closure_eq_of_convex {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Convex ℝ K) : volume (closure K) = volume K :=
  measure_congr (closure_ae_eq_of_null_frontier (hK.addHaar_frontier volume))

private lemma exists_finset_ball_sphere_cover {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    ∃ S₀ : Finset (EuclideanSpace ℝ (Fin d)), S₀.Nonempty ∧ (∀ u ∈ S₀, ‖u‖ = 1) ∧
      (⋂ u ∈ S₀, closedHalfspace u R) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let δ : ℝ := 1 / (2 * (R + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨T, hT_cov⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover
    (fun u : sphere (0 : E) 1 ↦ ball (u : E) δ) (fun _ ↦ isOpen_ball)
    fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, mem_ball_self hδ⟩
  let S₀ : Finset E := T.image Subtype.val
  have hS₀_norm : ∀ u ∈ S₀, ‖u‖ = 1 := fun u hu ↦ by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hu; exact mem_sphere_zero_iff_norm.mp w.2
  have hS₀_ne : S₀.Nonempty := by
    let e₀ : E := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
    obtain ⟨u, huT, -⟩ := mem_iUnion₂.mp (hT_cov (mem_sphere_zero_iff_norm.mpr
      ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩) : e₀ ∈ sphere (0 : E) 1))
    exact ⟨u.1, Finset.mem_image_of_mem _ huT⟩
  refine ⟨S₀, hS₀_ne, hS₀_norm, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]; by_contra! hgt
  have hx_pos : 0 < ‖x‖ := by linarith
  let v : E := ‖x‖⁻¹ • x
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  obtain ⟨u, huT, huv⟩ := mem_iUnion₂.mp (hT_cov (mem_sphere_zero_iff_norm.mpr hv_norm))
  have hinner_uv : 1 - δ < ⟪(u : E), v⟫_ℝ := by
    have hcs := (real_inner_le_norm (v - u) v).trans_eq (by rw [hv_norm, mul_one])
    have hsub : ⟪(u : E), v⟫_ℝ = 1 - ⟪v - u, v⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hv_norm, one_pow, real_inner_comm]; ring
    rw [← dist_eq_norm] at hcs; linarith [show dist v u < δ from huv]
  have hinner_ux : ⟪(u : E), x⟫_ℝ = ‖x‖ * ⟪(u : E), v⟫_ℝ := by
    calc ⟪(u : E), x⟫_ℝ = ⟪(u : E), ‖x‖ • v⟫_ℝ := by
          simp [v, smul_smul, mul_inv_cancel₀ hx_pos.ne']
      _ = ‖x‖ * ⟪(u : E), v⟫_ℝ := inner_smul_right _ _ _
  have h1δ : 0 < 1 - δ := by
    have : δ < 1 / 2 := (div_lt_div_iff₀ (by positivity) two_pos).mpr (by linarith); linarith
  have hR_lt : R < (R + 1) * (1 - δ) := by
    have hR1 : R + 1 ≠ 0 := by linarith
    dsimp [δ]; field_simp; linarith
  have hle := mem_closedHalfspace_iff.mp
    (mem_iInter₂.mp hx u.1 (Finset.mem_image_of_mem _ huT))
  nlinarith [mul_lt_mul_of_pos_right hgt h1δ, mul_lt_mul_of_pos_left hinner_uv hx_pos]

private lemma exists_unit_closedHalfspace_sep {d : ℕ} (hd : 1 ≤ d)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_conv : Convex ℝ X) (hX_comp : IsCompact X)
    {y : EuclideanSpace ℝ (Fin d)} (hyX : y ∉ X) :
    ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ),
      ‖a‖ = 1 ∧ X ⊆ closedHalfspace a b ∧ y ∉ closedHalfspace a b := by
  let E := EuclideanSpace ℝ (Fin d)
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · let e₀ : E := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
    refine ⟨e₀, ⟪e₀, y⟫_ℝ - 1, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 _,
      fun _ hx ↦ hx.elim, fun hy ↦ by rw [mem_closedHalfspace_iff] at hy; linarith⟩
  · obtain ⟨f, t, hft, hfy⟩ := geometric_hahn_banach_closed_point hX_conv hX_comp.isClosed hyX
    let u : E := (InnerProductSpace.toDual ℝ E).symm f
    have hfu (z : E) : f z = ⟪u, z⟫_ℝ := by
      change f z = (InnerProductSpace.toDual ℝ E) u z; simp [u]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun hu0 ↦ by
      have h1 := hft x₀ hx₀; rw [hfu, hu0, inner_zero_left] at h1
      rw [hfu, hu0, inner_zero_left] at hfy; linarith
    refine ⟨‖u‖⁻¹ • u, ‖u‖⁻¹ * t,
      by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne'],
      fun x hx ↦ ?_, fun hy ↦ ?_⟩
    · rw [mem_closedHalfspace_iff, inner_smul_left, RCLike.conj_to_real]
      exact mul_le_mul_of_nonneg_left ((hfu x ▸ hft x hx).le) (inv_nonneg.mpr hu_pos.le)
    · rw [mem_closedHalfspace_iff, inner_smul_left, RCLike.conj_to_real] at hy
      linarith [mul_lt_mul_of_pos_left (hfu y ▸ hfy) (inv_pos.mpr hu_pos)]

/-- **Halfspace outer cover of a finite convex family**: for any nonempty finite family `G` of
compact convex sets inside `closedBall 0 R` (`d ≥ 1`, `R > 0`) and `ε > 0`, there is a finite
nonempty set `Hs` of unit-normal closed halfspaces, each containing at least one member of `G`,
whose intersection lies in `closedBall 0 (R + 1)` and has volume at most
`volume (⋂ X ∈ G, X) + ε`. -/
theorem exists_halfspace_cover_of_finite_family {d : ℕ} (hd : 1 ≤ d)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {G : Finset (Set (EuclideanSpace ℝ (Fin d)))} (hG_ne : G.Nonempty)
    (hG_conv : ∀ X ∈ G, Convex ℝ X) (hG_comp : ∀ X ∈ G, IsCompact X)
    (hG_sub : ∀ X ∈ G, X ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    ∃ Hs : Finset (EuclideanSpace ℝ (Fin d) × ℝ),
      Hs.Nonempty ∧ (∀ p ∈ Hs, ‖p.1‖ = 1 ∧ ∃ X ∈ G, X ⊆ closedHalfspace p.1 p.2) ∧
      (⋂ p ∈ Hs, closedHalfspace p.1 p.2) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) ∧
      volume (⋂ p ∈ Hs, closedHalfspace p.1 p.2) ≤ volume (⋂ X ∈ G, X) + ENNReal.ofReal ε := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨S₀, hS₀_ne, hS₀_norm, hS₀_ball⟩ := exists_finset_ball_sphere_cover hd hR
  let Hs₀ : Finset (E × ℝ) := S₀.image fun u ↦ (u, R)
  let B₀ : Set E := ⋂ p ∈ Hs₀, closedHalfspace p.1 p.2
  have hB₀_sub : B₀ ⊆ closedBall (0 : E) (R + 1) := by
    have hB₀_eq : B₀ = ⋂ u ∈ S₀, closedHalfspace u R := by
      ext x; simp only [B₀, Hs₀, mem_iInter, Finset.mem_image, forall_exists_index, and_imp]
      exact ⟨fun h u hu ↦ h _ u hu rfl, fun h _ u hu heq ↦ heq ▸ h u hu⟩
    exact hB₀_eq ▸ hS₀_ball
  have hB₀_comp : IsCompact B₀ := (isCompact_closedBall (0 : E) (R + 1)).of_isClosed_subset
    (isClosed_biInter fun p _ ↦ isClosed_closedHalfspace p.1 p.2) hB₀_sub
  obtain ⟨X₀, hX₀⟩ := hG_ne
  have hI_fin : volume (⋂ X ∈ G, X) ≠ ∞ := ((isCompact_closedBall (0 : E) R).isBounded.subset
    ((biInter_subset_of_mem hX₀).trans (hG_sub X₀ hX₀))).measure_lt_top.ne
  obtain ⟨U, hIU, hU_open, hU_vol⟩ := (⋂ X ∈ G, X).exists_isOpen_lt_of_lt _
    (ENNReal.lt_add_right hI_fin (ENNReal.ofReal_pos.mpr hε).ne')
  have hsep (y : ↥(B₀ \ U)) : ∃ p : E × ℝ, ‖p.1‖ = 1 ∧
      (∃ X ∈ G, X ⊆ closedHalfspace p.1 p.2) ∧ y.1 ∉ closedHalfspace p.1 p.2 := by
    have hyI : y.1 ∉ ⋂ X ∈ G, X := fun h ↦ y.2.2 (hIU h)
    simp only [mem_iInter, not_forall, exists_prop] at hyI
    obtain ⟨X, hXG, hyX⟩ := hyI
    obtain ⟨a, b, ha_norm, hXa, hya⟩ :=
      exists_unit_closedHalfspace_sep hd (hG_conv X hXG) (hG_comp X hXG) hyX
    exact ⟨(a, b), ha_norm, ⟨X, hXG, hXa⟩, hya⟩
  choose p_of hp_norm hp_cov hp_out using hsep
  obtain ⟨T, hT_cov⟩ := (hB₀_comp.diff hU_open).elim_finite_subcover
    (fun y : ↥(B₀ \ U) ↦ (closedHalfspace (p_of y).1 (p_of y).2)ᶜ)
    (fun _ ↦ (isClosed_closedHalfspace _ _).isOpen_compl)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hp_out ⟨y, hy⟩⟩)
  let Hs : Finset (E × ℝ) := Hs₀ ∪ T.image p_of
  refine ⟨Hs, (hS₀_ne.image _).mono Finset.subset_union_left, fun q hq ↦ ?_,
    (biInter_mono Finset.subset_union_left fun _ _ ↦ Subset.rfl).trans hB₀_sub, ?_⟩
  · rcases Finset.mem_union.mp hq with hq₀ | hq₁
    · obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hq₀
      refine ⟨hS₀_norm u huS, X₀, hX₀, fun x hx ↦ ?_⟩
      rw [mem_closedHalfspace_iff]
      calc ⟪u, x⟫_ℝ ≤ ‖u‖ * ‖x‖ := real_inner_le_norm u x
        _ = ‖x‖ := by rw [hS₀_norm u huS, one_mul]
        _ ≤ R := mem_closedBall_zero_iff.mp (hG_sub X₀ hX₀ hx)
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hq₁; exact ⟨hp_norm y, hp_cov y⟩
  · refine (measure_mono fun z hz ↦ ?_).trans hU_vol.le
    have hzB : z ∈ B₀ := mem_iInter₂.mpr fun q hq ↦
      mem_iInter₂.mp hz q (Finset.mem_union_left _ hq)
    by_contra hzU
    obtain ⟨y, hyT, hyz⟩ := mem_iUnion₂.mp (hT_cov ⟨hzB, hzU⟩)
    exact hyz (mem_iInter₂.mp hz (p_of y)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyT)))

/-- **Outer polyhedral approximation**: every compact convex subset `K ⊆ closedBall 0 R` (`d ≥ 1`,
`R > 0`) can be approximated from outside in volume within `ε > 0` by a finite intersection of
closed halfspaces with nonzero normals contained in `closedBall 0 (R + 1)`. -/
theorem exists_finset_closedHalfspace_inter_volume_le {d : ℕ} (hd : 1 ≤ d)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    ∃ Hs : Finset (EuclideanSpace ℝ (Fin d) × ℝ),
      (∀ p ∈ Hs, p.1 ≠ 0 ∧ K ⊆ closedHalfspace p.1 p.2) ∧
      (⋂ p ∈ Hs, closedHalfspace p.1 p.2) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) ∧
      volume (⋂ p ∈ Hs, closedHalfspace p.1 p.2) ≤ volume K + ENNReal.ofReal ε := by
  obtain ⟨Hs, -, hHs_prop, hHs_ball, hHs_vol⟩ :=
    exists_halfspace_cover_of_finite_family hd hR hε (Finset.singleton_nonempty K)
      (fun _ h ↦ (Finset.mem_singleton.mp h) ▸ hK_conv)
      (fun _ h ↦ (Finset.mem_singleton.mp h) ▸ hK_comp)
      (fun _ h ↦ (Finset.mem_singleton.mp h) ▸ hK_sub)
  refine ⟨Hs, fun p hp ↦ ?_, hHs_ball, by simpa using hHs_vol⟩
  obtain ⟨hnorm, X, hXK, hsub⟩ := hHs_prop p hp; rw [Finset.mem_singleton] at hXK
  exact ⟨norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero), hXK ▸ hsub⟩

/-- Truncating and closing a finite family of convex sets inside `closedBall 0 R` does not increase
the Lebesgue measure of their intersection. -/
theorem volume_iInter_closure_inter_closedBall_le {d : ℕ} (R : ℝ)
    {G : Finset (Set (EuclideanSpace ℝ (Fin d)))} (hG_conv : ∀ X ∈ G, Convex ℝ X) :
    volume (⋂ X ∈ G, closure (X ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) ≤
      volume (⋂ X ∈ G, X) := by
  have hnull :
      volume (⋃ X ∈ G, frontier (X ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) = 0 :=
    (measure_biUnion_null_iff G.countable_toSet).mpr fun X hX ↦
      ((hG_conv X hX).inter (convex_closedBall 0 R)).addHaar_frontier volume
  have hsub : (⋂ X ∈ G, closure (X ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) ⊆
      (⋂ X ∈ G, X) ∪ ⋃ X ∈ G, frontier (X ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
    intro x hx; by_cases hxI : x ∈ ⋂ X ∈ G, X
    · exact Or.inl hxI
    · simp only [mem_iInter, not_forall, exists_prop] at hxI
      obtain ⟨X, hXG, hxX⟩ := hxI
      exact Or.inr (mem_iUnion₂.mpr ⟨X, hXG, mem_iInter₂.mp hx X hXG,
        fun hmem ↦ hxX (interior_subset hmem).1⟩)
  calc volume (⋂ X ∈ G, closure (X ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R))
      ≤ volume ((⋂ X ∈ G, X) ∪
          ⋃ X ∈ G, frontier (X ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) := measure_mono hsub
    _ ≤ volume (⋂ X ∈ G, X) +
          volume (⋃ X ∈ G, frontier (X ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) :=
        measure_union_le _ _
    _ = volume (⋂ X ∈ G, X) := by rw [hnull, add_zero]

/-- Given finitely many measurable sets in `EuclideanSpace ℝ (Fin d)` each having volume strictly
greater than `v`, there exists a common radius `R ≥ 1` such that intersecting each set with
`closedBall 0 R` preserves volume strictly greater than `v`. -/
theorem exists_closedBall_radius_of_forall_lt {d : ℕ} {ι : Type*} [Finite ι]
    {S : ι → Set (EuclideanSpace ℝ (Fin d))} {v : ℝ≥0∞} (hS : ∀ i, v < volume (S i)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ i, v < volume (S i ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
  classical
  cases nonempty_fintype ι
  have hi (i : ι) : ∃ n : ℕ,
      v < volume (S i ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n + 1 : ℝ)) := by
    have hmono :
        Monotone fun n : ℕ ↦ S i ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n + 1 : ℝ) :=
      fun _ _ hab ↦ inter_subset_inter_right _ (closedBall_subset_closedBall (by gcongr))
    have hunion :
        (⋃ n : ℕ, S i ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n + 1 : ℝ)) = S i := by
      ext x; simp only [mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
      refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖; exact ⟨n, hx, by linarith⟩
    have htend : Tendsto (fun n : ℕ ↦
        volume (S i ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n + 1 : ℝ)))
        atTop (𝓝 (volume (S i))) := by
      conv_rhs => rw [← hunion]
      exact tendsto_measure_iUnion_atTop hmono
    exact (htend.eventually (lt_mem_nhds (hS i))).exists
  choose n_of hn_of using hi
  let N : ℕ := Finset.univ.sup n_of
  refine ⟨(N : ℝ) + 1, le_add_of_nonneg_left (Nat.cast_nonneg N), fun i ↦
    (hn_of i).trans_le (measure_mono (inter_subset_inter_right _
      (closedBall_subset_closedBall ?_)))⟩
  have hle : (n_of i : ℝ) ≤ N := Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ i))
  linarith

/-- **Halfspace family reduction**: any finite sequence of finite convex families `F k` (`k < m`)
whose per-family intersections have volume `≤ 1` and whose rainbow intersections all have volume
strictly exceeding `V ≥ 0` can be replaced by finite nonempty families `H k` of closed halfspaces
with nonzero normals, uniformly bounded per-family intersections of volume `≤ 1`, and every rainbow
intersection still having volume strictly exceeding `V`. -/
theorem exists_halfspace_family_reduction {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (F : Fin m → Finset (Set (EuclideanSpace ℝ (Fin d))))
    (hF_conv : ∀ k, ∀ s ∈ F k, Convex ℝ s) {V : ℝ} (hV : 0 ≤ V)
    (hF_small : ∀ k, volume (⋂ s ∈ F k, s) ≤ ENNReal.ofReal 1)
    (hF_rain : ∀ sel : (∀ k, F k), ENNReal.ofReal V < volume (⋂ k, (sel k).1)) :
    ∃ (H : Fin m → Finset (EuclideanSpace ℝ (Fin d) × ℝ)) (R' : ℝ),
      0 < R' ∧ (∀ k, (H k).Nonempty) ∧ (∀ k, ∀ p ∈ H k, p.1 ≠ 0) ∧
      (∀ k, volume (⋂ p ∈ H k, closedHalfspace p.1 p.2) ≤ ENNReal.ofReal 1) ∧
      (∀ k, (⋂ p ∈ H k, closedHalfspace p.1 p.2) ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin d)) R') ∧
      (∀ sel : (∀ k, H k),
        ENNReal.ofReal V < volume (⋂ k, closedHalfspace (sel k).1.1 (sel k).1.2)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  have hd_pos : 0 < d := hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact hd_pos)
  have huniv_top : (volume (Set.univ : Set E)) = ⊤ := measure_univ_of_isAddLeftInvariant volume
  rcases Nat.eq_zero_or_pos m with rfl | _
  · refine ⟨Fin.elim0, 1, one_pos, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
      fun k ↦ k.elim0, fun sel ↦ ?_⟩
    rw [iInter_of_empty, huniv_top]; exact ENNReal.ofReal_lt_top
  · have hF_ne : ∀ k, (F k).Nonempty := fun k ↦ by
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hle := hF_small k
      rw [hne, show (⋂ s ∈ (∅ : Finset (Set E)), s) = Set.univ by ext; simp,
        huniv_top, ENNReal.ofReal_one] at hle
      exact ENNReal.top_ne_one (top_le_iff.mp hle).symm
    have hsel_ne : Nonempty (∀ k, F k) := ⟨fun k ↦ ⟨_, (hF_ne k).choose_spec⟩⟩
    let ratio (sel : ∀ k, F k) : ℝ :=
      if volume (⋂ k, (sel k).1) = ⊤ then 0 else V / (volume (⋂ k, (sel k).1)).toReal
    have hratio_lt (sel : ∀ k, F k) : ratio sel < 1 := by
      dsimp [ratio]; split_ifs with htop
      · exact zero_lt_one
      · have hlt := (ENNReal.ofReal_lt_iff_lt_toReal hV htop).mp (hF_rain sel)
        exact (div_lt_one (lt_of_le_of_lt hV hlt)).mpr hlt
    have hratio_nn (sel : ∀ k, F k) : 0 ≤ ratio sel := by
      dsimp [ratio]; split_ifs; exacts [le_rfl, div_nonneg hV ENNReal.toReal_nonneg]
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty ratio
    have hM_nn : 0 ≤ M := (hratio_nn hsel_ne.some).trans (Finset.le_sup' ratio (Finset.mem_univ _))
    have hM_lt : M < 1 := by
      obtain ⟨sel₀, -, hsel₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ratio
      dsimp [M]; rw [hsel₀]; exact hratio_lt sel₀
    let t : ℝ := (1 + M) / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have ht_lt : t < 1 := by dsimp [t]; linarith
    have hMt : M < t := by dsimp [t]; linarith
    let c : ℝ := t ^ (1 / (d : ℝ))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos ht_pos _
    have hc_pow : c ^ d = t := by
      dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hd_pos.ne'), Real.rpow_one]
    have hscale {S : Set E} : volume (c • S) = ENNReal.ofReal t * volume S := by
      rw [Measure.addHaar_smul_of_nonneg volume hc_pos.le S, finrank_euclideanSpace_fin, hc_pow]
    have hrain_c (sel : ∀ k, F k) : ENNReal.ofReal V < volume (⋂ k, c • (sel k).1) := by
      have himg : (⋂ k, c • (sel k).1) = c • (⋂ k, (sel k).1) := by
        ext x; simp only [mem_iInter, mem_smul_set]
        refine ⟨fun hx ↦ ⟨c⁻¹ • x, fun k ↦ ?_,
            by rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]⟩,
          by rintro ⟨y, hy, rfl⟩ k; exact ⟨y, hy k, rfl⟩⟩
        obtain ⟨y, hy, hyx⟩ := hx k; rwa [← hyx, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
      rw [himg, hscale]
      rcases eq_or_ne (volume (⋂ k, (sel k).1)) ⊤ with htop | hfin
      · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht_pos).ne']
        exact ENNReal.ofReal_lt_top
      · have hle := Finset.le_sup' ratio (Finset.mem_univ sel)
        have hlt_v := (ENNReal.ofReal_lt_iff_lt_toReal hV hfin).mp (hF_rain sel)
        have hw_pos := lt_of_le_of_lt hV hlt_v
        have hV_lt : V < t * (volume (⋂ k, (sel k).1)).toReal :=
          (div_le_iff₀ hw_pos).mp (by simpa [ratio, hfin] using hle) |>.trans_lt
            (mul_lt_mul_of_pos_right hMt hw_pos)
        rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ht_pos.le]
        exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos ht_pos hw_pos)).mpr hV_lt
    obtain ⟨R, hR_ge, hR_rain⟩ := exists_closedBall_radius_of_forall_lt hrain_c
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge
    let G (k : Fin m) : Finset (Set E) :=
      (F k).image fun s ↦ closure ((c • s) ∩ closedBall (0 : E) R)
    have hG_vol (k : Fin m) : volume (⋂ X ∈ G k, X) ≤ ENNReal.ofReal t := by
      let G' : Finset (Set E) := (F k).image fun s ↦ c • s
      have hbi1 : (⋂ X ∈ G k, X) = ⋂ X ∈ G', closure (X ∩ closedBall (0 : E) R) := by
        ext x; simp only [G, G', mem_iInter, Finset.mem_image, forall_exists_index, and_imp]
        exact ⟨fun h _ s hs heq ↦ heq ▸ h _ s hs rfl, fun h _ s hs heq ↦ heq ▸ h _ s hs rfl⟩
      have hbi2 : (⋂ X ∈ G', X) = c • (⋂ s ∈ F k, s) := by
        ext x; simp only [G', mem_iInter, Finset.mem_image, mem_smul_set]
        refine ⟨fun hx ↦ ⟨c⁻¹ • x, fun s hs ↦ ?_,
            by rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]⟩,
          fun ⟨y, hy, hyx⟩ _ ⟨s, hs, heq⟩ ↦ heq ▸ hyx ▸ ⟨y, hy s hs, rfl⟩⟩
        obtain ⟨y, hy, hyx⟩ := hx (c • s) ⟨s, hs, rfl⟩
        rwa [← hyx, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
      rw [hbi1]
      calc volume (⋂ X ∈ G', closure (X ∩ closedBall (0 : E) R))
          ≤ volume (⋂ X ∈ G', X) := volume_iInter_closure_inter_closedBall_le R fun X hX ↦ by
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (show X ∈ Finset.image _ (F k) from hX)
            exact (hF_conv k s hs).smul c
        _ = ENNReal.ofReal t * volume (⋂ s ∈ F k, s) := by rw [hbi2, hscale]
        _ ≤ ENNReal.ofReal t * ENNReal.ofReal 1 := by gcongr; exact hF_small k
        _ = ENNReal.ofReal t := by rw [ENNReal.ofReal_one, mul_one]
    have hcov (k : Fin m) := exists_halfspace_cover_of_finite_family hd hR (sub_pos.mpr ht_lt)
      ((hF_ne k).image _)
      (fun X hX ↦ by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (show X ∈ Finset.image _ (F k) from hX)
        exact (((hF_conv k s hs).smul c).inter (convex_closedBall 0 R)).closure)
      (fun X hX ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (show X ∈ Finset.image _ (F k) from hX)
        exact (isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure
          (closure_minimal inter_subset_right isClosed_closedBall))
      (fun X hX ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (show X ∈ Finset.image _ (F k) from hX)
        exact closure_minimal inter_subset_right isClosed_closedBall)
    choose H hH_ne hH_prop hH_ball hH_vol using hcov
    refine ⟨H, R + 1, by linarith, hH_ne, fun k p hp ↦ ?_, fun k ↦ ?_, hH_ball, fun sel ↦ ?_⟩
    · exact norm_ne_zero_iff.mp (by rw [(hH_prop k p hp).1]; exact one_ne_zero)
    · calc volume (⋂ p ∈ H k, closedHalfspace p.1 p.2)
          ≤ volume (⋂ X ∈ G k, X) + ENNReal.ofReal (1 - t) := hH_vol k
        _ ≤ ENNReal.ofReal t + ENNReal.ofReal (1 - t) := by gcongr; exact hG_vol k
        _ = ENNReal.ofReal 1 := by
            rw [← ENNReal.ofReal_add ht_pos.le (sub_nonneg.mpr ht_lt.le), add_sub_cancel]
    · have hpick (k : Fin m) : ∃ s : F k,
          (c • s.1) ∩ closedBall (0 : E) R ⊆ closedHalfspace (sel k).1.1 (sel k).1.2 := by
        obtain ⟨-, X, hXG, hXsub⟩ := hH_prop k (sel k).1 (sel k).2
        obtain ⟨s, hsF, rfl⟩ := Finset.mem_image.mp (show X ∈ Finset.image _ (F k) from hXG)
        exact ⟨⟨s, hsF⟩, subset_closure.trans hXsub⟩
      choose selF hselF using hpick
      exact (hR_rain selF).trans_le (measure_mono fun x hx ↦ mem_iInter.mpr fun k ↦
        hselF k ⟨mem_iInter.mp hx.1 k, hx.2⟩)

end HalfspaceReduction

end Convex

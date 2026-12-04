/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Conic.ProperCone

/-!
# Finitely Generated Pointed Cones in Normed and Inner Product Spaces

This module develops foundational topological, conic-hull, and orthogonal-projection properties for
finitely generated pointed convex cones `PointedCone.hull ℝ s` in real normed and inner product
spaces:

1. **Radial–convex characterization**: `PointedCone.mem_hull_iff_exists_nonneg_mem_convexHull`
   characterizes elements of `PointedCone.hull ℝ s` (for nonempty `s`) as nonnegative scalar
   multiples of points in `convexHull ℝ s`.
2. **Closedness and proper-cone bundling**: `PointedCone.isClosed_hull_of_finite` proves via conic
   Carathéodory decomposition onto linearly independent generator subsets that the conical hull of
   any finite set in a real normed space is closed, yielding `PointedCone.toProperConeOfFinite`.
3. **Salience from origin exclusion and conic projection Pythagoras**:
   `PointedCone.isSalient_hull_of_zero_notMem_convexHull` establishes salience whenever
   `0 ∉ convexHull ℝ s`, and `PointedCone.norm_sq_eq_norm_proj_sq_add_norm_sub_proj_sq` expresses
   Moreau's orthogonal decomposition as `‖z‖ ^ 2 = ‖K.proj z‖ ^ 2 + ‖z - K.proj z‖ ^ 2`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PointedCone.toProperConeOfFinite`: the conical hull `PointedCone.hull ℝ s` of a finite set `s`
  in a real normed space, bundled as a closed proper cone `ProperCone ℝ E`.

## Main results

* `PointedCone.mem_hull_iff_exists_nonneg_mem_convexHull`: radial characterization of
  `PointedCone.hull ℝ s` via `convexHull ℝ s` for nonempty `s`.
* `PointedCone.isClosed_hull_of_finite`: closedness of `PointedCone.hull ℝ s` for finite `s` in a
  real normed space.
* `PointedCone.coe_toProperConeOfFinite`: underlying set of `PointedCone.toProperConeOfFinite`.
* `PointedCone.isSalient_hull_of_zero_notMem_convexHull`: salience of a finitely generated cone
  when `0 ∉ convexHull ℝ s`.
* `PointedCone.norm_sq_eq_norm_proj_sq_add_norm_sub_proj_sq`: Pythagorean identity for orthogonal
  projection onto a proper cone in a real Hilbert space.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, §§2, 17, 19.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  doi:10.1007/978-3-642-02431-3.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441, §§2.1.5, 2.6.
* J.-J. Moreau, *Décomposition orthogonale d'un espace hilbertien selon deux cônes mutuellement
  polaires*, C. R. Acad. Sci. Paris 255 (1962), 238–240.

## Tags

pointed cone, finitely generated cone, Carathéodory, proper cone, salient cone, Moreau decomposition
-/

public section

open scoped Pointwise BigOperators

namespace PointedCone

section RadialHull

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- In a real vector space, a vector lies in `PointedCone.hull ℝ s` for a nonempty set `s` if and
only if it equals `r • y` for some scalar `r ≥ 0` and some `y ∈ convexHull ℝ s`. -/
theorem mem_hull_iff_exists_nonneg_mem_convexHull {s : Set E} (hs : s.Nonempty) {x : E} :
    x ∈ PointedCone.hull ℝ s ↔ ∃ r : ℝ, 0 ≤ r ∧ x ∈ r • convexHull ℝ s := by
  constructor
  · intro hx
    rw [PointedCone.mem_hull_set] at hx
    rcases hx with ⟨c, hc_supp, hc_nonneg, rfl⟩
    set r : ℝ := ∑ m ∈ c.support, c m
    have hr_nonneg : 0 ≤ r := Finset.sum_nonneg fun m _ ↦ hc_nonneg m
    by_cases hr0 : r = 0
    · obtain ⟨x₀, hx₀⟩ := hs
      refine ⟨0, le_rfl, x₀, subset_convexHull ℝ s hx₀, ?_⟩
      have hc_zero : ∀ m ∈ c.support, c m = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hc_nonneg m).mp hr0
      simp only [Finsupp.sum, zero_smul]
      exact (Finset.sum_eq_zero fun m hm ↦ by simp [hc_zero m hm]).symm
    · refine ⟨r, hr_nonneg, ∑ m ∈ c.support, (c m / r) • m, ?_, ?_⟩
      · refine (convex_convexHull ℝ s).sum_mem (fun m _ ↦ div_nonneg (hc_nonneg m) hr_nonneg) ?_
          fun m hm ↦ subset_convexHull ℝ s (hc_supp hm)
        rw [← Finset.sum_div, div_self hr0]
      · simp only [Finsupp.sum, Finset.smul_sum, smul_smul, mul_div_cancel₀ _ hr0]
  · rintro ⟨r, hr, y, hy, rfl⟩
    have hsub : convexHull ℝ s ⊆ (PointedCone.hull ℝ s : Set E) :=
      convexHull_min PointedCone.subset_hull (PointedCone.convex _)
    exact (PointedCone.hull ℝ s).smul_mem hr (hsub hy)

/-- One conic Carathéodory pivot step: if a nonnegative finitely supported combination `c` has
linearly dependent support, there exists a nonnegative combination `c'` with the same vector sum
and strictly smaller support contained in `c.support`. -/
private theorem exists_nonneg_finsupp_sum_eq_of_not_linearIndependent
    {c : E →₀ ℝ} (hc_nonneg : ∀ y, 0 ≤ c y)
    (hli : ¬ LinearIndependent ℝ (fun v : c.support ↦ (v : E))) :
    ∃ c' : E →₀ ℝ, c'.support ⊂ c.support ∧ (∀ y, 0 ≤ c' y) ∧
      c'.sum (fun m r ↦ r • m) = c.sum (fun m r ↦ r • m) := by
  classical
  -- Step 1: Extract a linear dependence on `c.support` with at least one positive coefficient.
  rw [Fintype.not_linearIndependent_iff] at hli
  rcases hli with ⟨g, hg_sum, v₀, hv₀⟩
  have exists_pos_coeff : ∃ g' : c.support → ℝ,
      (∑ v : c.support, g' v • (v : E) = 0) ∧ ∃ v₁ : c.support, 0 < g' v₁ := by
    rcases lt_or_gt_of_ne hv₀ with hlt | hgt
    · refine ⟨fun v ↦ -g v, ?_, v₀, neg_pos.mpr hlt⟩
      simp only [neg_smul, Finset.sum_neg_distrib, neg_eq_zero]
      exact hg_sum
    · exact ⟨g, hg_sum, v₀, hgt⟩
  rcases exists_pos_coeff with ⟨g', hg'_sum, v₁, hv₁_pos⟩
  -- Step 2: Choose the minimal positive ratio `t = min_{g' v > 0} c v / g' v`.
  let P : Finset c.support := Finset.univ.filter fun v ↦ 0 < g' v
  have hP : P.Nonempty := ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁_pos⟩⟩
  let t : ℝ := P.inf' hP fun v ↦ c v.val / g' v
  obtain ⟨v_min, hv_min_mem, hv_min_eq⟩ :=
    Finset.exists_mem_eq_inf' hP fun v ↦ c v.val / g' v
  have hv_min_pos : 0 < g' v_min := (Finset.mem_filter.mp hv_min_mem).2
  have ht_pos : 0 < t := by
    dsimp only [t]
    rw [hv_min_eq]
    exact div_pos (lt_of_le_of_ne (hc_nonneg v_min.val)
      (Ne.symm (Finsupp.mem_support_iff.mp v_min.property))) hv_min_pos
  have ht_le : ∀ v : c.support, t * g' v ≤ c v.val := by
    intro v
    by_cases hgv : 0 < g' v
    · have hvP : v ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgv⟩
      exact (le_div_iff₀ hgv).mp (Finset.inf'_le _ hvP)
    · push Not at hgv
      exact (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hgv).trans (hc_nonneg v.val)
  -- Step 3: Subtract `t • g'` to eliminate `v_min` while preserving nonnegativity and the sum.
  let c' : E →₀ ℝ :=
    Finsupp.onFinset (c.support.erase v_min.val)
      (fun y ↦ if hy : y ∈ c.support then c y - t * g' ⟨y, hy⟩ else 0)
      (by
        intro y hy
        simp only [Finset.mem_erase, ne_eq]
        by_cases hyc : y ∈ c.support
        · simp only [hyc, ↓reduceDIte] at hy
          refine ⟨?_, hyc⟩
          rintro rfl
          apply hy
          dsimp only [t]
          rw [hv_min_eq, div_mul_cancel₀ _ hv_min_pos.ne', sub_self]
        · simp [hyc] at hy)
  have hc'_supp_erase : c'.support ⊆ c.support.erase v_min.val := Finsupp.support_onFinset_subset
  have hc'_ssub : c'.support ⊂ c.support :=
    Finset.ssubset_of_subset_of_ssubset hc'_supp_erase (Finset.erase_ssubset v_min.property)
  have hc'_nonneg : ∀ y, 0 ≤ c' y := by
    intro y
    simp only [c', Finsupp.onFinset_apply]
    split_ifs with hyc
    · exact sub_nonneg.mpr (ht_le ⟨y, hyc⟩)
    · exact le_rfl
  have hc'_sum : c'.sum (fun m r ↦ r • m) = c.sum (fun m r ↦ r • m) := by
    rw [Finsupp.sum_of_support_subset c' hc'_ssub.subset _ (fun m _ ↦ zero_smul ℝ m)]
    simp only [Finsupp.sum, c', Finsupp.onFinset_apply]
    rw [← Finset.sum_attach c.support
      (fun m ↦ (if hm : m ∈ c.support then c m - t * g' ⟨m, hm⟩ else 0) • m)]
    simp only [Finset.coe_mem, ↓reduceDIte, sub_smul, Finset.sum_sub_distrib]
    have hzero_term : ∑ m ∈ c.support.attach, (t * g' m) • (m : E) = 0 := by
      simp_rw [mul_smul, ← Finset.smul_sum]
      change t • (∑ v : c.support, g' v • (v : E)) = 0
      rw [hg'_sum, smul_zero]
    rw [hzero_term, sub_zero, Finset.sum_attach c.support (fun m ↦ c m • m)]
  exact ⟨c', hc'_ssub, hc'_nonneg, hc'_sum⟩

/-- Conic Carathéodory decomposition: every element in the conical hull of a finite set `F` lies
in the conical hull of a linearly independent subset `I ⊆ F`. -/
private theorem exists_linearIndependent_sub_mem_hull {F : Finset E} {x : E}
    (hx : x ∈ PointedCone.hull ℝ (F : Set E)) :
    ∃ I : Finset E, I ⊆ F ∧ LinearIndependent ℝ (fun v : I ↦ (v : E)) ∧
      x ∈ PointedCone.hull ℝ (I : Set E) := by
  classical
  rw [PointedCone.mem_hull_set] at hx
  rcases hx with ⟨c, hc_supp, hc_nonneg, rfl⟩
  suffices h : ∀ (n : ℕ) (c : E →₀ ℝ), c.support.card = n → (↑c.support : Set E) ⊆ F →
      (∀ y, 0 ≤ c y) → ∃ I : Finset E, I ⊆ F ∧ LinearIndependent ℝ (fun v : I ↦ (v : E)) ∧
        c.sum (fun m r ↦ r • m) ∈ PointedCone.hull ℝ (I : Set E) from
    h c.support.card c rfl hc_supp hc_nonneg
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c hcard hsupp hnonneg
    by_cases hli : LinearIndependent ℝ (fun v : c.support ↦ (v : E))
    · refine ⟨c.support, fun y hy ↦ hsupp hy, hli, ?_⟩
      rw [PointedCone.mem_hull_set]
      exact ⟨c, Set.Subset.rfl, hnonneg, rfl⟩
    · obtain ⟨c', hc'_ssub, hc'_nonneg, hc'_sum⟩ :=
        exists_nonneg_finsupp_sum_eq_of_not_linearIndependent hnonneg hli
      rw [← hc'_sum]
      exact ih c'.support.card (hcard ▸ Finset.card_lt_card hc'_ssub) c' rfl
        (fun y hy ↦ hsupp (hc'_ssub.subset hy)) hc'_nonneg

end RadialHull

section Closedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a linearly independent finite set `I`, the conical hull `PointedCone.hull ℝ (I : Set E)`
is closed in a real normed space. -/
private theorem isClosed_hull_of_linearIndependent {I : Finset E}
    (hI : LinearIndependent ℝ (fun v : I ↦ (v : E))) :
    IsClosed (PointedCone.hull ℝ (I : Set E) : Set E) := by
  classical
  let L : (I → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ (fun v : I ↦ (v : E))
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    ext v
    exact Fintype.linearIndependent_iff.mp hI w hw v
  let e : (I → ℝ) ≃L[ℝ] LinearMap.range L :=
    (LinearEquiv.ofInjective L hLinj).toContinuousLinearEquiv
  let P : Set (I → ℝ) := {w | ∀ v : I, 0 ≤ w v}
  have hP_closed : IsClosed P := by
    have hP_eq : P = ⋂ v : I, {w : I → ℝ | 0 ≤ w v} := by
      ext w
      simp [P]
    rw [hP_eq]
    exact isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)
  have hSub_closed : IsClosed ((↑) '' (e '' P) : Set E) :=
    (Submodule.isClosed_of_finiteDimensional (LinearMap.range L)).isClosedMap_subtype_val _
      (e.toHomeomorph.isClosed_image.mpr hP_closed)
  have heq : ((↑) '' (e '' P) : Set E) = (PointedCone.hull ℝ (I : Set E) : Set E) := by
    ext x
    simp only [Set.mem_image, P, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, SetLike.mem_coe, PointedCone.mem_hull_set]
    constructor
    · rintro ⟨hxR, w, hw_nonneg, hwe⟩
      have hLx : L w = x := by
        have hval : ((e w : LinearMap.range L) : E) = x := congrArg Subtype.val hwe
        simpa [e, LinearEquiv.ofInjective_apply] using hval
      let c : E →₀ ℝ :=
        Finsupp.onFinset I (fun y ↦ if hy : y ∈ I then w ⟨y, hy⟩ else 0) (by
          intro y hy
          by_cases hyI : y ∈ I
          · exact hyI
          · simp [hyI] at hy)
      refine ⟨c, fun y hy ↦ Finset.mem_coe.mpr (Finsupp.support_onFinset_subset hy), ?_, ?_⟩
      · intro y
        simp only [c, Finsupp.onFinset_apply]
        split_ifs with hyI
        · exact hw_nonneg ⟨y, hyI⟩
        · exact le_rfl
      · rw [← hLx, Finsupp.sum_of_support_subset c Finsupp.support_onFinset_subset _
          (fun m _ ↦ zero_smul ℝ m)]
        simp only [c, Finsupp.onFinset_apply]
        rw [← Finset.sum_attach I (fun y ↦ (if hy : y ∈ I then w ⟨y, hy⟩ else 0) • y)]
        simp [L, Fintype.linearCombination_apply]
    · rintro ⟨c, hc_supp, hc_nonneg, rfl⟩
      let w : I → ℝ := fun v ↦ c v.val
      have hLw : L w = c.sum (fun m r ↦ r • m) := by
        simp only [L, Fintype.linearCombination_apply, w, Finsupp.sum]
        rw [Finset.sum_coe_sort I (fun y ↦ c y • y)]
        symm
        refine Finset.sum_subset (fun y hy ↦ Finset.mem_coe.mp (hc_supp hy)) ?_
        intro y _ hy_not
        rw [Finsupp.notMem_support_iff.mp hy_not, zero_smul]
      refine ⟨⟨w, hLw⟩, w, fun v ↦ hc_nonneg v.val, ?_⟩
      ext
      simp [e, LinearEquiv.ofInjective_apply, hLw]
  rwa [← heq]

/-- The conical hull of any finite subset `s` of a real normed space is topologically closed. -/
theorem isClosed_hull_of_finite {s : Set E} (hs : s.Finite) :
    IsClosed (PointedCone.hull ℝ s : Set E) := by
  classical
  let F : Finset E := hs.toFinset
  rw [← hs.coe_toFinset]
  let cand : Finset (Finset E) :=
    F.powerset.filter fun I ↦ LinearIndependent ℝ (fun v : I ↦ (v : E))
  have hunion : (PointedCone.hull ℝ (F : Set E) : Set E) =
      ⋃ I ∈ cand, (PointedCone.hull ℝ (I : Set E) : Set E) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iUnion, exists_prop, cand, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · intro hx
      obtain ⟨I, hIF, hIli, hxI⟩ := exists_linearIndependent_sub_mem_hull hx
      exact ⟨I, ⟨hIF, hIli⟩, hxI⟩
    · rintro ⟨I, ⟨hIF, _⟩, hxI⟩
      exact Submodule.span_mono (Finset.coe_subset.mpr hIF) hxI
  rw [hunion]
  exact cand.finite_toSet.isClosed_biUnion fun I hI ↦
    isClosed_hull_of_linearIndependent (Finset.mem_filter.mp hI).2

/-- Bundle the conical hull `PointedCone.hull ℝ s` of a finite set `s` in a real normed space as a
closed proper cone `ProperCone ℝ E`. -/
@[expose] noncomputable def toProperConeOfFinite {s : Set E} (hs : s.Finite) : ProperCone ℝ E where
  carrier := (PointedCone.hull ℝ s : Set E)
  add_mem' := (PointedCone.hull ℝ s).add_mem'
  zero_mem' := (PointedCone.hull ℝ s).zero_mem'
  smul_mem' := (PointedCone.hull ℝ s).smul_mem'
  isClosed' := isClosed_hull_of_finite hs

/-- The underlying set of `PointedCone.toProperConeOfFinite hs` is `PointedCone.hull ℝ s`. -/
@[simp]
theorem coe_toProperConeOfFinite {s : Set E} (hs : s.Finite) :
    (toProperConeOfFinite hs : Set E) = (PointedCone.hull ℝ s : Set E) :=
  rfl

/-- If `s` is finite and `0 ∉ convexHull ℝ s` in a real normed space, then the finitely generated
cone `PointedCone.toProperConeOfFinite hs` is salient (`K ∩ (-K) = {0}`). -/
theorem isSalient_hull_of_zero_notMem_convexHull {s : Set E} (hs : s.Finite)
    (h0 : (0 : E) ∉ convexHull ℝ s) :
    (toProperConeOfFinite hs).IsSalient := by
  by_cases hsne : s.Nonempty
  · rw [ProperCone.isSalient_iff]
    intro x hx hnx
    change x ∈ (PointedCone.hull ℝ s : Set E) at hx
    change -x ∈ (PointedCone.hull ℝ s : Set E) at hnx
    rw [SetLike.mem_coe, mem_hull_iff_exists_nonneg_mem_convexHull hsne] at hx hnx
    rcases hx with ⟨r₁, hr₁, y₁, hy₁, rfl⟩
    rcases hnx with ⟨r₂, hr₂, y₂, hy₂, hneg⟩
    by_cases hr12 : r₁ + r₂ = 0
    · have hr₁0 : r₁ = 0 := by linarith
      simp [hr₁0]
    · have hr12_pos : 0 < r₁ + r₂ := lt_of_le_of_ne (add_nonneg hr₁ hr₂) (Ne.symm hr12)
      exfalso
      apply h0
      have hcomb : (r₁ / (r₁ + r₂)) • y₁ + (r₂ / (r₁ + r₂)) • y₂ = 0 := by
        have hsum : r₁ • y₁ + r₂ • y₂ = 0 := by
          rw [show r₂ • y₂ = -(r₁ • y₁) from hneg, add_neg_cancel]
        calc
          (r₁ / (r₁ + r₂)) • y₁ + (r₂ / (r₁ + r₂)) • y₂
              = (r₁ + r₂)⁻¹ • (r₁ • y₁ + r₂ • y₂) := by
                rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
          _ = 0 := by rw [hsum, smul_zero]
      rw [← hcomb]
      exact (convex_convexHull ℝ s) hy₁ hy₂ (div_nonneg hr₁ hr12_pos.le)
        (div_nonneg hr₂ hr12_pos.le) (by rw [← add_div, div_self hr12])
  · rw [Set.not_nonempty_iff_eq_empty] at hsne
    subst hsne
    simp [toProperConeOfFinite, PointedCone.hull]

end Closedness

section ProjectionPythagoras

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pythagorean identity for orthogonal projection onto a proper cone `K`:
`‖z‖ ^ 2 = ‖K.proj z‖ ^ 2 + ‖z - K.proj z‖ ^ 2`. -/
theorem norm_sq_eq_norm_proj_sq_add_norm_sub_proj_sq (K : ProperCone ℝ E) (z : E) :
    ‖z‖ ^ 2 = ‖K.proj z‖ ^ 2 + ‖z - K.proj z‖ ^ 2 := by
  have hpyth := ProperCone.norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq K z
  have hpolar : K.polar.proj z = z - K.proj z :=
    eq_sub_of_add_eq' (ProperCone.add_polar_proj_eq_self K z)
  rwa [hpolar] at hpyth

end ProjectionPythagoras

end PointedCone

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.PolyhedralMultifunction

import TauCeti.Analysis.Convex.Homogenization
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Convex Finite Unions of Polyhedra (Rockafellar Theorem 19.6)

In any finite-dimensional real normed space, if the union of finitely many convex polyhedra is
convex, then that union is itself a convex polyhedron. The proof identifies the closed
homogenization of each nonempty polyhedron with a dual-finitely-generated pointed cone in
`E × ℝ`, passes to the finite union of generating sets via Minkowski–Weyl duality, decomposes the
height-one slice of the generated cone via `Finset.setOf_prod_one_mem_hull_eq_convexHull_add`, and
recovers the union as an affine height-one slice of a finitely generated cone.

## Main declarations

- `VariationalAnalysis.isConvexPolyhedron_biUnion_of_convex`: finite `Finset` union of convex
  polyhedra that is convex is a convex polyhedron.
- `VariationalAnalysis.isConvexPolyhedron_iUnion_of_convex`: `[Finite ι]` indexed union of convex
  polyhedra that is convex is a convex polyhedron.
- `VariationalAnalysis.isConvexPolyhedron_union_Icc_witness`: concrete non-vacuity check on
  overlapping intervals.
- `VariationalAnalysis.not_isConvexPolyhedron_disjoint_Icc_union`: sharpness check showing the
  convexity hypothesis cannot be dropped.
-/

public section

open Set Filter Topology

namespace VariationalAnalysis

section PolyhedralUnion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma fg_homogenization_of_nonempty {P : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    (hne : P.Nonempty) : (Set.homogenization P).FG := by
  classical
  obtain ⟨n, g, hP_eq⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  let φ : Fin n → Module.Dual ℝ (E × ℝ) := fun i ↦
    (-g i 0) • LinearMap.snd ℝ E ℝ - (g i).contLinear.toLinearMap.comp (LinearMap.fst ℝ E ℝ)
  let F : Finset (Module.Dual ℝ (E × ℝ)) := insert (LinearMap.snd ℝ E ℝ) (Finset.univ.image φ)
  let C : PointedCone ℝ (E × ℝ) := PointedCone.dual LinearMap.id (F : Set _)
  have hg_val (i : Fin n) (x : E) : g i x = (g i).contLinear x + g i 0 := by
    have h := (g i).contLinear_apply_vsub x 0
    change (g i).contLinear (x - 0) = g i x - g i 0 at h
    rw [sub_zero] at h; linarith
  have hmemC (p : E × ℝ) :
      p ∈ C ↔ 0 ≤ p.2 ∧ ∀ i : Fin n, (g i).contLinear p.1 ≤ (-g i 0) * p.2 := by
    simp only [C, PointedCone.mem_dual, LinearMap.id_apply, Finset.mem_coe, F, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ⟨h (Or.inl rfl), fun i ↦ ?_⟩, fun ⟨hp2, hle⟩ f hf ↦ ?_⟩
    · have hφ := h (Or.inr ⟨i, rfl⟩)
      simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.snd_apply,
        LinearMap.comp_apply, LinearMap.fst_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
        sub_nonneg] at hφ
      exact hφ
    · rcases hf with rfl | ⟨i, rfl⟩
      · exact hp2
      · simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.snd_apply,
          LinearMap.comp_apply, LinearMap.fst_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
          sub_nonneg]
        exact hle i
  have hCfg : C.FG :=
    (PointedCone.fg_iff_dualFG (C := C)).mpr (PointedCone.DualFG.dual_of_finset LinearMap.id F)
  have hCclosed : IsClosed (C : Set (E × ℝ)) := by
    have hset : (C : Set (E × ℝ)) = ⋂ f ∈ F, {z : E × ℝ | 0 ≤ f z} := by
      ext z; simp [C, PointedCone.mem_dual]
    rw [hset]
    exact isClosed_biInter fun f _ ↦
      isClosed_le continuous_const f.continuous_of_finiteDimensional
  have hCheight : ∀ z ∈ C, 0 ≤ z.2 := fun z hz ↦ ((hmemC z).mp hz).1
  have hslice : {x : E | (x, (1 : ℝ)) ∈ C} = P := by
    ext x
    rw [Set.mem_ofPred_eq, hmemC, hP_eq]
    simp only [zero_le_one, true_and, mul_one, Set.mem_ofPred_eq]
    exact forall_congr' fun i ↦ by rw [hg_val i x]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hhom : Set.homogenization P = C := by
    rw [← hslice]
    exact PointedCone.homogenization_slice_one C hCclosed hCheight (by rwa [hslice])
  rwa [hhom]

omit [FiniteDimensional ℝ E] in
private lemma mem_recessionCone_of_nonempty_subset_isClosed_convex {P U : Set E}
    (hUconv : Convex ℝ U) (hUcl : IsClosed U) (hPU : P ⊆ U) (hPne : P.Nonempty)
    {v : E} (hv : v ∈ Set.recessionCone ℝ P) : v ∈ Set.recessionCone ℝ U := by
  obtain ⟨p, hp⟩ := hPne
  rw [Set.mem_recessionCone] at hv ⊢
  intro x hx t ht
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hε_pos (k : ℕ) : 0 < ε k := inv_pos.mpr (by positivity)
  have hε_le (k : ℕ) : ε k ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hmem (k : ℕ) : (1 - ε k) • x + ε k • (p + ((ε k)⁻¹ * t) • v) ∈ U := by
    refine hUconv hx (hPU (hv p hp ((ε k)⁻¹ * t) (mul_nonneg (inv_nonneg.mpr (hε_pos k).le) ht)))
      (sub_nonneg.mpr (hε_le k)) (hε_pos k).le (sub_add_cancel 1 (ε k))
  have hsimp (k : ℕ) : (1 - ε k) • x + ε k • (p + ((ε k)⁻¹ * t) • v) =
      (1 - ε k) • x + ε k • p + t • v := by
    rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ (hε_pos k).ne', one_mul, ← add_assoc]
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun k : ℕ ↦ (1 - ε k) • x + ε k • p + t • v) atTop (𝓝 (x + t • v)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 - ε k) • x) atTop (𝓝 x) := by
      simpa [sub_zero, one_smul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hε0).smul_const x
    have h2 : Tendsto (fun k : ℕ ↦ ε k • p) atTop (𝓝 0) := by
      simpa [zero_smul] using hε0.smul_const p
    simpa [add_zero] using (h1.add h2).add tendsto_const_nhds
  exact hUcl.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ (hsimp k) ▸ hmem k)

/-- Rockafellar's Polyhedral Union Theorem (`Convex Analysis`, Theorem 19.6): in a
finite-dimensional real normed space, if the union of a finite family `{P i | i ∈ s}` of convex
polyhedra is convex, then that union is itself a convex polyhedron. -/
theorem isConvexPolyhedron_biUnion_of_convex {ι : Type*} (s : Finset ι) {P : ι → Set E}
    (hP : ∀ i ∈ s, TauCeti.IsConvexPolyhedron (P i)) (hconv : Convex ℝ (⋃ i ∈ s, P i)) :
    TauCeti.IsConvexPolyhedron (⋃ i ∈ s, P i) := by
  classical
  let U : Set E := ⋃ i ∈ s, P i
  let s' : Finset ι := s.filter fun i ↦ (P i).Nonempty
  have hU_eq : U = ⋃ i ∈ s', P i := by
    ext x
    simp only [U, Set.mem_iUnion, exists_prop, s', Finset.mem_filter]
    exact ⟨fun ⟨i, his, hxi⟩ ↦ ⟨i, ⟨his, ⟨x, hxi⟩⟩, hxi⟩,
      fun ⟨i, ⟨his, _⟩, hxi⟩ ↦ ⟨i, his, hxi⟩⟩
  change TauCeti.IsConvexPolyhedron U
  by_cases hs' : s'.Nonempty
  · have hfg : ∀ i : ι, ∃ G : Finset (E × ℝ),
        i ∈ s' → PointedCone.hull ℝ (G : Set (E × ℝ)) = Set.homogenization (P i) := fun i ↦ by
      by_cases hi : i ∈ s'
      · obtain ⟨his, hne⟩ := Finset.mem_filter.mp hi
        obtain ⟨G, hG⟩ := fg_homogenization_of_nonempty (hP i his) hne
        exact ⟨G, fun _ ↦ hG⟩
      · exact ⟨∅, fun h ↦ absurd h hi⟩
    choose G hG using hfg
    let Gall : Finset (E × ℝ) := s'.biUnion G
    let K : PointedCone ℝ (E × ℝ) := PointedCone.hull ℝ (Gall : Set (E × ℝ))
    have hheight : ∀ z ∈ Gall, 0 ≤ z.2 := by
      intro z hz
      obtain ⟨i, hi, hzG⟩ := Finset.mem_biUnion.mp hz
      have hz_hom : z ∈ Set.homogenization (P i) :=
        hG i hi ▸ PointedCone.subset_hull (Finset.mem_coe.mpr hzG)
      exact Set.homogenization_height_nonneg hz_hom
    have hU_closed : IsClosed U := s.finite_toSet.isClosed_biUnion fun i hi ↦ (hP i hi).isClosed
    have hU_slice : U = {x : E | (x, (1 : ℝ)) ∈ K} := by
      refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [hU_eq] at hx
        obtain ⟨i, hi, hxP⟩ := Set.mem_iUnion₂.mp hx
        have hx_hom : (x, (1 : ℝ)) ∈ Set.homogenization (P i) := Set.mem_homogenization_one hxP
        rw [← hG i hi] at hx_hom
        exact (Submodule.span_mono
          (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem G hi))) hx_hom
      · have hslice_eq := Finset.setOf_prod_one_mem_hull_eq_convexHull_add Gall hheight
        change x ∈ {x : E | (x, (1 : ℝ)) ∈ PointedCone.hull ℝ (Gall : Set (E × ℝ))} at hx
        rw [hslice_eq] at hx
        obtain ⟨q, hq, r, hr, rfl⟩ := hx
        have hpos_sub : (Gall.positiveSliceGenerators : Set E) ⊆ U := by
          intro p hp
          obtain ⟨z, hzGall, hzpos, rfl⟩ :=
            Finset.mem_positiveSliceGenerators.mp (Finset.mem_coe.mp hp)
          obtain ⟨i, hi, hzG⟩ := Finset.mem_biUnion.mp hzGall
          have his : i ∈ s := (Finset.mem_filter.mp hi).1
          have hz_hom : (z.1, z.2) ∈ Set.homogenization (P i) :=
            hG i hi ▸ PointedCone.subset_hull (Finset.mem_coe.mpr hzG)
          have hpP : z.2⁻¹ • z.1 ∈ P i :=
            ((hP i his).convex.mem_homogenization_pos_iff (hP i his).isClosed hzpos).mp hz_hom
          exact Set.mem_iUnion₂.mpr ⟨i, his, hpP⟩
        have hqU : q ∈ U := convexHull_min hpos_sub hconv hq
        have hzero_le : PointedCone.hull ℝ (Gall.zeroSliceGenerators : Set E) ≤
            Set.recessionCone ℝ U := by
          refine Submodule.span_le.mpr fun v hv ↦ ?_
          obtain ⟨z, hzGall, hz0, rfl⟩ := Finset.mem_zeroSliceGenerators.mp (Finset.mem_coe.mp hv)
          obtain ⟨i, hi, hzG⟩ := Finset.mem_biUnion.mp hzGall
          obtain ⟨his, hne⟩ := Finset.mem_filter.mp hi
          have hz_hom : (z.1, (0 : ℝ)) ∈ Set.homogenization (P i) := by
            rw [← hz0, ← hG i hi]
            exact PointedCone.subset_hull (Finset.mem_coe.mpr hzG)
          have hvP : z.1 ∈ Set.recessionCone ℝ (P i) :=
            (hP i his).convex.mem_recessionCone_of_mem_homogenization_zero
              (hP i his).isClosed hz_hom
          exact mem_recessionCone_of_nonempty_subset_isClosed_convex hconv hU_closed
            (fun y hy ↦ Set.mem_iUnion₂.mpr ⟨i, his, hy⟩) hne hvP
        have hr_rec : r ∈ Set.recessionCone ℝ U := hzero_le hr
        simpa using Set.mem_recessionCone.mp hr_rec q hqU 1 zero_le_one
    have hK_poly : TauCeti.IsConvexPolyhedron (K : Set (E × ℝ)) :=
      isConvexPolyhedron_of_pointedCone_fg (Submodule.fg_span Gall.finite_toSet)
    let lift : E →ᴬ[ℝ] E × ℝ :=
      (ContinuousLinearMap.inl ℝ E ℝ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ E ((0 : E), (1 : ℝ))
    have hpre : U = lift ⁻¹' (K : Set (E × ℝ)) := by
      ext x
      rw [hU_slice]
      simp [lift]
    rw [hpre]
    exact hK_poly.preimage lift
  · rw [Finset.not_nonempty_iff_eq_empty] at hs'
    have hU_empty : U = ∅ := by rw [hU_eq, hs']; simp
    rw [hU_empty]
    exact TauCeti.isConvexPolyhedron_empty

/-- Rockafellar's Polyhedral Union Theorem (`Finite ι`): in a finite-dimensional real normed
space, if the union `⋃ i, P i` of finitely many convex polyhedra is convex, then it is a convex
polyhedron. -/
theorem isConvexPolyhedron_iUnion_of_convex {ι : Type*} [Finite ι] {P : ι → Set E}
    (hP : ∀ i, TauCeti.IsConvexPolyhedron (P i)) (hconv : Convex ℝ (⋃ i, P i)) :
    TauCeti.IsConvexPolyhedron (⋃ i, P i) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hEq : (⋃ i, P i) = ⋃ i ∈ Finset.univ, P i := by ext x; simp
  rw [hEq]
  exact isConvexPolyhedron_biUnion_of_convex Finset.univ (fun i _ ↦ hP i) (hEq ▸ hconv)

/-- Positive non-vacuity witness: the union `[0, 2] ∪ [1, 3]` of two overlapping polyhedral
intervals in `ℝ` is convex, hence a convex polyhedron. -/
theorem isConvexPolyhedron_union_Icc_witness :
    TauCeti.IsConvexPolyhedron (Set.Icc (0 : ℝ) 2 ∪ Set.Icc 1 3) := by
  let P : Bool → Set ℝ := fun b ↦ if b then Set.Icc 0 2 else Set.Icc 1 3
  have hEq : Set.Icc (0 : ℝ) 2 ∪ Set.Icc 1 3 = ⋃ b : Bool, P b := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool, P]
    exact or_comm
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) 2 ∪ Set.Icc 1 3) := by
    have hIcc : Set.Icc (0 : ℝ) 2 ∪ Set.Icc 1 3 = Set.Icc 0 3 := by
      ext x
      simp only [Set.mem_union, Set.mem_Icc]
      refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      · by_cases hx : x ≤ 2
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨by linarith, h2⟩
    exact hIcc ▸ convex_Icc 0 3
  rw [hEq]
  refine isConvexPolyhedron_iUnion_of_convex (fun b ↦ ?_) (hEq ▸ hconv)
  cases b <;> exact TauCeti.isConvexPolyhedron_Icc _ _

/-- Sharpness witness: the disjoint union `[0, 1] ∪ [2, 3]` of two convex polyhedra in `ℝ` fails
to be convex and is not a convex polyhedron. -/
theorem not_isConvexPolyhedron_disjoint_Icc_union :
    ¬ TauCeti.IsConvexPolyhedron (Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) := by
  intro hpoly
  have hmid := hpoly.convex (Or.inl ⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ _)
    (Or.inr ⟨le_rfl, by norm_num⟩ : (2 : ℝ) ∈ _)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Set.mem_union, Set.mem_Icc, smul_eq_mul] at hmid
  norm_num at hmid

end PolyhedralUnion

end VariationalAnalysis

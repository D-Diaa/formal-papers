module

public import PaperLib.Optimization.Convex.GeneralizedPolyhedral.Defs

import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Minkowski–Weyl Representation, Linear Image Closure, and Optimal Attainment

This module establishes the finite-generator plus closed-lineality representation theory and
fundamental variational permanence properties of generalized polyhedral convex sets and functions
in real topological and locally convex topological vector spaces, following Rockafellar (1970),
Bonnans–Shapiro (2000), Luan–Yao–Yen (2017), and Mordukhovich–Nam (2022):

* **Minkowski–Weyl–Rockafellar decomposition**: A nonempty subset `D` of a real locally convex
  topological vector space `X` is a generalized convex polyhedron
  (`PaperLib.Convex.IsGenConvexPolyhedron`) if and only if
  `D = convexHull ℝ U + PointedCone.hull ℝ V + X₀` for a nonempty `Finset` `U`, a `Finset` `V`,
  and a closed linear subspace `X₀ : Submodule ℝ X`; `D` is a classical convex polyhedron
  (`TauCeti.IsConvexPolyhedron`) if and only if in addition `X ⧸ X₀` is finite-dimensional.
* **Closure of continuous linear images**: For any continuous linear operator `T : X →L[ℝ] Y` into
  a locally convex topological vector space `Y` and any generalized convex polyhedron `D ⊆ X`, the
  topological closure `closure (T '' D)` is a generalized convex polyhedron in `Y`.
* **Existence of optimal solutions**: Every proper generalized polyhedral convex function
  `ψ : Y → EReal` bounded below by a real constant on a generalized convex polyhedron `C ⊆ Y` that
  meets the effective domain `{y | ψ y ≠ ⊤}` attains its finite infimum `sInf (ψ '' C)` at a point
  `y₀ ∈ C`.
* **Non-vacuity and sharpness benchmarks**: Concrete attainment on an unbounded polyhedral ray in
  `ℝ × ℝ` with an objective unbounded below on `ℝ × ℝ`, together with sharpness counterexamples on
  `ℝ` showing failure of attainment on the non-polyhedral convex constraint `Set.Ioi 0` and for the
  smooth proper convex non-polyhedral objective `y ↦ (Real.exp (-y) : EReal)`.

## Main results

* Generator-to-inequality and Minkowski–Weyl–Rockafellar equivalences:
  `PaperLib.Convex.isGenConvexPolyhedron_convexHull_add_cone_add_submodule`,
  `PaperLib.Convex.isConvexPolyhedron_convexHull_add_cone_add_submodule`,
  `PaperLib.Convex.IsGenConvexPolyhedron.exists_convexHull_add_cone_add_submodule`,
  `PaperLib.Convex.exists_convexHull_add_cone_add_submodule_of_isConvexPolyhedron`,
  `PaperLib.Convex.isGenConvexPolyhedron_iff_exists_convexHull_add_cone_add_submodule`,
  `PaperLib.Convex.isConvexPolyhedron_iff_exists_convexHull_add_cone_add_submodule`.
* Closure of continuous linear images:
  `PaperLib.Convex.IsGenConvexPolyhedron.closure_image_continuousLinearMap`.
* Optimal attainment and benchmarks:
  `PaperLib.Convex.IsGenPolyhedralConvexFun.exists_isMinOn_of_bddBelow`,
  `PaperLib.Convex.exists_min_unbounded_genPolyhedral_ray_r2`,
  `PaperLib.Convex.not_exists_min_of_nonPolyhedral_constraint_ioi`,
  `PaperLib.Convex.not_isGenPolyhedralConvexFun_exp_neg`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970.
  DOI: `10.1515/9781400873173`.
* J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer, 2000.
  DOI: `10.1007/978-1-4612-1394-9`.
* N. N. Luan, J.-C. Yao, and N. D. Yen, "On Some Generalized Polyhedral Convex Constructions",
  *Numerical Functional Analysis and Optimization* 39 (2018), 537–570.
  DOI: `10.1080/01630563.2017.1387863`.
* B. S. Mordukhovich and N. M. Nam, *Convex Analysis and Beyond*, Springer, 2022.
  DOI: `10.1007/978-3-030-94785-9`.
-/

public section

open Filter Set Topology
open scoped Pointwise NNReal PaperLib.Submodule

/-! ### Homogenization and Quotient Reduction Helpers -/

section HomogenizationHelpers

private lemma mem_convexHull_add_cone_iff_homogenized {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U V : Finset E) (y : E) :
    y ∈ convexHull ℝ (U : Set E) + (PointedCone.hull ℝ (V : Set E) : Set E) ↔
      (y, (1 : ℝ)) ∈ PointedCone.hull ℝ
        ((U : Set E) ×ˢ {(1 : ℝ)} ∪ (V : Set E) ×ˢ {(0 : ℝ)}) := by
  classical
  let T : Finset (E × ℝ) :=
    U.image (fun u ↦ (u, (1 : ℝ))) ∪ V.image (fun v ↦ (v, (0 : ℝ)))
  let C : PointedCone ℝ (E × ℝ) := PointedCone.hull ℝ (T : Set (E × ℝ))
  have hT_coe : (T : Set (E × ℝ)) = (U : Set E) ×ˢ {(1 : ℝ)} ∪ (V : Set E) ×ˢ {(0 : ℝ)} := by
    ext ⟨z, r⟩
    simp [T, eq_comm]
  rw [← hT_coe]
  change y ∈ convexHull ℝ (U : Set E) + (PointedCone.hull ℝ (V : Set E) : Set E) ↔ (y, (1 : ℝ)) ∈ C
  constructor
  · rintro ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    obtain ⟨w, hw_nn, hw_sum, rfl⟩ := Finset.mem_convexHull'.mp hy₁
    have hy₁C : (∑ u ∈ U, w u • u, (1 : ℝ)) ∈ C := by
      have hsum_eq : ∑ u ∈ U, w u • (u, (1 : ℝ)) = (∑ u ∈ U, w u • u, (1 : ℝ)) :=
        Prod.ext (by simp [Prod.fst_sum]) (by simpa [Prod.snd_sum, smul_eq_mul] using hw_sum)
      rw [← hsum_eq]
      exact C.sum_mem fun u hu ↦ PointedCone.smul_mem C (hw_nn u hu)
        (PointedCone.subset_hull (Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu))))
    have hy₂C : (y₂, (0 : ℝ)) ∈ C := by
      have hle : PointedCone.hull ℝ (V : Set E) ≤ C.comap (LinearMap.inl ℝ E ℝ) := by
        rw [Submodule.span_le]
        intro v hv
        exact PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hv))))
      exact hle hy₂
    simpa using C.add_mem hy₁C hy₂C
  · intro hyC
    obtain ⟨c, hc_supp, hc_nn, hc_sum⟩ := PointedCone.mem_hull_set.mp hyC
    let S₁ : Finset (E × ℝ) := c.support.filter (fun p ↦ p.2 = 1)
    let S₀ : Finset (E × ℝ) := c.support.filter (fun p ↦ p.2 ≠ 1)
    have hsplit : ∑ p ∈ S₁, c p • p + ∑ p ∈ S₀, c p • p = (y, (1 : ℝ)) := by
      rw [Finset.sum_filter_add_sum_filter_not]
      simpa [Finsupp.sum] using hc_sum
    have hpS₁ : ∀ p ∈ S₁, p.1 ∈ U ∧ p.2 = 1 := fun p hp ↦ by
      have hpT : p ∈ T := Finset.mem_coe.mp (hc_supp (Finset.mem_filter.mp hp).1)
      have hp2 : p.2 = 1 := (Finset.mem_filter.mp hp).2
      rcases Finset.mem_union.mp hpT with hpU | hpV
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hpU
        exact ⟨hu, rfl⟩
      · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hpV
        norm_num at hp2
    have hpS₀ : ∀ p ∈ S₀, p.1 ∈ V ∧ p.2 = 0 := fun p hp ↦ by
      have hpT : p ∈ T := Finset.mem_coe.mp (hc_supp (Finset.mem_filter.mp hp).1)
      have hp2 : p.2 ≠ 1 := (Finset.mem_filter.mp hp).2
      rcases Finset.mem_union.mp hpT with hpU | hpV
      · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hpU
        exact absurd rfl hp2
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hpV
        exact ⟨hv, rfl⟩
    have hsum1 : ∑ p ∈ S₁, c p = 1 := by
      have hsnd := congrArg Prod.snd hsplit
      simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at hsnd
      have h1 : ∑ p ∈ S₁, c p * p.2 = ∑ p ∈ S₁, c p :=
        Finset.sum_congr rfl fun p hp ↦ by rw [(hpS₁ p hp).2, mul_one]
      have h0 : ∑ p ∈ S₀, c p * p.2 = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by rw [(hpS₀ p hp).2, mul_zero]
      linarith
    have hfst : (∑ p ∈ S₁, c p • p.1) + (∑ p ∈ S₀, c p • p.1) = y := by
      simpa [Prod.fst_add, Prod.fst_sum] using congrArg Prod.fst hsplit
    refine ⟨∑ p ∈ S₁, c p • p.1, ?_, ∑ p ∈ S₀, c p • p.1, ?_, hfst⟩
    · exact (convex_convexHull ℝ (U : Set E)).sum_mem (fun p _ ↦ hc_nn p) hsum1 fun p hp ↦
        subset_convexHull ℝ (U : Set E) (Finset.mem_coe.mpr (hpS₁ p hp).1)
    · exact (PointedCone.hull ℝ (V : Set E)).sum_mem fun p hp ↦
        PointedCone.smul_mem _ (hc_nn p)
          (PointedCone.subset_hull (Finset.mem_coe.mpr (hpS₀ p hp).1))

private lemma exists_strongDual_le_of_finiteDimensional_convexHull_add_cone {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] (U V : Finset E) :
    ∃ (m : ℕ) (ψ : Fin m → StrongDual ℝ E) (β : Fin m → ℝ),
      convexHull ℝ (U : Set E) + (PointedCone.hull ℝ (V : Set E) : Set E) =
        {y : E | ∀ i, ψ i y ≤ β i} := by
  classical
  let T : Finset (E × ℝ) :=
    U.image (fun u ↦ (u, (1 : ℝ))) ∪ V.image (fun v ↦ (v, (0 : ℝ)))
  let C : PointedCone ℝ (E × ℝ) := PointedCone.hull ℝ (T : Set (E × ℝ))
  obtain ⟨F, hF⟩ := (PointedCone.fg_iff_dualFG (C := C)).mp (Submodule.fg_span T.finite_toSet)
  let e := F.equivFin
  refine ⟨F.card,
    fun i ↦ LinearMap.toContinuousLinearMap (-(e.symm i).1.comp (LinearMap.inl ℝ E ℝ)),
    fun i ↦ (e.symm i).1 (0, 1), ?_⟩
  ext y
  have hT_eq : (U : Set E) ×ˢ {(1 : ℝ)} ∪ (V : Set E) ×ˢ {(0 : ℝ)} = (T : Set (E × ℝ)) := by
    ext ⟨z, r⟩
    simp [T, eq_comm]
  rw [mem_convexHull_add_cone_iff_homogenized U V y, hT_eq]
  change (y, (1 : ℝ)) ∈ C ↔ _
  rw [← hF]
  simp only [PointedCone.mem_dual, LinearMap.id_apply, Finset.mem_coe, Set.mem_ofPred_eq,
    LinearMap.coe_toContinuousLinearMap', LinearMap.neg_apply, LinearMap.comp_apply,
    LinearMap.inl_apply]
  have hdec (φ : Module.Dual ℝ (E × ℝ)) : φ (y, (1 : ℝ)) = φ (y, 0) + φ (0, 1) := by
    rw [← map_add]
    simp
  refine ⟨fun hy i ↦ ?_, fun hy φ hφ ↦ ?_⟩
  · have h0 := hy (e.symm i).2
    rw [hdec] at h0
    linarith
  · have h0 := hy (e ⟨φ, hφ⟩)
    simp only [Equiv.symm_apply_apply] at h0
    rw [hdec]
    linarith

private lemma image_pointedCone_hull {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (f : X →ₗ[ℝ] Y) (s : Set X) :
    f '' (PointedCone.hull ℝ s : Set X) = (PointedCone.hull ℝ (f '' s) : Set Y) := by
  rw [← PointedCone.coe_map]
  exact congrArg SetLike.coe (Submodule.map_span (f : X →ₗ[ℝ≥0] Y) s)

private lemma quotient_reduction_convexHull_add_cone_add_submodule {X : Type*}
    [AddCommGroup X] [Module ℝ X] {U V : Finset X} (X₀ : Submodule ℝ X) {u₀ : X} (hu₀ : u₀ ∈ U) :
    let Q₁ : Submodule ℝ (X ⧸ X₀) :=
      vectorSpan ℝ (X₀.mkQ '' (U : Set X)) ⊔ Submodule.span ℝ (X₀.mkQ '' (V : Set X))
    ∃ (U₁ V₁ : Finset Q₁),
      FiniteDimensional ℝ Q₁ ∧
      ∀ x : X,
        x ∈ convexHull ℝ (U : Set X) + (PointedCone.hull ℝ (V : Set X) : Set X) + (X₀ : Set X) ↔
          ∃ hq : X₀.mkQ x - X₀.mkQ u₀ ∈ Q₁,
            (⟨X₀.mkQ x - X₀.mkQ u₀, hq⟩ : Q₁) ∈
              convexHull ℝ (U₁ : Set Q₁) + (PointedCone.hull ℝ (V₁ : Set Q₁) : Set Q₁) := by
  classical
  intro Q₁
  have hFD₁ : FiniteDimensional ℝ (vectorSpan ℝ (X₀.mkQ '' (U : Set X))) := by
    rw [vectorSpan_def]
    exact Module.Finite.span_of_finite ℝ ((U.finite_toSet.image X₀.mkQ).vsub
      (U.finite_toSet.image X₀.mkQ))
  have hFD₂ : FiniteDimensional ℝ (Submodule.span ℝ (X₀.mkQ '' (V : Set X))) :=
    Module.Finite.span_of_finite ℝ (V.finite_toSet.image X₀.mkQ)
  have hFD : FiniteDimensional ℝ Q₁ := Submodule.finiteDimensional_sup _ _
  have hu_mem : ∀ u ∈ U, X₀.mkQ u - X₀.mkQ u₀ ∈ Q₁ := fun u hu ↦
    Submodule.mem_sup_left
      (vsub_mem_vectorSpan ℝ ⟨u, Finset.mem_coe.mpr hu, rfl⟩ ⟨u₀, Finset.mem_coe.mpr hu₀, rfl⟩)
  have hv_mem : ∀ v ∈ V, X₀.mkQ v ∈ Q₁ := fun v hv ↦
    Submodule.mem_sup_right (Submodule.subset_span ⟨v, Finset.mem_coe.mpr hv, rfl⟩)
  let U₁ : Finset Q₁ := U.attach.image fun u ↦ ⟨X₀.mkQ u.1 - X₀.mkQ u₀, hu_mem u.1 u.2⟩
  let V₁ : Finset Q₁ := V.attach.image fun v ↦ ⟨X₀.mkQ v.1, hv_mem v.1 v.2⟩
  have hU₁_val : Q₁.subtype '' (U₁ : Set Q₁) =
      (fun q ↦ q - X₀.mkQ u₀) '' (X₀.mkQ '' (U : Set X)) := by
    ext y
    simp only [U₁, Finset.coe_image, Finset.coe_attach, Set.image_image, Submodule.coe_subtype,
      Set.mem_image, Set.mem_univ, true_and, Subtype.exists, Finset.mem_coe, exists_prop]
  have hV₁_val : Q₁.subtype '' (V₁ : Set Q₁) = X₀.mkQ '' (V : Set X) := by
    ext y
    simp only [V₁, Finset.coe_image, Finset.coe_attach, Set.image_image, Submodule.coe_subtype,
      Set.mem_image, Set.mem_univ, true_and, Subtype.exists, Finset.mem_coe, exists_prop]
  have hconv_sub : (fun q : X ⧸ X₀ ↦ q - X₀.mkQ u₀) '' convexHull ℝ (X₀.mkQ '' (U : Set X)) =
      convexHull ℝ ((fun q ↦ q - X₀.mkQ u₀) '' (X₀.mkQ '' (U : Set X))) := by
    let f : (X ⧸ X₀) →ᵃ[ℝ] (X ⧸ X₀) :=
      AffineMap.id ℝ (X ⧸ X₀) - AffineMap.const ℝ (X ⧸ X₀) (X₀.mkQ u₀)
    have hf : (f : (X ⧸ X₀) → (X ⧸ X₀)) = fun q ↦ q - X₀.mkQ u₀ := by
      ext q
      rfl
    simpa [hf] using f.image_convexHull (X₀.mkQ '' (U : Set X))
  refine ⟨U₁, V₁, hFD, fun x ↦ ?_⟩
  constructor
  · rintro ⟨_, ⟨u', hu', v', hv', rfl⟩, w, hw, rfl⟩
    have hshift : X₀.mkQ u' - X₀.mkQ u₀ ∈ Q₁.subtype '' convexHull ℝ (U₁ : Set Q₁) := by
      rw [Q₁.subtype.image_convexHull, hU₁_val, ← hconv_sub]
      exact ⟨X₀.mkQ u', by rw [← X₀.mkQ.image_convexHull]; exact ⟨u', hu', rfl⟩, rfl⟩
    obtain ⟨q₁, hq₁, hq₁_eq⟩ := hshift
    have hv_img : X₀.mkQ v' ∈ Q₁.subtype '' (PointedCone.hull ℝ (V₁ : Set Q₁) : Set Q₁) := by
      rw [image_pointedCone_hull, hV₁_val, ← image_pointedCone_hull]
      exact ⟨v', hv', rfl⟩
    obtain ⟨q₂, hq₂, hq₂_eq⟩ := hv_img
    have hmk_w : X₀.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero X₀).mpr hw
    have htot : X₀.mkQ (u' + v' + w) - X₀.mkQ u₀ = Q₁.subtype (q₁ + q₂) := by
      rw [map_add, map_add, hmk_w, add_zero, add_sub_right_comm, ← hq₁_eq, ← hq₂_eq, map_add]
    refine ⟨htot ▸ (q₁ + q₂).2, ?_⟩
    have hq_eq : (⟨X₀.mkQ (u' + v' + w) - X₀.mkQ u₀, htot ▸ (q₁ + q₂).2⟩ : Q₁) = q₁ + q₂ :=
      Subtype.ext htot
    rw [hq_eq]
    exact ⟨q₁, hq₁, q₂, hq₂, rfl⟩
  · rintro ⟨hq, q₁, hq₁, q₂, hq₂, hq_sum⟩
    have hq₁_sub : Q₁.subtype q₁ ∈
        (fun q : X ⧸ X₀ ↦ q - X₀.mkQ u₀) '' (X₀.mkQ '' convexHull ℝ (U : Set X)) := by
      have hm : Q₁.subtype q₁ ∈ Q₁.subtype '' convexHull ℝ (U₁ : Set Q₁) := ⟨q₁, hq₁, rfl⟩
      rwa [Q₁.subtype.image_convexHull, hU₁_val, ← hconv_sub, ← X₀.mkQ.image_convexHull] at hm
    obtain ⟨_, ⟨u', hu', rfl⟩, hu'_eq⟩ := hq₁_sub
    have hq₂_sub : Q₁.subtype q₂ ∈ X₀.mkQ '' (PointedCone.hull ℝ (V : Set X) : Set X) := by
      have hm : Q₁.subtype q₂ ∈ Q₁.subtype '' (PointedCone.hull ℝ (V₁ : Set Q₁) : Set Q₁) :=
        ⟨q₂, hq₂, rfl⟩
      rwa [image_pointedCone_hull, hV₁_val, ← image_pointedCone_hull] at hm
    obtain ⟨v', hv', hv'_eq⟩ := hq₂_sub
    have hval_sum : X₀.mkQ x - X₀.mkQ u₀ = (X₀.mkQ u' - X₀.mkQ u₀) + X₀.mkQ v' := by
      have h1 : Q₁.subtype (q₁ + q₂) = X₀.mkQ x - X₀.mkQ u₀ := congrArg Q₁.subtype hq_sum
      rw [map_add, ← hu'_eq, ← hv'_eq] at h1
      exact h1.symm
    have hdiff_zero : X₀.mkQ (x - (u' + v')) = 0 := by
      rw [map_sub, map_add]
      exact sub_eq_zero.mpr (by
        calc X₀.mkQ x = X₀.mkQ x - X₀.mkQ u₀ + X₀.mkQ u₀ := (sub_add_cancel _ _).symm
          _ = (X₀.mkQ u' - X₀.mkQ u₀ + X₀.mkQ v') + X₀.mkQ u₀ := by rw [hval_sum]
          _ = X₀.mkQ u' + X₀.mkQ v' := by abel)
    have hw : x - (u' + v') ∈ X₀ := (Submodule.Quotient.mk_eq_zero X₀).mp hdiff_zero
    exact ⟨u' + v', ⟨u', hu', v', hv', rfl⟩, x - (u' + v'), hw, add_sub_cancel _ _⟩

private lemma exists_convexHull_add_cone_of_finiteDimensional_dual_le {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (l : Fin m → Module.Dual ℝ E)
    (β : Fin m → ℝ) (hβ : ∀ i, 0 ≤ β i) :
    ∃ (U₀ V₀ : Finset E), U₀.Nonempty ∧
      {y : E | ∀ i, l i y ≤ β i} =
        convexHull ℝ (U₀ : Set E) + (PointedCone.hull ℝ (V₀ : Set E) : Set E) := by
  classical
  let φ : Fin m → Module.Dual ℝ (E × ℝ) := fun i ↦
    β i • LinearMap.snd ℝ E ℝ - (l i).comp (LinearMap.fst ℝ E ℝ)
  let F : Finset (Module.Dual ℝ (E × ℝ)) := insert (LinearMap.snd ℝ E ℝ) (Finset.univ.image φ)
  let C : PointedCone ℝ (E × ℝ) := PointedCone.dual LinearMap.id (F : Set _)
  have hmemC (p : E × ℝ) : p ∈ C ↔ 0 ≤ p.2 ∧ ∀ i : Fin m, l i p.1 ≤ β i * p.2 := by
    simp only [C, PointedCone.mem_dual, LinearMap.id_apply, Finset.mem_coe, F, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ⟨h (Or.inl rfl), fun i ↦ ?_⟩, fun ⟨hp2, hli⟩ f hf ↦ ?_⟩
    · simpa [φ, smul_eq_mul, sub_nonneg] using h (Or.inr ⟨i, rfl⟩)
    · rcases hf with rfl | ⟨i, rfl⟩
      · exact hp2
      · simpa [φ, smul_eq_mul, sub_nonneg] using hli i
  obtain ⟨G, hG⟩ := (PointedCone.fg_iff_dualFG (C := C)).mpr
    (PointedCone.DualFG.dual_of_finset LinearMap.id F)
  let G_pos : Finset (E × ℝ) := G.filter fun g ↦ 0 < g.2
  let G_zero : Finset (E × ℝ) := G.filter fun g ↦ ¬ 0 < g.2
  have h01_mem : ((0 : E), (1 : ℝ)) ∈ C :=
    (hmemC (0, 1)).mpr ⟨zero_le_one, fun i ↦ by simpa using hβ i⟩
  have hG_pos_ne : G_pos.Nonempty := by
    by_contra hG_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hG_empty
    obtain ⟨c, hc_supp, -, hc_sum⟩ := PointedCone.mem_hull_set.mp (hG.symm ▸ h01_mem)
    have hsnd := congrArg Prod.snd hc_sum
    simp only [Finsupp.sum, Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at hsnd
    have hzero : ∑ g ∈ c.support, c g * g.2 = 0 := Finset.sum_eq_zero fun g hg ↦ by
      have hgG : g ∈ G := Finset.mem_coe.mp (hc_supp hg)
      have hgC : g ∈ C := hG ▸ PointedCone.subset_hull (Finset.mem_coe.mpr hgG)
      have hg2_not_pos : ¬ 0 < g.2 := fun hpos ↦ by
        have hm : g ∈ G_pos := Finset.mem_filter.mpr ⟨hgG, hpos⟩
        simp [hG_empty] at hm
      rw [le_antisymm (not_lt.mp hg2_not_pos) ((hmemC g).mp hgC).1, mul_zero]
    linarith
  let U₀ : Finset E := G_pos.image fun g ↦ g.2⁻¹ • g.1
  let V₀ : Finset E := G_zero.image Prod.fst
  refine ⟨U₀, V₀, hG_pos_ne.image _, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    have hyC : (y, (1 : ℝ)) ∈ C := (hmemC (y, 1)).mpr ⟨zero_le_one, fun i ↦ by simpa using hy i⟩
    obtain ⟨c, hc_supp, hc_nn, hc_sum⟩ := PointedCone.mem_hull_set.mp (hG.symm ▸ hyC)
    let S_pos : Finset (E × ℝ) := c.support.filter fun g ↦ 0 < g.2
    let S_zero : Finset (E × ℝ) := c.support.filter fun g ↦ ¬ 0 < g.2
    have hsplit : ∑ g ∈ S_pos, c g • g + ∑ g ∈ S_zero, c g • g = (y, (1 : ℝ)) := by
      rw [Finset.sum_filter_add_sum_filter_not]
      simpa [Finsupp.sum] using hc_sum
    have hg_zero_snd : ∀ g ∈ S_zero, g.2 = 0 := fun g hg ↦ by
      have hgG : g ∈ G := Finset.mem_coe.mp (hc_supp (Finset.mem_filter.mp hg).1)
      have hgC : g ∈ C := hG ▸ PointedCone.subset_hull (Finset.mem_coe.mpr hgG)
      exact le_antisymm (not_lt.mp (Finset.mem_filter.mp hg).2) ((hmemC g).mp hgC).1
    have hsum1 : ∑ g ∈ S_pos, c g * g.2 = 1 := by
      have hsnd := congrArg Prod.snd hsplit
      simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at hsnd
      have h0 : ∑ g ∈ S_zero, c g * g.2 = 0 :=
        Finset.sum_eq_zero fun g hg ↦ by rw [hg_zero_snd g hg, mul_zero]
      linarith
    have hfst : (∑ g ∈ S_pos, (c g * g.2) • (g.2⁻¹ • g.1)) + ∑ g ∈ S_zero, c g • g.1 = y := by
      have h1 : ∑ g ∈ S_pos, c g • g.1 + ∑ g ∈ S_zero, c g • g.1 = y := by
        simpa [Prod.fst_add, Prod.fst_sum] using congrArg Prod.fst hsplit
      rw [← h1]
      congr 1
      exact Finset.sum_congr rfl fun g hg ↦ by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (Finset.mem_filter.mp hg).2.ne', mul_one]
    refine ⟨_, (convex_convexHull ℝ (U₀ : Set E)).sum_mem
        (fun g hg ↦ mul_nonneg (hc_nn g) (Finset.mem_filter.mp hg).2.le) hsum1 fun g hg ↦
        subset_convexHull ℝ (U₀ : Set E) (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hc_supp (Finset.mem_filter.mp hg).1),
            (Finset.mem_filter.mp hg).2⟩, rfl⟩)),
      _, (PointedCone.hull ℝ (V₀ : Set E)).sum_mem fun g hg ↦
        PointedCone.smul_mem _ (hc_nn g) (PointedCone.subset_hull (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr
            ⟨Finset.mem_coe.mp (hc_supp (Finset.mem_filter.mp hg).1),
              (Finset.mem_filter.mp hg).2⟩, rfl⟩))), hfst⟩
  · rintro _ ⟨u', hu', v', hv', rfl⟩
    have hconv_P : Convex ℝ {y : E | ∀ i, l i y ≤ β i} := by
      rw [Set.ofPred_forall]
      exact convex_iInter fun i ↦ (convex_Iic (β i)).linear_preimage (l i)
    have hU₀_sub : (U₀ : Set E) ⊆ {y : E | ∀ i, l i y ≤ β i} := by
      intro u hu i
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨hgG, hg_pos⟩ := Finset.mem_filter.mp hg
      have hgC := (hmemC g).mp (hG ▸ PointedCone.subset_hull (Finset.mem_coe.mpr hgG))
      rw [map_smul, smul_eq_mul]
      calc g.2⁻¹ * l i g.1 ≤ g.2⁻¹ * (β i * g.2) :=
          mul_le_mul_of_nonneg_left (hgC.2 i) (inv_nonneg.mpr hg_pos.le)
        _ = β i * (g.2⁻¹ * g.2) := by ring
        _ = β i := by rw [inv_mul_cancel₀ hg_pos.ne', mul_one]
    have hu'P : ∀ i, l i u' ≤ β i := convexHull_min hU₀_sub hconv_P hu'
    let recCone : PointedCone ℝ E :=
      { carrier := {z : E | ∀ i, l i z ≤ 0}
        add_mem' := fun {a b} ha hb i ↦ by rw [map_add]; linarith [ha i, hb i]
        zero_mem' := fun i ↦ by simp
        smul_mem' := fun c {z} hz i ↦ by
          change l i ((c : ℝ) • z) ≤ 0
          rw [map_smul, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos c.2 (hz i) }
    have hv'C : ∀ i, l i v' ≤ 0 := by
      have hle_cone : PointedCone.hull ℝ (V₀ : Set E) ≤ recCone := by
        rw [Submodule.span_le]
        intro v hv i
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        obtain ⟨hgG, hg_not_pos⟩ := Finset.mem_filter.mp hg
        have hgC := (hmemC g).mp (hG ▸ PointedCone.subset_hull (Finset.mem_coe.mpr hgG))
        simpa [le_antisymm (not_lt.mp hg_not_pos) hgC.1] using hgC.2 i
      exact hle_cone hv'
    intro i
    rw [map_add]
    linarith [hu'P i, hv'C i]

private lemma exists_decomposition_of_affine_and_strongDual_le {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {m : ℕ} (xStar : Fin m → StrongDual ℝ X) (α : Fin m → ℝ) (L : AffineSubspace ℝ X)
    (hL : IsClosed (L : Set X)) {x₀ : X}
    (hx₀ : x₀ ∈ {x ∈ (L : Set X) | ∀ i, xStar i x ≤ α i}) :
    let X₀ : Submodule ℝ X :=
      L.direction ⊓ LinearMap.ker (LinearMap.pi fun i ↦ (xStar i).toLinearMap)
    IsClosed (X₀ : Set X) ∧
      ∃ (U V : Finset X), U.Nonempty ∧
        {x ∈ (L : Set X) | ∀ i, xStar i x ≤ α i} =
          convexHull ℝ (U : Set X) + (PointedCone.hull ℝ (V : Set X) : Set X) + (X₀ : Set X) := by
  classical
  intro X₀
  rcases hx₀ with ⟨hx₀L, hx₀_le⟩
  let W : Submodule ℝ X := L.direction
  have hW_closed : IsClosed (W : Set X) := by
    have hdir : (W : Set X) = (Homeomorph.vaddConst x₀).symm '' (L : Set X) := by
      rw [AffineSubspace.coe_direction_eq_vsub_set_right hx₀L]
      ext v
      simp [vsub_eq_sub, sub_eq_neg_add]
    rw [hdir]
    exact (Homeomorph.vaddConst x₀).symm.isClosed_image.mpr hL
  have hX₀_coe : (X₀ : Set X) = (W : Set X) ∩ ⋂ i : Fin m, {x : X | xStar i x = 0} := by
    ext x
    simp [X₀, W, funext_iff]
  refine ⟨hX₀_coe ▸ hW_closed.inter
    (isClosed_iInter fun i ↦ isClosed_eq (xStar i).continuous continuous_const), ?_⟩
  let Φ : W →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i ↦ (xStar i).toLinearMap.comp W.subtype
  let K : Submodule ℝ W := LinearMap.ker Φ
  have hquot_fd : FiniteDimensional ℝ (W ⧸ K) := Module.Finite.equiv Φ.quotKerEquivRange.symm
  obtain ⟨W₁_sub, hcompl⟩ := Submodule.exists_isCompl K
  have hW₁_sub_fd : FiniteDimensional ℝ W₁_sub :=
    Module.Finite.equiv (K.quotientEquivOfIsCompl W₁_sub hcompl)
  let W₁ : Submodule ℝ X := W₁_sub.map W.subtype
  have hW₁_fd : FiniteDimensional ℝ W₁ := Module.Finite.map W₁_sub W.subtype
  have hW₁_le_W : W₁ ≤ W := fun _ ⟨w, _, hw⟩ ↦ hw ▸ w.2
  obtain ⟨U₀, V₀, hU₀_ne, hW₁_eq⟩ := exists_convexHull_add_cone_of_finiteDimensional_dual_le
    (fun i : Fin m ↦ (xStar i).toLinearMap.comp W₁.subtype) (fun i ↦ α i - xStar i x₀)
    (fun i ↦ sub_nonneg.mpr (hx₀_le i))
  let U : Finset X := U₀.image fun u : W₁ ↦ x₀ + (u : X)
  let V : Finset X := V₀.image fun v : W₁ ↦ (v : X)
  let shiftW₁ : W₁ →ᵃ[ℝ] X := AffineMap.const ℝ W₁ x₀ + W₁.subtype.toAffineMap
  have hconv_U : convexHull ℝ (U : Set X) =
      (fun u : W₁ ↦ x₀ + (u : X)) '' convexHull ℝ (U₀ : Set W₁) := by
    have hf : (shiftW₁ : W₁ → X) = fun u : W₁ ↦ x₀ + (u : X) := rfl
    simpa [U, Finset.coe_image, hf] using (shiftW₁.image_convexHull (U₀ : Set W₁)).symm
  have hcone_V : (PointedCone.hull ℝ (V : Set X) : Set X) =
      W₁.subtype '' (PointedCone.hull ℝ (V₀ : Set W₁) : Set W₁) := by
    simpa [V, Finset.coe_image] using (image_pointedCone_hull W₁.subtype (V₀ : Set W₁)).symm
  refine ⟨U, V, hU₀_ne.image _, Set.Subset.antisymm ?_ ?_⟩
  · intro x ⟨hxL, hx_le⟩
    have hxW : x - x₀ ∈ W := vsub_eq_sub x x₀ ▸ AffineSubspace.vsub_mem_direction hxL hx₀L
    have htop : (⟨x - x₀, hxW⟩ : W) ∈ W₁_sub ⊔ K := hcompl.symm.sup_eq_top.symm ▸ trivial
    obtain ⟨u₁, hu₁, u₀, hu₀, hsum⟩ := Submodule.mem_sup.mp htop
    let w₁ : W₁ := ⟨(u₁ : X), ⟨u₁, hu₁, rfl⟩⟩
    have hw₀ : (u₀ : X) ∈ X₀ := ⟨u₀.2, LinearMap.mem_ker.mp hu₀⟩
    have hw₀_ker : ∀ i, xStar i (u₀ : X) = 0 := fun i ↦ congrFun (LinearMap.mem_ker.mp hw₀.2) i
    have hw_eq : (w₁ : X) + (u₀ : X) = x - x₀ := congrArg Subtype.val hsum
    have hw₁_mem :
        w₁ ∈ convexHull ℝ (U₀ : Set W₁) + (PointedCone.hull ℝ (V₀ : Set W₁) : Set W₁) := by
      rw [← hW₁_eq]
      intro i
      change xStar i (w₁ : X) ≤ α i - xStar i x₀
      rw [eq_sub_of_add_eq hw_eq, map_sub, map_sub, hw₀_ker i, sub_zero]
      linarith [hx_le i]
    obtain ⟨q₁, hq₁, q₂, hq₂, hq_sum⟩ := hw₁_mem
    refine ⟨(x₀ + (q₁ : X)) + (q₂ : X), ⟨x₀ + (q₁ : X), hconv_U ▸ ⟨q₁, hq₁, rfl⟩,
      (q₂ : X), hcone_V ▸ ⟨q₂, hq₂, rfl⟩, rfl⟩, (u₀ : X), hw₀, ?_⟩
    calc (x₀ + (q₁ : X)) + (q₂ : X) + (u₀ : X)
        = x₀ + (((q₁ + q₂ : W₁) : X) + (u₀ : X)) := by simp [add_assoc]
      _ = x₀ + ((w₁ : X) + (u₀ : X)) := by rw [show (q₁ + q₂ : W₁) = w₁ from hq_sum]
      _ = x₀ + (x - x₀) := by rw [hw_eq]
      _ = x := add_sub_cancel x₀ x
  · rintro _ ⟨_, ⟨u', hu', v', hv', rfl⟩, w₀, hw₀, rfl⟩
    obtain ⟨q₁, hq₁, rfl⟩ := hconv_U ▸ hu'
    obtain ⟨q₂, hq₂, rfl⟩ := hcone_V ▸ hv'
    have hq_le : ∀ i, xStar i ((q₁ + q₂ : W₁) : X) ≤ α i - xStar i x₀ := by
      have hm : q₁ + q₂ ∈
          {y : W₁ | ∀ i, (xStar i).toLinearMap.comp W₁.subtype y ≤ α i - xStar i x₀} :=
        hW₁_eq ▸ ⟨q₁, hq₁, q₂, hq₂, rfl⟩
      exact hm
    have hw₀_ker : ∀ i, xStar i w₀ = 0 := fun i ↦ congrFun (LinearMap.mem_ker.mp hw₀.2) i
    refine ⟨?_, fun i ↦ ?_⟩
    · have hdir : ((q₁ + q₂ : W₁) : X) + w₀ ∈ L.direction :=
        W.add_mem (hW₁_le_W (q₁ + q₂).2) hw₀.1
      simpa [vadd_eq_add, add_assoc, add_comm, add_left_comm] using
        AffineSubspace.vadd_mem_of_mem_direction hdir hx₀L
    · calc xStar i (x₀ + (q₁ : X) + (q₂ : X) + w₀)
          = xStar i x₀ + xStar i ((q₁ + q₂ : W₁) : X) + xStar i w₀ := by
            simp [map_add, add_assoc]
        _ ≤ xStar i x₀ + (α i - xStar i x₀) + 0 := by linarith [hq_le i, hw₀_ker i]
        _ = α i := by ring

end HomogenizationHelpers

/-! ### Minkowski–Weyl–Rockafellar Representation -/

namespace PaperLib.Convex

section MinkowskiWeylPolyhedron

/-- In a real topological vector space `X`, the Minkowski sum
`convexHull ℝ U + PointedCone.hull ℝ V + X₀` of the convex hull of a nonempty finite set `U`, the
finitely generated pointed cone over `V`, and a closed linear subspace `X₀` of finite codimension
(`FiniteDimensional ℝ (X ⧸ X₀)`) is a classical convex polyhedron. -/
theorem isConvexPolyhedron_convexHull_add_cone_add_submodule {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] {U V : Finset X} {X₀ : _root_.Submodule ℝ X} (hU : U.Nonempty)
    (hX₀ : IsClosed (X₀ : Set X)) [FiniteDimensional ℝ (X ⧸ X₀)] :
    TauCeti.IsConvexPolyhedron
      (convexHull ℝ (U : Set X) + (PointedCone.hull ℝ (V : Set X) : Set X) + (X₀ : Set X)) := by
  obtain ⟨u₀, hu₀⟩ := hU
  let π : X →L[ℝ] (X ⧸ X₀) := { toLinearMap := X₀.mkQ, cont := X₀.continuous_mkQ }
  let Q₁ : _root_.Submodule ℝ (X ⧸ X₀) :=
    vectorSpan ℝ (X₀.mkQ '' (U : Set X)) ⊔ _root_.Submodule.span ℝ (X₀.mkQ '' (V : Set X))
  obtain ⟨U₁, V₁, hFD_Q₁, hmem⟩ := quotient_reduction_convexHull_add_cone_add_submodule X₀ hu₀
  obtain ⟨m, ψ, β, hQ₁_eq⟩ := exists_strongDual_le_of_finiteDimensional_convexHull_add_cone U₁ V₁
  obtain ⟨Q₂, hcompl⟩ := _root_.Submodule.exists_isCompl Q₁
  let p₁ : (X ⧸ X₀) →ₗ[ℝ] Q₁ := _root_.Submodule.projectionOnto Q₁ Q₂ hcompl
  let ψTil : Fin m → StrongDual ℝ (X ⧸ X₀) := fun i ↦
    LinearMap.toContinuousLinearMap ((ψ i).toLinearMap.comp p₁)
  let LQ : AffineSubspace ℝ (X ⧸ X₀) := AffineSubspace.mk' (X₀.mkQ u₀) Q₁
  have hLQ_coe : (LQ : Set (X ⧸ X₀)) = (fun q ↦ q - X₀.mkQ u₀) ⁻¹' (Q₁ : Set (X ⧸ X₀)) := by
    ext q
    rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem
      (AffineSubspace.self_mem_mk' (X₀.mkQ u₀) Q₁), AffineSubspace.direction_mk', vsub_eq_sub]
    rfl
  have hLQ_closed : IsClosed (LQ : Set (X ⧸ X₀)) := by
    rw [hLQ_coe]
    exact Q₁.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
  let DQ : Set (X ⧸ X₀) :=
    {q ∈ (LQ : Set (X ⧸ X₀)) | ∀ i, ψTil i q ≤ β i + ψTil i (X₀.mkQ u₀)}
  have hDQ_gen : IsGenConvexPolyhedron DQ :=
    isGenConvexPolyhedron_iff.mpr
      ⟨m, ψTil, fun i ↦ β i + ψTil i (X₀.mkQ u₀), LQ, hLQ_closed, rfl⟩
  have hDQ_poly : TauCeti.IsConvexPolyhedron DQ :=
    isGenConvexPolyhedron_iff_isConvexPolyhedron_of_finiteDimensional.mp hDQ_gen
  have hpre : convexHull ℝ (U : Set X) + (PointedCone.hull ℝ (V : Set X) : Set X) + (X₀ : Set X) =
      π.toContinuousAffineMap ⁻¹' DQ := by
    ext x
    rw [hmem x, hQ₁_eq]
    change (∃ hq : X₀.mkQ x - X₀.mkQ u₀ ∈ Q₁, ∀ i, ψ i ⟨X₀.mkQ x - X₀.mkQ u₀, hq⟩ ≤ β i) ↔
      X₀.mkQ x ∈ LQ ∧ ∀ i, ψTil i (X₀.mkQ x) ≤ β i + ψTil i (X₀.mkQ u₀)
    have hmem_LQ : X₀.mkQ x ∈ LQ ↔ X₀.mkQ x - X₀.mkQ u₀ ∈ Q₁ := by
      rw [← SetLike.mem_coe, hLQ_coe, Set.mem_preimage, SetLike.mem_coe]
    rw [hmem_LQ]
    have hsub (hq : X₀.mkQ x - X₀.mkQ u₀ ∈ Q₁) (i : Fin m) :
        ψTil i (X₀.mkQ x) - ψTil i (X₀.mkQ u₀) = ψ i ⟨X₀.mkQ x - X₀.mkQ u₀, hq⟩ := by
      rw [← map_sub]
      change ψ i (p₁ (X₀.mkQ x - X₀.mkQ u₀)) = _
      rw [_root_.Submodule.projectionOnto_apply_left hcompl ⟨X₀.mkQ x - X₀.mkQ u₀, hq⟩]
    exact ⟨fun ⟨hq, hle⟩ ↦ ⟨hq, fun i ↦ by linarith [hle i, hsub hq i]⟩,
      fun ⟨hq, hle⟩ ↦ ⟨hq, fun i ↦ by linarith [hle i, hsub hq i]⟩⟩
  rw [hpre]
  exact hDQ_poly.preimage π.toContinuousAffineMap

/-- Every nonempty classical convex polyhedron `D` in a real topological additive group module `X`
decomposes as `convexHull ℝ U + PointedCone.hull ℝ V + X₀` for a nonempty `Finset` `U`, a `Finset`
`V`, and a closed linear subspace `X₀` of finite codimension (`FiniteDimensional ℝ (X ⧸ X₀)`). -/
theorem exists_convexHull_add_cone_add_submodule_of_isConvexPolyhedron {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {D : Set X} (hpoly : TauCeti.IsConvexPolyhedron D) (hD : D.Nonempty) :
    ∃ (U V : Finset X) (X₀ : _root_.Submodule ℝ X),
      U.Nonempty ∧ IsClosed (X₀ : Set X) ∧ FiniteDimensional ℝ (X ⧸ X₀) ∧
        D = convexHull ℝ (U : Set X) + (PointedCone.hull ℝ (V : Set X) : Set X) + (X₀ : Set X) := by
  obtain ⟨m, xStar, α, rfl⟩ := isConvexPolyhedron_iff_exists_strongDual_le.mp hpoly
  obtain ⟨x₀, hx₀⟩ := hD
  obtain ⟨hX₀_closed, U, V, hU_ne, hEq⟩ := exists_decomposition_of_affine_and_strongDual_le
    xStar α ⊤ isClosed_univ ⟨trivial, hx₀⟩
  let Φ : X →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i ↦ (xStar i).toLinearMap
  let X₀ : _root_.Submodule ℝ X := (⊤ : AffineSubspace ℝ X).direction ⊓ LinearMap.ker Φ
  have hX₀_ker : X₀ = LinearMap.ker Φ := by simp [X₀]
  have hFD : FiniteDimensional ℝ (X ⧸ X₀) :=
    hX₀_ker ▸ Module.Finite.equiv Φ.quotKerEquivRange.symm
  refine ⟨U, V, X₀, hU_ne, hX₀_closed, hFD, ?_⟩
  rw [show {x : X | ∀ i, xStar i x ≤ α i} =
    {x ∈ ((⊤ : AffineSubspace ℝ X) : Set X) | ∀ i, xStar i x ≤ α i} by ext x; simp]
  exact hEq

end MinkowskiWeylPolyhedron

section MinkowskiWeylGenPolyhedron

/-- **Minkowski–Weyl–Rockafellar representation of classical convex polyhedra.** A nonempty subset
`D` of a real topological vector space `X` is a classical convex polyhedron if and only if
`D = convexHull ℝ U + PointedCone.hull ℝ V + X₀` for a nonempty `Finset` `U`, a `Finset` `V`, and a
closed linear subspace `X₀` of finite codimension (`FiniteDimensional ℝ (X ⧸ X₀)`). -/
theorem isConvexPolyhedron_iff_exists_convexHull_add_cone_add_submodule {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] {D : Set X} (hD : D.Nonempty) :
    TauCeti.IsConvexPolyhedron D ↔
      ∃ (U V : Finset X) (X₀ : _root_.Submodule ℝ X),
        U.Nonempty ∧ IsClosed (X₀ : Set X) ∧ FiniteDimensional ℝ (X ⧸ X₀) ∧
          D = convexHull ℝ (U : Set X) + (PointedCone.hull ℝ (V : Set X) : Set X) +
            (X₀ : Set X) :=
  ⟨fun hpoly ↦ exists_convexHull_add_cone_add_submodule_of_isConvexPolyhedron hpoly hD,
    fun ⟨_, _, _, hU, hX₀, _, hEq⟩ ↦
      hEq ▸ isConvexPolyhedron_convexHull_add_cone_add_submodule hU hX₀⟩

/-- In a real locally convex topological vector space `X`, the Minkowski sum
`convexHull ℝ U + PointedCone.hull ℝ V + X₀` of the convex hull of a nonempty finite set `U`, the
finitely generated pointed cone over `V`, and a closed linear subspace `X₀` is a generalized convex
polyhedron. -/
theorem isGenConvexPolyhedron_convexHull_add_cone_add_submodule {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] {U V : Finset X} {X₀ : _root_.Submodule ℝ X}
    (hU : U.Nonempty) (hX₀ : IsClosed (X₀ : Set X)) :
    IsGenConvexPolyhedron
      (convexHull ℝ (U : Set X) + (PointedCone.hull ℝ (V : Set X) : Set X) + (X₀ : Set X)) := by
  obtain ⟨u₀, hu₀⟩ := hU
  let π : X →L[ℝ] (X ⧸ X₀) := { toLinearMap := X₀.mkQ, cont := X₀.continuous_mkQ }
  let Q₁ : _root_.Submodule ℝ (X ⧸ X₀) :=
    vectorSpan ℝ (X₀.mkQ '' (U : Set X)) ⊔ _root_.Submodule.span ℝ (X₀.mkQ '' (V : Set X))
  obtain ⟨U₁, V₁, hFD_Q₁, hmem⟩ := quotient_reduction_convexHull_add_cone_add_submodule X₀ hu₀
  obtain ⟨m, ψ, β, hQ₁_eq⟩ := exists_strongDual_le_of_finiteDimensional_convexHull_add_cone U₁ V₁
  choose ψTil hψTil using fun i : Fin m ↦
    PaperLib.ContinuousLinearMap.exists_extension_strongDual Q₁ (ψ i)
  let L : AffineSubspace ℝ X := AffineSubspace.mk' u₀ (Q₁.comap X₀.mkQ)
  have hL_coe : (L : Set X) = (fun x ↦ X₀.mkQ x - X₀.mkQ u₀) ⁻¹' (Q₁ : Set (X ⧸ X₀)) := by
    ext x
    rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem
      (AffineSubspace.self_mem_mk' u₀ (Q₁.comap X₀.mkQ)), AffineSubspace.direction_mk',
      vsub_eq_sub, _root_.Submodule.mem_comap, map_sub]
    rfl
  have hL_closed : IsClosed (L : Set X) := by
    rw [hL_coe]
    exact Q₁.isClosed_of_finiteDimensional.preimage (π.continuous.sub continuous_const)
  let xStar : Fin m → StrongDual ℝ X := fun i ↦ (ψTil i).comp π
  let α : Fin m → ℝ := fun i ↦ β i + xStar i u₀
  refine isGenConvexPolyhedron_iff.mpr ⟨m, xStar, α, L, hL_closed, ?_⟩
  ext x
  rw [hmem x, hQ₁_eq]
  change (∃ hq : X₀.mkQ x - X₀.mkQ u₀ ∈ Q₁, ∀ i, ψ i ⟨X₀.mkQ x - X₀.mkQ u₀, hq⟩ ≤ β i) ↔
    x ∈ L ∧ ∀ i, xStar i x ≤ α i
  have hmem_L : x ∈ L ↔ X₀.mkQ x - X₀.mkQ u₀ ∈ Q₁ := by
    rw [← SetLike.mem_coe, hL_coe, Set.mem_preimage, SetLike.mem_coe]
  rw [hmem_L]
  have hsub (hq : X₀.mkQ x - X₀.mkQ u₀ ∈ Q₁) (i : Fin m) :
      xStar i x - xStar i u₀ = ψ i ⟨X₀.mkQ x - X₀.mkQ u₀, hq⟩ := by
    change ψTil i (X₀.mkQ x) - ψTil i (X₀.mkQ u₀) = _
    rw [← map_sub, hψTil i ⟨X₀.mkQ x - X₀.mkQ u₀, hq⟩]
  exact ⟨fun ⟨hq, hle⟩ ↦ ⟨hq, fun i ↦ by
      linarith [hle i, hsub hq i, show α i = β i + xStar i u₀ from rfl]⟩,
    fun ⟨hq, hle⟩ ↦ ⟨hq, fun i ↦ by
      linarith [hle i, hsub hq i, show α i = β i + xStar i u₀ from rfl]⟩⟩

/-- Every nonempty generalized convex polyhedron `D` in a real topological additive group module `X`
decomposes as `convexHull ℝ U + PointedCone.hull ℝ V + X₀` for a nonempty `Finset` `U`, a `Finset`
`V`, and a closed linear subspace `X₀`. -/
theorem IsGenConvexPolyhedron.exists_convexHull_add_cone_add_submodule {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {D : Set X} (hpoly : IsGenConvexPolyhedron D) (hD : D.Nonempty) :
    ∃ (U V : Finset X) (X₀ : _root_.Submodule ℝ X),
      U.Nonempty ∧ IsClosed (X₀ : Set X) ∧
        D = convexHull ℝ (U : Set X) + (PointedCone.hull ℝ (V : Set X) : Set X) + (X₀ : Set X) := by
  obtain ⟨m, xStar, α, L, hL, rfl⟩ := isGenConvexPolyhedron_iff.mp hpoly
  obtain ⟨x₀, hx₀⟩ := hD
  obtain ⟨hX₀_closed, U, V, hU_ne, hEq⟩ :=
    exists_decomposition_of_affine_and_strongDual_le xStar α L hL hx₀
  exact ⟨U, V, _, hU_ne, hX₀_closed, hEq⟩

/-- **Minkowski–Weyl–Rockafellar representation of generalized convex polyhedra.** A nonempty
subset `D` of a real locally convex topological vector space `X` is a generalized convex polyhedron
if and only if `D = convexHull ℝ U + PointedCone.hull ℝ V + X₀` for a nonempty `Finset` `U`, a
`Finset` `V`, and a closed linear subspace `X₀`. -/
theorem isGenConvexPolyhedron_iff_exists_convexHull_add_cone_add_submodule {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] {D : Set X} (hD : D.Nonempty) :
    IsGenConvexPolyhedron D ↔
      ∃ (U V : Finset X) (X₀ : _root_.Submodule ℝ X),
        U.Nonempty ∧ IsClosed (X₀ : Set X) ∧
          D = convexHull ℝ (U : Set X) + (PointedCone.hull ℝ (V : Set X) : Set X) +
            (X₀ : Set X) :=
  ⟨fun hpoly ↦ hpoly.exists_convexHull_add_cone_add_submodule hD,
    fun ⟨_, _, _, hU, hX₀, hEq⟩ ↦
      hEq ▸ isGenConvexPolyhedron_convexHull_add_cone_add_submodule hU hX₀⟩

end MinkowskiWeylGenPolyhedron

/-! ### Closure of Continuous Linear Images -/

section ClosureLinearImage

/-- **Closure of continuous linear images of generalized convex polyhedra.** For any continuous
linear operator `T : X →L[ℝ] Y` from a real topological additive group module `X` into a real
locally convex topological vector space `Y` and any generalized convex polyhedron `D ⊆ X`, the
topological closure `closure (T '' D)` is a generalized convex polyhedron in `Y`. -/
theorem IsGenConvexPolyhedron.closure_image_continuousLinearMap {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    {D : Set X} (hD : IsGenConvexPolyhedron D) (T : X →L[ℝ] Y) :
    IsGenConvexPolyhedron (closure (T '' D)) := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · simpa using isGenConvexPolyhedron_empty
  · obtain ⟨U, V, X₀, hU_ne, -, rfl⟩ := hD.exists_convexHull_add_cone_add_submodule hD_ne
    let UY : Finset Y := U.image T
    let VY : Finset Y := V.image T
    let KY : Set Y := convexHull ℝ (UY : Set Y) + (PointedCone.hull ℝ (VY : Set Y) : Set Y)
    let Y₀ : _root_.Submodule ℝ Y := (X₀.map T.toLinearMap).topologicalClosure
    have hS_poly : IsGenConvexPolyhedron (KY + (Y₀ : Set Y)) :=
      isGenConvexPolyhedron_convexHull_add_cone_add_submodule (hU_ne.image T)
        (X₀.map T.toLinearMap).isClosed_topologicalClosure
    have himg_add : ∀ A B : Set X, T '' (A + B) = T '' A + T '' B := fun A B ↦ by
      ext y
      simp only [Set.mem_image, Set.mem_add]
      constructor
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨T a, ⟨a, ha, rfl⟩, T b, ⟨b, hb, rfl⟩, (T.map_add a b).symm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, T.map_add a b⟩
    have hconvT : T '' convexHull ℝ (U : Set X) = convexHull ℝ (T '' (U : Set X)) :=
      T.toLinearMap.image_convexHull (U : Set X)
    have hconeT : T '' (PointedCone.hull ℝ (V : Set X) : Set X) =
        (PointedCone.hull ℝ (T '' (V : Set X)) : Set Y) :=
      image_pointedCone_hull T.toLinearMap (V : Set X)
    have hTD : T '' (convexHull ℝ (U : Set X) +
        (PointedCone.hull ℝ (V : Set X) : Set X) + (X₀ : Set X)) =
        KY + T '' (X₀ : Set X) := by
      rw [himg_add, himg_add, hconvT, hconeT]
      simp [KY, UY, VY, Finset.coe_image]
    have hY₀_coe : (Y₀ : Set Y) = closure (T '' (X₀ : Set X)) := by
      rw [_root_.Submodule.topologicalClosure_coe, _root_.Submodule.map_coe]
      rfl
    have hcl_eq : closure (T '' (convexHull ℝ (U : Set X) +
        (PointedCone.hull ℝ (V : Set X) : Set X) + (X₀ : Set X))) = KY + (Y₀ : Set Y) := by
      rw [hTD]
      refine Set.Subset.antisymm ?_ ?_
      · refine closure_minimal ?_ hS_poly.isClosed
        rw [hY₀_coe]
        exact Set.add_subset_add_left subset_closure
      · rw [hY₀_coe]
        rintro _ ⟨k, hk, z, hz, rfl⟩
        have hcont : Continuous (fun w : Y ↦ k + w) := continuous_const.add continuous_id
        have hmem : k + z ∈ closure ((fun w : Y ↦ k + w) '' (T '' (X₀ : Set X))) :=
          image_closure_subset_closure_image hcont ⟨z, hz, rfl⟩
        refine closure_mono ?_ hmem
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨k, hk, w, hw, rfl⟩
    rwa [hcl_eq]

end ClosureLinearImage

/-! ### Optimal Attainment for Generalized Polyhedral Convex Programs -/

section Attainment

/-- **Existence of optimal solutions for generalized polyhedral convex programs.** Let `Y` be a
real topological additive group module, let `ψ : Y → EReal` be a proper generalized polyhedral
convex function, and let `C ⊆ Y` be a generalized convex polyhedron meeting the effective domain
`{y : Y | ψ y ≠ ⊤}`. If `ψ` is bounded below on `C` by a real constant `γ`, then `ψ` attains its
finite minimum on `C`. -/
theorem IsGenPolyhedralConvexFun.exists_isMinOn_of_bddBelow {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    {ψ : Y → EReal} {C : Set Y} (hProper : TauCeti.IsProper ψ)
    (hψ : IsGenPolyhedralConvexFun ψ) (hC : IsGenConvexPolyhedron C)
    (hdom : (C ∩ {y : Y | ψ y ≠ ⊤}).Nonempty) {γ : ℝ} (hγ : ∀ y ∈ C, (γ : EReal) ≤ ψ y) :
    ∃ y₀ ∈ C, ψ y₀ ≠ ⊥ ∧ ψ y₀ ≠ ⊤ ∧ (∀ y ∈ C, ψ y₀ ≤ ψ y) ∧ sInf (ψ '' C) = ψ y₀ := by
  let E : Set (Y × ℝ) := _root_.VariationalAnalysis.epigraph ψ ∩ (C ×ˢ Set.univ)
  have hE_poly : IsGenConvexPolyhedron E :=
    (isGenPolyhedralConvexFun_iff.mp hψ).inter (hC.prod isGenConvexPolyhedron_univ)
  obtain ⟨yBar, hyBarC, hyBarTop⟩ := hdom
  have hyBarBot : ψ yBar ≠ ⊥ := hProper.ne_bot yBar
  have hE_ne : E.Nonempty := ⟨(yBar, (ψ yBar).toReal),
    _root_.VariationalAnalysis.mem_epigraph_iff.mpr (EReal.coe_toReal hyBarTop hyBarBot).symm.le,
    hyBarC, trivial⟩
  have hE_bdd : ∀ p ∈ E, γ ≤ p.2 := fun p hp ↦
    EReal.coe_le_coe_iff.mp
      ((hγ p.1 hp.2.1).trans (_root_.VariationalAnalysis.mem_epigraph_iff.mp hp.1))
  obtain ⟨U, V, W₀, hU_ne, -, hE_eq⟩ := hE_poly.exists_convexHull_add_cone_add_submodule hE_ne
  obtain ⟨p₀, hp₀U, hp₀_min⟩ := Finset.exists_min_image U Prod.snd hU_ne
  have hmem_add : ∀ {u v w : Y × ℝ},
      u ∈ convexHull ℝ (U : Set (Y × ℝ)) →
      v ∈ (PointedCone.hull ℝ (V : Set (Y × ℝ)) : Set (Y × ℝ)) →
      w ∈ W₀ → u + v + w ∈ E := by
    intro u v w hu hv hw
    rw [hE_eq]
    exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩
  have hp₀_conv : p₀ ∈ convexHull ℝ (U : Set (Y × ℝ)) :=
    subset_convexHull ℝ (U : Set (Y × ℝ)) (Finset.mem_coe.mpr hp₀U)
  have hp₀E : p₀ ∈ E := by
    simpa using hmem_add hp₀_conv (PointedCone.hull ℝ (V : Set (Y × ℝ))).zero_mem W₀.zero_mem
  have hW₀_snd : ∀ w ∈ W₀, w.2 = 0 := fun w hw ↦ by
    by_contra hw_ne
    let M : ℝ := (γ - 1 - p₀.2) / w.2
    have hpt : p₀ + 0 + M • w ∈ E :=
      hmem_add hp₀_conv (PointedCone.hull ℝ (V : Set (Y × ℝ))).zero_mem (W₀.smul_mem M hw)
    have hle := hE_bdd _ hpt
    simp only [add_zero, Prod.snd_add, Prod.smul_snd, smul_eq_mul, M,
      div_mul_cancel₀ _ hw_ne] at hle
    linarith
  have hV_snd : ∀ v ∈ PointedCone.hull ℝ (V : Set (Y × ℝ)), 0 ≤ v.2 := fun v hv ↦ by
    by_contra hv_neg
    push Not at hv_neg
    have hp₀_ge : γ ≤ p₀.2 := hE_bdd p₀ hp₀E
    let M : ℝ := (γ - 1 - p₀.2) / v.2
    have hM_pos : 0 < M := div_pos_of_neg_of_neg (by linarith) hv_neg
    have hpt : p₀ + M • v + 0 ∈ E :=
      hmem_add hp₀_conv (PointedCone.smul_mem _ hM_pos.le hv) W₀.zero_mem
    have hle := hE_bdd _ hpt
    simp only [add_zero, Prod.snd_add, Prod.smul_snd, smul_eq_mul, M,
      div_mul_cancel₀ _ hv_neg.ne] at hle
    linarith
  have hU_snd : ∀ u ∈ convexHull ℝ (U : Set (Y × ℝ)), p₀.2 ≤ u.2 :=
    convexHull_min (fun u hu ↦ hp₀_min u (Finset.mem_coe.mp hu))
      ((convex_Ici p₀.2).linear_preimage (LinearMap.snd ℝ Y ℝ))
  have hE_min : ∀ q ∈ E, p₀.2 ≤ q.2 := fun q hq ↦ by
    rw [hE_eq] at hq
    obtain ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩ := hq
    have hu2 := hU_snd u hu
    have hv2 := hV_snd v hv
    have hw2 := hW₀_snd w hw
    simp only [Prod.snd_add]
    linarith
  have hp₀C : p₀.1 ∈ C := hp₀E.2.1
  have hψ_le_p₀ : ψ p₀.1 ≤ (p₀.2 : EReal) :=
    _root_.VariationalAnalysis.mem_epigraph_iff.mp hp₀E.1
  have hψ_ne_bot : ψ p₀.1 ≠ ⊥ := hProper.ne_bot p₀.1
  have hψ_ne_top : ψ p₀.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top p₀.2) hψ_le_p₀
  have hmin : ∀ y ∈ C, ψ p₀.1 ≤ ψ y := fun y hyC ↦ by
    by_cases hy_top : ψ y = ⊤
    · rw [hy_top]
      exact le_top
    · have hy_bot : ψ y ≠ ⊥ := hProper.ne_bot y
      have hy_coe : ((ψ y).toReal : EReal) = ψ y := EReal.coe_toReal hy_top hy_bot
      have hyE : (y, (ψ y).toReal) ∈ E :=
        ⟨_root_.VariationalAnalysis.mem_epigraph_iff.mpr hy_coe.symm.le, hyC, trivial⟩
      exact hψ_le_p₀.trans (hy_coe ▸ EReal.coe_le_coe_iff.mpr (hE_min _ hyE))
  refine ⟨p₀.1, hp₀C, hψ_ne_bot, hψ_ne_top, hmin,
    le_antisymm (sInf_le ⟨p₀.1, hp₀C, rfl⟩) (le_sInf fun _ ⟨y, hyC, h⟩ ↦ h ▸ hmin y hyC)⟩

end Attainment

/-! ### Non-Vacuity and Sharpness Benchmarks -/

section Benchmarks

/-- **Concrete attainment witness on an unbounded generalized polyhedral ray in `ℝ × ℝ`.**
For the linear objective `ψ (x, y) = 2x - y` (which is unbounded below on `ℝ × ℝ`) and the
unbounded non-compact feasible ray `C = {(x, y) : ℝ × ℝ | x - y = 1 ∧ 0 ≤ y}`, all hypotheses of
`PaperLib.Convex.IsGenPolyhedralConvexFun.exists_isMinOn_of_bddBelow` hold and `ψ` attains its
minimum value `2` at `(1, 0) ∈ C`. -/
theorem exists_min_unbounded_genPolyhedral_ray_r2 :
    let ψ : ℝ × ℝ → EReal := fun p ↦ ((2 * p.1 - p.2 : ℝ) : EReal)
    let C : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 - p.2 = 1 ∧ 0 ≤ p.2}
    TauCeti.IsProper ψ ∧ IsGenPolyhedralConvexFun ψ ∧ IsGenConvexPolyhedron C ∧
      ¬ IsCompact C ∧ (C ∩ {p | ψ p ≠ ⊤}).Nonempty ∧ (∀ p ∈ C, ((2 : ℝ) : EReal) ≤ ψ p) ∧
      (∃ p₀ ∈ C, (∀ p ∈ C, ψ p₀ ≤ ψ p) ∧ sInf (ψ '' C) = ψ p₀) ∧
      sInf (ψ '' C) = ((2 : ℝ) : EReal) := by
  intro ψ C
  have hProper : TauCeti.IsProper ψ := TauCeti.isProper_coe _
  have hψ : IsGenPolyhedralConvexFun ψ := by
    rw [isGenPolyhedralConvexFun_iff]
    let l : StrongDual ℝ ((ℝ × ℝ) × ℝ) :=
      (2 : ℝ) • ((_root_.ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (_root_.ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) -
        (_root_.ContinuousLinearMap.snd ℝ ℝ ℝ).comp (_root_.ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) -
        _root_.ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
    have hepi : _root_.VariationalAnalysis.epigraph ψ =
        {q : (ℝ × ℝ) × ℝ | ∀ _ : Fin 1, l q ≤ 0} := by
      ext ⟨⟨x, y⟩, t⟩
      have hl : l ((x, y), t) = 2 * x - y - t := rfl
      simp only [_root_.VariationalAnalysis.mem_epigraph_iff, ψ, EReal.coe_le_coe_iff,
        Set.mem_ofPred_eq, Fin.forall_fin_one, hl]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hepi]
    exact isGenConvexPolyhedron_of_isConvexPolyhedron
      (isConvexPolyhedron_setOf_forall_strongDual_le (fun _ : Fin 1 ↦ l) (fun _ ↦ 0))
  have hC : IsGenConvexPolyhedron C := by
    let A : (ℝ × ℝ) →L[ℝ] ℝ :=
      _root_.ContinuousLinearMap.fst ℝ ℝ ℝ - _root_.ContinuousLinearMap.snd ℝ ℝ ℝ
    let lC : Fin 1 → StrongDual ℝ (ℝ × ℝ) := fun _ ↦ -_root_.ContinuousLinearMap.snd ℝ ℝ ℝ
    convert isGenConvexPolyhedron_setOf_continuousLinearMap_eq_and_le A 1 lC (fun _ ↦ 0) using 1
    ext ⟨x, y⟩
    simp [C, A, lC]
  have hnot_comp : ¬ IsCompact C := fun hcomp ↦ by
    have hbdd := hcomp.image (_root_.ContinuousLinearMap.snd ℝ ℝ ℝ).continuous
    obtain ⟨R, hR_pos, hR⟩ := hbdd.isBounded.exists_pos_norm_le
    let t : ℝ := R + 1
    have ht_nonneg : 0 ≤ t := by linarith
    have ht_mem : (t + 1, t) ∈ C := ⟨by ring, ht_nonneg⟩
    have hle : ‖t‖ ≤ R := hR t ⟨(t + 1, t), ht_mem, rfl⟩
    rw [Real.norm_of_nonneg ht_nonneg] at hle
    linarith
  have h10_C : ((1 : ℝ), (0 : ℝ)) ∈ C := ⟨by norm_num, le_rfl⟩
  have hdom : (C ∩ {p | ψ p ≠ ⊤}).Nonempty := ⟨(1, 0), h10_C, EReal.coe_ne_top _⟩
  have hγ : ∀ p ∈ C, ((2 : ℝ) : EReal) ≤ ψ p := fun ⟨x, y⟩ ⟨hxy, hy⟩ ↦
    EReal.coe_le_coe_iff.mpr (by linarith)
  obtain ⟨p₀, hp₀C, -, -, hp₀_min, hsInf⟩ := hψ.exists_isMinOn_of_bddBelow hProper hC hdom hγ
  have hval : ψ p₀ = ((2 : ℝ) : EReal) :=
    le_antisymm (by simpa [ψ] using hp₀_min (1, 0) h10_C) (hγ p₀ hp₀C)
  exact ⟨hProper, hψ, hC, hnot_comp, hdom, hγ, ⟨p₀, hp₀C, hp₀_min, hsInf⟩, hsInf.trans hval⟩

/-- **Sharpness of `IsGenConvexPolyhedron C` in optimal attainment.** For the proper generalized
polyhedral convex linear objective `ψ (y) = y` on the open convex half-line `C = Set.Ioi (0 : ℝ)`,
`C` is convex and nonempty and `ψ` is bounded below by `0` on `C` with `sInf (ψ '' C) = 0`, yet
`C` is not a generalized convex polyhedron and `ψ` fails to attain a minimum on `C`. -/
theorem not_exists_min_of_nonPolyhedral_constraint_ioi :
    let ψ : ℝ → EReal := fun y ↦ (y : EReal)
    let C : Set ℝ := Set.Ioi 0
    TauCeti.IsProper ψ ∧ IsGenPolyhedralConvexFun ψ ∧ _root_.Convex ℝ C ∧
      ¬ IsGenConvexPolyhedron C ∧ (C ∩ {y | ψ y ≠ ⊤}).Nonempty ∧
      (∀ y ∈ C, ((0 : ℝ) : EReal) ≤ ψ y) ∧ sInf (ψ '' C) = ((0 : ℝ) : EReal) ∧
      ¬ ∃ y₀ ∈ C, ∀ y ∈ C, ψ y₀ ≤ ψ y := by
  intro ψ C
  have hProper : TauCeti.IsProper ψ := TauCeti.isProper_coe _
  have hψ : IsGenPolyhedralConvexFun ψ := by
    rw [isGenPolyhedralConvexFun_iff]
    let l : StrongDual ℝ (ℝ × ℝ) :=
      _root_.ContinuousLinearMap.fst ℝ ℝ ℝ - _root_.ContinuousLinearMap.snd ℝ ℝ ℝ
    have hepi : _root_.VariationalAnalysis.epigraph ψ =
        {p : ℝ × ℝ | ∀ _ : Fin 1, l p ≤ 0} := by
      ext ⟨y, t⟩
      have hl : l (y, t) = y - t := rfl
      simp only [_root_.VariationalAnalysis.mem_epigraph_iff, ψ, EReal.coe_le_coe_iff,
        Set.mem_ofPred_eq, Fin.forall_fin_one, hl]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hepi]
    exact isGenConvexPolyhedron_of_isConvexPolyhedron
      (isConvexPolyhedron_setOf_forall_strongDual_le (fun _ : Fin 1 ↦ l) (fun _ ↦ 0))
  have hnot_poly : ¬ IsGenConvexPolyhedron C := fun hC ↦ by
    have hcl : IsClosed (Set.Ioi (0 : ℝ)) := hC.isClosed
    have h0 : (0 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
      rw [← hcl.closure_eq, closure_Ioi]
      exact Set.mem_Ici.mpr le_rfl
    exact lt_irrefl 0 h0
  have hdom : (C ∩ {y | ψ y ≠ ⊤}).Nonempty := ⟨1, zero_lt_one, EReal.coe_ne_top 1⟩
  have hγ : ∀ y ∈ C, ((0 : ℝ) : EReal) ≤ ψ y := fun y hy ↦ EReal.coe_le_coe_iff.mpr hy.le
  have hsInf : sInf (ψ '' C) = ((0 : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_sInf fun _ ⟨y, hy, h⟩ ↦ h ▸ hγ y hy)
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr0, hr_inf⟩ := EReal.exists_between_coe_real hlt
    have hr_pos : 0 < r := EReal.coe_lt_coe_iff.mp hr0
    have hle : sInf (ψ '' C) ≤ ((r / 2 : ℝ) : EReal) := sInf_le ⟨r / 2, half_pos hr_pos, rfl⟩
    linarith [EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le hr_inf hle)]
  have hno_min : ¬ ∃ y₀ ∈ C, ∀ y ∈ C, ψ y₀ ≤ ψ y := fun ⟨y₀, hy₀, hmin⟩ ↦ by
    linarith [EReal.coe_le_coe_iff.mp (hmin (y₀ / 2) (half_pos hy₀)), show 0 < y₀ from hy₀]
  exact ⟨hProper, hψ, convex_Ioi 0, hnot_poly, hdom, hγ, hsInf, hno_min⟩

/-- **Sharpness of `IsGenPolyhedralConvexFun ψ` in optimal attainment (`y ↦ exp (-y)`).** The
smooth proper lower-semicontinuous convex function `ψ (y) = (Real.exp (-y) : EReal)` on `ℝ` has
closed convex epigraph and is bounded below by `0` on `Set.univ` with `sInf (ψ '' Set.univ) = 0`,
yet fails to attain a minimum on `Set.univ` and is therefore *not* a generalized polyhedral convex
function. -/
theorem not_isGenPolyhedralConvexFun_exp_neg :
    let ψ : ℝ → EReal := fun y ↦ (Real.exp (-y) : EReal)
    TauCeti.IsProper ψ ∧ LowerSemicontinuous ψ ∧
      _root_.Convex ℝ (_root_.VariationalAnalysis.epigraph ψ) ∧
      (∀ y : ℝ, ((0 : ℝ) : EReal) ≤ ψ y) ∧ sInf (ψ '' Set.univ) = ((0 : ℝ) : EReal) ∧
      (¬ ∃ y₀ : ℝ, ∀ y : ℝ, ψ y₀ ≤ ψ y) ∧ ¬ IsGenPolyhedralConvexFun ψ := by
  intro ψ
  have hProper : TauCeti.IsProper ψ := TauCeti.isProper_coe _
  have hlsc : LowerSemicontinuous ψ :=
    (continuous_coe_real_ereal.comp (Real.continuous_exp.comp continuous_neg)).lowerSemicontinuous
  have hconv_epi : _root_.Convex ℝ (_root_.VariationalAnalysis.epigraph ψ) := by
    rintro ⟨y₁, t₁⟩ h₁ ⟨y₂, t₂⟩ h₂ a b ha hb hab
    rw [_root_.VariationalAnalysis.mem_epigraph_iff] at h₁ h₂ ⊢
    refine EReal.coe_le_coe_iff.mpr ?_
    have hexp_conv := convexOn_exp.2 (Set.mem_univ (-y₁)) (Set.mem_univ (-y₂)) ha hb hab
    simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hexp_conv ⊢
    rw [show -(a * y₁ + b * y₂) = a * -y₁ + b * -y₂ by ring]
    exact hexp_conv.trans (add_le_add
      (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp h₁) ha)
      (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp h₂) hb))
  have hγ : ∀ y : ℝ, ((0 : ℝ) : EReal) ≤ ψ y := fun y ↦
    EReal.coe_le_coe_iff.mpr (Real.exp_pos (-y)).le
  have hsInf : sInf (ψ '' Set.univ) = ((0 : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_sInf fun _ ⟨y, _, h⟩ ↦ h ▸ hγ y)
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr0, hr_inf⟩ := EReal.exists_between_coe_real hlt
    have hr_pos : 0 < r := EReal.coe_lt_coe_iff.mp hr0
    let y : ℝ := -Real.log (r / 2)
    have hy_val : ψ y = ((r / 2 : ℝ) : EReal) := by simp [ψ, y, Real.exp_log (half_pos hr_pos)]
    have hle : sInf (ψ '' Set.univ) ≤ ((r / 2 : ℝ) : EReal) :=
      hy_val ▸ sInf_le ⟨y, Set.mem_univ y, rfl⟩
    linarith [EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le hr_inf hle)]
  have hno_min : ¬ ∃ y₀ : ℝ, ∀ y : ℝ, ψ y₀ ≤ ψ y := fun ⟨y₀, hmin⟩ ↦ by
    linarith [EReal.coe_le_coe_iff.mp (hmin (y₀ + 1)),
      Real.exp_lt_exp.mpr (by linarith : -(y₀ + 1) < -y₀)]
  have hnot_gen : ¬ IsGenPolyhedralConvexFun ψ := fun hψ ↦ by
    obtain ⟨y₀, -, -, -, hmin, -⟩ := hψ.exists_isMinOn_of_bddBelow hProper
      isGenConvexPolyhedron_univ ⟨0, Set.mem_univ 0, EReal.coe_ne_top _⟩ (fun y _ ↦ hγ y)
    exact hno_min ⟨y₀, fun y ↦ hmin y (Set.mem_univ y)⟩
  exact ⟨hProper, hlsc, hconv_epi, hγ, hsInf, hno_min, hnot_gen⟩

end Benchmarks

end PaperLib.Convex

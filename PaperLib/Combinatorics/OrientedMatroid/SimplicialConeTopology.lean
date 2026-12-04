module

public import PaperLib.Combinatorics.OrientedMatroid.GaleFan
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Topological Lemmas and Covering Theorem for Complete Simplicial Fans

This module establishes the finite-dimensional topological infrastructure over `ℝ` used to prove
the Basis/Flip/Injectivity characterization of complete simplicial fans for closed
`(r - 1)`-pseudomanifolds: closedness of simplicial cones and their faces, openness of open
simplicial cones, codimension-2 and ridge-hyperplane avoidance via Baire density of finite
intersections of dense open sets, local ridge extension, transverse ridge-crossing multiplicity
invariance, global covering from `(B) ∧ (F)`, and localized star-ball covering.

## Main declarations

- `OrientedMatroid.isClosed_coneOfConfig_of_det_ne_zero`,
  `OrientedMatroid.isOpen_relIntConeOfConfig_of_det_ne_zero`,
  `OrientedMatroid.interior_coneOfConfig_eq_relIntConeOfConfig`:
  closedness of full-dimensional simplicial cones, openness of their relative interiors, and
  identification `interior (coneOfConfig A I) = relIntConeOfConfig A I`.
- `OrientedMatroid.iUnion_coneOfConfig_eq_univ_of_basis_flip`:
  for a closed `(r - 1)`-pseudomanifold `facets` satisfying `(B) ∧ (F)`, the union of facet cones
  covers `Set.univ : Set (Fin r → ℝ)`.
- `OrientedMatroid.ball_subset_star_of_basis_flip`:
  localized star-ball covering around any point `x ∈ relIntConeOfConfig A τ` (`τ ⊆ I ∈ facets`)
  under `(B) ∧ (F)`.
-/

@[expose] public section

namespace OrientedMatroid

open scoped Matrix

/-! ### 1. Topological Properties of Simplicial Cones and Proper Subspaces over `ℝ` -/

section SimplicialConeTopology

/-- A full-dimensional simplicial cone `coneOfConfig A I` (with `orderedSubmatrix A I hI`
nonsingular) is closed in `Fin r → ℝ`. -/
theorem isClosed_coneOfConfig_of_det_ne_zero {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℝ) {I : Finset (Fin m)} (hI : I.card = r)
    (hdet : (orderedSubmatrix A I hI).det ≠ 0) :
    IsClosed (coneOfConfig A I) := by
  have hEq : coneOfConfig A I =
      {x : Fin r → ℝ | ∀ a : Fin r, 0 ≤ ((orderedSubmatrix A I hI)⁻¹ *ᵥ x) a} := by
    ext x; exact mem_coneOfConfig_iff_inv_mulVec_nonneg hI hdet
  rw [hEq]
  have hinter : {x : Fin r → ℝ | ∀ a : Fin r, 0 ≤ ((orderedSubmatrix A I hI)⁻¹ *ᵥ x) a} =
      ⋂ a : Fin r, (fun x : Fin r → ℝ ↦ ((orderedSubmatrix A I hI)⁻¹ *ᵥ x) a) ⁻¹'
        Set.Ici (0 : ℝ) := by
    ext x; simp
  rw [hinter]
  exact isClosed_iInter fun a ↦ isClosed_Ici.preimage ((continuous_apply a).comp
    (orderedSubmatrix A I hI)⁻¹.mulVecLin.continuous_of_finiteDimensional)

/-- The open simplicial cone `relIntConeOfConfig A I` (with `orderedSubmatrix A I hI` nonsingular)
is open in `Fin r → ℝ`. -/
theorem isOpen_relIntConeOfConfig_of_det_ne_zero {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℝ) {I : Finset (Fin m)} (hI : I.card = r)
    (hdet : (orderedSubmatrix A I hI).det ≠ 0) :
    IsOpen (relIntConeOfConfig A I) := by
  have hEq : relIntConeOfConfig A I =
      {x : Fin r → ℝ | ∀ a : Fin r, 0 < ((orderedSubmatrix A I hI)⁻¹ *ᵥ x) a} := by
    ext x; exact mem_relIntConeOfConfig_iff_inv_mulVec_pos hI hdet
  rw [hEq]
  have hinter : {x : Fin r → ℝ | ∀ a : Fin r, 0 < ((orderedSubmatrix A I hI)⁻¹ *ᵥ x) a} =
      ⋂ a : Fin r, (fun x : Fin r → ℝ ↦ ((orderedSubmatrix A I hI)⁻¹ *ᵥ x) a) ⁻¹'
        Set.Ioi (0 : ℝ) := by
    ext x; simp
  rw [hinter]
  exact isOpen_iInter_of_finite fun a ↦ isOpen_Ioi.preimage ((continuous_apply a).comp
    (orderedSubmatrix A I hI)⁻¹.mulVecLin.continuous_of_finiteDimensional)

/-- For a nonsingular square submatrix `orderedSubmatrix A I hI`, the topological interior of the
simplicial cone `coneOfConfig A I` equals its relative interior `relIntConeOfConfig A I`. -/
theorem interior_coneOfConfig_eq_relIntConeOfConfig {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℝ) {I : Finset (Fin m)} (hI : I.card = r)
    (hdet : (orderedSubmatrix A I hI).det ≠ 0) :
    interior (coneOfConfig A I) = relIntConeOfConfig A I := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx_mem : x ∈ coneOfConfig A I := interior_subset hx
    rw [mem_coneOfConfig_iff_inv_mulVec_nonneg hI hdet] at hx_mem
    rw [mem_relIntConeOfConfig_iff_inv_mulVec_pos hI hdet]
    intro a
    refine lt_of_le_of_ne (hx_mem a) (fun h0 ↦ ?_)
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let v : Fin r → ℝ := (orderedSubmatrix A I hI).col a
    have hv_coord : (orderedSubmatrix A I hI)⁻¹ *ᵥ v = Pi.single a (1 : ℝ) := by
      have hmul := Matrix.nonsing_inv_mul (orderedSubmatrix A I hI) (isUnit_iff_ne_zero.mpr hdet)
      ext b
      have hba := congr_fun (congr_fun hmul b) a
      simpa [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using hba
    let t : ℝ := ε / (2 * (‖v‖ + 1))
    have ht_pos : 0 < t := div_pos hε_pos (by positivity)
    have hdist : dist (x - t • v) x < ε := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hmul : t * (2 * (‖v‖ + 1)) = ε := div_mul_cancel₀ ε (by positivity)
      nlinarith [norm_nonneg v]
    have hmem_sub : x - t • v ∈ coneOfConfig A I := interior_subset (hball hdist)
    have hnonneg := (mem_coneOfConfig_iff_inv_mulVec_nonneg hI hdet).mp hmem_sub a
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv_coord, Pi.sub_apply, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, ← h0, zero_sub] at hnonneg
    linarith
  · exact interior_maximal (relIntConeOfConfig_subset_coneOfConfig A I)
      (isOpen_relIntConeOfConfig_of_det_ne_zero A hI hdet)

/-- Any subface cone `coneOfConfig A τ` (`τ ⊆ I`) of a nonsingular simplicial cone
`coneOfConfig A I` is closed in `Fin r → ℝ`. -/
theorem isClosed_coneOfConfig_sub_of_det_ne_zero {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℝ) {I τ : Finset (Fin m)} (hI : I.card = r)
    (hdet : (orderedSubmatrix A I hI).det ≠ 0) (hτI : τ ⊆ I) :
    IsClosed (coneOfConfig A τ) := by
  let MI := orderedSubmatrix A I hI
  have hunit : IsUnit MI.det := isUnit_iff_ne_zero.mpr hdet
  have hEq : coneOfConfig A τ =
      {x : Fin r → ℝ | (∀ a : Fin r, 0 ≤ (MI⁻¹ *ᵥ x) a) ∧
        (∀ a : Fin r, I.orderEmbOfFin hI a ∉ τ → (MI⁻¹ *ᵥ x) a = 0)} := by
    ext x
    constructor
    · rintro ⟨c, hc0, hcsupp, rfl⟩
      have hcsuppI : ∀ j ∉ I, c j = 0 := fun j hj ↦ hcsupp j fun h ↦ hj (hτI h)
      have hcoord : MI⁻¹ *ᵥ (A *ᵥ c) = c ∘ I.orderEmbOfFin hI := by
        rw [mulVec_eq_orderedSubmatrix_mulVec A hI hcsuppI, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      simp only [Set.mem_ofPred_eq, hcoord, Function.comp_apply]
      exact ⟨fun a ↦ hc0 _, fun a ha ↦ hcsupp _ ha⟩
    · rintro ⟨hnonneg, hzero⟩
      let y : Fin r → ℝ := MI⁻¹ *ᵥ x
      let c : Fin m → ℝ := fun j ↦
        if hj : j ∈ I then y ((I.orderIsoOfFin hI).symm ⟨j, hj⟩) else 0
      refine ⟨c, fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩
      · dsimp [c]; split_ifs with hj
        · exact hnonneg _
        · exact le_rfl
      · dsimp [c]; split_ifs with hjI
        · have hemb : I.orderEmbOfFin hI ((I.orderIsoOfFin hI).symm ⟨j, hjI⟩) = j :=
            congr_arg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨j, hjI⟩)
          exact hzero _ (hemb.symm ▸ hj)
        · rfl
      · have hc_supp : ∀ j ∉ I, c j = 0 := fun j hj ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hj
        rw [mulVec_eq_orderedSubmatrix_mulVec A hI hc_supp]
        have hc_comp : c ∘ I.orderEmbOfFin hI = y := by
          ext a
          have ha : I.orderEmbOfFin hI a ∈ I := Finset.orderEmbOfFin_mem I hI a
          simp only [Function.comp_apply, c, dite_eq_left, ha]
          congr 1
          exact (I.orderIsoOfFin hI).symm_apply_apply a
        rw [hc_comp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [hEq]
  have h1 : IsClosed {x : Fin r → ℝ | ∀ a : Fin r, 0 ≤ (MI⁻¹ *ᵥ x) a} := by
    have : {x : Fin r → ℝ | ∀ a : Fin r, 0 ≤ (MI⁻¹ *ᵥ x) a} =
        ⋂ a : Fin r, (fun x : Fin r → ℝ ↦ (MI⁻¹ *ᵥ x) a) ⁻¹' Set.Ici (0 : ℝ) := by ext x; simp
    rw [this]
    exact isClosed_iInter fun a ↦ isClosed_Ici.preimage ((continuous_apply a).comp
      MI⁻¹.mulVecLin.continuous_of_finiteDimensional)
  have h2 : IsClosed {x : Fin r → ℝ |
      ∀ a : Fin r, I.orderEmbOfFin hI a ∉ τ → (MI⁻¹ *ᵥ x) a = 0} := by
    have : {x : Fin r → ℝ | ∀ a : Fin r, I.orderEmbOfFin hI a ∉ τ → (MI⁻¹ *ᵥ x) a = 0} =
        ⋂ (a : Fin r) (_ : I.orderEmbOfFin hI a ∉ τ),
          (fun x : Fin r → ℝ ↦ (MI⁻¹ *ᵥ x) a) ⁻¹' {(0 : ℝ)} := by ext x; simp
    rw [this]
    exact isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ isClosed_singleton.preimage
      ((continuous_apply a).comp MI⁻¹.mulVecLin.continuous_of_finiteDimensional)
  exact h1.inter h2

/-- The complement of a proper `ℝ`-subspace `S ≠ ⊤` in `Fin r → ℝ` is open and dense. -/
theorem isOpen_and_dense_compl_submodule {r : ℕ}
    (S : Submodule ℝ (Fin r → ℝ)) (hS : S ≠ ⊤) :
    IsOpen (S : Set (Fin r → ℝ))ᶜ ∧ Dense (S : Set (Fin r → ℝ))ᶜ := by
  have hclosed : IsClosed (S : Set (Fin r → ℝ)) := S.isClosed_of_finiteDimensional
  refine ⟨hclosed.isOpen_compl, ?_⟩
  rw [Metric.dense_iff]
  intro x ε hε
  have hne : ∃ v : Fin r → ℝ, v ∉ S := by
    by_contra h
    push Not at h
    exact hS (Submodule.eq_top_iff'.mpr h)
  obtain ⟨v, hv⟩ := hne
  by_cases hxS : x ∈ S
  · have hv_ne : v ≠ 0 := fun h0 ↦ hv (h0 ▸ S.zero_mem)
    have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let t : ℝ := ε / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hε (by positivity)
    refine ⟨x + t • v, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have hmul : t * ‖v‖ = ε / 2 := by
        dsimp [t]; field_simp
      linarith
    · intro hmem
      have htv : t • v ∈ S := by
        have := S.sub_mem hmem hxS
        simpa using this
      have hv_in : v ∈ S := by
        have := S.smul_mem t⁻¹ htv
        rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at this
      exact hv hv_in
  · exact ⟨x, Metric.mem_ball_self hε, hxS⟩

/-- A finite intersection of open dense sets in `Fin r → ℝ` is open and dense. -/
theorem isOpen_and_dense_biInter {α : Type*} {r : ℕ} (s : Finset α)
    {f : α → Set (Fin r → ℝ)}
    (ho : ∀ a ∈ s, IsOpen (f a)) (hd : ∀ a ∈ s, Dense (f a)) :
    IsOpen (⋂ a ∈ s, f a) ∧ Dense (⋂ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [isOpen_univ, dense_univ]
  | insert a s ha ih =>
    have ho_s : ∀ b ∈ s, IsOpen (f b) := fun b hb ↦ ho b (Finset.mem_insert_of_mem hb)
    have hd_s : ∀ b ∈ s, Dense (f b) := fun b hb ↦ hd b (Finset.mem_insert_of_mem hb)
    obtain ⟨ho_ih, hd_ih⟩ := ih ho_s hd_s
    have hEq : (⋂ b ∈ insert a s, f b) = f a ∩ (⋂ b ∈ s, f b) := by
      ext x; simp
    rw [hEq]
    have hoa := ho a (Finset.mem_insert_self a s)
    have hda := hd a (Finset.mem_insert_self a s)
    exact ⟨hoa.inter ho_ih, hda.inter_of_isOpen_left hd_ih hoa⟩

/-- If `x ∈ coneOfConfig A I` (`I.card = r`) does not lie in any `(≤ r - 2)`-face cone of `I`, then
either `x ∈ relIntConeOfConfig A I` or `x ∈ relIntConeOfConfig A R` for some ridge `R ⊆ I` of
cardinality `r - 1`. -/
theorem mem_ridge_or_relInt_of_not_codimTwo {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℝ) {I : Finset (Fin m)} (hI : I.card = r)
    {x : Fin r → ℝ}
    (hxI : x ∈ coneOfConfig A I)
    (havoid : ∀ τ ⊆ I, τ.card ≤ r - 2 → x ∉ coneOfConfig A τ) :
    x ∈ relIntConeOfConfig A I ∨
      ∃ R ⊆ I, R.card = r - 1 ∧ x ∈ relIntConeOfConfig A R := by
  obtain ⟨c, hc0, hcsupp, hcx⟩ := hxI
  let supp : Finset (Fin m) := I.filter fun j ↦ 0 < c j
  have hsuppI : supp ⊆ I := Finset.filter_subset _ I
  have hx_supp : x ∈ relIntConeOfConfig A supp := by
    refine ⟨c, fun j hj ↦ (Finset.mem_filter.mp hj).2, fun j hj ↦ ?_, hcx⟩
    by_cases hjI : j ∈ I
    · have hnotpos : ¬ 0 < c j := fun h ↦ hj (Finset.mem_filter.mpr ⟨hjI, h⟩)
      exact le_antisymm (not_lt.mp hnotpos) (hc0 j)
    · exact hcsupp j hjI
  have hcard_le : supp.card ≤ r := (Finset.card_le_card hsuppI).trans_eq hI
  have hcard_gt : ¬ supp.card ≤ r - 2 := fun hle ↦
    havoid supp hsuppI hle (relIntConeOfConfig_subset_coneOfConfig A supp hx_supp)
  have hcase : supp.card = r ∨ supp.card = r - 1 := by omega
  rcases hcase with hfull | hridge
  · left
    have hsupp_eq : supp = I := Finset.eq_of_subset_of_card_le hsuppI (by omega)
    exact hsupp_eq ▸ hx_supp
  · right
    exact ⟨supp, hsuppI, hridge, hx_supp⟩

/-- For `2 ≤ r`, the set of points in `Fin r → ℝ` avoiding every `(≤ r - 2)`-face cone of `facets`
(under `(B)`) is open and dense. -/
theorem isOpen_and_dense_avoid_codimTwo {r m : ℕ} (hr : 2 ≤ r)
    (A : Matrix (Fin r) (Fin m) ℝ) {facets : Finset (Finset (Fin m))}
    (hB : SatisfiesBasisCondition A facets) :
    ∃ U : Set (Fin r → ℝ), IsOpen U ∧ Dense U ∧
      ∀ x ∈ U, ∀ I ∈ facets, ∀ τ ⊆ I, τ.card ≤ r - 2 → x ∉ coneOfConfig A τ := by
  let Uτ : Finset (Fin m) × Finset (Fin m) → Set (Fin r → ℝ) := fun p ↦ (coneOfConfig A p.2)ᶜ
  let pairs : Finset (Finset (Fin m) × Finset (Fin m)) :=
    facets.biUnion fun I ↦ (I.powerset.filter fun τ ↦ τ.card ≤ r - 2).image (I, ·)
  have hpair_od : ∀ p ∈ pairs, IsOpen (Uτ p) ∧ Dense (Uτ p) := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨I, hI, hp'⟩ := hp
    rw [Finset.mem_image] at hp'
    obtain ⟨τ, hτ, hp_eq⟩ := hp'
    have hτI : τ ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hτ).1
    have hτcard : τ.card ≤ r - 2 := (Finset.mem_filter.mp hτ).2
    have hp2 : p.2 = τ := by rw [← hp_eq]
    obtain ⟨hIcard, hIdet⟩ := hB I hI
    have hclosed := isClosed_coneOfConfig_sub_of_det_ne_zero A hIcard hIdet hτI
    let S : Submodule ℝ (Fin r → ℝ) := Submodule.span ℝ (A.col '' (τ : Set (Fin m)))
    have hfinrank : Module.finrank ℝ S < r := by
      have hS_eq : S = Submodule.span ℝ ((τ.image A.col : Finset (Fin r → ℝ)) :
          Set (Fin r → ℝ)) := by
        simp only [S, Finset.coe_image]
      rw [hS_eq]
      have hle : Module.finrank ℝ (Submodule.span ℝ ((τ.image A.col : Finset (Fin r → ℝ)) :
          Set (Fin r → ℝ))) ≤ (τ.image A.col).card := by
        simpa using finrank_span_le_card (R := ℝ) ((τ.image A.col : Finset (Fin r → ℝ)) :
          Set (Fin r → ℝ))
      exact hle.trans_lt (by
        have him : (τ.image A.col).card ≤ r - 2 := Finset.card_image_le.trans hτcard
        omega)
    have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
      have : Module.finrank ℝ S = r := by rw [htop, finrank_top, Module.finrank_fin_fun]
      omega
    have hsub : coneOfConfig A τ ⊆ (S : Set (Fin r → ℝ)) := by
      rw [coneOfConfig_eq_coe_hull]
      exact PointedCone.hull_le_span ℝ _
    have hod_S := isOpen_and_dense_compl_submodule S hS_ne_top
    rw [show Uτ p = (coneOfConfig A τ)ᶜ by simp [Uτ, hp2]]
    exact ⟨hclosed.isOpen_compl, hod_S.2.mono (Set.compl_subset_compl.mpr hsub)⟩
  obtain ⟨hopen, hdense⟩ := isOpen_and_dense_biInter pairs
    (fun p hp ↦ (hpair_od p hp).1) (fun p hp ↦ (hpair_od p hp).2)
  refine ⟨⋂ p ∈ pairs, Uτ p, hopen, hdense, fun x hx I hI τ hτI hτcard hmem ↦ ?_⟩
  have hp : (I, τ) ∈ pairs := Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_image.mpr
    ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hτI, hτcard⟩, rfl⟩⟩
  exact (Set.mem_iInter₂.mp hx (I, τ) hp) hmem

/-- For `2 ≤ r`, given `x₀` outside every `(≤ r - 2)`-face cone of `facets`, the set of points
`x₁ : Fin r → ℝ` whose closed segment `[x₀, x₁]` misses every `(≤ r - 2)`-face cone of `facets`
is open and dense in `Fin r → ℝ`. -/
theorem isOpen_and_dense_avoid_codimTwo_segment {r m : ℕ} (hr : 2 ≤ r)
    (A : Matrix (Fin r) (Fin m) ℝ) {facets : Finset (Finset (Fin m))}
    {x₀ : Fin r → ℝ}
    (hx₀ : ∀ I ∈ facets, ∀ τ ⊆ I, τ.card ≤ r - 2 → x₀ ∉ coneOfConfig A τ) :
    ∃ U : Set (Fin r → ℝ), IsOpen U ∧ Dense U ∧
      ∀ x₁ ∈ U, ∀ I ∈ facets, ∀ τ ⊆ I, τ.card ≤ r - 2 →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x₀ + t • x₁ ∉ coneOfConfig A τ := by
  let pairs : Finset (Finset (Fin m) × Finset (Fin m)) :=
    facets.biUnion fun I ↦ (I.powerset.filter fun τ ↦ τ.card ≤ r - 2).image (I, ·)
  let Sfn : Finset (Fin m) × Finset (Fin m) → Submodule ℝ (Fin r → ℝ) :=
    fun p ↦ Submodule.span ℝ (insert x₀ (A.col '' (p.2 : Set (Fin m))))
  have hS_od : ∀ p ∈ pairs, IsOpen (Sfn p : Set (Fin r → ℝ))ᶜ ∧
      Dense (Sfn p : Set (Fin r → ℝ))ᶜ := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨I, -, hp'⟩ := hp
    rw [Finset.mem_image] at hp'
    obtain ⟨τ, hτ, hp_eq⟩ := hp'
    have hτcard : τ.card ≤ r - 2 := (Finset.mem_filter.mp hτ).2
    have hp2 : p.2 = τ := by rw [← hp_eq]
    have hS_eq : Sfn p = Submodule.span ℝ ((insert x₀ (τ.image A.col) :
        Finset (Fin r → ℝ)) : Set (Fin r → ℝ)) := by
      simp only [Sfn, hp2, Finset.coe_insert, Finset.coe_image]
    have hfinrank : Module.finrank ℝ (Sfn p) < r := by
      rw [hS_eq]
      have hle : Module.finrank ℝ (Submodule.span ℝ ((insert x₀ (τ.image A.col) :
          Finset (Fin r → ℝ)) : Set (Fin r → ℝ))) ≤ (insert x₀ (τ.image A.col)).card := by
        simpa using finrank_span_le_card (R := ℝ) ((insert x₀ (τ.image A.col) :
          Finset (Fin r → ℝ)) : Set (Fin r → ℝ))
      have hcard := Finset.card_insert_le x₀ (τ.image A.col)
      have him : (τ.image A.col).card ≤ r - 2 := Finset.card_image_le.trans hτcard
      omega
    have hS_ne_top : Sfn p ≠ ⊤ := fun htop ↦ by
      have : Module.finrank ℝ (Sfn p) = r := by
        rw [htop, finrank_top, Module.finrank_fin_fun]
      omega
    exact isOpen_and_dense_compl_submodule (Sfn p) hS_ne_top
  obtain ⟨hopen, hdense⟩ := isOpen_and_dense_biInter pairs
    (fun p hp ↦ (hS_od p hp).1) (fun p hp ↦ (hS_od p hp).2)
  refine ⟨⋂ p ∈ pairs, (Sfn p : Set (Fin r → ℝ))ᶜ, hopen, hdense, ?_⟩
  intro x₁ hx₁ I hI τ hτI hτcard t _ hmem
  have hp : (I, τ) ∈ pairs := Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_image.mpr
    ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hτI, hτcard⟩, rfl⟩⟩
  have hx₁' : x₁ ∉ Sfn (I, τ) := Set.mem_iInter₂.mp hx₁ (I, τ) hp
  by_cases ht0 : t = 0
  · rw [ht0, sub_zero, one_smul, zero_smul, add_zero] at hmem
    exact hx₀ I hI τ hτI hτcard hmem
  · have hmem_span : (1 - t) • x₀ + t • x₁ ∈ Sfn (I, τ) := by
      have hsub : coneOfConfig A τ ⊆ (Sfn (I, τ) : Set (Fin r → ℝ)) := by
        rw [coneOfConfig_eq_coe_hull]
        intro y hy
        exact Submodule.span_mono (Set.subset_insert x₀ _) (PointedCone.hull_le_span ℝ _ hy)
      exact hsub hmem
    have hx₀_in_S : x₀ ∈ Sfn (I, τ) := Submodule.subset_span (Set.mem_insert x₀ _)
    have htx₁ : t • x₁ ∈ Sfn (I, τ) := by
      have := (Sfn (I, τ)).sub_mem hmem_span ((Sfn (I, τ)).smul_mem (1 - t) hx₀_in_S)
      simpa [add_comm] using this
    have hx₁_in_S := (Sfn (I, τ)).smul_mem t⁻¹ htx₁
    rw [smul_smul, inv_mul_cancel₀ ht0, one_smul] at hx₁_in_S
    exact hx₁' hx₁_in_S

/-- Given `x₀ : Fin r → ℝ` and a closed `(r - 1)`-pseudomanifold `facets`, the set of points `x₁`
outside all ridge hyperplanes `span(A|_R)` and their translates `x₀ + span(A|_R)` is open and
dense in `Fin r → ℝ`. -/
theorem isOpen_and_dense_avoid_ridge_hyperplanes {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℝ) {facets : Finset (Finset (Fin m))}
    (hpm : IsClosedPseudomanifold r facets) (x₀ : Fin r → ℝ) :
    ∃ U : Set (Fin r → ℝ), IsOpen U ∧ Dense U ∧
      ∀ x₁ ∈ U, ∀ I ∈ facets, ∀ R ⊆ I, R.card = r - 1 →
        x₁ ∉ Submodule.span ℝ (A.col '' (R : Set (Fin m))) ∧
        (x₁ - x₀) ∉ Submodule.span ℝ (A.col '' (R : Set (Fin m))) := by
  have hr : 1 ≤ r := hpm.one_le_rank
  let pairs : Finset (Finset (Fin m) × Finset (Fin m)) :=
    facets.biUnion fun I ↦ (I.powersetCard (r - 1)).image (I, ·)
  let Sfn : Finset (Fin m) × Finset (Fin m) → Submodule ℝ (Fin r → ℝ) :=
    fun p ↦ Submodule.span ℝ (A.col '' (p.2 : Set (Fin m)))
  let Ufn : Finset (Fin m) × Finset (Fin m) → Set (Fin r → ℝ) :=
    fun p ↦ (Sfn p : Set (Fin r → ℝ))ᶜ ∩
      (fun x : Fin r → ℝ ↦ x - x₀) ⁻¹' (Sfn p : Set (Fin r → ℝ))ᶜ
  have hU_od : ∀ p ∈ pairs, IsOpen (Ufn p) ∧ Dense (Ufn p) := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨I, -, hp'⟩ := hp
    rw [Finset.mem_image] at hp'
    obtain ⟨R, hR, hp_eq⟩ := hp'
    have hRcard : R.card = r - 1 := (Finset.mem_powersetCard.mp hR).2
    have hp2 : p.2 = R := by rw [← hp_eq]
    have hS_eq : Sfn p = Submodule.span ℝ ((R.image A.col : Finset (Fin r → ℝ)) :
        Set (Fin r → ℝ)) := by
      simp only [Sfn, hp2, Finset.coe_image]
    have hfinrank : Module.finrank ℝ (Sfn p) < r := by
      rw [hS_eq]
      have hle : Module.finrank ℝ (Submodule.span ℝ ((R.image A.col : Finset (Fin r → ℝ)) :
          Set (Fin r → ℝ))) ≤ (R.image A.col).card := by
        simpa using finrank_span_le_card (R := ℝ) ((R.image A.col : Finset (Fin r → ℝ)) :
          Set (Fin r → ℝ))
      have him : (R.image A.col).card ≤ r - 1 := Finset.card_image_le.trans hRcard.le
      omega
    have hS_ne_top : Sfn p ≠ ⊤ := fun htop ↦ by
      have : Module.finrank ℝ (Sfn p) = r := by
        rw [htop, finrank_top, Module.finrank_fin_fun]
      omega
    obtain ⟨ho, hd⟩ := isOpen_and_dense_compl_submodule (Sfn p) hS_ne_top
    have htr_open : IsOpen ((fun x : Fin r → ℝ ↦ x - x₀) ⁻¹' (Sfn p : Set (Fin r → ℝ))ᶜ) :=
      ho.preimage (continuous_id.sub continuous_const)
    have htr_dense : Dense ((fun x : Fin r → ℝ ↦ x - x₀) ⁻¹' (Sfn p : Set (Fin r → ℝ))ᶜ) := by
      rw [Metric.dense_iff]
      intro x ε hε
      obtain ⟨y, hy_ball, hy_mem⟩ := Metric.dense_iff.mp hd (x - x₀) ε hε
      refine ⟨y + x₀, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm] at hy_ball ⊢
        simpa [sub_sub_eq_add_sub, add_sub_right_comm] using hy_ball
      · simpa using hy_mem
    exact ⟨ho.inter htr_open, hd.inter_of_isOpen_left htr_dense ho⟩
  obtain ⟨hopen, hdense⟩ := isOpen_and_dense_biInter pairs
    (fun p hp ↦ (hU_od p hp).1) (fun p hp ↦ (hU_od p hp).2)
  refine ⟨⋂ p ∈ pairs, Ufn p, hopen, hdense, fun x₁ hx₁ I hI R hRI hRcard ↦ ?_⟩
  have hp : (I, R) ∈ pairs := Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_image.mpr
    ⟨R, Finset.mem_powersetCard.mpr ⟨hRI, hRcard⟩, rfl⟩⟩
  exact Set.mem_iInter₂.mp hx₁ (I, R) hp

end SimplicialConeTopology

/-! ### 2. Local Ridge Extension, Global Covering, and Localized Star Covering -/

section RidgeCovering

/-- Local extension from a ridge `R = I ∩ J`: if `γ tstar ∈ relIntConeOfConfig A (I ∩ J)` with
`tstar < 1`, then there exists `t₁ ∈ (tstar, 1]` such that
`γ t₁ ∈ coneOfConfig A I ∪ coneOfConfig A J`. -/
theorem local_extension_from_ridge {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℝ) {I J : Finset (Fin m)} (hI : I.card = r) (hJ : J.card = r)
    (hIdet : (orderedSubmatrix A I hI).det ≠ 0) (hJdet : (orderedSubmatrix A J hJ).det ≠ 0)
    {i j : Fin m} (hIJ : I \ J = {i}) (hJI : J \ I = {j})
    {φ : Fin r → ℝ} (hφ_ridge : ∀ k ∈ I ∩ J, φ ⬝ᵥ A.col k = 0)
    (hφ_neg : (φ ⬝ᵥ A.col i) * (φ ⬝ᵥ A.col j) < 0)
    {x₀ x₁ : Fin r → ℝ} {tstar : ℝ} (htstar_lt : tstar < 1)
    (hyR : ((1 - tstar) • x₀ + tstar • x₁) ∈ relIntConeOfConfig A (I ∩ J)) :
    ∃ t₁ : ℝ, tstar < t₁ ∧ t₁ ≤ 1 ∧
      (((1 - t₁) • x₀ + t₁ • x₁) ∈ coneOfConfig A I ∨
       ((1 - t₁) • x₀ + t₁ • x₁) ∈ coneOfConfig A J) := by
  let γ : ℝ → (Fin r → ℝ) := fun t ↦ (1 - t) • x₀ + t • x₁
  have hiI : i ∈ I := (Finset.mem_sdiff.mp (hIJ ▸ Finset.mem_singleton_self i)).1
  have hiJ : i ∉ J := (Finset.mem_sdiff.mp (hIJ ▸ Finset.mem_singleton_self i)).2
  have hjJ : j ∈ J := (Finset.mem_sdiff.mp (hJI ▸ Finset.mem_singleton_self j)).1
  have hjI : j ∉ I := (Finset.mem_sdiff.mp (hJI ▸ Finset.mem_singleton_self j)).2
  have hr_pos : 0 < r := hI ▸ Finset.card_pos.mpr ⟨i, hiI⟩
  have hne_fin : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
  have hcone_ext : ∀ (K : Finset (Fin m)) (hK : K.card = r)
      (hKdet : (orderedSubmatrix A K hK).det ≠ 0) (v : Fin m)
      (hvK : v ∈ K) (hRsub : I ∩ J ⊆ K) (hvR : v ∉ I ∩ J)
      (hφv_ne : φ ⬝ᵥ A.col v ≠ 0)
      (hnonneg_v : 0 ≤ (φ ⬝ᵥ A.col v) * (φ ⬝ᵥ (x₁ - x₀))),
      ∃ t₁ : ℝ, tstar < t₁ ∧ t₁ ≤ 1 ∧ γ t₁ ∈ coneOfConfig A K := by
    intro K hK hKdet v hvK hRsub hvR hφv_ne hnonneg_v
    let MK := orderedSubmatrix A K hK
    have hunitK : IsUnit MK.det := isUnit_iff_ne_zero.mpr hKdet
    let pv : Fin r := (K.orderIsoOfFin hK).symm ⟨v, hvK⟩
    have hpv : K.orderEmbOfFin hK pv = v :=
      congr_arg Subtype.val ((K.orderIsoOfFin hK).apply_symm_apply ⟨v, hvK⟩)
    obtain ⟨c, hcpos, hcsupp, hcy⟩ := hyR
    have hc_subK : ∀ k ∉ K, c k = 0 := fun k hk ↦ hcsupp k fun h ↦ hk (hRsub h)
    have hcoord_y : MK⁻¹ *ᵥ γ tstar = c ∘ K.orderEmbOfFin hK := by
      have hcy' : γ tstar = A *ᵥ c := hcy.symm
      rw [hcy', mulVec_eq_orderedSubmatrix_mulVec A hK hc_subK, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hunitK, Matrix.one_mulVec]
    have hK_eq_insert : ∀ k ∈ K, k ≠ v → k ∈ I ∩ J := fun k hk hkv ↦ by
      have hsub_erase : I ∩ J ⊆ K.erase v := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hvR (h ▸ hx), hRsub hx⟩
      have hcard_IJ : (I ∩ J).card = r - 1 := by
        have hsum := Finset.card_sdiff_add_card_inter I J
        rw [hIJ, Finset.card_singleton, hI] at hsum; omega
      have hcard_erase : (K.erase v).card = r - 1 := by
        rw [Finset.card_erase_of_mem hvK, hK]
      have heq : I ∩ J = K.erase v :=
        Finset.eq_of_subset_of_card_le hsub_erase (by rw [hcard_IJ, hcard_erase])
      rw [heq]; exact Finset.mem_erase.mpr ⟨hkv, hk⟩
    have hpos_ne_pv : ∀ a : Fin r, a ≠ pv → 0 < (MK⁻¹ *ᵥ γ tstar) a := fun a ha ↦ by
      rw [hcoord_y, Function.comp_apply]
      have haK := Finset.orderEmbOfFin_mem K hK a
      have hav : K.orderEmbOfFin hK a ≠ v :=
        fun h ↦ ha ((K.orderEmbOfFin hK).injective (h.trans hpv.symm))
      exact hcpos _ (hK_eq_insert _ haK hav)
    have hzero_pv : (MK⁻¹ *ᵥ γ tstar) pv = 0 := by
      rw [hcoord_y, Function.comp_apply, hpv]
      exact hcsupp v hvR
    have hφ_MK : ∀ z : Fin r → ℝ, φ ⬝ᵥ z = (φ ⬝ᵥ A.col v) * (MK⁻¹ *ᵥ z) pv := fun z ↦ by
      have hz : z = MK *ᵥ (MK⁻¹ *ᵥ z) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunitK, Matrix.one_mulVec]
      conv_lhs => rw [hz]
      have hsum : MK *ᵥ (MK⁻¹ *ᵥ z) =
          ∑ a : Fin r, ((MK⁻¹ *ᵥ z) a) • A.col (K.orderEmbOfFin hK a) := by
        ext l
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
          Matrix.col_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rw [hsum, dotProduct_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pv)]
      have hrest : ∑ a ∈ Finset.univ.erase pv,
          φ ⬝ᵥ ((MK⁻¹ *ᵥ z) a • A.col (K.orderEmbOfFin hK a)) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hapv : a ≠ pv := (Finset.mem_erase.mp ha).1
        have haK := Finset.orderEmbOfFin_mem K hK a
        have hav : K.orderEmbOfFin hK a ≠ v :=
          fun h ↦ hapv ((K.orderEmbOfFin hK).injective (h.trans hpv.symm))
        rw [dotProduct_smul, hφ_ridge _ (hK_eq_insert _ haK hav), smul_zero]
      rw [hrest, add_zero, dotProduct_smul, hpv, smul_eq_mul, mul_comm]
    have hγ_diff : ∀ t : ℝ, γ t = γ tstar + (t - tstar) • (x₁ - x₀) := fun t ↦ by
      ext a; simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hcoord_diff : ∀ t : ℝ, ∀ a : Fin r,
        (MK⁻¹ *ᵥ γ t) a = (MK⁻¹ *ᵥ γ tstar) a + (t - tstar) * (MK⁻¹ *ᵥ (x₁ - x₀)) a := fun t a ↦ by
      rw [hγ_diff t, Matrix.mulVec_add, Matrix.mulVec_smul]; simp
    have hpv_nonneg_slope : 0 ≤ (MK⁻¹ *ᵥ (x₁ - x₀)) pv := by
      have hmul : (φ ⬝ᵥ A.col v) ^ 2 * (MK⁻¹ *ᵥ (x₁ - x₀)) pv =
          (φ ⬝ᵥ A.col v) * (φ ⬝ᵥ (x₁ - x₀)) := by
        rw [hφ_MK (x₁ - x₀)]; ring
      have hsq : 0 < (φ ⬝ᵥ A.col v) ^ 2 := sq_pos_of_ne_zero hφv_ne
      nlinarith
    have hex_δ : ∃ δ > 0, ∀ a : Fin r, a ≠ pv →
        0 ≤ (MK⁻¹ *ᵥ γ tstar) a + δ * (MK⁻¹ *ᵥ (x₁ - x₀)) a := by
      have hpos_a : ∀ a : Fin r, ∃ δa > 0, a ≠ pv →
          ∀ s : ℝ, 0 ≤ s → s ≤ δa → 0 ≤ (MK⁻¹ *ᵥ γ tstar) a + s * (MK⁻¹ *ᵥ (x₁ - x₀)) a := by
        intro a
        by_cases hapv : a = pv
        · exact ⟨1, zero_lt_one, fun h ↦ absurd hapv h⟩
        · have hy := hpos_ne_pv a hapv
          set m_a := (MK⁻¹ *ᵥ (x₁ - x₀)) a
          by_cases hm : 0 ≤ m_a
          · exact ⟨1, zero_lt_one, fun _ s hs0 _ ↦ by nlinarith⟩
          · have hm_neg : 0 < -m_a := neg_pos.mpr (not_le.mp hm)
            refine ⟨(MK⁻¹ *ᵥ γ tstar) a / (-m_a), div_pos hy hm_neg, fun _ s _ hsδ ↦ ?_⟩
            have hmul : s * (-m_a) ≤ (MK⁻¹ *ᵥ γ tstar) a := (le_div_iff₀ hm_neg).mp hsδ
            linarith
      choose δa hδa_pos hδa_prop using hpos_a
      let Sδ : Finset ℝ := Finset.univ.image δa
      have hSδ_ne : Sδ.Nonempty := (Finset.univ_nonempty_iff.mpr hne_fin).image δa
      let δ₀ := min (1 - tstar) (Sδ.min' hSδ_ne)
      have hδ₀_pos : 0 < δ₀ := by
        refine lt_min (sub_pos.mpr htstar_lt) ?_
        rw [Finset.lt_min'_iff]
        intro y hy
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
        exact hδa_pos a
      refine ⟨δ₀, hδ₀_pos, fun a ha ↦ hδa_prop a ha δ₀ hδ₀_pos.le ?_⟩
      exact (min_le_right _ _).trans
        (Finset.min'_le Sδ (δa a) (Finset.mem_image_of_mem δa (Finset.mem_univ a)))
    obtain ⟨δ, hδ_pos, hδ_nonneg⟩ := hex_δ
    let t₁ := min 1 (tstar + δ / 2)
    have ht₁_gt : tstar < t₁ := lt_min htstar_lt (by linarith)
    have ht₁_le : t₁ ≤ 1 := min_le_left _ _
    refine ⟨t₁, ht₁_gt, ht₁_le, (mem_coneOfConfig_iff_inv_mulVec_nonneg hK hKdet).mpr fun a ↦ ?_⟩
    rw [hcoord_diff t₁ a]
    by_cases hapv : a = pv
    · subst hapv
      rw [hzero_pv, zero_add]
      exact mul_nonneg (sub_nonneg.mpr ht₁_gt.le) hpv_nonneg_slope
    · have hle : t₁ - tstar ≤ δ := by
        have : t₁ ≤ tstar + δ / 2 := min_le_right _ _
        linarith
      have ht_ratio : t₁ - tstar = ((t₁ - tstar) / δ) * δ := by field_simp
      have h01 : 0 ≤ (t₁ - tstar) / δ := div_nonneg (sub_nonneg.mpr ht₁_gt.le) hδ_pos.le
      have h10 : (t₁ - tstar) / δ ≤ 1 := (div_le_one hδ_pos).mpr hle
      have hy_pos := hpos_ne_pv a hapv
      have h_at_δ := hδ_nonneg a hapv
      nlinarith
  have hi_not_inter : i ∉ I ∩ J := fun h ↦ hiJ (Finset.mem_inter.mp h).2
  have hj_not_inter : j ∉ I ∩ J := fun h ↦ hjI (Finset.mem_inter.mp h).1
  by_cases hsign : 0 ≤ (φ ⬝ᵥ A.col i) * (φ ⬝ᵥ (x₁ - x₀))
  · obtain ⟨t₁, ht₁_gt, ht₁_le, ht₁_mem⟩ :=
      hcone_ext I hI hIdet i hiI Finset.inter_subset_left hi_not_inter
        (left_ne_zero_of_mul hφ_neg.ne) hsign
    exact ⟨t₁, ht₁_gt, ht₁_le, Or.inl ht₁_mem⟩
  · have hneg_i : (φ ⬝ᵥ A.col i) * (φ ⬝ᵥ (x₁ - x₀)) < 0 := not_le.mp hsign
    have hpos_j : 0 ≤ (φ ⬝ᵥ A.col j) * (φ ⬝ᵥ (x₁ - x₀)) := by
      have hprod : ((φ ⬝ᵥ A.col i) * (φ ⬝ᵥ A.col j)) *
          ((φ ⬝ᵥ A.col i) * (φ ⬝ᵥ (x₁ - x₀))) =
          (φ ⬝ᵥ A.col i) ^ 2 * ((φ ⬝ᵥ A.col j) * (φ ⬝ᵥ (x₁ - x₀))) := by ring
      have hleft : 0 < ((φ ⬝ᵥ A.col i) * (φ ⬝ᵥ A.col j)) *
          ((φ ⬝ᵥ A.col i) * (φ ⬝ᵥ (x₁ - x₀))) := mul_pos_of_neg_of_neg hφ_neg hneg_i
      have hsq : 0 < (φ ⬝ᵥ A.col i) ^ 2 := sq_pos_of_ne_zero (left_ne_zero_of_mul hφ_neg.ne)
      nlinarith
    obtain ⟨t₁, ht₁_gt, ht₁_le, ht₁_mem⟩ :=
      hcone_ext J hJ hJdet j hjJ Finset.inter_subset_right hj_not_inter
        (right_ne_zero_of_mul hφ_neg.ne) hpos_j
    exact ⟨t₁, ht₁_gt, ht₁_le, Or.inr ht₁_mem⟩

/-- Across a transverse ridge crossing `γ t₀ ∈ relIntConeOfConfig A (I ∩ J)` with
`φ ⬝ᵥ (x₁ - x₀) ≠ 0`, on `(t₀ - δ, t₀)` and `(t₀, t₀ + δ)` the facet pair `{I, J}` contributes
exact multiplicity `1` to the open-cone count on both sides. -/
theorem ridge_pair_sides {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℝ) {I J : Finset (Fin m)} (hI : I.card = r) (hJ : J.card = r)
    (hIdet : (orderedSubmatrix A I hI).det ≠ 0) (hJdet : (orderedSubmatrix A J hJ).det ≠ 0)
    {i j : Fin m} (hIJ : I \ J = {i}) (hJI : J \ I = {j})
    {φ : Fin r → ℝ} (hφ_ridge : ∀ k ∈ I ∩ J, φ ⬝ᵥ A.col k = 0)
    (hφ_neg : (φ ⬝ᵥ A.col i) * (φ ⬝ᵥ A.col j) < 0)
    {x₀ x₁ : Fin r → ℝ} (hφ_dir : φ ⬝ᵥ (x₁ - x₀) ≠ 0)
    {t₀ : ℝ} (hyR : ((1 - t₀) • x₀ + t₀ • x₁) ∈ relIntConeOfConfig A (I ∩ J)) :
    ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ → t ≠ t₀ →
      (((1 - t) • x₀ + t • x₁) ∈ relIntConeOfConfig A I ∧
       ((1 - t) • x₀ + t • x₁) ∉ relIntConeOfConfig A J) ∨
      (((1 - t) • x₀ + t • x₁) ∈ relIntConeOfConfig A J ∧
       ((1 - t) • x₀ + t • x₁) ∉ relIntConeOfConfig A I) := by
  let γ : ℝ → (Fin r → ℝ) := fun t ↦ (1 - t) • x₀ + t • x₁
  have hiI : i ∈ I := (Finset.mem_sdiff.mp (hIJ ▸ Finset.mem_singleton_self i)).1
  have hiJ : i ∉ J := (Finset.mem_sdiff.mp (hIJ ▸ Finset.mem_singleton_self i)).2
  have hjJ : j ∈ J := (Finset.mem_sdiff.mp (hJI ▸ Finset.mem_singleton_self j)).1
  have hjI : j ∉ I := (Finset.mem_sdiff.mp (hJI ▸ Finset.mem_singleton_self j)).2
  have hr_pos : 0 < r := hI ▸ Finset.card_pos.mpr ⟨i, hiI⟩
  have hne_fin : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
  have hside : ∀ (K : Finset (Fin m)) (hK : K.card = r)
      (hKdet : (orderedSubmatrix A K hK).det ≠ 0) (v : Fin m)
      (hvK : v ∈ K) (hRsub : I ∩ J ⊆ K) (hvR : v ∉ I ∩ J)
      (hφv_ne : φ ⬝ᵥ A.col v ≠ 0),
      ∃ δK > 0, ∀ t : ℝ, |t - t₀| < δK →
        (γ t ∈ relIntConeOfConfig A K ↔
          0 < (t - t₀) * ((φ ⬝ᵥ A.col v) * (φ ⬝ᵥ (x₁ - x₀)))) := by
    intro K hK hKdet v hvK hRsub hvR hφv_ne
    let MK := orderedSubmatrix A K hK
    have hunitK : IsUnit MK.det := isUnit_iff_ne_zero.mpr hKdet
    let pv : Fin r := (K.orderIsoOfFin hK).symm ⟨v, hvK⟩
    have hpv : K.orderEmbOfFin hK pv = v :=
      congr_arg Subtype.val ((K.orderIsoOfFin hK).apply_symm_apply ⟨v, hvK⟩)
    obtain ⟨c, hcpos, hcsupp, hcy⟩ := hyR
    have hc_subK : ∀ k ∉ K, c k = 0 := fun k hk ↦ hcsupp k fun h ↦ hk (hRsub h)
    have hcoord_y : MK⁻¹ *ᵥ γ t₀ = c ∘ K.orderEmbOfFin hK := by
      have hcy' : γ t₀ = A *ᵥ c := hcy.symm
      rw [hcy', mulVec_eq_orderedSubmatrix_mulVec A hK hc_subK, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hunitK, Matrix.one_mulVec]
    have hK_eq_insert : ∀ k ∈ K, k ≠ v → k ∈ I ∩ J := fun k hk hkv ↦ by
      have hsub_erase : I ∩ J ⊆ K.erase v := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hvR (h ▸ hx), hRsub hx⟩
      have hcard_IJ : (I ∩ J).card = r - 1 := by
        have hsum := Finset.card_sdiff_add_card_inter I J
        rw [hIJ, Finset.card_singleton, hI] at hsum; omega
      have hcard_erase : (K.erase v).card = r - 1 := by
        rw [Finset.card_erase_of_mem hvK, hK]
      have heq : I ∩ J = K.erase v :=
        Finset.eq_of_subset_of_card_le hsub_erase (by rw [hcard_IJ, hcard_erase])
      rw [heq]; exact Finset.mem_erase.mpr ⟨hkv, hk⟩
    have hpos_ne_pv : ∀ a : Fin r, a ≠ pv → 0 < (MK⁻¹ *ᵥ γ t₀) a := fun a ha ↦ by
      rw [hcoord_y, Function.comp_apply]
      have haK := Finset.orderEmbOfFin_mem K hK a
      have hav : K.orderEmbOfFin hK a ≠ v :=
        fun h ↦ ha ((K.orderEmbOfFin hK).injective (h.trans hpv.symm))
      exact hcpos _ (hK_eq_insert _ haK hav)
    have hzero_pv : (MK⁻¹ *ᵥ γ t₀) pv = 0 := by
      rw [hcoord_y, Function.comp_apply, hpv]
      exact hcsupp v hvR
    have hφ_MK : ∀ z : Fin r → ℝ, φ ⬝ᵥ z = (φ ⬝ᵥ A.col v) * (MK⁻¹ *ᵥ z) pv := fun z ↦ by
      have hz : z = MK *ᵥ (MK⁻¹ *ᵥ z) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunitK, Matrix.one_mulVec]
      conv_lhs => rw [hz]
      have hsum : MK *ᵥ (MK⁻¹ *ᵥ z) =
          ∑ a : Fin r, ((MK⁻¹ *ᵥ z) a) • A.col (K.orderEmbOfFin hK a) := by
        ext l
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
          Matrix.col_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rw [hsum, dotProduct_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pv)]
      have hrest : ∑ a ∈ Finset.univ.erase pv,
          φ ⬝ᵥ ((MK⁻¹ *ᵥ z) a • A.col (K.orderEmbOfFin hK a)) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hapv : a ≠ pv := (Finset.mem_erase.mp ha).1
        have haK := Finset.orderEmbOfFin_mem K hK a
        have hav : K.orderEmbOfFin hK a ≠ v :=
          fun h ↦ hapv ((K.orderEmbOfFin hK).injective (h.trans hpv.symm))
        rw [dotProduct_smul, hφ_ridge _ (hK_eq_insert _ haK hav), smul_zero]
      rw [hrest, add_zero, dotProduct_smul, hpv, smul_eq_mul, mul_comm]
    have hγ_diff : ∀ t : ℝ, γ t = γ t₀ + (t - t₀) • (x₁ - x₀) := fun t ↦ by
      ext a; simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hcoord_diff : ∀ t : ℝ, ∀ a : Fin r,
        (MK⁻¹ *ᵥ γ t) a = (MK⁻¹ *ᵥ γ t₀) a + (t - t₀) * (MK⁻¹ *ᵥ (x₁ - x₀)) a := fun t a ↦ by
      rw [hγ_diff t, Matrix.mulVec_add, Matrix.mulVec_smul]; simp
    have hpos_a : ∀ a : Fin r, ∃ δa > 0, a ≠ pv →
        ∀ t : ℝ, |t - t₀| < δa → 0 < (MK⁻¹ *ᵥ γ t) a := by
      intro a
      by_cases hapv : a = pv
      · exact ⟨1, zero_lt_one, fun h ↦ absurd hapv h⟩
      · have hy := hpos_ne_pv a hapv
        set m_a := (MK⁻¹ *ᵥ (x₁ - x₀)) a
        refine ⟨(MK⁻¹ *ᵥ γ t₀) a / (|m_a| + 1), div_pos hy (by positivity), fun _ t ht ↦ ?_⟩
        rw [hcoord_diff t a]
        have h1 : |t - t₀| * |m_a| < (MK⁻¹ *ᵥ γ t₀) a := by
          have hlt : |t - t₀| * (|m_a| + 1) < (MK⁻¹ *ᵥ γ t₀) a :=
            (lt_div_iff₀ (by positivity : (0 : ℝ) < |m_a| + 1)).mp ht
          nlinarith [abs_nonneg (t - t₀)]
        have h2 : |(t - t₀) * m_a| = |t - t₀| * |m_a| := abs_mul _ _
        linarith [(abs_lt.mp (h2.symm ▸ h1)).1]
    choose δa hδa_pos hδa_prop using hpos_a
    let Sδ : Finset ℝ := Finset.univ.image δa
    have hSδ_ne : Sδ.Nonempty := (Finset.univ_nonempty_iff.mpr hne_fin).image δa
    let δK := Sδ.min' hSδ_ne
    have hδK_pos : 0 < δK := by
      rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      exact hδa_pos a
    refine ⟨δK, hδK_pos, fun t ht ↦ ?_⟩
    rw [mem_relIntConeOfConfig_iff_inv_mulVec_pos hK hKdet]
    have hpv_iff : 0 < (MK⁻¹ *ᵥ γ t) pv ↔
        0 < (t - t₀) * ((φ ⬝ᵥ A.col v) * (φ ⬝ᵥ (x₁ - x₀))) := by
      rw [hcoord_diff t pv, hzero_pv, zero_add]
      have hmul : (φ ⬝ᵥ A.col v) ^ 2 * ((t - t₀) * (MK⁻¹ *ᵥ (x₁ - x₀)) pv) =
          (t - t₀) * ((φ ⬝ᵥ A.col v) * (φ ⬝ᵥ (x₁ - x₀))) := by
        rw [hφ_MK (x₁ - x₀)]; ring
      have hsq : 0 < (φ ⬝ᵥ A.col v) ^ 2 := sq_pos_of_ne_zero hφv_ne
      constructor <;> intro h <;> nlinarith
    constructor
    · intro h; exact hpv_iff.mp (h pv)
    · intro h a
      by_cases hapv : a = pv
      · exact hapv ▸ hpv_iff.mpr h
      · exact hδa_prop a hapv t (ht.trans_le
          (Finset.min'_le Sδ (δa a) (Finset.mem_image_of_mem δa (Finset.mem_univ a))))
  have hi_not_inter : i ∉ I ∩ J := fun h ↦ hiJ (Finset.mem_inter.mp h).2
  have hj_not_inter : j ∉ I ∩ J := fun h ↦ hjI (Finset.mem_inter.mp h).1
  obtain ⟨δI, hδI_pos, hδI⟩ := hside I hI hIdet i hiI Finset.inter_subset_left hi_not_inter
    (left_ne_zero_of_mul hφ_neg.ne)
  obtain ⟨δJ, hδJ_pos, hδJ⟩ := hside J hJ hJdet j hjJ Finset.inter_subset_right hj_not_inter
    (right_ne_zero_of_mul hφ_neg.ne)
  refine ⟨min δI δJ, lt_min hδI_pos hδJ_pos, fun t ht hne ↦ ?_⟩
  rw [hδI t (lt_of_lt_of_le ht (min_le_left _ _)),
      hδJ t (lt_of_lt_of_le ht (min_le_right _ _))]
  have hprod_neg : ((t - t₀) * ((φ ⬝ᵥ A.col i) * (φ ⬝ᵥ (x₁ - x₀)))) *
      ((t - t₀) * ((φ ⬝ᵥ A.col j) * (φ ⬝ᵥ (x₁ - x₀)))) < 0 := by
    have heq : ((t - t₀) * ((φ ⬝ᵥ A.col i) * (φ ⬝ᵥ (x₁ - x₀)))) *
        ((t - t₀) * ((φ ⬝ᵥ A.col j) * (φ ⬝ᵥ (x₁ - x₀)))) =
        (t - t₀) ^ 2 * (φ ⬝ᵥ (x₁ - x₀)) ^ 2 * ((φ ⬝ᵥ A.col i) * (φ ⬝ᵥ A.col j)) := by ring
    rw [heq]
    have hsq1 : 0 < (t - t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hsq2 : 0 < (φ ⬝ᵥ (x₁ - x₀)) ^ 2 := sq_pos_of_ne_zero hφ_dir
    exact mul_neg_of_pos_of_neg (mul_pos hsq1 hsq2) hφ_neg
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod_neg.ne) with hneg | hpos
  · right
    have hjpos : 0 < (t - t₀) * ((φ ⬝ᵥ A.col j) * (φ ⬝ᵥ (x₁ - x₀))) :=
      pos_of_mul_neg_right hprod_neg hneg.le
    exact ⟨hjpos, not_lt.mpr hneg.le⟩
  · left
    have hjneg : (t - t₀) * ((φ ⬝ᵥ A.col j) * (φ ⬝ᵥ (x₁ - x₀))) < 0 :=
      neg_of_mul_neg_right hprod_neg hpos.le
    exact ⟨hpos, not_lt.mpr hjneg.le⟩

/-- **Covering from `(B) ∧ (F)`**: for a closed `(r - 1)`-pseudomanifold `facets` on `Fin m`
and `A : Matrix (Fin r) (Fin m) ℝ` satisfying `(B)` and `(F)`, the union of facet cones
`⋃ I ∈ facets, coneOfConfig A I` covers `Set.univ`. -/
theorem iUnion_coneOfConfig_eq_univ_of_basis_flip {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℝ) {facets : Finset (Finset (Fin m))}
    (hpm : IsClosedPseudomanifold r facets)
    (hB : SatisfiesBasisCondition A facets) (hF : SatisfiesFlipCondition A facets) :
    (⋃ I ∈ facets, coneOfConfig A I) = Set.univ := by
  have hr : 1 ≤ r := hpm.one_le_rank
  let Ucov : Set (Fin r → ℝ) := ⋃ I ∈ facets, coneOfConfig A I
  have hUcov_closed : IsClosed Ucov := by
    have heq : Ucov = ⋃ I ∈ (facets : Set (Finset (Fin m))), coneOfConfig A I := rfl
    rw [heq]
    refine facets.finite_toSet.isClosed_biUnion fun I hI ↦ ?_
    obtain ⟨hIcard, hIdet⟩ := hB I hI
    exact isClosed_coneOfConfig_of_det_ne_zero A hIcard hIdet
  suffices hdense : Dense Ucov by
    rw [dense_iff_closure_eq, hUcov_closed.closure_eq] at hdense
    exact hdense
  obtain ⟨I₀, hI₀⟩ := hpm.1
  obtain ⟨hI₀card, hI₀det⟩ := hB I₀ hI₀
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨x₀, hx₀I₀⟩ := relIntConeOfConfig_nonempty (K := ℝ) A I₀
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hI₀card
    have hAi_ne : A 0 i ≠ 0 := by
      have h0 : I₀.orderEmbOfFin hI₀card 0 = i :=
        Finset.mem_singleton.mp (hi_eq ▸ Finset.orderEmbOfFin_mem I₀ hI₀card 0)
      intro ha0; apply hI₀det
      simp [orderedSubmatrix_apply, h0, ha0]
    have hx₀_sign : 0 < x₀ 0 * A 0 i := by
      obtain ⟨c, hcpos, hcsupp, rfl⟩ := hx₀I₀
      have hmul : (A *ᵥ c) 0 = A 0 i * c i := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_subset (Finset.subset_univ I₀) (fun k _ hk ↦ by simp [hcsupp k hk]),
          hi_eq, Finset.sum_singleton]
      rw [hmul]
      have hci : 0 < c i := hcpos i (hi_eq ▸ Finset.mem_singleton_self i)
      nlinarith [mul_self_pos.mpr hAi_ne]
    suffices hall : ∀ y : Fin 1 → ℝ, y ∈ Ucov by
      rw [dense_iff_closure_eq, show Ucov = Set.univ from Set.eq_univ_iff_forall.mpr hall,
        closure_univ]
    intro y
    by_cases hy_same : 0 ≤ y 0 * x₀ 0
    · refine Set.mem_biUnion hI₀ ((mem_coneOfConfig_iff_inv_mulVec_nonneg hI₀card hI₀det).mpr ?_)
      intro a
      have ha : a = 0 := Fin.ext (by omega); subst ha
      have h0 : I₀.orderEmbOfFin hI₀card 0 = i :=
        Finset.mem_singleton.mp (hi_eq ▸ Finset.orderEmbOfFin_mem I₀ hI₀card 0)
      have hinv : ((orderedSubmatrix A I₀ hI₀card)⁻¹ *ᵥ y) 0 = y 0 / A 0 i := by
        have h1 := congr_fun (congr_fun (Matrix.mul_nonsing_inv (orderedSubmatrix A I₀ hI₀card)
          (isUnit_iff_ne_zero.mpr hI₀det)) 0) 0
        simp only [Matrix.mul_apply, orderedSubmatrix_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, h0] at h1
        have hinv00 : (orderedSubmatrix A I₀ hI₀card)⁻¹ 0 0 = (A 0 i)⁻¹ :=
          eq_inv_of_mul_eq_one_right h1
        rw [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, hinv00, div_eq_mul_inv, mul_comm]
      rw [hinv]
      have hprod : 0 ≤ (y 0 / A 0 i) * (x₀ 0 * A 0 i) := by
        have heq : (y 0 / A 0 i) * (x₀ 0 * A 0 i) = y 0 * x₀ 0 := by field_simp
        rwa [heq]
      exact nonneg_of_mul_nonneg_left hprod hx₀_sign
    · have hy_opp : y 0 * x₀ 0 < 0 := not_le.mp hy_same
      obtain ⟨J, ⟨hJf, hJne, -⟩, -⟩ :=
        hpm.exists_unique_ridge_neighbor hI₀ (Finset.empty_subset I₀) (by simp)
      obtain ⟨hJcard, hJdet⟩ := hB J hJf
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hJcard
      have hij : i ≠ j := fun h ↦ hJne (by rw [hi_eq, hj_eq, h])
      have hIJ : I₀ \ J = {i} := by
        rw [hi_eq, hj_eq]; ext k; simp only [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hij⟩⟩
      have hJI : J \ I₀ = {j} := by
        rw [hi_eq, hj_eq]; ext k; simp only [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hij.symm⟩⟩
      obtain ⟨φ, -, hφ_neg⟩ := hF I₀ hI₀ J hJf i j hIJ hJI
      have hAj_ne : A 0 j ≠ 0 := by
        have h0 : J.orderEmbOfFin hJcard 0 = j :=
          Finset.mem_singleton.mp (hj_eq ▸ Finset.orderEmbOfFin_mem J hJcard 0)
        intro ha0; apply hJdet
        simp [orderedSubmatrix_apply, h0, ha0]
      have hφ_neg' : φ 0 ^ 2 * (A 0 i * A 0 j) < 0 := by
        have hdot : (φ ⬝ᵥ A.col i) * (φ ⬝ᵥ A.col j) = φ 0 ^ 2 * (A 0 i * A 0 j) := by
          simp [dotProduct, Matrix.col_apply]; ring
        rwa [← hdot]
      have hAiAj_neg : A 0 i * A 0 j < 0 := by
        have hφ0_ne : φ 0 ≠ 0 := fun h ↦ by simp [h] at hφ_neg'
        nlinarith [sq_pos_of_ne_zero hφ0_ne]
      refine Set.mem_biUnion hJf ((mem_coneOfConfig_iff_inv_mulVec_nonneg hJcard hJdet).mpr ?_)
      intro a
      have ha : a = 0 := Fin.ext (by omega); subst ha
      have h0 : J.orderEmbOfFin hJcard 0 = j :=
        Finset.mem_singleton.mp (hj_eq ▸ Finset.orderEmbOfFin_mem J hJcard 0)
      have hinv : ((orderedSubmatrix A J hJcard)⁻¹ *ᵥ y) 0 = y 0 / A 0 j := by
        have h1 := congr_fun (congr_fun (Matrix.mul_nonsing_inv (orderedSubmatrix A J hJcard)
          (isUnit_iff_ne_zero.mpr hJdet)) 0) 0
        simp only [Matrix.mul_apply, orderedSubmatrix_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, h0] at h1
        have hinv00 : (orderedSubmatrix A J hJcard)⁻¹ 0 0 = (A 0 j)⁻¹ :=
          eq_inv_of_mul_eq_one_right h1
        rw [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, hinv00, div_eq_mul_inv, mul_comm]
      rw [hinv]
      have hprod : 0 < (y 0 / A 0 j) * ((x₀ 0 * A 0 i) * (A 0 j * A 0 j)) := by
        have heq : (y 0 / A 0 j) * ((x₀ 0 * A 0 i) * (A 0 j * A 0 j)) =
            (y 0 * x₀ 0) * (A 0 i * A 0 j) := by field_simp
        rw [heq]
        exact mul_pos_of_neg_of_neg hy_opp hAiAj_neg
      have hdenom : 0 < (x₀ 0 * A 0 i) * (A 0 j * A 0 j) :=
        mul_pos hx₀_sign (mul_self_pos.mpr hAj_ne)
      exact (pos_of_mul_pos_left hprod hdenom.le).le
  · have hr2 : 2 ≤ r := by omega
    obtain ⟨W, hW_open, hW_dense, hW_prop⟩ := isOpen_and_dense_avoid_codimTwo hr2 A hB
    have hopenI₀ := isOpen_relIntConeOfConfig_of_det_ne_zero A hI₀card hI₀det
    have hneI₀ := relIntConeOfConfig_nonempty (K := ℝ) A I₀
    obtain ⟨x₀, hx₀I₀, hx₀W⟩ := hW_dense.inter_open_nonempty (relIntConeOfConfig A I₀) hopenI₀ hneI₀
    obtain ⟨U, hU_open, hU_dense, hU_prop⟩ :=
      isOpen_and_dense_avoid_codimTwo_segment hr2 A (hW_prop x₀ hx₀W)
    suffices hU_sub : U ⊆ Ucov from hU_dense.mono hU_sub
    intro x₁ hx₁
    by_contra hx₁_not
    let γ : ℝ → (Fin r → ℝ) := fun t ↦ (1 - t) • x₀ + t • x₁
    let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ Ucov}
    have hT_ne : T.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by
      have hx₀U : x₀ ∈ Ucov :=
        Set.mem_biUnion hI₀ (relIntConeOfConfig_subset_coneOfConfig A I₀ hx₀I₀)
      simpa [γ] using hx₀U⟩⟩
    have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hT_closed : IsClosed T := isClosed_Icc.inter (hUcov_closed.preimage hγ_cont)
    let tstar : ℝ := sSup T
    have htstar_mem : tstar ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
    have htstar_lt : tstar < 1 := lt_of_le_of_ne htstar_mem.1.2 fun h1 ↦ by
      have hmem1 : γ 1 ∈ Ucov := h1 ▸ htstar_mem.2
      have hγ1 : γ 1 = x₁ := by simp [γ]
      exact hx₁_not (hγ1 ▸ hmem1)
    obtain ⟨I, hI, hyI⟩ := Set.mem_iUnion₂.mp htstar_mem.2
    obtain ⟨hIcard, hIdet⟩ := hB I hI
    have hy_avoid : ∀ τ ⊆ I, τ.card ≤ r - 2 → γ tstar ∉ coneOfConfig A τ :=
      fun τ hτI hτcard ↦ hU_prop x₁ hx₁ I hI τ hτI hτcard tstar htstar_mem.1
    rcases mem_ridge_or_relInt_of_not_codimTwo A hIcard hyI hy_avoid with
        hy_relInt | ⟨R, hRI, hRcard, hyR⟩
    · have hopenI := isOpen_relIntConeOfConfig_of_det_ne_zero A hIcard hIdet
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp
        ((hopenI.preimage hγ_cont).mem_nhds hy_relInt)
      let t₁ := min 1 (tstar + δ / 2)
      have ht₁_gt : tstar < t₁ := lt_min htstar_lt (by linarith)
      have hdist : dist t₁ tstar < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
        have : t₁ ≤ tstar + δ / 2 := min_le_right _ _
        linarith
      have ht₁_mem : t₁ ∈ T := ⟨⟨htstar_mem.1.1.trans ht₁_gt.le, min_le_left _ _⟩,
        Set.mem_biUnion hI (relIntConeOfConfig_subset_coneOfConfig A I (hδ_sub hdist))⟩
      exact ht₁_gt.not_ge (le_csSup hT_bdd ht₁_mem)
    · obtain ⟨J, ⟨hJf, hJne, hRJ⟩, -⟩ :=
        hpm.exists_unique_ridge_neighbor hI hRI hRcard
      obtain ⟨hJcard, hJdet⟩ := hB J hJf
      have hR_eq_inter : R = I ∩ J := by
        have hsub : R ⊆ I ∩ J := Finset.subset_inter hRI hRJ
        have hlt_card : (I ∩ J).card < r := by
          by_contra hge
          have hle : (I ∩ J).card ≤ r :=
            (Finset.card_le_card Finset.inter_subset_left).trans_eq hIcard
          have h1 : I ∩ J = I :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have h2 : I ∩ J = J :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact hJne (h2.symm.trans h1)
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hR_eq_inter] at hyR
      have hadj : RidgeAdj r I J := ⟨hJne.symm, hIcard, hJcard, by rw [← hR_eq_inter, hRcard]⟩
      obtain ⟨i, j, hIJ, hJI⟩ := (ridgeAdj_iff_exists_sdiff_singleton hIcard hJcard).mp hadj
      obtain ⟨φ, hφ_ridge, hφ_neg⟩ := hF I hI J hJf i j hIJ hJI
      obtain ⟨t₁, ht₁_gt, ht₁_le, ht₁_or⟩ :=
        local_extension_from_ridge A hIcard hJcard hIdet hJdet hIJ hJI hφ_ridge hφ_neg htstar_lt hyR
      have ht₁_Ucov : γ t₁ ∈ Ucov := by
        rcases ht₁_or with h1 | h1
        · exact Set.mem_biUnion hI h1
        · exact Set.mem_biUnion hJf h1
      have ht₁_mem : t₁ ∈ T := ⟨⟨htstar_mem.1.1.trans ht₁_gt.le, ht₁_le⟩, ht₁_Ucov⟩
      exact ht₁_gt.not_ge (le_csSup hT_bdd ht₁_mem)

/-- **Localized star covering**: for `x ∈ relIntConeOfConfig A τ` (`τ ⊆ I ∈ facets`) in a closed
`(r - 1)`-pseudomanifold satisfying `(B) ∧ (F)`, the union of facet cones in the star of `τ`
contains an open ball `Metric.ball x ε` around `x`. -/
theorem ball_subset_star_of_basis_flip {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℝ) {facets : Finset (Finset (Fin m))}
    (hpm : IsClosedPseudomanifold r facets)
    (hB : SatisfiesBasisCondition A facets) (hF : SatisfiesFlipCondition A facets)
    {I τ : Finset (Fin m)} (hI : I ∈ facets) (hτI : τ ⊆ I)
    {x : Fin r → ℝ} (hx : x ∈ relIntConeOfConfig A τ) :
    ∃ ε > 0, Metric.ball x ε ⊆ ⋃ K ∈ facets.filter (τ ⊆ ·), coneOfConfig A K := by
  have hr : 1 ≤ r := hpm.one_le_rank
  let star : Finset (Finset (Fin m)) := facets.filter (τ ⊆ ·)
  let Ustar : Set (Fin r → ℝ) := ⋃ K ∈ star, coneOfConfig A K
  have hI_star : I ∈ star := Finset.mem_filter.mpr ⟨hI, hτI⟩
  obtain ⟨hIcard, hIdet⟩ := hB I hI
  have hUstar_closed : IsClosed Ustar := by
    have heq : Ustar = ⋃ K ∈ (star : Set (Finset (Fin m))), coneOfConfig A K := rfl
    rw [heq]
    refine star.finite_toSet.isClosed_biUnion fun K hK ↦ ?_
    obtain ⟨hKcard, hKdet⟩ := hB K (Finset.mem_filter.mp hK).1
    exact isClosed_coneOfConfig_of_det_ne_zero A hKcard hKdet
  by_cases hτ_empty : τ = ∅
  · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    have hstar_eq : star = facets := by ext K; simp [star, hτ_empty]
    have huniv := iUnion_coneOfConfig_eq_univ_of_basis_flip A hpm hB hF
    change y ∈ Ustar
    rw [show Ustar = ⋃ K ∈ facets, coneOfConfig A K by simp [Ustar, hstar_eq], huniv]
    trivial
  by_cases hτ_eq_I : τ = I
  · subst hτ_eq_I
    have hopen := isOpen_relIntConeOfConfig_of_det_ne_zero A hIcard hIdet
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    exact ⟨ε, hε_pos, fun y hy ↦ Set.mem_biUnion hI_star
      (relIntConeOfConfig_subset_coneOfConfig A τ (hball hy))⟩
  have hr2 : 2 ≤ r := by
    have hpos : 0 < τ.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hτ_empty)
    have hlt : τ.card < I.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hτI, hτ_eq_I⟩)
    omega
  let badPairs : Finset (Finset (Fin m) × Finset (Fin m)) :=
    star.biUnion fun K ↦ (K.powersetCard (r - 1)).filter (fun R ↦ ¬ τ ⊆ R) |>.image (K, ·)
  have hbad_closed : IsClosed (⋃ p ∈ (badPairs : Set (Finset (Fin m) × Finset (Fin m))),
      coneOfConfig A p.2) := by
    refine badPairs.finite_toSet.isClosed_biUnion fun p hp ↦ ?_
    rw [Finset.mem_coe, Finset.mem_biUnion] at hp
    obtain ⟨K, hK, hp'⟩ := hp
    rw [Finset.mem_image] at hp'
    obtain ⟨R, hR, rfl⟩ := hp'
    obtain ⟨hKcard, hKdet⟩ := hB K (Finset.mem_filter.mp hK).1
    exact isClosed_coneOfConfig_sub_of_det_ne_zero A hKcard hKdet
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).1
  have hx_not_bad : x ∉ ⋃ p ∈ (badPairs : Set (Finset (Fin m) × Finset (Fin m))),
      coneOfConfig A p.2 := by
    intro hmem
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hmem
    rw [Finset.mem_coe, Finset.mem_biUnion] at hp
    obtain ⟨K, hK, hp'⟩ := hp
    rw [Finset.mem_image] at hp'
    obtain ⟨R, hR, rfl⟩ := hp'
    have hKf : K ∈ facets := (Finset.mem_filter.mp hK).1
    have hτK : τ ⊆ K := (Finset.mem_filter.mp hK).2
    have hRK : R ⊆ K := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).1
    have hnot_τR : ¬ τ ⊆ R := (Finset.mem_filter.mp hR).2
    obtain ⟨hKcard, hKdet⟩ := hB K hKf
    obtain ⟨c1, hc1pos, hc1supp, hc1x⟩ := hx
    obtain ⟨c2, -, hc2supp, hc2x⟩ := hxp
    have hc1_sub : ∀ k ∉ K, c1 k = 0 := fun k hk ↦ hc1supp k fun h ↦ hk (hτK h)
    have hc2_sub : ∀ k ∉ K, c2 k = 0 := fun k hk ↦ hc2supp k fun h ↦ hk (hRK h)
    have heq_c := eq_of_mulVec_eq_of_det_orderedSubmatrix_ne_zero hKcard hKdet
      hc1_sub hc2_sub (hc1x.trans hc2x.symm)
    apply hnot_τR
    intro k hk
    by_contra hkR
    have h1 : 0 < c1 k := hc1pos k hk
    have h2 : c2 k = 0 := hc2supp k hkR
    linarith [congr_fun heq_c k]
  obtain ⟨ε, hε_pos, hball_disj⟩ := Metric.isOpen_iff.mp hbad_closed.isOpen_compl x hx_not_bad
  have hxI_closure : x ∈ closure (relIntConeOfConfig A I) := by
    obtain ⟨u, huI⟩ := relIntConeOfConfig_nonempty (K := ℝ) A I
    rw [Metric.mem_closure_iff]
    intro δ hδ_pos
    let t : ℝ := min 1 (δ / (2 * (‖u‖ + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
    refine ⟨x + t • u, ?_, ?_⟩
    · obtain ⟨c1, hc1pos, hc1supp, hc1x⟩ := hx
      obtain ⟨c2, hc2pos, hc2supp, hc2u⟩ := huI
      refine ⟨c1 + t • c2, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : 0 ≤ c1 k := by
          by_cases hkτ : k ∈ τ
          · exact (hc1pos k hkτ).le
          · rw [hc1supp k hkτ]
        have h2 : 0 < t * c2 k := mul_pos ht_pos (hc2pos k hk)
        linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc1supp k fun h ↦ hk (hτI h),
          hc2supp k hk, mul_zero, add_zero]
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hc1x, hc2u]
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have htle : t ≤ δ / (2 * (‖u‖ + 1)) := min_le_right _ _
      have hmul : t * (2 * (‖u‖ + 1)) ≤ δ := (le_div_iff₀ (by positivity)).mp htle
      nlinarith [norm_nonneg u]
  obtain ⟨W, hW_open, hW_dense, hW_prop⟩ := isOpen_and_dense_avoid_codimTwo hr2 A hB
  have hopen_inter : IsOpen (relIntConeOfConfig A I ∩ Metric.ball x ε) :=
    (isOpen_relIntConeOfConfig_of_det_ne_zero A hIcard hIdet).inter Metric.isOpen_ball
  have hne_inter : (relIntConeOfConfig A I ∩ Metric.ball x ε).Nonempty := by
    obtain ⟨y, hyI, hydist⟩ := Metric.mem_closure_iff.mp hxI_closure ε hε_pos
    exact ⟨y, hyI, by rwa [Metric.mem_ball, dist_comm]⟩
  obtain ⟨x₀, ⟨hx₀I, hx₀ball⟩, hx₀W⟩ := hW_dense.inter_open_nonempty _ hopen_inter hne_inter
  obtain ⟨U, hU_open, hU_dense, hU_prop⟩ :=
    isOpen_and_dense_avoid_codimTwo_segment hr2 A (hW_prop x₀ hx₀W)
  have hU_ball_sub : U ∩ Metric.ball x ε ⊆ Ustar := by
    intro x₁ ⟨hx₁U, hx₁ball⟩
    by_contra hx₁_not
    let γ : ℝ → (Fin r → ℝ) := fun t ↦ (1 - t) • x₀ + t • x₁
    have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball x ε := fun t ht ↦
      (convex_ball x ε) hx₀ball hx₁ball (sub_nonneg.mpr ht.2) ht.1 (by ring)
    let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ Ustar}
    have hT_ne : T.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by
      have hx₀U : x₀ ∈ Ustar :=
        Set.mem_biUnion hI_star (relIntConeOfConfig_subset_coneOfConfig A I hx₀I)
      simpa [γ] using hx₀U⟩⟩
    have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hT_closed : IsClosed T := isClosed_Icc.inter (hUstar_closed.preimage hγ_cont)
    let tstar : ℝ := sSup T
    have htstar_mem : tstar ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
    have htstar_lt : tstar < 1 := lt_of_le_of_ne htstar_mem.1.2 fun h1 ↦ by
      have hmem1 : γ 1 ∈ Ustar := h1 ▸ htstar_mem.2
      have hγ1 : γ 1 = x₁ := by simp [γ]
      exact hx₁_not (hγ1 ▸ hmem1)
    obtain ⟨K, hK_star, hyK⟩ := Set.mem_iUnion₂.mp htstar_mem.2
    have hKf : K ∈ facets := (Finset.mem_filter.mp hK_star).1
    obtain ⟨hKcard, hKdet⟩ := hB K hKf
    have hy_avoid : ∀ σ ⊆ K, σ.card ≤ r - 2 → γ tstar ∉ coneOfConfig A σ :=
      fun σ hσK hσcard ↦ hU_prop x₁ hx₁U K hKf σ hσK hσcard tstar htstar_mem.1
    rcases mem_ridge_or_relInt_of_not_codimTwo A hKcard hyK hy_avoid with
        hy_relInt | ⟨R, hRK, hRcard, hyR⟩
    · have hopenK := isOpen_relIntConeOfConfig_of_det_ne_zero A hKcard hKdet
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp
        ((hopenK.preimage hγ_cont).mem_nhds hy_relInt)
      let t₁ := min 1 (tstar + δ / 2)
      have ht₁_gt : tstar < t₁ := lt_min htstar_lt (by linarith)
      have hdist : dist t₁ tstar < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
        have : t₁ ≤ tstar + δ / 2 := min_le_right _ _
        linarith
      have ht₁_mem : t₁ ∈ T := ⟨⟨htstar_mem.1.1.trans ht₁_gt.le, min_le_left _ _⟩,
        Set.mem_biUnion hK_star (relIntConeOfConfig_subset_coneOfConfig A K (hδ_sub hdist))⟩
      exact ht₁_gt.not_ge (le_csSup hT_bdd ht₁_mem)
    · have hτR : τ ⊆ R := by
        by_contra hnot
        have hp_bad : (K, R) ∈ badPairs := Finset.mem_biUnion.mpr ⟨K, hK_star,
          Finset.mem_image.mpr ⟨R, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨hRK, hRcard⟩, hnot⟩, rfl⟩⟩
        exact hball_disj (hγ_ball tstar htstar_mem.1) (Set.mem_biUnion hp_bad
          (relIntConeOfConfig_subset_coneOfConfig A R hyR))
      obtain ⟨J, ⟨hJf, hJne, hRJ⟩, -⟩ := hpm.exists_unique_ridge_neighbor hKf hRK hRcard
      have hJ_star : J ∈ star := Finset.mem_filter.mpr ⟨hJf, hτR.trans hRJ⟩
      obtain ⟨hJcard, hJdet⟩ := hB J hJf
      have hR_eq_inter : R = K ∩ J := by
        have hsub : R ⊆ K ∩ J := Finset.subset_inter hRK hRJ
        have hlt_card : (K ∩ J).card < r := by
          by_contra hge
          have hle : (K ∩ J).card ≤ r :=
            (Finset.card_le_card Finset.inter_subset_left).trans_eq hKcard
          have h1 : K ∩ J = K :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have h2 : K ∩ J = J :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact hJne (h2.symm.trans h1)
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hR_eq_inter] at hyR
      have hadj : RidgeAdj r K J := ⟨hJne.symm, hKcard, hJcard, by rw [← hR_eq_inter, hRcard]⟩
      obtain ⟨i, j, hKJ, hJK⟩ := (ridgeAdj_iff_exists_sdiff_singleton hKcard hJcard).mp hadj
      obtain ⟨φ, hφ_ridge, hφ_neg⟩ := hF K hKf J hJf i j hKJ hJK
      obtain ⟨t₁, ht₁_gt, ht₁_le, ht₁_or⟩ :=
        local_extension_from_ridge A hKcard hJcard hKdet hJdet hKJ hJK hφ_ridge hφ_neg htstar_lt hyR
      have ht₁_Ustar : γ t₁ ∈ Ustar := by
        rcases ht₁_or with h1 | h1
        · exact Set.mem_biUnion hK_star h1
        · exact Set.mem_biUnion hJ_star h1
      have ht₁_mem : t₁ ∈ T := ⟨⟨htstar_mem.1.1.trans ht₁_gt.le, ht₁_le⟩, ht₁_Ustar⟩
      exact ht₁_gt.not_ge (le_csSup hT_bdd ht₁_mem)
  refine ⟨ε, hε_pos, fun y hy ↦ ?_⟩
  have hy_cl : y ∈ closure (U ∩ Metric.ball x ε) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ_pos
    have hopen : IsOpen (Metric.ball x ε ∩ Metric.ball y δ) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    have hne : (Metric.ball x ε ∩ Metric.ball y δ).Nonempty := ⟨y, hy, Metric.mem_ball_self hδ_pos⟩
    obtain ⟨z, ⟨hzx, hzy⟩, hzU⟩ := hU_dense.inter_open_nonempty _ hopen hne
    exact ⟨z, ⟨hzU, hzx⟩, by rwa [dist_comm]⟩
  change y ∈ Ustar
  rw [← hUstar_closed.closure_eq]
  exact closure_mono hU_ball_sub hy_cl

end RidgeCovering

end OrientedMatroid

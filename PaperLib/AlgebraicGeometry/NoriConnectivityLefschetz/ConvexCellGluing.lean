/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.Analysis.Convex.Intrinsic

/-!
# Radial Coning and Dimension-Inductive Cell Gluing

This module provides two geometric-topological building blocks used in the inductive proof of
compact semialgebraic triangulation for complement Lefschetz:

## Main declarations

* `exists_extend_intrinsicFrontier_homeomorph`: every self-homeomorphism of the intrinsic frontier
  of a compact convex set `C` (with a chosen intrinsic interior point) extends to a
  self-homeomorphism of `C` preserving its intrinsic interior, by radial coning via
  `TauCeti.convexClosedBallHomeomorph`.
* `exists_homeomorph_of_cellData`: cellwise homeomorphisms between a finite family of compact
  convex cells `P i` and closed sets `Q i` (with open-cell pieces `Qo i`), matching their face
  posets, glue by induction on cell dimension into a global homeomorphism
  `(⋃ i, P i) ≃ₜ (⋃ i, Q i)` preserving every closed and open cell.
-/

public section

noncomputable section

open Set Filter Topology Metric TauCeti

namespace AlgebraicGeometry.ConvexCellGluing

/-! ### Radial coning extension on compact convex sets -/

section RadialConing

private def radialConeFun {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : sphere (0 : V) 1 → sphere (0 : V) 1) (v : closedBall (0 : V) 1) : closedBall (0 : V) 1 :=
  @dite _ ((v : V) = 0) (Classical.propDecidable _)
    (fun _ ↦ ⟨0, mem_closedBall_self zero_le_one⟩)
    (fun h ↦
      let u : sphere (0 : V) 1 :=
        ⟨‖(v : V)‖⁻¹ • (v : V), by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
      ⟨‖(v : V)‖ • (g u : V), by
        rw [mem_closedBall_zero_iff, norm_smul, norm_norm, mem_sphere_zero_iff_norm.mp (g u).2,
          mul_one]
        exact mem_closedBall_zero_iff.mp v.2⟩)

private lemma norm_radialConeFun {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : sphere (0 : V) 1 → sphere (0 : V) 1) (v : closedBall (0 : V) 1) :
    ‖(radialConeFun g v : V)‖ = ‖(v : V)‖ := by
  dsimp only [radialConeFun]
  split_ifs with h
  · simp [h]
  · simp [norm_smul, mem_sphere_zero_iff_norm.mp (g _).2]

private lemma radialConeFun_eq_zero_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : sphere (0 : V) 1 → sphere (0 : V) 1) (v : closedBall (0 : V) 1) :
    (radialConeFun g v : V) = 0 ↔ (v : V) = 0 := by
  rw [← norm_eq_zero, norm_radialConeFun, norm_eq_zero]

private lemma radialConeFun_of_norm_eq_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : sphere (0 : V) 1 → sphere (0 : V) 1) (v : closedBall (0 : V) 1) (hv : ‖(v : V)‖ = 1) :
    (radialConeFun g v : V) = (g ⟨v.1, mem_sphere_zero_iff_norm.mpr hv⟩ : V) := by
  have hne : (v : V) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv
    exact zero_ne_one hv
  simp [radialConeFun, hne, hv]

private lemma radialConeFun_of_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : sphere (0 : V) 1 → sphere (0 : V) 1) (v : closedBall (0 : V) 1) (hv : (v : V) ≠ 0) :
    (radialConeFun g v : V) =
      ‖(v : V)‖ • (g ⟨‖(v : V)‖⁻¹ • (v : V), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩ : V) := by
  simp [radialConeFun, hv]

private lemma radialConeFun_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g₁ g₂ : sphere (0 : V) 1 → sphere (0 : V) 1) (v : closedBall (0 : V) 1) :
    radialConeFun g₁ (radialConeFun g₂ v) = radialConeFun (g₁ ∘ g₂) v := by
  apply Subtype.ext
  by_cases hv : (v : V) = 0
  · have h2 : (radialConeFun g₂ v : V) = 0 := (radialConeFun_eq_zero_iff g₂ v).mpr hv
    have h1 : (radialConeFun g₁ (radialConeFun g₂ v) : V) = 0 :=
      (radialConeFun_eq_zero_iff g₁ _).mpr h2
    have h3 : (radialConeFun (g₁ ∘ g₂) v : V) = 0 := (radialConeFun_eq_zero_iff _ v).mpr hv
    rw [h1, h3]
  · have h2 : (radialConeFun g₂ v : V) ≠ 0 := mt (radialConeFun_eq_zero_iff g₂ v).mp hv
    have hn : ‖(radialConeFun g₂ v : V)‖ = ‖(v : V)‖ := norm_radialConeFun g₂ v
    have hnpos : ‖(v : V)‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [radialConeFun_of_ne_zero g₁ _ h2, radialConeFun_of_ne_zero (g₁ ∘ g₂) v hv]
    simp only [hn, Function.comp_apply]
    congr 1
    refine congrArg (fun u : sphere (0 : V) 1 ↦ (g₁ u : V)) (Subtype.ext ?_)
    change ‖(v : V)‖⁻¹ • (radialConeFun g₂ v : V) =
      (g₂ ⟨‖(v : V)‖⁻¹ • (v : V), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnpos])⟩ : V)
    rw [radialConeFun_of_ne_zero g₂ v hv, smul_smul]
    simp [inv_mul_cancel₀ hnpos]

private lemma radialConeFun_id {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : closedBall (0 : V) 1) : radialConeFun id v = v := by
  apply Subtype.ext
  by_cases hv : (v : V) = 0
  · simp [radialConeFun, hv]
  · have hnpos : ‖(v : V)‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    simp only [radialConeFun, hv, ↓reduceDIte, id_eq]
    rw [smul_smul, mul_inv_cancel₀ hnpos, one_smul]

private lemma continuous_radialConeFun {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : sphere (0 : V) 1 → sphere (0 : V) 1} (hg : Continuous g) :
    Continuous (radialConeFun g) := by
  refine continuous_iff_continuousAt.mpr fun v ↦ ?_
  by_cases hv : (v : V) = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun w hw ↦ ?_⟩
    change dist (radialConeFun g w : V) (radialConeFun g v : V) < ε
    have hv0 : (radialConeFun g v : V) = 0 := (radialConeFun_eq_zero_iff g v).mpr hv
    rw [hv0, dist_zero_right, norm_radialConeFun]
    simpa [Subtype.dist_eq, hv, dist_zero_right] using hw
  · have hopen : IsOpen {w : closedBall (0 : V) 1 | (w : V) ≠ 0} :=
      isOpen_ne.preimage continuous_subtype_val
    have hnorm_ne : ∀ w : {w : closedBall (0 : V) 1 | (w : V) ≠ 0}, ‖(w.1 : V)‖ ≠ 0 :=
      fun w ↦ norm_ne_zero_iff.mpr w.2
    let φ : {w : closedBall (0 : V) 1 | (w : V) ≠ 0} → sphere (0 : V) 1 := fun w ↦
      ⟨‖(w.1 : V)‖⁻¹ • (w.1 : V), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (hnorm_ne w)]⟩
    have hφ : Continuous φ :=
      (((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀ hnorm_ne).smul
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have hcontOn : ContinuousOn (fun w : closedBall (0 : V) 1 ↦ (radialConeFun g w : V))
        {w | (w : V) ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hψ : Continuous fun w : {w : closedBall (0 : V) 1 | (w : V) ≠ 0} ↦
          ‖(w.1 : V)‖ • (g (φ w) : V) :=
        (continuous_subtype_val.comp continuous_subtype_val).norm.smul
          (continuous_subtype_val.comp (hg.comp hφ))
      refine hψ.congr fun w ↦ ?_
      have hw : (w.1 : V) ≠ 0 := w.2
      change ‖(w.1 : V)‖ • (g (φ w) : V) = (radialConeFun g w.1 : V)
      simp [radialConeFun, hw, φ]
    exact tendsto_subtype_rng.mpr (hcontOn.continuousAt (hopen.mem_nhds hv))

/-- Radial coning extension of a self-homeomorphism of the unit sphere to the closed unit ball. -/
private def radialConeClosedBall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : sphere (0 : V) 1 ≃ₜ sphere (0 : V) 1) :
    closedBall (0 : V) 1 ≃ₜ closedBall (0 : V) 1 where
  toFun := radialConeFun g
  invFun := radialConeFun g.symm
  left_inv v := by
    rw [radialConeFun_comp]
    have h : (g.symm ∘ g : sphere (0 : V) 1 → sphere (0 : V) 1) = id := funext g.symm_apply_apply
    rw [h, radialConeFun_id]
  right_inv v := by
    rw [radialConeFun_comp]
    have h : (g ∘ g.symm : sphere (0 : V) 1 → sphere (0 : V) 1) = id := funext g.apply_symm_apply
    rw [h, radialConeFun_id]
  continuous_toFun := continuous_radialConeFun g.continuous
  continuous_invFun := continuous_radialConeFun g.symm.continuous

/-- Every self-homeomorphism of the intrinsic frontier of a compact convex set `C` (with a given
intrinsic interior point `c`) extends to a self-homeomorphism of `C` preserving its intrinsic
interior. -/
theorem exists_extend_intrinsicFrontier_homeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (hCv : Convex ℝ C) {c : E} (hc : c ∈ intrinsicInterior ℝ C)
    (h : intrinsicFrontier ℝ C ≃ₜ intrinsicFrontier ℝ C) :
    ∃ e : C ≃ₜ C,
      (∀ x : intrinsicFrontier ℝ C,
        (e ⟨x.1, intrinsicFrontier_subset hC.isClosed x.2⟩ : E) = (h x : E)) ∧
      (∀ x : C, (x : E) ∈ intrinsicInterior ℝ C ↔ (e x : E) ∈ intrinsicInterior ℝ C) := by
  let ψ := convexClosedBallHomeomorph hCv hC.isClosed hC.isBounded hc
  let V := (affineSpan ℝ C).direction
  have hfr_iff : ∀ v : closedBall (0 : V) 1,
      (ψ v : E) ∈ intrinsicFrontier ℝ C ↔ ‖(v : V)‖ = 1 :=
    coe_convexClosedBallHomeomorph_mem_intrinsicFrontier_iff hCv hC.isClosed hC.isBounded hc
  have hψS_inv : ∀ x : intrinsicFrontier ℝ C,
      (ψ.symm ⟨x.1, intrinsicFrontier_subset hC.isClosed x.2⟩ : V) ∈ sphere (0 : V) 1 := by
    intro x
    rw [mem_sphere_zero_iff_norm, ← hfr_iff]
    simp
  let ψS : sphere (0 : V) 1 ≃ₜ intrinsicFrontier ℝ C :=
    { toFun := fun u ↦ ⟨(ψ ⟨u.1, sphere_subset_closedBall u.2⟩ : E),
        (hfr_iff ⟨u.1, sphere_subset_closedBall u.2⟩).mpr (mem_sphere_zero_iff_norm.mp u.2)⟩
      invFun := fun x ↦ ⟨(ψ.symm ⟨x.1, intrinsicFrontier_subset hC.isClosed x.2⟩ : V), hψS_inv x⟩
      left_inv := fun u ↦ Subtype.ext <| by
        change (ψ.symm (ψ ⟨u.1, sphere_subset_closedBall u.2⟩) : V) = u.1
        exact congrArg Subtype.val (ψ.symm_apply_apply ⟨u.1, sphere_subset_closedBall u.2⟩)
      right_inv := fun x ↦ Subtype.ext <| by
        change (ψ (ψ.symm ⟨x.1, intrinsicFrontier_subset hC.isClosed x.2⟩) : E) = x.1
        exact congrArg Subtype.val
          (ψ.apply_symm_apply ⟨x.1, intrinsicFrontier_subset hC.isClosed x.2⟩)
      continuous_toFun :=
        (continuous_subtype_val.comp (ψ.continuous.comp
          (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp (ψ.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _))).subtype_mk hψS_inv }
  let g : sphere (0 : V) 1 ≃ₜ sphere (0 : V) 1 := (ψS.trans h).trans ψS.symm
  let e : C ≃ₜ C := (ψ.symm.trans (radialConeClosedBall g)).trans ψ
  have he_fr : ∀ x : intrinsicFrontier ℝ C,
      (e ⟨x.1, intrinsicFrontier_subset hC.isClosed x.2⟩ : E) = (h x : E) := by
    intro x
    let v : closedBall (0 : V) 1 := ψ.symm ⟨x.1, intrinsicFrontier_subset hC.isClosed x.2⟩
    have hv : ‖(v : V)‖ = 1 := by
      rw [← hfr_iff v]
      simp [v]
    have h1 : (radialConeClosedBall g v : V) = (g ⟨v.1, mem_sphere_zero_iff_norm.mpr hv⟩ : V) :=
      radialConeFun_of_norm_eq_one g v hv
    have h2 : (ψS ⟨v.1, mem_sphere_zero_iff_norm.mpr hv⟩ : E) = x.1 := by
      change (ψ v : E) = x.1
      simp [v]
    have h3 : (⟨v.1, mem_sphere_zero_iff_norm.mpr hv⟩ : sphere (0 : V) 1) = ψS.symm x :=
      ψS.injective (by rw [ψS.apply_symm_apply]; exact Subtype.ext h2)
    have h4 : (radialConeClosedBall g v : closedBall (0 : V) 1) =
        ⟨(ψS.symm (h x) : V), sphere_subset_closedBall (ψS.symm (h x)).2⟩ := by
      apply Subtype.ext
      rw [h1, h3]
      simp [g]
    change (ψ (radialConeClosedBall g v) : E) = (h x : E)
    rw [h4]
    exact congrArg Subtype.val (ψS.apply_symm_apply (h x))
  refine ⟨e, he_fr, fun x ↦ ?_⟩
  have hmem_int : ∀ y : C,
      (y : E) ∈ intrinsicInterior ℝ C ↔ ‖(ψ.symm y : V)‖ ≠ 1 := by
    intro y
    have hfr' : (y : E) ∈ intrinsicFrontier ℝ C ↔ ‖(ψ.symm y : V)‖ = 1 := by
      simpa using hfr_iff (ψ.symm y)
    rw [← hC.isClosed.sdiff_intrinsicInterior] at hfr'
    simp only [Set.mem_sdiff, y.2, true_and] at hfr'
    exact not_iff_not.mp (hfr'.trans not_not.symm)
  rw [hmem_int x, hmem_int (e x)]
  have hnorm : ‖(ψ.symm (e x) : V)‖ = ‖(ψ.symm x : V)‖ := by
    have : ψ.symm (e x) = radialConeClosedBall g (ψ.symm x) := by
      simp [e]
    rw [this]
    exact norm_radialConeFun g (ψ.symm x)
  rw [hnorm]

end RadialConing

/-! ### Dimension-inductive cell gluing of homeomorphisms -/

section CellGluing

/-- Cellwise homeomorphisms between a finite family of compact convex cells `P i` and a family of
closed sets `Q i` (with open-cell pieces `Qo i`), matching their face posets, glue into a global
homeomorphism `(⋃ i, P i) ≃ₜ (⋃ i, Q i)` sending each `P i` onto `Q i` and `intrinsicInterior (P i)`
onto `Qo i`. -/
theorem exists_homeomorph_of_cellData
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    (P Q Qo : ι → Set E)
    (hPc : ∀ i, IsCompact (P i))
    (hPv : ∀ i, Convex ℝ (P i))
    (hPne : ∀ i, (P i).Nonempty)
    (hQo_sub : ∀ i, Qo i ⊆ Q i)
    (hPdisj : Pairwise fun i j ↦ Disjoint (intrinsicInterior ℝ (P i)) (intrinsicInterior ℝ (P j)))
    (hQdisj : Pairwise fun i j ↦ Disjoint (Qo i) (Qo j))
    (hPcov : ∀ i, ∀ x ∈ P i, ∃ j, x ∈ intrinsicInterior ℝ (P j) ∧ P j ⊆ P i)
    (hQcov : ∀ i, ∀ y ∈ Q i, ∃ j, y ∈ Qo j ∧ P j ⊆ P i ∧ Q j ⊆ Q i)
    (hPQsub : ∀ i j, j ≠ i → P j ⊆ P i → Q j ⊆ Q i \ Qo i)
    (hCell : ∀ i, ∃ e : P i ≃ₜ Q i,
      ∀ x : P i, (x : E) ∈ intrinsicInterior ℝ (P i) ↔ (e x : E) ∈ Qo i) :
    ∃ Ψ : (⋃ i, P i : Set E) ≃ₜ (⋃ i, Q i : Set E),
      (∀ i, Subtype.val '' (Ψ '' {x | (x : E) ∈ P i}) = Q i) ∧
      (∀ i, Subtype.val '' (Ψ '' {x | (x : E) ∈ intrinsicInterior ℝ (P i)}) = Qo i) := by
  classical
  let dim : ι → ℕ := fun i ↦ Module.finrank ℝ (vectorSpan ℝ (P i))
  have hdim_lt : ∀ {i j : ι}, j ≠ i → P j ⊆ P i → dim j < dim i := fun {i j} hne hsub ↦
    finrank_vectorSpan_lt_of_disjoint_intrinsicInterior (hPv j) (hPne j) hsub (hPdisj hne)
  let U : ℕ → Set E := fun d ↦ ⋃ (i : ι) (_ : dim i < d), P i
  let V : ℕ → Set E := fun d ↦ ⋃ (i : ι) (_ : dim i < d), Q i
  have hInd : ∀ d : ℕ, ∃ Ψ : U d ≃ₜ V d,
      ∀ i, dim i < d →
        (∀ x : U d, (x : E) ∈ P i ↔ (Ψ x : E) ∈ Q i) ∧
        (∀ x : U d, (x : E) ∈ intrinsicInterior ℝ (P i) ↔ (Ψ x : E) ∈ Qo i) := by
    intro d
    induction d with
    | zero =>
      have hU0 : U 0 = ∅ := by simp [U]
      have hV0 : V 0 = ∅ := by simp [V]
      refine ⟨{
        toFun := fun x ↦ False.elim (by simpa [hU0] using x.2)
        invFun := fun y ↦ False.elim (by simpa [hV0] using y.2)
        left_inv := fun x ↦ False.elim (by simpa [hU0] using x.2)
        right_inv := fun y ↦ False.elim (by simpa [hV0] using y.2)
        continuous_toFun := continuous_iff_continuousAt.mpr fun x ↦
          False.elim (by simpa [hU0] using x.2)
        continuous_invFun := continuous_iff_continuousAt.mpr fun y ↦
          False.elim (by simpa [hV0] using y.2) }, fun i hi ↦ by omega⟩
    | succ d ih =>
      obtain ⟨Ψd, hΨd⟩ := ih
      have hExt : ∀ i : ι, dim i = d →
          ∃ Ψi : P i ≃ₜ Q i,
            (∀ x : P i, (x : E) ∈ intrinsicInterior ℝ (P i) ↔ (Ψi x : E) ∈ Qo i) ∧
            (∀ (x : P i) (hx : (x : E) ∈ U d), (Ψi x : E) = (Ψd ⟨x.1, hx⟩ : E)) := by
        intro i hdi
        obtain ⟨ei, hei⟩ := hCell i
        have hfr_sub_U : intrinsicFrontier ℝ (P i) ⊆ U d := by
          intro x hx
          have hxP : x ∈ P i := intrinsicFrontier_subset (hPc i).isClosed hx
          have hxnot : x ∉ intrinsicInterior ℝ (P i) := by
            rw [← (hPc i).isClosed.sdiff_intrinsicInterior] at hx
            exact hx.2
          obtain ⟨j, hjint, hjP⟩ := hPcov i x hxP
          have hji : j ≠ i := fun h ↦ hxnot (h ▸ hjint)
          exact mem_iUnion₂.mpr ⟨j, hdi ▸ hdim_lt hji hjP, intrinsicInterior_subset hjint⟩
        have hP_inter_U : P i ∩ U d = intrinsicFrontier ℝ (P i) := by
          refine Subset.antisymm ?_
            (subset_inter (intrinsicFrontier_subset (hPc i).isClosed) hfr_sub_U)
          rintro x ⟨hxP, hxU⟩
          rw [← (hPc i).isClosed.sdiff_intrinsicInterior]
          refine ⟨hxP, fun hxint ↦ ?_⟩
          obtain ⟨k, hkd, hxk⟩ := mem_iUnion₂.mp hxU
          obtain ⟨j, hjint, hjPk⟩ := hPcov k x hxk
          have hji : j = i := by
            by_contra hne
            exact Set.disjoint_left.mp (hPdisj hne) hjint hxint
          subst hji
          have hle : dim j ≤ dim k := by
            by_cases hjk : j = k
            · subst hjk; exact le_rfl
            · exact (hdim_lt hjk hjPk).le
          omega
        have hΨd_fr_maps : ∀ x : intrinsicFrontier ℝ (P i),
            (Ψd ⟨x.1, hfr_sub_U x.2⟩ : E) ∈ Q i \ Qo i := by
          intro x
          have hxP : x.1 ∈ P i := intrinsicFrontier_subset (hPc i).isClosed x.2
          have hxnot : x.1 ∉ intrinsicInterior ℝ (P i) := by
            have hx2 : (x : E) ∈ P i \ intrinsicInterior ℝ (P i) := by
              rw [(hPc i).isClosed.sdiff_intrinsicInterior]
              exact x.2
            exact hx2.2
          obtain ⟨j, hjint, hjP⟩ := hPcov i x.1 hxP
          have hji : j ≠ i := fun h ↦ hxnot (h ▸ hjint)
          have hjd : dim j < d := hdi ▸ hdim_lt hji hjP
          have hyQ : (Ψd ⟨x.1, hfr_sub_U x.2⟩ : E) ∈ Q j :=
            ((hΨd j hjd).1 ⟨x.1, hfr_sub_U x.2⟩).mp (intrinsicInterior_subset hjint)
          exact hPQsub i j hji hjP hyQ
        have hQfr_sub_V : Q i \ Qo i ⊆ V d := by
          rintro y ⟨hyQ, hynot⟩
          obtain ⟨j, hjQo, hjP, _⟩ := hQcov i y hyQ
          have hji : j ≠ i := fun h ↦ hynot (h ▸ hjQo)
          exact mem_iUnion₂.mpr ⟨j, hdi ▸ hdim_lt hji hjP, hQo_sub j hjQo⟩
        have hΨd_symm_fr_maps : ∀ y : (Q i \ Qo i : Set E),
            (Ψd.symm ⟨y.1, hQfr_sub_V y.2⟩ : E) ∈ intrinsicFrontier ℝ (P i) := by
          intro y
          obtain ⟨j, hjQo, hjP, _⟩ := hQcov i y.1 y.2.1
          have hji : j ≠ i := fun h ↦ y.2.2 (h ▸ hjQo)
          have hjd : dim j < d := hdi ▸ hdim_lt hji hjP
          have hxP : (Ψd.symm ⟨y.1, hQfr_sub_V y.2⟩ : E) ∈ P j :=
            ((hΨd j hjd).1 (Ψd.symm ⟨y.1, hQfr_sub_V y.2⟩)).mpr
              (by simpa using hQo_sub j hjQo)
          have hxU : (Ψd.symm ⟨y.1, hQfr_sub_V y.2⟩ : E) ∈ U d :=
            (Ψd.symm ⟨y.1, hQfr_sub_V y.2⟩).2
          rw [← hP_inter_U]
          exact ⟨hjP hxP, hxU⟩
        let Ψd_fr : intrinsicFrontier ℝ (P i) ≃ₜ (Q i \ Qo i : Set E) :=
          { toFun := fun x ↦ ⟨(Ψd ⟨x.1, hfr_sub_U x.2⟩ : E), hΨd_fr_maps x⟩
            invFun := fun y ↦ ⟨(Ψd.symm ⟨y.1, hQfr_sub_V y.2⟩ : E), hΨd_symm_fr_maps y⟩
            left_inv := fun x ↦ Subtype.ext <| by simp
            right_inv := fun y ↦ Subtype.ext <| by simp
            continuous_toFun := (continuous_subtype_val.comp (Ψd.continuous.comp
              (continuous_subtype_val.subtype_mk _))).subtype_mk _
            continuous_invFun := (continuous_subtype_val.comp (Ψd.symm.continuous.comp
              (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
        have hei_fr : ∀ x : P i, (x : E) ∈ intrinsicFrontier ℝ (P i) ↔ (ei x : E) ∈ Q i \ Qo i := by
          intro x
          rw [← (hPc i).isClosed.sdiff_intrinsicInterior]
          simp only [Set.mem_sdiff, x.2, (ei x).2, true_and]
          exact not_iff_not.mpr (hei x)
        let ei_fr : intrinsicFrontier ℝ (P i) ≃ₜ (Q i \ Qo i : Set E) :=
          { toFun := fun x ↦ ⟨(ei ⟨x.1, intrinsicFrontier_subset (hPc i).isClosed x.2⟩ : E),
              (hei_fr ⟨x.1, intrinsicFrontier_subset (hPc i).isClosed x.2⟩).mp x.2⟩
            invFun := fun y ↦ ⟨(ei.symm ⟨y.1, y.2.1⟩ : E), by
              rw [hei_fr]
              simp⟩
            left_inv := fun x ↦ Subtype.ext <| by simp
            right_inv := fun y ↦ Subtype.ext <| by simp
            continuous_toFun := (continuous_subtype_val.comp (ei.continuous.comp
              (continuous_subtype_val.subtype_mk _))).subtype_mk _
            continuous_invFun := (continuous_subtype_val.comp (ei.symm.continuous.comp
              (continuous_subtype_val.subtype_mk fun y ↦ y.2.1))).subtype_mk
              fun y ↦ (hei_fr (ei.symm ⟨y.1, y.2.1⟩)).mpr (by simp) }
        obtain ⟨c, hc⟩ := (hPne i).intrinsicInterior (hPv i)
        obtain ⟨hi_ext, hi_fr, hi_int⟩ :=
          exists_extend_intrinsicFrontier_homeomorph (hPc i) (hPv i) hc (Ψd_fr.trans ei_fr.symm)
        refine ⟨hi_ext.trans ei, fun x ↦ ?_, fun x hxU ↦ ?_⟩
        · exact (hi_int x).trans (hei (hi_ext x))
        · have hxfr : (x : E) ∈ intrinsicFrontier ℝ (P i) := hP_inter_U ▸ ⟨x.2, hxU⟩
          have h1 : (hi_ext x : E) = ((Ψd_fr.trans ei_fr.symm) ⟨x.1, hxfr⟩ : E) := hi_fr ⟨x.1, hxfr⟩
          have h2 : hi_ext x = ei.symm ⟨(Ψd ⟨x.1, hxU⟩ : E), (hΨd_fr_maps ⟨x.1, hxfr⟩).1⟩ :=
            Subtype.ext h1
          change (ei (hi_ext x) : E) = (Ψd ⟨x.1, hxU⟩ : E)
          rw [h2]
          exact congrArg Subtype.val
            (ei.apply_symm_apply ⟨(Ψd ⟨x.1, hxU⟩ : E), (hΨd_fr_maps ⟨x.1, hxfr⟩).1⟩)
      let D := {i : ι // dim i = d}
      choose ΨD hΨD_int hΨD_agree using fun j : D ↦ hExt j.1 j.2
      have hU_eq : U (d + 1) = U d ∪ ⋃ j : D, P j.1 := by
        ext x
        simp only [U, D, mem_union, mem_iUnion, Subtype.exists]
        constructor
        · rintro ⟨i, hi, hxi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact Or.inl ⟨i, hlt, hxi⟩
          · exact Or.inr ⟨i, heq, hxi⟩
        · rintro (⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩)
          · exact ⟨i, Nat.lt_succ_of_lt hi, hxi⟩
          · exact ⟨i, by omega, hxi⟩
      have hV_eq : V (d + 1) = V d ∪ ⋃ j : D, Q j.1 := by
        ext y
        simp only [V, D, mem_union, mem_iUnion, Subtype.exists]
        constructor
        · rintro ⟨i, hi, hyi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact Or.inl ⟨i, hlt, hyi⟩
          · exact Or.inr ⟨i, heq, hyi⟩
        · rintro (⟨i, hi, hyi⟩ | ⟨i, hi, hyi⟩)
          · exact ⟨i, Nat.lt_succ_of_lt hi, hyi⟩
          · exact ⟨i, by omega, hyi⟩
      have hDD_inter : ∀ j k : D, j ≠ k → P j.1 ∩ P k.1 ⊆ U d := by
        intro j k hjk x ⟨hxj, hxk⟩
        obtain ⟨m, hmint, hmPj⟩ := hPcov j.1 x hxj
        obtain ⟨m', hm'int, hm'Pk⟩ := hPcov k.1 x hxk
        have hmm' : m = m' := by
          by_contra hne
          exact Set.disjoint_left.mp (hPdisj hne) hmint hm'int
        subst hmm'
        have hmj : m ≠ j.1 := by
          intro h
          subst h
          have hjk' : j.1 ≠ k.1 := fun h' ↦ hjk (Subtype.ext h')
          have := hdim_lt hjk' hm'Pk
          omega
        exact mem_iUnion₂.mpr ⟨m, j.2 ▸ hdim_lt hmj hmPj, intrinsicInterior_subset hmint⟩
      let F : E → E := fun x ↦
        if hxU : x ∈ U d then (Ψd ⟨x, hxU⟩ : E)
        else if hxD : ∃ j : D, x ∈ P j.1 then (ΨD hxD.choose ⟨x, hxD.choose_spec⟩ : E)
        else x
      have hF_Ud : ∀ x (hx : x ∈ U d), F x = (Ψd ⟨x, hx⟩ : E) := fun x hx ↦ by
        simp [F, hx]
      have hF_Pj : ∀ (j : D) (x : E) (hx : x ∈ P j.1), F x = (ΨD j ⟨x, hx⟩ : E) := by
        intro j x hx
        by_cases hxU : x ∈ U d
        · rw [hF_Ud x hxU, hΨD_agree j ⟨x, hx⟩ hxU]
        · have hex : ∃ k : D, x ∈ P k.1 := ⟨j, hx⟩
          simp only [F, hxU, ↓reduceDIte, hex]
          have hkeq : hex.choose = j := by
            by_contra hne
            exact hxU (hDD_inter hex.choose j hne ⟨hex.choose_spec, hx⟩)
          subst hkeq
          rfl
      have hF_maps : ∀ x ∈ U (d + 1), F x ∈ V (d + 1) := by
        intro x hx
        rw [hU_eq] at hx
        rw [hV_eq]
        rcases hx with hxU | hxD
        · rw [hF_Ud x hxU]
          exact Or.inl (Ψd ⟨x, hxU⟩).2
        · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxD
          rw [hF_Pj j x hxj]
          exact Or.inr (mem_iUnion.mpr ⟨j, (ΨD j ⟨x, hxj⟩).2⟩)
      have hF_cont : ContinuousOn F (U (d + 1)) := by
        have hUd_closed : IsClosed (U d) :=
          isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun _ ↦ (hPc i).isClosed
        have hF_cont_Ud : ContinuousOn F (U d) := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact (continuous_subtype_val.comp Ψd.continuous).congr fun x ↦ (hF_Ud x.1 x.2).symm
        have hF_cont_D : ContinuousOn F (⋃ j : D, P j.1) := by
          refine (locallyFinite_of_finite (fun j : D ↦ P j.1)).continuousOn_iUnion
            (fun j ↦ (hPc j.1).isClosed) fun j ↦ ?_
          rw [continuousOn_iff_continuous_domRestrict]
          exact (continuous_subtype_val.comp (ΨD j).continuous).congr fun x ↦
            (hF_Pj j x.1 x.2).symm
        have hD_closed : IsClosed (⋃ j : D, P j.1) :=
          isClosed_iUnion_of_finite fun j ↦ (hPc j.1).isClosed
        rw [hU_eq]
        exact hF_cont_Ud.union_of_isClosed hF_cont_D hUd_closed hD_closed
      have hF_int_maps : ∀ i, dim i < d + 1 → ∀ x ∈ intrinsicInterior ℝ (P i), F x ∈ Qo i := by
        intro i hi x hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hxU : x ∈ U d := mem_iUnion₂.mpr ⟨i, hlt, intrinsicInterior_subset hx⟩
          rw [hF_Ud x hxU]
          exact ((hΨd i hlt).2 ⟨x, hxU⟩).mp hx
        · let j : D := ⟨i, heq⟩
          rw [hF_Pj j x (intrinsicInterior_subset hx)]
          exact (hΨD_int j ⟨x, intrinsicInterior_subset hx⟩).mp hx
      have hF_inj : InjOn F (U (d + 1)) := by
        intro x₁ hx₁ x₂ hx₂ hFx
        obtain ⟨i₁, hi₁, hx₁P⟩ := mem_iUnion₂.mp hx₁
        obtain ⟨j₁, hx₁int, hj₁P⟩ := hPcov i₁ x₁ hx₁P
        have hj₁d : dim j₁ < d + 1 := by
          by_cases h : j₁ = i₁
          · subst h; exact hi₁
          · exact (hdim_lt h hj₁P).trans hi₁
        obtain ⟨i₂, hi₂, hx₂P⟩ := mem_iUnion₂.mp hx₂
        obtain ⟨j₂, hx₂int, hj₂P⟩ := hPcov i₂ x₂ hx₂P
        have hj₂d : dim j₂ < d + 1 := by
          by_cases h : j₂ = i₂
          · subst h; exact hi₂
          · exact (hdim_lt h hj₂P).trans hi₂
        have hy₁ : F x₁ ∈ Qo j₁ := hF_int_maps j₁ hj₁d x₁ hx₁int
        have hy₂ : F x₂ ∈ Qo j₂ := hF_int_maps j₂ hj₂d x₂ hx₂int
        have hj_eq : j₁ = j₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hQdisj hne) hy₁ (hFx ▸ hy₂)
        subst hj_eq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁d with hlt | heq
        · have h1U : x₁ ∈ U d := mem_iUnion₂.mpr ⟨j₁, hlt, intrinsicInterior_subset hx₁int⟩
          have h2U : x₂ ∈ U d := mem_iUnion₂.mpr ⟨j₁, hlt, intrinsicInterior_subset hx₂int⟩
          rw [hF_Ud x₁ h1U, hF_Ud x₂ h2U] at hFx
          exact congrArg Subtype.val (Ψd.injective (Subtype.ext hFx))
        · let j : D := ⟨j₁, heq⟩
          have h1P : x₁ ∈ P j.1 := intrinsicInterior_subset hx₁int
          have h2P : x₂ ∈ P j.1 := intrinsicInterior_subset hx₂int
          rw [hF_Pj j x₁ h1P, hF_Pj j x₂ h2P] at hFx
          exact congrArg Subtype.val ((ΨD j).injective (Subtype.ext hFx))
      have hF_surj : SurjOn F (U (d + 1)) (V (d + 1)) := by
        intro y hy
        rw [hV_eq] at hy
        rcases hy with hyV | hyD
        · let x := Ψd.symm ⟨y, hyV⟩
          refine ⟨x.1, hU_eq ▸ Or.inl x.2, ?_⟩
          rw [hF_Ud x.1 x.2]
          exact congrArg Subtype.val (Ψd.apply_symm_apply ⟨y, hyV⟩)
        · obtain ⟨j, hyj⟩ := mem_iUnion.mp hyD
          let x := (ΨD j).symm ⟨y, hyj⟩
          refine ⟨x.1, hU_eq ▸ Or.inr (mem_iUnion.mpr ⟨j, x.2⟩), ?_⟩
          rw [hF_Pj j x.1 x.2]
          exact congrArg Subtype.val ((ΨD j).apply_symm_apply ⟨y, hyj⟩)
      let f : U (d + 1) → V (d + 1) := fun x ↦ ⟨F x.1, hF_maps x.1 x.2⟩
      have hf_cont : Continuous f :=
        (continuousOn_iff_continuous_domRestrict.mp hF_cont).subtype_mk _
      have hf_bij : Function.Bijective f := by
        refine ⟨fun x₁ x₂ h ↦ Subtype.ext (hF_inj x₁.2 x₂.2 (congrArg Subtype.val h)),
          fun y ↦ ?_⟩
        obtain ⟨x, hxU, hFx⟩ := hF_surj y.2
        exact ⟨⟨x, hxU⟩, Subtype.ext hFx⟩
      have hU_compact : CompactSpace (U (d + 1)) := by
        rw [← isCompact_iff_compactSpace]
        exact isCompact_iUnion fun i ↦ isCompact_iUnion fun _ ↦ hPc i
      let Ψ' : U (d + 1) ≃ₜ V (d + 1) :=
        hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
      have hΨ'_val : ∀ x : U (d + 1), (Ψ' x : E) = F x.1 := fun _ ↦ rfl
      refine ⟨Ψ', fun i hi ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
      · rw [hΨ'_val]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · constructor
          · intro hxP
            have hxU : x.1 ∈ U d := mem_iUnion₂.mpr ⟨i, hlt, hxP⟩
            rw [hF_Ud x.1 hxU]
            exact ((hΨd i hlt).1 ⟨x.1, hxU⟩).mp hxP
          · intro hFxQ
            have hFxV : F x.1 ∈ V d := mem_iUnion₂.mpr ⟨i, hlt, hFxQ⟩
            let x₀ := Ψd.symm ⟨F x.1, hFxV⟩
            have hx₀_eq : F x₀.1 = F x.1 := by
              rw [hF_Ud x₀.1 x₀.2]
              exact congrArg Subtype.val (Ψd.apply_symm_apply ⟨F x.1, hFxV⟩)
            have hxx₀ : x₀.1 = x.1 := hF_inj (hU_eq ▸ Or.inl x₀.2) x.2 hx₀_eq
            rw [← hxx₀]
            exact ((hΨd i hlt).1 x₀).mpr (by
              have : (Ψd x₀ : E) = F x.1 := by simp [x₀]
              rwa [this])
        · let j : D := ⟨i, heq⟩
          constructor
          · intro hxP
            rw [hF_Pj j x.1 hxP]
            exact (ΨD j ⟨x.1, hxP⟩).2
          · intro hFxQ
            let x₀ := (ΨD j).symm ⟨F x.1, hFxQ⟩
            have hx₀_eq : F x₀.1 = F x.1 := by
              rw [hF_Pj j x₀.1 x₀.2]
              exact congrArg Subtype.val ((ΨD j).apply_symm_apply ⟨F x.1, hFxQ⟩)
            have hxx₀ : x₀.1 = x.1 :=
              hF_inj (hU_eq ▸ Or.inr (mem_iUnion.mpr ⟨j, x₀.2⟩)) x.2 hx₀_eq
            rw [← hxx₀]
            exact x₀.2
      · rw [hΨ'_val]
        constructor
        · exact hF_int_maps i hi x.1
        · intro hFxQo
          obtain ⟨k, hkd, hxkP⟩ := mem_iUnion₂.mp x.2
          obtain ⟨j, hxjint, hjPk⟩ := hPcov k x.1 hxkP
          have hjd : dim j < d + 1 := by
            by_cases h : j = k
            · subst h; exact hkd
            · exact (hdim_lt h hjPk).trans hkd
          have hFxQoj : F x.1 ∈ Qo j := hF_int_maps j hjd x.1 hxjint
          have hji : j = i := by
            by_contra hne
            exact Set.disjoint_left.mp (hQdisj hne) hFxQoj hFxQo
          exact hji ▸ hxjint
  let d₀ := Module.finrank ℝ E + 1
  have hdim_all : ∀ i : ι, dim i < d₀ := fun i ↦
    Nat.lt_succ_of_le (Submodule.finrank_le (vectorSpan ℝ (P i)))
  obtain ⟨Ψ₀, hΨ₀⟩ := hInd d₀
  have hU_all : U d₀ = ⋃ i, P i := by
    ext x; simp [U, hdim_all]
  have hV_all : V d₀ = ⋃ i, Q i := by
    ext y; simp [V, hdim_all]
  let Ψ : (⋃ i, P i : Set E) ≃ₜ (⋃ i, Q i : Set E) :=
    ((Homeomorph.setCongr hU_all.symm).trans Ψ₀).trans (Homeomorph.setCongr hV_all)
  refine ⟨Ψ, fun i ↦ ?_, fun i ↦ ?_⟩
  · ext y
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨x, hxP, rfl⟩, rfl⟩
      exact ((hΨ₀ i (hdim_all i)).1 ⟨x.1, hU_all.symm ▸ x.2⟩).mp hxP
    · intro hyQ
      have hyV : y ∈ ⋃ k, Q k := mem_iUnion.mpr ⟨i, hyQ⟩
      let x := Ψ.symm ⟨y, hyV⟩
      refine ⟨Ψ x, ⟨x, ?_, rfl⟩, congrArg Subtype.val (Ψ.apply_symm_apply ⟨y, hyV⟩)⟩
      exact ((hΨ₀ i (hdim_all i)).1 ⟨x.1, hU_all.symm ▸ x.2⟩).mpr (by
        have h : (Ψ₀ ⟨x.1, hU_all.symm ▸ x.2⟩ : E) = (Ψ x : E) := rfl
        rw [h, congrArg Subtype.val (Ψ.apply_symm_apply ⟨y, hyV⟩)]
        exact hyQ)
  · ext y
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨x, hxint, rfl⟩, rfl⟩
      exact ((hΨ₀ i (hdim_all i)).2 ⟨x.1, hU_all.symm ▸ x.2⟩).mp hxint
    · intro hyQo
      have hyV : y ∈ ⋃ k, Q k := mem_iUnion.mpr ⟨i, hQo_sub i hyQo⟩
      let x := Ψ.symm ⟨y, hyV⟩
      refine ⟨Ψ x, ⟨x, ?_, rfl⟩, congrArg Subtype.val (Ψ.apply_symm_apply ⟨y, hyV⟩)⟩
      exact ((hΨ₀ i (hdim_all i)).2 ⟨x.1, hU_all.symm ▸ x.2⟩).mpr (by
        have h : (Ψ₀ ⟨x.1, hU_all.symm ▸ x.2⟩ : E) = (Ψ x : E) := rfl
        rw [h, congrArg Subtype.val (Ψ.apply_symm_apply ⟨y, hyV⟩)]
        exact hyQo)

end CellGluing

end AlgebraicGeometry.ConvexCellGluing

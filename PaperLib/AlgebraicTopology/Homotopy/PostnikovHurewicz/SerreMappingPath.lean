/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreRelativeCross
public import TauCeti.AlgebraicTopology.Singular.Fibration.FirstPage
public import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
public import TauCeti.Topology.Homotopy.SerreFibration.RelativeCube

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Equiv
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

/-!
# Mapping-Path Replacement and Skew-Product Ball Evaluation for Serre Fibrations

This module provides two foundational tools used to identify the first differential of the
homological Serre spectral sequence of a Serre fibration over a simply connected base:

1. **Mapping-path Hurewicz replacement for Serre fibrations**
   (`isWeakHomotopyEquivalence_mappingPathIncl_fiberMap`,
   `serreSpectralSequenceMappingPathMap`,
   `isIso_serreSpectralSequenceMappingPathMap_hom_f`):
   the constant-path inclusion `E ⟶ MappingPathSpace p.hom` into the Hurewicz mapping-path
   replacement of a Serre fibration `p : E ⟶ B` induces weak homotopy equivalences on every fibre
   and hence an isomorphism on every page `r ≥ 2` of the Serre spectral sequence.
2. **Skew-product evaluation over a punctured ball**
   (`singularHomologyCrossRel_comp_skewMap_ball`):
   for a map of pairs `F = (ψ ∘ fst, τ) : (W × Y₁, U × Y₁) ⟶ (B × Y₂, (B \ {0}) × Y₂)` into a
   product with a punctured open ball in a finite-dimensional real normed space `V` of dimension
   `k`, if every slice `τ(w, -) : Y₁ ⟶ Y₂` induces the same morphism `T : H_q(Y₁; R) ⟶ H_q(Y₂; R)`
   on degree-`q` homology, then `H_{k+q}(F)` sends every relative cross product `a × b` to
   `ψ_*(a) × T(b)`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 3.B and 4.2.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter I.7.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
  AlgebraicTopology Opposite Metric Set Topology Topology.RelCWComplex unitInterval
open scoped Simplicial Topology.Homotopy

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

/-! ### Section 1: Mapping-path Hurewicz replacement for Serre fibrations -/

section MappingPathReplacement

variable {E B : TopCat.{u}} {p : E ⟶ B}

/-- The mapping-path replacement fibration `MappingPathSpace p.hom ⟶ B`. -/
abbrev mappingPathProj (p : E ⟶ B) : TopCat.of (TauCeti.MappingPathSpace p.hom) ⟶ B :=
  TopCat.ofHom (TauCeti.MappingPathSpace.endpoint p.hom)

/-- The constant-path inclusion `E ⟶ MappingPathSpace p.hom`. -/
abbrev mappingPathIncl (p : E ⟶ B) : E ⟶ TopCat.of (TauCeti.MappingPathSpace p.hom) :=
  TopCat.ofHom (TauCeti.MappingPathSpace.incl p.hom)

theorem mappingPathProj_apply (p : E ⟶ B) (x : TauCeti.MappingPathSpace p.hom) :
    mappingPathProj p x = x.1.2 1 :=
  TauCeti.MappingPathSpace.endpoint_apply p.hom x

theorem mappingPathProj_comp_mappingPathIncl_apply (p : E ⟶ B) (e : E) :
    mappingPathProj p (mappingPathIncl p e) = p e :=
  ContinuousMap.congr_fun (TauCeti.MappingPathSpace.endpoint_comp_incl p.hom) e

private theorem mappingPathIncl_val (p : E ⟶ B) (e : E) :
    (mappingPathIncl p e).1 = (e, ContinuousMap.const I (p e)) :=
  TauCeti.MappingPathSpace.incl_val p.hom e

/-- The commutative square witnessing `mappingPathIncl p` as a morphism over `𝟙 B`. -/
theorem mappingPathIncl_commSq (p : E ⟶ B) :
    CommSq (mappingPathIncl p) p (mappingPathProj p) (𝟙 B) :=
  ⟨by
    ext e
    exact ContinuousMap.congr_fun (TauCeti.MappingPathSpace.endpoint_comp_incl p.hom) e⟩

theorem mem_serreFibrations_mappingPathProj (p : E ⟶ B) :
    TauCeti.TopCat.serreFibrations (mappingPathProj p) :=
  (TauCeti.MappingPathSpace.isHurewiczFibration_endpoint.{0} p.hom).mem_serreFibrations

private theorem isWeakHomotopyEquivalence_mappingPathIncl (p : E ⟶ B) :
    (mappingPathIncl p).hom.IsWeakHomotopyEquivalence := by
  have heq : (mappingPathIncl p).hom = (TauCeti.MappingPathSpace.homotopyEquiv p.hom).toFun :=
    ContinuousMap.ext fun e ↦ (TauCeti.MappingPathSpace.homotopyEquiv_apply p.hom e).symm
  rw [heq]
  exact (TauCeti.MappingPathSpace.homotopyEquiv p.hom).isWeakHomotopyEquivalence

private def tailParam (s t : I) : I :=
  ⟨(1 - (t : ℝ)) * (s : ℝ) + (t : ℝ),
    ⟨by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2], by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩⟩

private theorem continuous_tailParam : Continuous (Function.uncurry tailParam) :=
  Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)).add
      (continuous_subtype_val.comp continuous_snd)) _

private theorem homotopyGroup_map_topCat_id_apply {N : Type*} {X : TopCat.{u}} {x : X}
    (y : HomotopyGroup N X x) : HomotopyGroup.map (𝟙 X : X ⟶ X).hom rfl y = y :=
  HomotopyGroup.map_id_apply y

/-- **Fibres of a Serre fibration are weakly equivalent to its mapping-path fibres.** For any
Serre fibration `p : E ⟶ B` and point `b : B`, the constant-path inclusion induces a weak homotopy
equivalence `p.fiber b ⟶ (mappingPathProj p).fiber b`. -/
theorem isWeakHomotopyEquivalence_mappingPathIncl_fiberMap
    (hp : TauCeti.TopCat.serreFibrations p) (b : B) :
    ((mappingPathIncl_commSq p).fiberMap b).hom.IsWeakHomotopyEquivalence := by
  set sq := mappingPathIncl_commSq p
  let hp' := mem_serreFibrations_mappingPathProj p
  let hf := isWeakHomotopyEquivalence_mappingPathIncl p
  refine ContinuousMap.isWeakHomotopyEquivalence_iff_joined.2 ⟨?_, ?_, ?_⟩
  · -- Surjectivity on π₀: lift the path γ in `(e₀, γ)` to `E` and shrink the tail.
    rintro ⟨⟨⟨e₀, γ⟩, h0⟩, h1⟩
    have hγ1 : γ 1 = b := by
      simpa [mappingPathProj, TauCeti.MappingPathSpace.endpoint_apply] using h1
    obtain ⟨Γ, hΓ0, hΓp⟩ :=
      TauCeti.TopCat.exists_path_lift_of_mem_serreFibrations hp (⟨γ, h0, hγ1⟩ : Path (p e₀) b)
    have he1 : p (Γ 1) = b := (congrFun hΓp 1).trans hγ1
    let γTail : I → C(I, B) := fun s ↦
      ⟨fun t ↦ γ (tailParam s t),
        γ.continuous.comp (continuous_tailParam.comp (continuous_const.prodMk continuous_id))⟩
    have hγTail : Continuous γTail :=
      ContinuousMap.continuous_of_continuous_uncurry γTail (γ.continuous.comp continuous_tailParam)
    let cFun : I → (mappingPathProj p).fiber ((𝟙 B : B ⟶ B) b) := fun s ↦
      ⟨⟨(Γ s, γTail s), by
          have h0' : tailParam s 0 = s := Subtype.ext (by simp [tailParam])
          simpa [γTail, h0'] using (congrFun hΓp s).symm⟩,
        by
          have h1' : tailParam s 1 = 1 := Subtype.ext (by simp [tailParam])
          simpa [γTail, mappingPathProj, TauCeti.MappingPathSpace.endpoint_apply, h1'] using hγ1⟩
    have hcFun : Continuous cFun :=
      Continuous.subtype_mk
        (Continuous.subtype_mk (Γ.continuous.prodMk hγTail) fun s ↦ (cFun s).1.2)
        fun s ↦ (cFun s).2
    refine ⟨⟨Γ 1, he1⟩, Joined.symm ⟨⟨⟨cFun, hcFun⟩, ?_, ?_⟩⟩⟩
    · apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact hΓ0
      · ext t
        exact congrArg γ (Subtype.ext (by simp [tailParam]))
    · apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact (congrArg Prod.fst (mappingPathIncl_val p (Γ 1))).symm.trans
          (congrArg (fun z : TauCeti.MappingPathSpace p.hom ↦ z.1.1)
            (sq.fiberMap_apply_coe b ⟨Γ 1, he1⟩)).symm
      · ext t
        have h1' : tailParam 1 t = 1 := Subtype.ext (by simp [tailParam])
        have hcoe : ((sq.fiberMap b ⟨Γ 1, he1⟩).1.1.2 t) = p (Γ 1) := by
          have h := congrArg (fun z : TauCeti.MappingPathSpace p.hom ↦ z.1.2 t)
            (sq.fiberMap_apply_coe b ⟨Γ 1, he1⟩)
          exact h.trans (by
            rw [mappingPathIncl_val]
            rfl)
        exact (congrArg γ h1').trans (hγ1.trans (he1.symm.trans hcoe.symm))
  · -- Injectivity on π₀: lift the 2-cube path homotopy via `exists_lift_openBox`.
    intro x₀ x₁ ⟨α⟩
    let H : C(I × (Fin 1 → I), B) :=
      ⟨fun z ↦ (α (z.2 0)).1.1.2 z.1,
        continuous_eval.comp
          (((continuous_subtype_val.comp (continuous_subtype_val.comp α.continuous)).snd.comp
            ((continuous_apply 0).comp continuous_snd)).prodMk continuous_fst)⟩
    let f : C(TauCeti.cylinderExtensionDomain (Cube.boundary (Fin 1)), E) :=
      ⟨fun z ↦ (α (z.1.2 0)).1.1.1,
        (continuous_subtype_val.comp (continuous_subtype_val.comp α.continuous)).fst.comp
          ((continuous_apply 0).comp (continuous_snd.comp continuous_subtype_val))⟩
    have hfH : ∀ z, p (f z) = H z := by
      rintro ⟨⟨t, s⟩, hz⟩
      rcases TauCeti.mem_cylinderExtensionDomain_iff.1 hz with rfl | ⟨i, hi⟩
      · exact (α (s 0)).1.2.symm
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        rcases hi with h0 | h1
        · dsimp only at h0
          have hα0 : α (s 0) = sq.fiberMap b x₀ := by
            rw [h0]
            exact α.source
          have hcoe := sq.fiberMap_apply_coe b x₀
          simp only [f, H, ContinuousMap.coe_mk, hα0, hcoe]
          rw [mappingPathIncl_val]
          rfl
        · dsimp only at h1
          have hα1 : α (s 0) = sq.fiberMap b x₁ := by
            rw [h1]
            exact α.target
          have hcoe := sq.fiberMap_apply_coe b x₁
          simp only [f, H, ContinuousMap.coe_mk, hα1, hcoe]
          rw [mappingPathIncl_val]
          rfl
    obtain ⟨G, hGH, hGf⟩ :=
      TauCeti.TopCat.exists_lift_openBox_of_mem_serreFibrations hp (Fin 1) f H hfH
    refine ⟨⟨⟨fun s ↦ ⟨G (1, fun _ ↦ s),
        (congrFun hGH (1, fun _ ↦ s)).trans
          ((TauCeti.MappingPathSpace.endpoint_apply p.hom (α s).1).symm.trans
            (Set.mem_singleton_iff.1 (α s).2))⟩,
      (G.continuous.comp (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id))).subtype_mk
        _⟩, ?_, ?_⟩⟩
    · apply Subtype.ext
      refine (hGf ⟨_, TauCeti.mem_cylinderExtensionDomain_iff.2 (Or.inr ⟨0, Or.inl rfl⟩)⟩).trans ?_
      change (α 0).1.1.1 = x₀.1
      rw [α.source, sq.fiberMap_apply_coe b x₀]
      exact congrArg Prod.fst (TauCeti.MappingPathSpace.incl_val p.hom x₀.1)
    · apply Subtype.ext
      refine (hGf ⟨_, TauCeti.mem_cylinderExtensionDomain_iff.2 (Or.inr ⟨0, Or.inr rfl⟩)⟩).trans ?_
      change (α 1).1.1.1 = x₁.1
      rw [α.target, sq.fiberMap_apply_coe b x₁]
      exact congrArg Prod.fst (TauCeti.MappingPathSpace.incl_val p.hom x₁.1)
  · -- Bijectivity on π_{n+1}: five lemma on the exact homotopy sequences of `p` and `p'`.
    intro n e
    let b' : B := (𝟙 B : B ⟶ B) b
    have hfe : (sq.fiberMap b e).1 = mappingPathIncl p e.1 := sq.fiberMap_apply_coe b e
    have hbij : ∀ (N : Type) [Finite N],
        Function.Bijective (HomotopyGroup.map (N := N) (mappingPathIncl p).hom hfe.symm) := by
      intro N _
      have h := hf.map_bijective N e.1
      revert h
      generalize (sq.fiberMap b e).1 = y at hfe ⊢
      subst hfe
      exact id
    refine (HomotopyGroup.bijective_map_iff_of_equiv (sq.fiberMap b).hom rfl
      (finSuccEquiv n).symm).1 ⟨?_, ?_⟩
    · refine (injective_iff_map_eq_one
        (HomotopyGroup.mapHom (N := Option (Fin n)) (sq.fiberMap b).hom rfl)).2 fun w hw ↦ ?_
      rw [HomotopyGroup.mapHom_apply] at hw
      have hiw : HomotopyGroup.map (p.fiberι b).hom (TopCat.Hom.fiberι_apply p b e) w = 1 := by
        apply (hbij (Option (Fin n))).1
        rw [HomotopyGroup.map_one, HomotopyGroup.map_comp_apply]
        have hsq : HomotopyGroup.map ((mappingPathIncl p).hom.comp (p.fiberι b).hom)
            ((congrArg (mappingPathIncl p) (TopCat.Hom.fiberι_apply p b e)).trans hfe.symm) w =
          HomotopyGroup.map ((mappingPathProj p).fiberι b').hom
            (TopCat.Hom.fiberι_apply (mappingPathProj p) b' (sq.fiberMap b e))
            (HomotopyGroup.map (sq.fiberMap b).hom rfl w) := by
          rw [HomotopyGroup.map_comp_apply]
          exact HomotopyGroup.map_congr
            (congrArg TopCat.Hom.hom (sq.fiberMap_comp_fiberι b)).symm _ _ w
        refine hsq.trans ?_
        rw [hw, HomotopyGroup.map_one]
      obtain ⟨y, rfl⟩ := (TauCeti.TopCat.mem_range_fibrationBoundary_iff hp).2
        (hiw.trans HomotopyGroup.mk_const_eq_one.symm)
      have hby' : TauCeti.TopCat.fibrationBoundary hp' (sq.fiberMap b e)
          (HomotopyGroup.map (𝟙 B : B ⟶ B).hom rfl y) = ⟦GenLoop.const⟧ := by
        rw [TauCeti.TopCat.fibrationBoundary_map sq hp hp', hw, HomotopyGroup.mk_const_eq_one]
      obtain ⟨z', hz'⟩ :=
        (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp').2 hby'
      obtain ⟨z, rfl⟩ := (hbij (Option (Option (Fin n)))).2 z'
      have hpz : HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.2) z = y := by
        have hcomp : HomotopyGroup.map (mappingPathProj p).hom
            (Set.mem_singleton_iff.1 (sq.fiberMap b e).2)
            (HomotopyGroup.map (mappingPathIncl p).hom hfe.symm z) =
          HomotopyGroup.map (𝟙 B : B ⟶ B).hom rfl
            (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.2) z) := by
          rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
          exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom sq.w) _ _ z
        have h1 := hcomp.symm.trans hz'
        rw [homotopyGroup_map_topCat_id_apply, homotopyGroup_map_topCat_id_apply] at h1
        exact h1
      rw [← HomotopyGroup.mk_const_eq_one]
      exact (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp).1 ⟨z, hpz⟩
    · intro w'
      obtain ⟨z, hz⟩ := (hbij (Option (Fin n))).2
        (HomotopyGroup.map ((mappingPathProj p).fiberι b').hom
          (TopCat.Hom.fiberι_apply (mappingPathProj p) b' (sq.fiberMap b e)) w')
      have hpz : HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.2) z = ⟦GenLoop.const⟧ := by
        have h1 : HomotopyGroup.map (mappingPathProj p).hom
            (Set.mem_singleton_iff.1 (sq.fiberMap b e).2)
            (HomotopyGroup.map (mappingPathIncl p).hom hfe.symm z) = ⟦GenLoop.const⟧ := by
          rw [hz]
          exact (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hp').1 ⟨w', rfl⟩
        have hcomp : HomotopyGroup.map (mappingPathProj p).hom
            (Set.mem_singleton_iff.1 (sq.fiberMap b e).2)
            (HomotopyGroup.map (mappingPathIncl p).hom hfe.symm z) =
          HomotopyGroup.map (𝟙 B : B ⟶ B).hom rfl
            (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e.2) z) := by
          rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
          exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom sq.w) _ _ z
        rw [hcomp, homotopyGroup_map_topCat_id_apply] at h1
        exact h1
      obtain ⟨w₁, hw₁⟩ := (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hp).2 hpz
      have hdiff : HomotopyGroup.map ((mappingPathProj p).fiberι b').hom
          (TopCat.Hom.fiberι_apply (mappingPathProj p) b' (sq.fiberMap b e))
          (w' * (HomotopyGroup.map (sq.fiberMap b).hom rfl w₁)⁻¹) = ⟦GenLoop.const⟧ := by
        rw [HomotopyGroup.map_mul, HomotopyGroup.map_inv]
        have hsq : HomotopyGroup.map ((mappingPathProj p).fiberι b').hom
            (TopCat.Hom.fiberι_apply (mappingPathProj p) b' (sq.fiberMap b e))
            (HomotopyGroup.map (sq.fiberMap b).hom rfl w₁) =
          HomotopyGroup.map (mappingPathIncl p).hom hfe.symm z := by
          rw [← hw₁, HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
          exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom (sq.fiberMap_comp_fiberι b)) _ _ w₁
        rw [hsq, hz, mul_inv_cancel, HomotopyGroup.mk_const_eq_one]
      obtain ⟨y, hy⟩ := (TauCeti.TopCat.mem_range_fibrationBoundary_iff hp').2 hdiff
      let y₀ : HomotopyGroup (Option (Option (Fin n))) B b := y
      have hy₀ : HomotopyGroup.map (𝟙 B : B ⟶ B).hom rfl y₀ = y :=
        homotopyGroup_map_topCat_id_apply y₀
      have hfb := TauCeti.TopCat.fibrationBoundary_map (e := e) sq hp hp' y₀
      refine ⟨TauCeti.TopCat.fibrationBoundary hp e y₀ * w₁, ?_⟩
      rw [HomotopyGroup.map_mul, ← hfb, hy₀, hy, inv_mul_cancel_right]

/-- The constant-path inclusion `mappingPathIncl p` preserves the skeletal preimage filtration. -/
theorem mapsTo_mappingPathIncl_preimageSkeleton [T2Space B] (C : Set B) {D : Set B}
    [RelCWComplex C D] (p : E ⟶ B) (q : ℤ) :
    Set.MapsTo (mappingPathIncl p) (TauCeti.preimageSkeleton C p q)
      (TauCeti.preimageSkeleton C (mappingPathProj p) q) := by
  intro e hx
  rw [TauCeti.preimageSkeleton_def] at hx ⊢
  simpa [Set.mem_preimage] using hx

private theorem isZero_preimageSkeletonStep_of_lt_neg_one [T2Space B] (C : Set B) {D : Set B}
    [RelCWComplex C D] (q : ℤ) (hlt : q < -1) (p : E ⟶ B) (R : Type u) [Ring R] (n : ℕ) :
    IsZero ((TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := C) p
      (Int.le_add_one le_rfl : q ≤ q + 1))).singularHomology (ModuleCat.of R R) n) := by
  have hq : TauCeti.preimageSkeleton C p q = p ⁻¹' D :=
    TauCeti.preimageSkeleton_of_neg (C := C) p (by omega : q < 0)
  have hq1 : TauCeti.preimageSkeleton C p (q + 1) = p ⁻¹' D :=
    TauCeti.preimageSkeleton_of_neg (C := C) p (by omega : q + 1 < 0)
  exact (TopPair.isZero_singularHomology_ofInclusion_congr (ModuleCat.of R R) _
    (subset_refl (p ⁻¹' D : Set E)) hq1 hq n).2
    (TopPair.isZero_singularHomology_ofInclusion_self (ModuleCat.of R R) (p ⁻¹' D) n)

private theorem isZero_preimageSkeletonStep_of_lt_dim [T2Space B] (C : Set B) {D : Set B}
    [RelCWComplex C D] (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [Ring R]
    (k : ℕ) (q : ℤ) (hk : q = (k : ℤ) - 1) {n : ℕ} (hnk : n < k) :
    IsZero ((TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := C) p
      (Int.le_add_one le_rfl : q ≤ q + 1))).singularHomology (ModuleCat.of R R) n) := by
  rw [TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C) (p := p) k q hk]
  exact (TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonPair C hp R k n).isZero_pt
    (Functor.isZero _ fun ⟨j⟩ ↦ TauCeti.TopCat.isZero_singularHomology_preimage_sphere
      (ModuleCat.of R R)
      (TauCeti.TopCat.mem_serreFibrations_pullbackFst hp (TauCeti.TopCat.cellULiftMap C k j))
      (by simpa using hnk))

/-- **Mapping-path comparison of Serre spectral sequences.** For a Serre fibration `p : E ⟶ B`
over a relative CW complex `C ⊆ B`, the constant-path inclusion `E ⟶ MappingPathSpace p.hom`
induces a morphism of Serre spectral sequences that is an isomorphism on every object of every
page `r ≥ 2`. -/
def serreSpectralSequenceMappingPathMap [T2Space B] (C : Set B) {D : Set B} [RelCWComplex C D]
    (p : E ⟶ B) (R : Type u) [Ring R] :
    TauCeti.TopCat.serreSpectralSequence C p R ⟶
      TauCeti.TopCat.serreSpectralSequence C (mappingPathProj p) R :=
  TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of R R)
    (TauCeti.monotone_preimageSkeleton (C := C) p)
    (TauCeti.monotone_preimageSkeleton (C := C) (mappingPathProj p))
    (mappingPathIncl p) (mapsTo_mappingPathIncl_preimageSkeleton C p)

/-- Naturality of the first-page identification under `serreSpectralSequenceMappingPathMap`. -/
@[simp]
theorem serreSpectralSequenceMappingPathMap_firstPageXIso_hom [T2Space B] (C : Set B) {D : Set B}
    [RelCWComplex C D] (p : E ⟶ B) (R : Type u) [Ring R]
    (pq : ℤ × ℤ) (q q' : ℤ) (hq : q = pq.2) (hq' : q' = pq.2 + 1)
    (m : ℤ) (hm : m = pq.1 + pq.2) (n : ℕ) (hn : m = -(n : ℤ)) :
    (((serreSpectralSequenceMappingPathMap C p R).hom 2 le_rfl).f pq) ≫
      (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
        (TauCeti.monotone_preimageSkeleton (C := C) (mappingPathProj p))
        pq q q' hq hq' m hm n hn).hom =
      (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
        (TauCeti.monotone_preimageSkeleton (C := C) p)
        pq q q' hq hq' m hm n hn).hom ≫
      TopPair.singularHomologyMap
        (TauCeti.filteredSpaceStepMap
          (TauCeti.monotone_preimageSkeleton (C := C) p)
          (TauCeti.monotone_preimageSkeleton (C := C) (mappingPathProj p))
          (mappingPathIncl p) (mapsTo_mappingPathIncl_preimageSkeleton C p) (by omega))
        (ModuleCat.of R R) n :=
  TauCeti.filteredSpaceSpectralSequenceFirstPageXIso_hom_naturality (ModuleCat.of R R)
    (TauCeti.monotone_preimageSkeleton (C := C) p)
    (TauCeti.monotone_preimageSkeleton (C := C) (mappingPathProj p))
    (mappingPathIncl p) (mapsTo_mappingPathIncl_preimageSkeleton C p)
    pq q q' hq hq' m hm n hn

theorem isIso_serreSpectralSequenceMappingPathMap_hom_f [T2Space B] (C : Set B) {D : Set B}
    [RelCWComplex C D] (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [Ring R]
    (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    IsIso (((serreSpectralSequenceMappingPathMap C p R).hom r hr).f pq) := by
  refine TauCeti.isIso_filteredSpaceSpectralSequenceMap_hom_f (ModuleCat.of R R)
    (TauCeti.monotone_preimageSkeleton (C := C) p)
    (TauCeti.monotone_preimageSkeleton (C := C) (mappingPathProj p))
    (mappingPathIncl p) (mapsTo_mappingPathIncl_preimageSkeleton C p) (fun q n ↦ ?_) r hr pq
  rcases lt_or_ge q (-1 : ℤ) with hlt | hge
  · exact (isZero_preimageSkeletonStep_of_lt_neg_one C q hlt p R n).isIso
      (isZero_preimageSkeletonStep_of_lt_neg_one C q hlt (mappingPathProj p) R n) _
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, q = (k : ℤ) - 1 := ⟨(q + 1).toNat, by omega⟩
    rcases lt_or_ge n k with hnk | hkn
    · exact (isZero_preimageSkeletonStep_of_lt_dim C hp R k q hk hnk).isIso
        (isZero_preimageSkeletonStep_of_lt_dim C (mem_serreFibrations_mappingPathProj p) R k q hk
          hnk) _
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hkn
      have hnat := TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma_hom_naturality
        (C := C) hp R (mem_serreFibrations_mappingPathProj p)
        ((mappingPathIncl_commSq p).w.trans (Category.comp_id p)) k t
        (fun j ↦ (mappingPathIncl_commSq p).fiberMap (map k j 0))
        (fun j x ↦ (mappingPathIncl_commSq p).fiberMap_apply_coe (map k j 0) x)
      have : ∀ j : cell C k, IsIso
          (((singularHomologyFunctor (ModuleCat.{u} R) t).obj (ModuleCat.of R R)).map
            ((mappingPathIncl_commSq p).fiberMap (map k j 0))) := fun j ↦
        (isWeakHomotopyEquivalence_mappingPathIncl_fiberMap hp
          (map k j 0)).isIso_singularHomologyMap (ModuleCat.of R R) t
      have hSig : IsIso (Limits.Sigma.map fun j : cell C k ↦
          ((singularHomologyFunctor (ModuleCat.{u} R) t).obj (ModuleCat.of R R)).map
            ((mappingPathIncl_commSq p).fiberMap (map k j 0))) := inferInstance
      have hisoPair : IsIso (TopPair.singularHomologyMap
          (TopCat.Hom.preimagePairMap (mappingPathIncl p)
            ((mappingPathIncl_commSq p).w.trans (Category.comp_id p))
            (TauCeti.skeletonLT_subset_skeletonLT_succ C k))
          (ModuleCat.of R R) (t + k)) := by
        rw [← Iso.eq_comp_inv] at hnat
        rw [hnat]
        exact IsIso.comp_isIso' (IsIso.comp_isIso' inferInstance hSig) inferInstance
      have heq1 := TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C)
        (p := p) k q hk
      have heq2 := TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C)
        (p := mappingPathProj p) k q hk
      have htoNat0 : (q + 1).toNat = k := by omega
      have htoNat1 : (q + 1 + 1).toNat = k + 1 := by omega
      let stepMap := TauCeti.filteredSpaceStepMap
        (TauCeti.monotone_preimageSkeleton (C := C) p)
        (TauCeti.monotone_preimageSkeleton (C := C) (mappingPathProj p))
        (mappingPathIncl p) (mapsTo_mappingPathIncl_preimageSkeleton C p)
        (Int.le_add_one le_rfl : q ≤ q + 1)
      have hstep :
          eqToHom heq1.symm ≫ stepMap ≫ eqToHom heq2 =
          TopCat.Hom.preimagePairMap (mappingPathIncl p)
            ((mappingPathIncl_commSq p).w.trans (Category.comp_id p))
            (TauCeti.skeletonLT_subset_skeletonLT_succ C k) := by
        have hcoe : ∀ {X : TopCat.{u}} {A₁ B₁ A₂ B₂ : Set X} {h₁ : B₁ ⊆ A₁} {h₂ : B₂ ⊆ A₂}
            (_ : A₁ = A₂) (_ : B₁ = B₂) (heq : TopPair.ofInclusion h₁ = TopPair.ofInclusion h₂)
            (x : (TopPair.ofInclusion h₁).fst), (TopPair.Hom.fst (eqToHom heq) x).1 = x.1 := by
          rintro X A₁ B₁ A₂ B₂ h₁ h₂ rfl rfl heq x
          rfl
        refine TopPair.hom_ext_of_fst _ ?_
        ext x
        apply Subtype.ext
        rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
        change (TopPair.Hom.fst (eqToHom heq2)
          (TopPair.Hom.fst stepMap
            (TopPair.Hom.fst (eqToHom heq1.symm) x))).1 = _
        rw [hcoe (by rw [TauCeti.preimageSkeleton_def, htoNat1])
            (by rw [TauCeti.preimageSkeleton_def, htoNat0]) heq2,
          TauCeti.filteredSpaceStepMap_fst_apply,
          hcoe (by rw [TauCeti.preimageSkeleton_def, htoNat1])
            (by rw [TauCeti.preimageSkeleton_def, htoNat0]) heq1.symm,
          TopCat.Hom.preimagePairMap_fst]
        exact (TopCat.Hom.coe_preimageMap_apply (mappingPathIncl p)
          ((mappingPathIncl_commSq p).w.trans (Category.comp_id p))
          (skeletonLT C ((k + 1 : ℕ) : ℕ∞)) x).symm
      have hstepH := congrArg (fun φ ↦ TopPair.singularHomologyMap φ (ModuleCat.of R R) (t + k))
        hstep
      rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at hstepH
      have : IsIso (TopPair.singularHomologyMap (eqToHom heq1.symm) (ModuleCat.of R R) (t + k) ≫
          TopPair.singularHomologyMap stepMap (ModuleCat.of R R) (t + k) ≫
          TopPair.singularHomologyMap (eqToHom heq2) (ModuleCat.of R R) (t + k)) := by
        rw [hstepH]
        exact hisoPair
      have : IsIso (TopPair.singularHomologyMap (eqToHom heq1.symm) (ModuleCat.of R R) (t + k)) :=
        by
          rw [TopPair.singularHomologyMap_eqToHom]
          infer_instance
      have : IsIso (TopPair.singularHomologyMap (eqToHom heq2) (ModuleCat.of R R) (t + k)) := by
        rw [TopPair.singularHomologyMap_eqToHom]
        infer_instance
      have : IsIso (TopPair.singularHomologyMap stepMap (ModuleCat.of R R) (t + k) ≫
          TopPair.singularHomologyMap (eqToHom heq2) (ModuleCat.of R R) (t + k)) :=
        IsIso.of_isIso_comp_left
          (TopPair.singularHomologyMap (eqToHom heq1.symm) (ModuleCat.of R R) (t + k)) _
      exact IsIso.of_isIso_comp_right _
        (TopPair.singularHomologyMap (eqToHom heq2) (ModuleCat.of R R) (t + k))

end MappingPathReplacement

/-! ### Section 2: Skew-product evaluation over a punctured ball -/

section SkewBallEval

variable {R : Type u} [CommRing R]

private theorem toSSet_const_last_map_eq_slice {W Y₁ Y₂ : TopCat.{u}} (τ : W ⊗ Y₁ ⟶ Y₂)
    (k q : ℕ) (x : (TopCat.toSSet.obj W) _⦋k⦌) (y : (TopCat.toSSet.obj Y₁) _⦋q⦌) :
    let w₀ : W := W.toSSetObjEquiv (op ⦋k⦌) x (Convexity.StdSimplex.single (Fin.last k))
    let τ_w₀ : Y₁ ⟶ Y₂ :=
      CartesianMonoidalCategory.lift (TopCat.ofHom (ContinuousMap.const Y₁ w₀)) (𝟙 Y₁) ≫ τ
    (Functor.LaxMonoidal.μ TopCat.toSSet W Y₁ ≫ TopCat.toSSet.map τ).app (op ⦋q⦌)
        (prodSimplex
          ((TopCat.toSSet.obj W).map (SimplexCategory.const ⦋q⦌ ⦋k⦌ (Fin.last k)).op x) y) =
      (TopCat.toSSet.map τ_w₀).app (op ⦋q⦌) y := by
  intro w₀ τ_w₀
  let c : Y₁ ⟶ W := TopCat.ofHom (ContinuousMap.const Y₁ w₀)
  have hx : (TopCat.toSSet.obj W).map (SimplexCategory.const ⦋q⦌ ⦋k⦌ (Fin.last k)).op x =
      (TopCat.toSSet.map c).app (op ⦋q⦌) y := by
    apply (W.toSSetObjEquiv (op ⦋q⦌)).injective
    ext t
    have hv : Convexity.StdSimplex.map (SimplexCategory.const ⦋q⦌ ⦋k⦌ (Fin.last k)) t =
        Convexity.StdSimplex.single (Fin.last k) := by
      ext i
      change (Finsupp.mapDomain (fun _ : Fin (q + 1) ↦ Fin.last k) t.weights) i =
        (Finsupp.single (Fin.last k) (1 : ℝ)) i
      rw [Finsupp.mapDomain, Finsupp.sum_apply]
      simp_rw [Finsupp.single_apply]
      by_cases hi : Fin.last k = i
      · subst hi
        simp only [↓reduceIte]
        exact t.total
      · simp [hi]
    rw [TopCat.toSSetObjEquiv_naturality_apply, hv, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
    rfl
  have hlift : CartesianMonoidalCategory.lift (TopCat.toSSet.map c) (𝟙 (TopCat.toSSet.obj Y₁)) ≫
      Functor.LaxMonoidal.μ TopCat.toSSet W Y₁ =
      TopCat.toSSet.map (CartesianMonoidalCategory.lift c (𝟙 Y₁)) := by
    rw [← cancel_mono (CartesianMonoidalCategory.prodComparison TopCat.toSSet W Y₁)]
    have hμδ : Functor.LaxMonoidal.μ TopCat.toSSet W Y₁ ≫
        CartesianMonoidalCategory.prodComparison TopCat.toSSet W Y₁ = 𝟙 _ := by
      rw [← Functor.OplaxMonoidal.δ_of_cartesianMonoidalCategory]
      exact Functor.Monoidal.μ_δ _ _ _
    rw [Category.assoc, hμδ, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp,
        CartesianMonoidalCategory.lift_fst]
    · rw [CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp,
        CartesianMonoidalCategory.lift_snd, CategoryTheory.Functor.map_id]
  have hcomp : CartesianMonoidalCategory.lift (TopCat.toSSet.map c) (𝟙 (TopCat.toSSet.obj Y₁)) ≫
      Functor.LaxMonoidal.μ TopCat.toSSet W Y₁ ≫ TopCat.toSSet.map τ =
      TopCat.toSSet.map τ_w₀ := by
    rw [← Category.assoc, hlift, ← Functor.map_comp]
  have hpt : (CartesianMonoidalCategory.lift (TopCat.toSSet.map c)
      (𝟙 (TopCat.toSSet.obj Y₁))).app (op ⦋q⦌) y =
      prodSimplex ((TopCat.toSSet.map c).app (op ⦋q⦌) y) y := rfl
  rw [hx, ← hpt]
  exact congrArg (fun φ : TopCat.toSSet.obj Y₁ ⟶ TopCat.toSSet.obj Y₂ ↦ φ.app (op ⦋q⦌) y) hcomp

/-- **Skew-product evaluation on relative cross products into a punctured ball.**
Let `V` be a finite-dimensional real normed space of dimension `k`, `B = ball (0 : V) ε` with
`ε > 0`, and `F = (ψ ∘ fst, τ) : (W × Y₁, U × Y₁) ⟶ (B × Y₂, (B \ {0}) × Y₂)` a map of pairs
whose first coordinate depends only on `W`. If for every `w : W` the slice map
`τ_w : Y₁ ⟶ Y₂` induces the same morphism `T : H_q(Y₁; R) ⟶ H_q(Y₂; R)` on degree-`q` homology,
then `H_{k+q}(F)` acts on relative cross products as `ψ_* ⊗ T`. -/
theorem singularHomologyCrossRel_comp_skewMap_ball
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ε : ℝ} (hε : 0 < ε)
    {W Y₁ Y₂ : TopCat.{u}} {U : Set W}
    (ψ : W ⟶ TopCat.of (ball (0 : V) ε))
    (hψ : Set.MapsTo ψ U ({x | (x : V) ≠ 0} : Set (TopCat.of (ball (0 : V) ε))))
    (τ : W ⊗ Y₁ ⟶ Y₂) (q : ℕ)
    (T : ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj Y₁ ⟶
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj Y₂)
    (hT : ∀ w : W,
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
        (CartesianMonoidalCategory.lift
          (TopCat.ofHom (ContinuousMap.const Y₁ w)) (𝟙 Y₁) ≫ τ) = T) :
    let B := TopCat.of (ball (0 : V) ε)
    let Bp : Set B := {x | (x : V) ≠ 0}
    let F : W ⊗ Y₁ ⟶ B ⊗ Y₂ :=
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst W Y₁ ≫ ψ) τ
    have hF : Set.MapsTo F (CartesianMonoidalCategory.fst W Y₁ ⁻¹' U)
        (CartesianMonoidalCategory.fst B Y₂ ⁻¹' Bp) := fun _ hz ↦ hψ hz
    TopCat.singularHomologyCrossRel W Y₁ U (ModuleCat.of R R) (ModuleCat.of R R)
        (Module.finrank ℝ V) q (Module.finrank ℝ V + q) rfl ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap F hF)
        (ModuleCat.of R R ⊗ ModuleCat.of R R) (Module.finrank ℝ V + q) =
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R)
        (Module.finrank ℝ V) ⊗ₘ T) ≫
      TopCat.singularHomologyCrossRel B Y₂ Bp (ModuleCat.of R R) (ModuleCat.of R R)
        (Module.finrank ℝ V) q (Module.finrank ℝ V + q) rfl := by
  intro B Bp F hF
  set k := Module.finrank ℝ V
  let PW := TopPair.ofSubset U
  let PB := TopPair.ofSubset Bp
  let KW := PW.singularChainComplex (ModuleCat.of R R)
  let KB := PB.singularChainComplex (ModuleCat.of R R)
  let L₁ := (TopCat.toSSet.obj Y₁).chainComplex (ModuleCat.of R R)
  let L₂ := (TopCat.toSSet.obj Y₂).chainComplex (ModuleCat.of R R)
  obtain ⟨K', e, hK'_d, hK'_zero, hdeg⟩ := exists_degeneracyVanishing_ballChainMap R (V := V) hε
  let Φchain :
      (TopPair.ofSubset (CartesianMonoidalCategory.fst B Y₂ ⁻¹' Bp)).singularChainComplex
          (ModuleCat.of R R ⊗ ModuleCat.of R R) ⟶ K' ⊗ L₂ :=
    awRel R B Y₂ Bp ≫ (e.hom ▷ L₂)
  have hiso_aw : IsIso (HomologicalComplex.homologyMap (awRel R B Y₂ Bp) (k + q)) := by
    have h1 := homologyMap_shuffleRel_comp_awRel R B Y₂ Bp (k + q)
    rw [HomologicalComplex.homologyMap_comp] at h1
    have : IsIso (HomologicalComplex.homologyMap
        (TopCat.shuffleRel B Y₂ Bp (ModuleCat.of R R) (ModuleCat.of R R)) (k + q)) :=
      (quasiIsoAt_iff_isIso_homologyMap _ (k + q)).1 inferInstance
    have : IsIso (HomologicalComplex.homologyMap
          (TopCat.shuffleRel B Y₂ Bp (ModuleCat.of R R) (ModuleCat.of R R)) (k + q) ≫
        HomologicalComplex.homologyMap (awRel R B Y₂ Bp) (k + q)) := by
      rw [h1]
      infer_instance
    exact IsIso.of_isIso_comp_left
      (HomologicalComplex.homologyMap
        (TopCat.shuffleRel B Y₂ Bp (ModuleCat.of R R) (ModuleCat.of R R)) (k + q)) _
  have hiso_eL₂ : IsIso (HomologicalComplex.homologyMap (e.hom ▷ L₂) (k + q)) := by
    let he := HomotopyEquiv.mapBifunctor (MonoidalCategory.curriedTensor (ModuleCat.{u} R))
      (ComplexShape.down ℕ) e (HomotopyEquiv.refl L₂)
    have hhom : he.hom = e.hom ▷ L₂ := by
      rw [HomotopyEquiv.mapBifunctor_hom, ← tensorHom_id]
      rfl
    rw [← hhom]
    exact (he.toHomologyIso (k + q)).isIso_hom
  have : IsIso (HomologicalComplex.homologyMap Φchain (k + q)) := by
    rw [HomologicalComplex.homologyMap_comp]
    infer_instance
  rw [← cancel_mono (HomologicalComplex.homologyMap Φchain (k + q))]
  have hRHS :
      TopCat.singularHomologyCrossRel B Y₂ Bp (ModuleCat.of R R) (ModuleCat.of R R) k q
          (k + q) rfl ≫
        HomologicalComplex.homologyMap Φchain (k + q) =
      (HomologicalComplex.homologyMap e.hom k ▷ L₂.homology q) ≫
        HomologicalComplex.homologyCross K' L₂ k q (k + q) rfl := by
    have hnat := HomologicalComplex.homologyCross_naturality e.hom (𝟙 L₂) k q (k + q) rfl
    rw [HomologicalComplex.homologyMap_id, tensorHom_id] at hnat
    let crB := HomologicalComplex.homologyCross KB L₂ k q (k + q) rfl
    let shB := HomologicalComplex.homologyMap
      (TopCat.shuffleRel B Y₂ Bp (ModuleCat.of R R) (ModuleCat.of R R)) (k + q)
    let awB := HomologicalComplex.homologyMap (awRel R B Y₂ Bp) (k + q)
    let eL₂ := HomologicalComplex.homologyMap (e.hom ▷ L₂) (k + q)
    have h1 :
        TopCat.singularHomologyCrossRel B Y₂ Bp (ModuleCat.of R R) (ModuleCat.of R R) k q
            (k + q) rfl ≫ HomologicalComplex.homologyMap Φchain (k + q) =
          crB ≫ (shB ≫ awB) ≫ eL₂ := by
      have hdef := TopCat.singularHomologyCrossRel_def B Y₂ Bp (ModuleCat.of R R)
        (ModuleCat.of R R) k q (k + q) rfl
      have hcomp := HomologicalComplex.homologyMap_comp (awRel R B Y₂ Bp) (e.hom ▷ L₂) (k + q)
      exact (hdef =≫ _).trans ((Category.assoc crB shB _).trans
        (congrArg (crB ≫ ·) ((congrArg (shB ≫ ·) hcomp).trans (Category.assoc shB awB eL₂).symm)))
    have h2 : crB ≫ (shB ≫ awB) ≫ eL₂ = crB ≫ eL₂ := by
      have hsh : shB ≫ awB = 𝟙 _ := by
        dsimp only [shB, awB]
        rw [← HomologicalComplex.homologyMap_comp, homologyMap_shuffleRel_comp_awRel]
      exact congrArg (crB ≫ ·) ((hsh =≫ eL₂).trans (Category.id_comp eL₂))
    refine h1.trans (h2.trans ?_)
    dsimp only [crB, eL₂]
    rw [← tensorHom_id]
    exact hnat.symm
  let chainTot : KW ⊗ L₁ ⟶ K' ⊗ L₂ :=
    localTopShuffleRel R W Y₁ U ≫
      TopPair.singularChainComplexMap (TopPair.ofSubsetMap F hF)
        (ModuleCat.of R R ⊗ ModuleCat.of R R) ≫ Φchain
  have hLHS :
      TopCat.singularHomologyCrossRel W Y₁ U (ModuleCat.of R R) (ModuleCat.of R R) k q
          (k + q) rfl ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap F hF)
          (ModuleCat.of R R ⊗ ModuleCat.of R R) (k + q) ≫
        HomologicalComplex.homologyMap Φchain (k + q) =
      HomologicalComplex.homologyCross KW L₁ k q (k + q) rfl ≫
        HomologicalComplex.homologyMap chainTot (k + q) := by
    let crW := HomologicalComplex.homologyCross KW L₁ k q (k + q) rfl
    have hdef := TopCat.singularHomologyCrossRel_def W Y₁ U (ModuleCat.of R R)
      (ModuleCat.of R R) k q (k + q) rfl
    have hloc := homologyMap_localTopShuffleRel_eq_shuffleRel R W Y₁ U (k + q)
    have hch := (HomologicalComplex.homologyMap_comp (localTopShuffleRel R W Y₁ U)
      (TopPair.singularChainComplexMap (TopPair.ofSubsetMap F hF) _ ≫ Φchain) (k + q)).trans
      (congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp
        (TopPair.singularChainComplexMap (TopPair.ofSubsetMap F hF) _) Φchain (k + q)))
    exact (hdef =≫ _).trans ((Category.assoc crW _ _).trans (congrArg (crW ≫ ·)
      ((hloc.symm =≫ _).trans hch.symm)))
  refine ((Category.assoc _ _ _).trans hLHS).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hRHS)).symm
  refine homology_tensor_homology_hom_ext KW L₁ k q ?_
  have : Epi ((PW.singularChainComplexπ (ModuleCat.of R R)).f k) :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      (PW.shortExact_singularChainComplexShortComplex (ModuleCat.of R R)) k |>.epi_g
  let Ppb := pullback ((PW.singularChainComplexπ (ModuleCat.of R R)).f k) (KW.iCycles k)
  let a₁ : Ppb ⟶ ((TopCat.toSSet.obj W).chainComplex (ModuleCat.of R R)).X k := pullback.fst _ _
  let a₂ : Ppb ⟶ KW.cycles k := pullback.snd _ _
  have hpb : a₁ ≫ (PW.singularChainComplexπ (ModuleCat.of R R)).f k = a₂ ≫ KW.iCycles k :=
    pullback.condition
  have : Epi a₂ := inferInstance
  have : Epi (a₂ ▷ L₁.cycles q) := by
    rw [ModuleCat.epi_iff_surjective]
    exact LinearMap.rTensor_surjective (L₁.cycles q)
      ((ModuleCat.epi_iff_surjective a₂).1 inferInstance)
  rw [← cancel_epi (a₂ ▷ L₁.cycles q)]
  let α : ((TopCat.toSSet.obj B).chainComplex (ModuleCat.of R R)).X k ⟶ K'.X k :=
    (PB.singularChainComplexπ (ModuleCat.of R R)).f k ≫ e.hom.f k
  let τSlice (x : (TopCat.toSSet.obj W) _⦋k⦌) : Y₁ ⟶ Y₂ :=
    CartesianMonoidalCategory.lift (TopCat.ofHom (ContinuousMap.const Y₁
      (W.toSSetObjEquiv (op ⦋k⦌) x (Convexity.StdSimplex.single (Fin.last k))))) (𝟙 Y₁) ≫ τ
  let cofanWTens := isColimitOfPreserves (tensorRight (L₁.cycles q))
    (SSet.isColimitChainComplexXCofan (TopCat.toSSet.obj W) (ModuleCat.of R R) k)
  let M_cyc : ((TopCat.toSSet.obj W).chainComplex (ModuleCat.of R R)).X k ⊗ L₁.cycles q ⟶
      K'.X k ⊗ L₂.cycles q :=
    cofanWTens.desc
      { pt := K'.X k ⊗ L₂.cycles q
        ι :=
          { app := fun ⟨x⟩ ↦
              ((TopCat.toSSet.obj B).ιChainComplex ((TopCat.toSSet.map ψ).app (op ⦋k⦌) x) ≫ α) ⊗ₘ
                HomologicalComplex.cyclesMap
                  (SSet.chainComplexMap (TopCat.toSSet.map (τSlice x)) (ModuleCat.of R R)) q
            naturality := by
              rintro ⟨x⟩ ⟨y⟩ ⟨⟨rfl⟩⟩
              simp } }
  have hM_cyc_ι (x : (TopCat.toSSet.obj W) _⦋k⦌) :
      ((TopCat.toSSet.obj W).ιChainComplex (R := ModuleCat.of R R) x ▷ L₁.cycles q) ≫ M_cyc =
        ((TopCat.toSSet.obj B).ιChainComplex ((TopCat.toSSet.map ψ).app (op ⦋k⦌) x) ≫ α) ⊗ₘ
          HomologicalComplex.cyclesMap
            (SSet.chainComplexMap (TopCat.toSSet.map (τSlice x)) (ModuleCat.of R R)) q :=
    cofanWTens.fac _ ⟨x⟩
  have hA :
      M_cyc ≫ (K'.X k ◁ L₂.iCycles q) ≫ ιTensorObj K' L₂ k q (k + q) rfl =
        (((PW.singularChainComplexπ (ModuleCat.of R R)).f k ⊗ₘ L₁.iCycles q) ≫
          ιTensorObj KW L₁ k q (k + q) rfl) ≫ chainTot.f (k + q) := by
    refine cofanWTens.hom_ext fun ⟨x⟩ ↦ ?_
    change ((TopCat.toSSet.obj W).ιChainComplex (R := ModuleCat.of R R) x ▷ L₁.cycles q) ≫ _ =
      ((TopCat.toSSet.obj W).ιChainComplex (R := ModuleCat.of R R) x ▷ L₁.cycles q) ≫ _
    simp only [Category.assoc]
    rw [reassoc_of% hM_cyc_ι]
    have hL₁ :
        (TopCat.toSSet.obj W).ιChainComplex (R := ModuleCat.of R R) x ▷ L₁.cycles q ≫
          ((PW.singularChainComplexπ (ModuleCat.of R R)).f k ⊗ₘ L₁.iCycles q) =
        (ModuleCat.of R R ◁ L₁.iCycles q) ≫
          (((TopCat.toSSet.obj W).ιChainComplex (R := ModuleCat.of R R) x ≫
            (PW.singularChainComplexπ (ModuleCat.of R R)).f k) ▷ L₁.X q) :=
      (whiskerRight_comp_tensorHom
        ((TopCat.toSSet.obj W).ιChainComplex (R := ModuleCat.of R R) x)
        ((PW.singularChainComplexπ (ModuleCat.of R R)).f k) (L₁.iCycles q)).trans
        (tensorHom_def' _ _)
    have hR₁ :
        (((TopCat.toSSet.obj B).ιChainComplex ((TopCat.toSSet.map ψ).app (op ⦋k⦌) x) ≫ α) ⊗ₘ
          HomologicalComplex.cyclesMap
            (SSet.chainComplexMap (TopCat.toSSet.map (τSlice x)) (ModuleCat.of R R)) q) ≫
          (K'.X k ◁ L₂.iCycles q) =
        (ModuleCat.of R R ◁ L₁.iCycles q) ≫
          (((TopCat.toSSet.obj B).ιChainComplex ((TopCat.toSSet.map ψ).app (op ⦋k⦌) x) ≫ α) ⊗ₘ
            (SSet.chainComplexMap (TopCat.toSSet.map (τSlice x)) (ModuleCat.of R R)).f q) := by
      rw [tensorHom_comp_whiskerLeft, HomologicalComplex.cyclesMap_i, whiskerLeft_comp_tensorHom]
    refine ((reassoc_of% hR₁) _).trans ?_
    refine Eq.trans ?_ ((reassoc_of% hL₁) _).symm
    congr 1
    let cofanY₁L := isColimitOfPreserves (tensorLeft (ModuleCat.of R R))
      (SSet.isColimitChainComplexXCofan (TopCat.toSSet.obj Y₁) (ModuleCat.of R R) q)
    refine cofanY₁L.hom_ext fun ⟨y⟩ ↦ ?_
    change (ModuleCat.of R R ◁ (TopCat.toSSet.obj Y₁).ιChainComplex (R := ModuleCat.of R R) y) ≫ _ =
      (ModuleCat.of R R ◁ (TopCat.toSSet.obj Y₁).ιChainComplex (R := ModuleCat.of R R) y) ≫ _
    have htot :
        (PW.singularChainComplexπ (ModuleCat.of R R) ▷ L₁) ≫ chainTot =
          localTopShuffle R W Y₁ ≫
          SSet.chainComplexMap (TopCat.toSSet.map F) (ModuleCat.of R R ⊗ ModuleCat.of R R) ≫
          TopCat.alexanderWhitney B Y₂ (ModuleCat.of R R) (ModuleCat.of R R) ≫
          ((PB.singularChainComplexπ (ModuleCat.of R R) ≫ e.hom) ▷ L₂) := by
      dsimp only [chainTot, Φchain]
      have h1s := singularChainComplexPi_whiskerRight_localTopShuffleRel R W Y₁ U
      have hπF := TopPair.singularChainComplexπ_pair_naturality
        (TopPair.ofSubsetMap F hF) (ModuleCat.of R R ⊗ ModuleCat.of R R)
      rw [TopPair.ofSubsetMap_fst] at hπF
      have h2s := singularChainComplexPi_awRel R B Y₂ Bp
      let Fmap := TopPair.singularChainComplexMap (TopPair.ofSubsetMap F hF)
        (ModuleCat.of R R ⊗ ModuleCat.of R R)
      let Fabs := SSet.chainComplexMap (TopCat.toSSet.map F) (ModuleCat.of R R ⊗ ModuleCat.of R R)
      let aw := awRel R B Y₂ Bp
      have s1 : (PW.singularChainComplexπ (ModuleCat.of R R) ▷ L₁) ≫
            localTopShuffleRel R W Y₁ U ≫ Fmap ≫ aw ≫ (e.hom ▷ L₂) =
          (localTopShuffle R W Y₁ ≫
            (TopPair.ofSubset (CartesianMonoidalCategory.fst W Y₁ ⁻¹' U)).singularChainComplexπ
              (ModuleCat.of R R ⊗ ModuleCat.of R R)) ≫
            Fmap ≫ aw ≫ (e.hom ▷ L₂) :=
        ((Category.assoc _ _ _).symm.trans
          ((((tensorHom_id _ L₁).symm =≫ localTopShuffleRel R W Y₁ U).trans h1s) =≫
            (Fmap ≫ aw ≫ (e.hom ▷ L₂))))
      have s2 : (localTopShuffle R W Y₁ ≫
            (TopPair.ofSubset (CartesianMonoidalCategory.fst W Y₁ ⁻¹' U)).singularChainComplexπ
              (ModuleCat.of R R ⊗ ModuleCat.of R R)) ≫
            Fmap ≫ aw ≫ (e.hom ▷ L₂) =
          localTopShuffle R W Y₁ ≫
            (Fabs ≫
              (TopPair.ofSubset (CartesianMonoidalCategory.fst B Y₂ ⁻¹' Bp)).singularChainComplexπ
                (ModuleCat.of R R ⊗ ModuleCat.of R R)) ≫
            aw ≫ (e.hom ▷ L₂) :=
        (Category.assoc (localTopShuffle R W Y₁) _ _).trans
          (congrArg (localTopShuffle R W Y₁ ≫ ·)
            ((Category.assoc _ _ _).symm.trans (hπF.symm =≫ (aw ≫ (e.hom ▷ L₂)))))
      have s3 : localTopShuffle R W Y₁ ≫
            (Fabs ≫
              (TopPair.ofSubset (CartesianMonoidalCategory.fst B Y₂ ⁻¹' Bp)).singularChainComplexπ
                (ModuleCat.of R R ⊗ ModuleCat.of R R)) ≫
            aw ≫ (e.hom ▷ L₂) =
          localTopShuffle R W Y₁ ≫ Fabs ≫
            TopCat.alexanderWhitney B Y₂ (ModuleCat.of R R) (ModuleCat.of R R) ≫
            ((PB.singularChainComplexπ (ModuleCat.of R R) ≫ e.hom) ▷ L₂) := by
        refine congrArg (localTopShuffle R W Y₁ ≫ ·) ((Category.assoc Fabs _ _).trans ?_)
        refine congrArg (Fabs ≫ ·) ?_
        refine ((Category.assoc _ _ _).symm.trans (h2s =≫ (e.hom ▷ L₂))).trans ?_
        exact (Category.assoc _ _ _).trans
          (congrArg (TopCat.alexanderWhitney B Y₂ _ _ ≫ ·)
            (comp_whiskerRight (PB.singularChainComplexπ (ModuleCat.of R R)) e.hom L₂).symm)
      exact s1.trans (s2.trans s3)
    have hpi_comm :
        (((PW.singularChainComplexπ (ModuleCat.of R R)).f k ▷ L₁.X q) ≫
          ιTensorObj KW L₁ k q (k + q) rfl) ≫ chainTot.f (k + q) =
        ιTensorObj ((TopCat.toSSet.obj W).chainComplex (ModuleCat.of R R)) L₁ k q (k + q) rfl ≫
          (localTopShuffle R W Y₁).f (k + q) ≫
          (SSet.chainComplexMap (TopCat.toSSet.map F) (ModuleCat.of R R ⊗ ModuleCat.of R R)).f
            (k + q) ≫
          (TopCat.alexanderWhitney B Y₂ (ModuleCat.of R R) (ModuleCat.of R R) ≫
            ((PB.singularChainComplexπ (ModuleCat.of R R) ≫ e.hom) ▷ L₂)).f (k + q) := by
      have htotf := congrArg (fun φ ↦ φ.f (k + q)) htot
      simp only [HomologicalComplex.comp_f] at htotf
      have hι : ((PW.singularChainComplexπ (ModuleCat.of R R)).f k ▷ L₁.X q) ≫
          ιTensorObj KW L₁ k q (k + q) rfl =
        ιTensorObj ((TopCat.toSSet.obj W).chainComplex (ModuleCat.of R R)) L₁ k q (k + q) rfl ≫
          (PW.singularChainComplexπ (ModuleCat.of R R) ▷ L₁).f (k + q) :=
        (HomologicalComplex.ι_whiskerRight (PW.singularChainComplexπ (ModuleCat.of R R)) L₁
          k q (k + q) rfl).symm
      exact (hι =≫ chainTot.f (k + q)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (ιTensorObj ((TopCat.toSSet.obj W).chainComplex (ModuleCat.of R R)) L₁ k q
            (k + q) rfl ≫ ·) htotf))
    have h1 :
        (ModuleCat.of R R ◁ (TopCat.toSSet.obj Y₁).ιChainComplex y) ≫
          (((TopCat.toSSet.obj W).ιChainComplex (R := ModuleCat.of R R) x ≫
              (PW.singularChainComplexπ (ModuleCat.of R R)).f k) ▷ L₁.X q) ≫
          ιTensorObj KW L₁ k q (k + q) rfl ≫ chainTot.f (k + q) =
        ((TopCat.toSSet.obj W).ιChainComplex (R := ModuleCat.of R R) x ⊗ₘ
            (TopCat.toSSet.obj Y₁).ιChainComplex (R := ModuleCat.of R R) y) ≫
          ιTensorObj ((TopCat.toSSet.obj W).chainComplex (ModuleCat.of R R)) L₁ k q (k + q) rfl ≫
          (localTopShuffle R W Y₁).f (k + q) ≫
          (SSet.chainComplexMap (TopCat.toSSet.map F) (ModuleCat.of R R ⊗ ModuleCat.of R R)).f
            (k + q) ≫
          (TopCat.alexanderWhitney B Y₂ (ModuleCat.of R R) (ModuleCat.of R R) ≫
            ((PB.singularChainComplexπ (ModuleCat.of R R) ≫ e.hom) ▷ L₂)).f (k + q) := by
      have hcomp :
          ((TopCat.toSSet.obj W).ιChainComplex (R := ModuleCat.of R R) x ≫
              (PW.singularChainComplexπ (ModuleCat.of R R)).f k) ▷ L₁.X q =
          ((TopCat.toSSet.obj W).ιChainComplex (R := ModuleCat.of R R) x ▷ L₁.X q) ≫
            ((PW.singularChainComplexπ (ModuleCat.of R R)).f k ▷ L₁.X q) :=
        comp_whiskerRight _ _ _
      refine (congrArg ((ModuleCat.of R R ◁ (TopCat.toSSet.obj Y₁).ιChainComplex y) ≫ ·)
        ((hcomp =≫ _).trans ((Category.assoc _ _ _).trans
          (congrArg (((TopCat.toSSet.obj W).ιChainComplex x ▷ L₁.X q) ≫ ·)
            ((Category.assoc _ _ _).symm.trans hpi_comm))))).trans ?_
      exact (Category.assoc _ _ _).symm.trans
        ((tensorHom_def' ((TopCat.toSSet.obj W).ιChainComplex (R := ModuleCat.of R R) x)
          ((TopCat.toSSet.obj Y₁).ιChainComplex (R := ModuleCat.of R R) y)).symm =≫ _)
    rw [h1]
    have hsset :
        Functor.LaxMonoidal.μ TopCat.toSSet W Y₁ ≫ TopCat.toSSet.map F ≫
          CartesianMonoidalCategory.prodComparison TopCat.toSSet B Y₂ =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst (TopCat.toSSet.obj W) (TopCat.toSSet.obj Y₁) ≫
            TopCat.toSSet.map ψ)
          (Functor.LaxMonoidal.μ TopCat.toSSet W Y₁ ≫ TopCat.toSSet.map τ) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
          CartesianMonoidalCategory.lift_fst, ← Functor.map_comp]
        have hμfst : Functor.LaxMonoidal.μ TopCat.toSSet W Y₁ ≫
            TopCat.toSSet.map (CartesianMonoidalCategory.fst W Y₁) =
            CartesianMonoidalCategory.fst (TopCat.toSSet.obj W) (TopCat.toSSet.obj Y₁) := by
          simp
        rw [show F ≫ CartesianMonoidalCategory.fst B Y₂ =
            CartesianMonoidalCategory.fst W Y₁ ≫ ψ by simp [F],
          Functor.map_comp, reassoc_of% hμfst]
      · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
          CartesianMonoidalCategory.lift_snd, ← Functor.map_comp,
          show F ≫ CartesianMonoidalCategory.snd B Y₂ = τ by simp [F]]
    have haw :
        (localTopShuffle R W Y₁).f (k + q) ≫
          (SSet.chainComplexMap (TopCat.toSSet.map F) (ModuleCat.of R R ⊗ ModuleCat.of R R)).f
            (k + q) ≫
          (TopCat.alexanderWhitney B Y₂ (ModuleCat.of R R) (ModuleCat.of R R) ≫
            ((PB.singularChainComplexπ (ModuleCat.of R R) ≫ e.hom) ▷ L₂)).f (k + q) =
        (localShuffle (TopCat.toSSet.obj W) (TopCat.toSSet.obj Y₁)
            (ModuleCat.of R R) (ModuleCat.of R R)).f (k + q) ≫
          (SSet.chainComplexMap
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst (TopCat.toSSet.obj W) (TopCat.toSSet.obj Y₁) ≫
                TopCat.toSSet.map ψ)
              (Functor.LaxMonoidal.μ TopCat.toSSet W Y₁ ≫ TopCat.toSSet.map τ))
            (ModuleCat.of R R ⊗ ModuleCat.of R R)).f (k + q) ≫
          awProj (TopCat.toSSet.obj B) (TopCat.toSSet.obj Y₂) k q (k + q) rfl α ≫
          ιTensorObj K' L₂ k q (k + q) rfl := by
      let πBe : (TopCat.toSSet.obj B).chainComplex (ModuleCat.of R R) ⟶ K' :=
        PB.singularChainComplexπ (ModuleCat.of R R) ≫ e.hom
      let pf := (SSet.chainComplexMap
        (CartesianMonoidalCategory.prodComparison TopCat.toSSet B Y₂)
        (ModuleCat.of R R ⊗ ModuleCat.of R R)).f (k + q)
      have haw1 :
          (TopCat.alexanderWhitney B Y₂ (ModuleCat.of R R) (ModuleCat.of R R) ≫ (πBe ▷ L₂)).f
            (k + q) =
          pf ≫ awProj (TopCat.toSSet.obj B) (TopCat.toSSet.obj Y₂) k q (k + q) rfl α ≫
            ιTensorObj K' L₂ k q (k + q) rfl := by
        rw [TopCat.alexanderWhitney_def, Category.assoc, HomologicalComplex.comp_f]
        exact congrArg (pf ≫ ·) (alexanderWhitney_whiskerRight_eq_awProj
          (TopCat.toSSet.obj B) (TopCat.toSSet.obj Y₂) k q (k + q) rfl hK'_zero πBe)
      have hmap3 :
          (SSet.chainComplexMap (Functor.LaxMonoidal.μ TopCat.toSSet W Y₁)
              (ModuleCat.of R R ⊗ ModuleCat.of R R)).f (k + q) ≫
            (SSet.chainComplexMap (TopCat.toSSet.map F) (ModuleCat.of R R ⊗ ModuleCat.of R R)).f
              (k + q) ≫ pf =
          (SSet.chainComplexMap
            (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst (TopCat.toSSet.obj W) (TopCat.toSSet.obj Y₁) ≫
                TopCat.toSSet.map ψ)
              (Functor.LaxMonoidal.μ TopCat.toSSet W Y₁ ≫ TopCat.toSSet.map τ))
            (ModuleCat.of R R ⊗ ModuleCat.of R R)).f (k + q) := by
        dsimp only [pf]
        rw [SSet.chainComplexMap_f_comp, SSet.chainComplexMap_f_comp, hsset]
      rw [localTopShuffle_def, HomologicalComplex.comp_f, Category.assoc]
      change _ ≫ _ ≫ _ ≫ (TopCat.alexanderWhitney B Y₂ (ModuleCat.of R R) (ModuleCat.of R R) ≫
          (πBe ▷ L₂)).f (k + q) = _
      rw [haw1, reassoc_of% hmap3]
    have hev := iotaChainComplex_localShuffle_lift_awProj k q (k + q) rfl
      (TopCat.toSSet.map ψ) (Functor.LaxMonoidal.μ TopCat.toSSet W Y₁ ≫ TopCat.toSSet.map τ)
      α hdeg x y
    rw [haw, reassoc_of% hev, toSSet_const_last_map_eq_slice τ k q x y,
      whiskerLeft_comp_tensorHom_assoc, SSet.ι_chainComplexMap_f]
  let T' : L₁.homology q ⟶ L₂.homology q := T
  let ψH : KW.homology k ⟶ KB.homology k :=
    TopPair.singularHomologyMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R) k
  have hB :
      M_cyc ≫ (K'.X k ◁ L₂.homologyπ q) =
        (((SSet.chainComplexMap (TopCat.toSSet.map ψ) (ModuleCat.of R R)).f k ≫ α) ⊗ₘ
          (L₁.homologyπ q ≫ T')) := by
    refine cofanWTens.hom_ext fun ⟨x⟩ ↦ ?_
    change ((TopCat.toSSet.obj W).ιChainComplex (R := ModuleCat.of R R) x ▷ L₁.cycles q) ≫ _ =
      ((TopCat.toSSet.obj W).ιChainComplex (R := ModuleCat.of R R) x ▷ L₁.cycles q) ≫ _
    rw [reassoc_of% hM_cyc_ι, tensorHom_comp_whiskerLeft, ← HomologicalComplex.homologyπ_naturality,
      whiskerRight_comp_tensorHom, SSet.ι_chainComplexMap_f_assoc,
      show HomologicalComplex.homologyMap
        (SSet.chainComplexMap (TopCat.toSSet.map (τSlice x)) (ModuleCat.of R R)) q = T' from hT _]
  have hiK'_all : ∀ m, IsIso (K'.iCycles m) := fun m ↦ by
    cases m with
    | zero => exact K'.isIso_iCycles₀
    | succ m => exact K'.isIso_iCycles (m + 1) m (by simp) (hK'_d (m + 1) m)
  have : IsIso (K'.iCycles k) := hiK'_all k
  let iK' : K'.X k ≅ K'.cycles k := (asIso (K'.iCycles k)).symm
  have hcyc :
      (a₂ ▷ L₁.cycles q) ≫ HomologicalComplex.cyclesCross KW L₁ k q (k + q) rfl ≫
        HomologicalComplex.cyclesMap chainTot (k + q) =
      (a₁ ▷ L₁.cycles q) ≫ M_cyc ≫ (iK'.hom ▷ L₂.cycles q) ≫
        HomologicalComplex.cyclesCross K' L₂ k q (k + q) rfl := by
    rw [← cancel_mono ((K' ⊗ L₂).iCycles (k + q))]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i]
    have hc1 := HomologicalComplex.cyclesCross_iCycles KW L₁ k q (k + q) rfl
    have hc2 := HomologicalComplex.cyclesCross_iCycles K' L₂ k q (k + q) rfl
    change (a₂ ▷ L₁.cycles q) ≫ HomologicalComplex.cyclesCross KW L₁ k q (k + q) rfl ≫
        (HomologicalComplex.tensorObj KW L₁).iCycles (k + q) ≫ chainTot.f (k + q) =
      (a₁ ▷ L₁.cycles q) ≫ M_cyc ≫ (iK'.hom ▷ L₂.cycles q) ≫
        HomologicalComplex.cyclesCross K' L₂ k q (k + q) rfl ≫
        (HomologicalComplex.tensorObj K' L₂).iCycles (k + q)
    have hiK'_cancel :
        (iK'.hom ▷ L₂.cycles q) ≫ (K'.iCycles k ⊗ₘ L₂.iCycles q) = (K'.X k ◁ L₂.iCycles q) := by
      rw [whiskerRight_comp_tensorHom,
        show iK'.hom ≫ K'.iCycles k = 𝟙 (K'.X k) from Iso.inv_hom_id (asIso (K'.iCycles k)),
        id_tensorHom]
    have hsplit : ((a₁ ≫ (PW.singularChainComplexπ (ModuleCat.of R R)).f k) ⊗ₘ L₁.iCycles q) =
        (a₁ ▷ L₁.cycles q) ≫ ((PW.singularChainComplexπ (ModuleCat.of R R)).f k ⊗ₘ L₁.iCycles q) :=
      (whiskerRight_comp_tensorHom a₁ ((PW.singularChainComplexπ (ModuleCat.of R R)).f k)
        (L₁.iCycles q)).symm
    rw [reassoc_of% hc1, hc2, whiskerRight_comp_tensorHom_assoc, ← hpb,
      reassoc_of% hsplit, reassoc_of% hiK'_cancel]
    exact congrArg ((a₁ ▷ L₁.cycles q) ≫ ·)
      ((Category.assoc _ _ _).symm.trans hA.symm)
  have hL_eval :
      (a₂ ▷ L₁.cycles q) ≫ (KW.homologyπ k ⊗ₘ L₁.homologyπ q) ≫
        HomologicalComplex.homologyCross KW L₁ k q (k + q) rfl ≫
        HomologicalComplex.homologyMap chainTot (k + q) =
      (a₁ ▷ L₁.cycles q) ≫ M_cyc ≫ (iK'.hom ▷ L₂.cycles q) ≫
        (K'.homologyπ k ⊗ₘ L₂.homologyπ q) ≫
        HomologicalComplex.homologyCross K' L₂ k q (k + q) rfl := by
    have hnatC : (HomologicalComplex.tensorObj KW L₁).homologyπ (k + q) ≫
          HomologicalComplex.homologyMap chainTot (k + q) =
        HomologicalComplex.cyclesMap chainTot (k + q) ≫
          (HomologicalComplex.tensorObj K' L₂).homologyπ (k + q) :=
      HomologicalComplex.homologyπ_naturality chainTot (k + q)
    rw [HomologicalComplex.homologyπ_tensorHom_homologyCross_assoc, hnatC,
      ← Category.assoc (HomologicalComplex.cyclesCross KW L₁ k q (k + q) rfl),
      ← Category.assoc (a₂ ▷ L₁.cycles q), hcyc, Category.assoc, Category.assoc,
      Category.assoc, HomologicalComplex.homologyπ_tensorHom_homologyCross]
  have h1 :
      (a₁ ▷ L₁.cycles q) ≫ M_cyc ≫ (iK'.hom ▷ L₂.cycles q) ≫
        (K'.homologyπ k ⊗ₘ L₂.homologyπ q) =
      (a₁ ≫ (SSet.chainComplexMap (TopCat.toSSet.map ψ) (ModuleCat.of R R)).f k ≫ α ≫
          iK'.hom ≫ K'.homologyπ k) ⊗ₘ (L₁.homologyπ q ≫ T') := by
    have hswap : (iK'.hom ▷ L₂.cycles q) ≫ (K'.homologyπ k ⊗ₘ L₂.homologyπ q) =
        (K'.X k ◁ L₂.homologyπ q) ≫ ((iK'.hom ≫ K'.homologyπ k) ▷ L₂.homology q) := by
      rw [whiskerRight_comp_tensorHom, tensorHom_def']
    rw [hswap, reassoc_of% hB, whiskerRight_comp_tensorHom_assoc,
      tensorHom_comp_whiskerRight, Category.assoc, Category.assoc]
  have hπψ :
      a₁ ≫ (SSet.chainComplexMap (TopCat.toSSet.map ψ) (ModuleCat.of R R)).f k ≫ α ≫
        iK'.hom ≫ K'.homologyπ k =
      a₂ ≫ KW.homologyπ k ≫ ψH ≫ HomologicalComplex.homologyMap e.hom k := by
    have hnatπ : (SSet.chainComplexMap (TopCat.toSSet.map ψ) (ModuleCat.of R R)).f k ≫
          (PB.singularChainComplexπ (ModuleCat.of R R)).f k =
        (PW.singularChainComplexπ (ModuleCat.of R R)).f k ≫
          (TopPair.singularChainComplexMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R)).f k := by
      have h := congrArg (fun φ ↦ φ.f k)
        (TopPair.singularChainComplexπ_pair_naturality
          (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R))
      rw [TopPair.ofSubsetMap_fst] at h
      exact h
    have hfac : a₁ ≫ (SSet.chainComplexMap (TopCat.toSSet.map ψ) (ModuleCat.of R R)).f k ≫ α =
        a₂ ≫ KW.iCycles k ≫
          (TopPair.singularChainComplexMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R)).f k ≫
          e.hom.f k := by
      refine (congrArg (a₁ ≫ ·)
        (((Category.assoc _ _ _).symm.trans (hnatπ =≫ e.hom.f k)).trans
          (Category.assoc _ _ _))).trans ?_
      exact ((Category.assoc a₁ _ _).symm.trans (hpb =≫ _)).trans (Category.assoc a₂ _ _)
    rw [reassoc_of% hfac]
    congr 1
    have hcm : KW.iCycles k ≫
        (TopPair.singularChainComplexMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R)).f k ≫
        e.hom.f k =
      HomologicalComplex.cyclesMap
        (TopPair.singularChainComplexMap (TopPair.ofSubsetMap ψ hψ) (ModuleCat.of R R) ≫ e.hom) k ≫
        K'.iCycles k := by
      rw [HomologicalComplex.cyclesMap_i, HomologicalComplex.comp_f]
    have hiK'_id : K'.iCycles k ≫ iK'.hom = 𝟙 (K'.cycles k) :=
      Iso.hom_inv_id (asIso (K'.iCycles k))
    rw [reassoc_of% hcm, reassoc_of% hiK'_id, ← HomologicalComplex.homologyπ_naturality,
      HomologicalComplex.homologyMap_comp]
  rw [hL_eval, reassoc_of% h1, hπψ]
  change ((a₂ ≫ KW.homologyπ k ≫ ψH ≫ HomologicalComplex.homologyMap e.hom k) ⊗ₘ
      (L₁.homologyπ q ≫ T')) ≫ HomologicalComplex.homologyCross K' L₂ k q (k + q) rfl =
    (a₂ ▷ L₁.cycles q) ≫ (KW.homologyπ k ⊗ₘ L₁.homologyπ q) ≫ (ψH ⊗ₘ T') ≫
      (HomologicalComplex.homologyMap e.hom k ▷ L₂.homology q) ≫
      HomologicalComplex.homologyCross K' L₂ k q (k + q) rfl
  simp only [whiskerRight_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_whiskerRight_assoc]

end SkewBallEval

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

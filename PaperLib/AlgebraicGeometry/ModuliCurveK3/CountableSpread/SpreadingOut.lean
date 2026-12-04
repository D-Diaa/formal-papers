/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.K3DerivedBridge

import PaperLib.AlgebraicGeometry.ModuliCurveK3.CountableSpread.FgSubalgLimit
import PaperLib.AlgebraicGeometry.ModuliCurveK3.CountableSpread.VeryGeneralPoint
import PaperLib.AlgebraicGeometry.ModuliCurveK3.ProjectiveBaseChange

/-!
# Spreading Out Fiber Isomorphisms to a Finite Extension of the Function Field

Combines countable-subfield descent for projective subschemes (`ProjectiveBaseChange`), very
general complex points (`CountableSpread.VeryGeneralPoint`), and cofiltered-limit spreading out
(`CountableSpread.FgSubalgLimit`) to produce a finite extension `K' / ℂ(B)` over which the
generic fibers of two families over a smooth complex curve are isomorphic.

## Main declarations

* `AlgebraicGeometry.exists_finiteExtension_iso_genericFiber`: spreads an isomorphism on
  uncountably many complex fibers over a smooth integral complex curve to a finite extension
  `K' / ℂ(B)` of the function field.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry

section SpreadingOut

private lemma nontrivial_tensorProduct_fields {K₀ F L : Type 0} [Field K₀] [Field F] [Field L]
    [Algebra K₀ F] [Algebra K₀ L] : Nontrivial (TensorProduct K₀ F L) := by
  let bF := Module.Basis.ofVectorSpace K₀ F
  let bL := Module.Basis.ofVectorSpace K₀ L
  have h1F : bF.repr (1 : F) ≠ 0 := fun h ↦
    one_ne_zero (bF.repr.injective (h.trans (map_zero _).symm))
  have h1L : bL.repr (1 : L) ≠ 0 := fun h ↦
    one_ne_zero (bL.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h1F
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp h1L
  let ψ : TensorProduct K₀ F L →ₗ[K₀] K₀ :=
    (LinearMap.mul' K₀ K₀).comp (TensorProduct.map (bF.coord i) (bL.coord j))
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg ψ h
  rw [map_zero] at h1
  change bF.coord i (1 : F) * bL.coord j (1 : L) = 0 at h1
  exact mul_ne_zero hi hj h1

private theorem exists_finite_extension_of_fgSubalg
    (K₀ F : Type 0) [Field K₀] [Field F] [Algebra K₀ F]
    (C : Type 0) [CommRing C] [Nontrivial C] [Algebra K₀ C] [Algebra.FiniteType K₀ C] :
    ∃ (K' : Type 0) (_ : Field K') (_ : Algebra F K') (_ : Module.Finite F K')
      (σC : C →+* K'),
      σC.comp (algebraMap K₀ C) = (algebraMap F K').comp (algebraMap K₀ F) := by
  obtain ⟨𝔫, h𝔫⟩ := Ideal.exists_maximal C
  let L := C ⧸ 𝔫
  let _ : Field L := Ideal.Quotient.field 𝔫
  have _ : Algebra.FiniteType K₀ L :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K₀ 𝔫) Ideal.Quotient.mk_surjective
  have _ : Module.Finite K₀ L := finite_of_finite_type_of_isJacobsonRing K₀ L
  let T := TensorProduct K₀ F L
  have _ : Nontrivial T := nontrivial_tensorProduct_fields (K₀ := K₀) (F := F) (L := L)
  obtain ⟨𝔮, h𝔮⟩ := Ideal.exists_maximal T
  let K' := T ⧸ 𝔮
  let _ : Field K' := Ideal.Quotient.field 𝔮
  have _ : Module.Finite F T := inferInstance
  have _ : Module.Finite F K' :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F 𝔮).toLinearMap Ideal.Quotient.mk_surjective
  let σC : C →+* K' :=
    ((Ideal.Quotient.mk 𝔮).comp (Algebra.TensorProduct.includeRight : L →ₐ[K₀] T).toRingHom).comp
      (Ideal.Quotient.mk 𝔫)
  refine ⟨K', inferInstance, inferInstance, inferInstance, σC, ?_⟩
  ext x
  change Ideal.Quotient.mk 𝔮 (1 ⊗ₜ[K₀] algebraMap K₀ L x) =
    Ideal.Quotient.mk 𝔮 (algebraMap K₀ F x ⊗ₜ[K₀] 1)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']

/-- **Spreading out generic isomorphism over a smooth complex curve**:
given a smooth, integral, separated, locally of finite type `1`-dimensional complex scheme `B`
(`hdim`), an excluded complex point `b₀ : ComplexPoint B`, `Spec ℂ`-schemes `𝒳₁, 𝒳₂` with
morphisms `f₁ : 𝒳₁ ⟶ B` and `f₂ : 𝒳₂ ⟶ B` compatible with the `Spec ℂ`-structures (`hf₁_over`,
`hf₂_over`), and closed immersions `i₁`, `i₂` into `B ×_ℂ ℙ^{N₁}_ℂ` and `B ×_ℂ ℙ^{N₂}_ℂ` over `B`
(`hi₁`, `hi₂`), if uncountably many complex points `b ≠ b₀` have `ℂ`-isomorphic fibers
`schemeFiber f₁ b` and `schemeFiber f₂ b` (`hnc`), then there exists a finite field extension
`K' / B.functionField` over which the base changes `𝒳₁ ×_B Spec K'` and `𝒳₂ ×_B Spec K'` along
`Spec K' ⟶ Spec B.functionField ⟶ B` are isomorphic over `Spec K'`. -/
theorem exists_finiteExtension_iso_genericFiber
    {B 𝒳₁ 𝒳₂ : Scheme.{0}} [Scheme.Over B (Spec (.of ℂ))]
    [Scheme.Over 𝒳₁ (Spec (.of ℂ))] [Scheme.Over 𝒳₂ (Spec (.of ℂ))]
    [IsIntegral B] [IsSeparated (B ↘ Spec (.of ℂ))]
    [LocallyOfFiniteType (B ↘ Spec (.of ℂ))] [Smooth (B ↘ Spec (.of ℂ))]
    (hdim : topologicalKrullDim B = 1) (b₀ : ComplexPoint B)
    (f₁ : 𝒳₁ ⟶ B) (f₂ : 𝒳₂ ⟶ B)
    (hf₁_over : f₁ ≫ (B ↘ Spec (.of ℂ)) = (𝒳₁ ↘ Spec (.of ℂ)))
    (hf₂_over : f₂ ≫ (B ↘ Spec (.of ℂ)) = (𝒳₂ ↘ Spec (.of ℂ)))
    {N₁ N₂ : ℕ}
    (i₁ : 𝒳₁ ⟶ Limits.pullback (B ↘ Spec (.of ℂ))
      (projectiveSpace ℂ N₁ ↘ Spec (.of ℂ)))
    [IsClosedImmersion i₁] (hi₁ : i₁ ≫ Limits.pullback.fst _ _ = f₁)
    (i₂ : 𝒳₂ ⟶ Limits.pullback (B ↘ Spec (.of ℂ))
      (projectiveSpace ℂ N₂ ↘ Spec (.of ℂ)))
    [IsClosedImmersion i₂] (hi₂ : i₂ ≫ Limits.pullback.fst _ _ = f₂)
    (hnc : ¬ Set.Countable {b : ComplexPoint B |
      b ≠ b₀ ∧ AreSchemesIsoOver ℂ (schemeFiber f₁ b) (schemeFiber f₂ b)}) :
    ∃ (K' : Type 0) (_ : Field K') (_ : Algebra B.functionField K')
      (_ : Module.Finite B.functionField K'),
      let g : Spec (.of K') ⟶ B :=
        Spec.map (CommRingCat.ofHom (algebraMap B.functionField K')) ≫
          B.fromSpecStalk (genericPoint B)
      ∃ e : Limits.pullback f₁ g ≅ Limits.pullback f₂ g,
        e.hom ≫ Limits.pullback.snd f₂ g = Limits.pullback.snd f₁ g := by
  classical
  let _ := hf₁_over
  let _ := hf₂_over
  let p₀ : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  -- 1. Choose an affine open `U ∋ b₀` of `B` with Noetherian domain `A := Γ(B, U)`.
  obtain ⟨U, hU, hb₀U, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (b₀.1 p₀))
  have _ : Nonempty U := ⟨⟨b₀.1 p₀, hb₀U⟩⟩
  have hgen_mem : genericPoint B ∈ U :=
    ((genericPoint_spec B).specializes (Set.mem_univ _)).mem_open U.isOpen hb₀U
  let A := Γ(B, U)
  let gU : Spec (.of A) ⟶ B := hU.isoSpec.inv ≫ U.ι
  let ιA : CommRingCat.of ℂ ⟶ CommRingCat.of A :=
    (Scheme.Spec.preimage (gU ≫ (B ↘ Spec (.of ℂ)))).unop
  have hSpecιA : Spec.map ιA = gU ≫ (B ↘ Spec (.of ℂ)) := Scheme.Spec.map_preimage _
  let _ : Algebra ℂ A := ιA.hom.toAlgebra
  have hNoethA : IsNoetherianRing A := by
    have hLFT : LocallyOfFiniteType (Spec.map ιA) := by rw [hSpecιA]; infer_instance
    have _ : Algebra.FiniteType ℂ A :=
      RingHom.finiteType_algebraMap.mp
        ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hLFT)
    exact Algebra.FiniteType.isNoetherianRing ℂ A
  have _ : IsFractionRing A B.functionField :=
    functionField_isFractionRing_of_isAffineOpen B U hU
  -- 2. Pull back `𝒳₁, 𝒳₂` to `Spec A` and embed them in `ℙ^{N_i}_A`.
  let X₁A := Limits.pullback f₁ gU
  let X₂A := Limits.pullback f₂ gU
  let j₁ : X₁A ⟶ projectiveSpace A N₁ :=
    Limits.pullback.lift
      (Limits.pullback.fst f₁ gU ≫ i₁ ≫ Limits.pullback.snd _ _)
      (Limits.pullback.snd f₁ gU)
      (by
        rw [Category.assoc, Category.assoc, ← Limits.pullback.condition, ← Category.assoc i₁,
          hi₁, Limits.pullback.condition_assoc, ← hSpecιA]
        rfl) ≫ (projectiveSpaceBaseChangeIso ℂ A N₁).inv
  let j₂ : X₂A ⟶ projectiveSpace A N₂ :=
    Limits.pullback.lift
      (Limits.pullback.fst f₂ gU ≫ i₂ ≫ Limits.pullback.snd _ _)
      (Limits.pullback.snd f₂ gU)
      (by
        rw [Category.assoc, Category.assoc, ← Limits.pullback.condition, ← Category.assoc i₂,
          hi₂, Limits.pullback.condition_assoc, ← hSpecιA]
        rfl) ≫ (projectiveSpaceBaseChangeIso ℂ A N₂).inv
  have hj₁_over : j₁ ≫ (projectiveSpace A N₁ ↘ Spec (.of A)) =
      Limits.pullback.snd f₁ gU := by
    dsimp only [j₁]
    rw [Category.assoc, ← projectiveSpaceBaseChangeIso_hom_snd ℂ A N₁, Iso.inv_hom_id_assoc,
      Limits.pullback.lift_snd]
  have hj₂_over : j₂ ≫ (projectiveSpace A N₂ ↘ Spec (.of A)) =
      Limits.pullback.snd f₂ gU := by
    dsimp only [j₂]
    rw [Category.assoc, ← projectiveSpaceBaseChangeIso_hom_snd ℂ A N₂, Iso.inv_hom_id_assoc,
      Limits.pullback.lift_snd]
  have hClosed (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ B) (N : ℕ)
      (i : 𝒳 ⟶ Limits.pullback (B ↘ Spec (.of ℂ))
        (projectiveSpace ℂ N ↘ Spec (.of ℂ)))
      [IsClosedImmersion i] (hi : i ≫ Limits.pullback.fst _ _ = f) :
      IsClosedImmersion (Limits.pullback.lift
        (Limits.pullback.fst f gU ≫ i ≫ Limits.pullback.snd _ _)
        (Limits.pullback.snd f gU)
        (by
          rw [Category.assoc, Category.assoc, ← Limits.pullback.condition, ← Category.assoc i,
            hi, Limits.pullback.condition_assoc, ← hSpecιA]
          rfl) ≫ (projectiveSpaceBaseChangeIso ℂ A N).inv) := by
    let pB := Limits.pullback.fst (B ↘ Spec (.of ℂ)) (projectiveSpace ℂ N ↘ Spec (.of ℂ))
    have hSpecAlg : Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
        gU ≫ (B ↘ Spec (.of ℂ)) := hSpecιA
    let q : Limits.pullback pB gU ⟶
        Limits.pullback (projectiveSpace ℂ N ↘ Spec (.of ℂ))
          (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) :=
      Limits.pullback.lift (Limits.pullback.fst _ _ ≫ Limits.pullback.snd _ _)
        (Limits.pullback.snd _ _)
        (by rw [Category.assoc, ← Limits.pullback.condition, Limits.pullback.condition_assoc,
          hSpecAlg])
    have _ : IsIso q := by
      let qInv : Limits.pullback (projectiveSpace ℂ N ↘ Spec (.of ℂ))
            (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) ⟶
          Limits.pullback pB gU :=
        Limits.pullback.lift
          (Limits.pullback.lift (Limits.pullback.snd _ _ ≫ gU) (Limits.pullback.fst _ _)
            (by rw [Category.assoc, ← hSpecAlg, ← Limits.pullback.condition]))
          (Limits.pullback.snd _ _)
          (by simp [pB])
      refine ⟨⟨qInv, ?_, ?_⟩⟩
      · apply Limits.pullback.hom_ext
        · apply Limits.pullback.hom_ext
          · simp only [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd_assoc,
              Category.id_comp, q, qInv]
            exact (Limits.pullback.condition (f := pB) (g := gU)).symm
          · simp [q, qInv]
        · simp [q, qInv]
      · apply Limits.pullback.hom_ext <;> simp [q, qInv]
    let m : Limits.pullback f gU ⟶ Limits.pullback pB gU :=
      Limits.pullback.map f gU pB gU i (𝟙 _) (𝟙 B) (by simp [pB, hi]) (by simp)
    have hpb_outer :
        IsPullback (Limits.pullback.fst f gU) (m ≫ Limits.pullback.snd pB gU) (i ≫ pB) gU := by
      simpa only [m, Limits.pullback.lift_snd, Category.comp_id, pB, hi] using
        IsPullback.of_hasPullback f gU
    have hm_pb : IsPullback (Limits.pullback.fst f gU) m i (Limits.pullback.fst pB gU) :=
      IsPullback.of_bot hpb_outer (by simp [m]) (IsPullback.of_hasPullback pB gU)
    have _ : IsClosedImmersion m := MorphismProperty.of_isPullback hm_pb inferInstance
    have hfac : m ≫ q ≫ (projectiveSpaceBaseChangeIso ℂ A N).inv =
        Limits.pullback.lift
          (Limits.pullback.fst f gU ≫ i ≫ Limits.pullback.snd _ _)
          (Limits.pullback.snd f gU)
          (by
            rw [Category.assoc, Category.assoc, ← Limits.pullback.condition, ← Category.assoc i,
              hi, Limits.pullback.condition_assoc, ← hSpecιA]
            rfl) ≫ (projectiveSpaceBaseChangeIso ℂ A N).inv := by
      rw [← Category.assoc]
      congr 1
      apply Limits.pullback.hom_ext <;> simp [m, q]
    rw [← hfac]
    infer_instance
  have _ : IsClosedImmersion j₁ := hClosed 𝒳₁ f₁ N₁ i₁ hi₁
  have _ : IsClosedImmersion j₂ := hClosed 𝒳₂ f₂ N₂ i₂ hi₂
  -- 3. Descend both closed subschemes to a countable subring `A₀ ⊆ A` and `K₀ = Frac(A₀)`.
  obtain ⟨S₁, hS₁⟩ := exists_finset_coeffs_of_closedImmersion j₁
  obtain ⟨S₂, hS₂⟩ := exists_finset_coeffs_of_closedImmersion j₂
  obtain ⟨A₀, hSsub, _⟩ := countable_subring_of_finset (S₁ ∪ S₂)
  have hcomap₁ := hS₁ A₀ (Finset.coe_subset.mpr Finset.subset_union_left |>.trans hSsub)
  have hcomap₂ := hS₂ A₀ (Finset.coe_subset.mpr Finset.subset_union_right |>.trans hSsub)
  obtain ⟨g₁₀, hpb₁₀⟩ := isPullback_baseChange_of_closedImmersion A₀ j₁ hcomap₁
  obtain ⟨g₂₀, hpb₂₀⟩ := isPullback_baseChange_of_closedImmersion A₀ j₂ hcomap₂
  let I₁₀ := j₁.ker.map (projectiveSpaceMap A₀ A N₁)
  let I₂₀ := j₂.ker.map (projectiveSpaceMap A₀ A N₂)
  let f₁₀ : I₁₀.subscheme ⟶ Spec (.of A₀) :=
    I₁₀.subschemeι ≫ (projectiveSpace A₀ N₁ ↘ Spec (.of A₀))
  let f₂₀ : I₂₀.subscheme ⟶ Spec (.of A₀) :=
    I₂₀.subschemeι ≫ (projectiveSpace A₀ N₂ ↘ Spec (.of A₀))
  let K₀ := FractionRing A₀
  have _ : IsProper f₁₀ := inferInstance
  have _ : IsProper f₂₀ := inferInstance
  have _ : IsProper (Limits.pullback.snd f₁₀
      (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀)))) := inferInstance
  have _ : IsProper (Limits.pullback.snd f₂₀
      (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀)))) := inferInstance
  -- 4. Pick very general `b₁ ∈ W ∩ U(ℂ)` with injective `A₀ → A → ℂ`, giving `K₀ ↪ ℂ`.
  obtain ⟨b₁, _, ev, ⟨_, hb₁_iso⟩, hev_eq, hev_inj⟩ :=
    exists_very_general_point hdim hU A₀ hnc
  let ι₀ : K₀ →+* ℂ := IsLocalization.lift (M := nonZeroDivisors A₀)
    (g := ev.comp A₀.subtype) (fun y ↦ isUnit_iff_ne_zero.mpr fun h ↦
      nonZeroDivisors.ne_zero y.2 (hev_inj (h.trans (map_zero _).symm)))
  let _ : Algebra K₀ ℂ := ι₀.toAlgebra
  have hι₀_comp : ι₀.comp (algebraMap A₀ K₀) = ev.comp A₀.subtype := by
    ext a
    exact IsLocalization.lift_eq _ a
  have hfib_iso : ∀ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ B) (X₀ : Scheme.{0})
      (f₀ : X₀ ⟶ Spec (.of A₀)) (gA : Limits.pullback f gU ⟶ X₀)
      (hpbA : IsPullback gA (Limits.pullback.snd f gU) f₀
        (Spec.map (CommRingCat.ofHom A₀.subtype))),
      ∃ e : schemeFiber f b₁ ≅
          Limits.pullback
            (Limits.pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
            (Spec.map (CommRingCat.ofHom (algebraMap K₀ ℂ))),
        e.hom ≫ Limits.pullback.snd _ _ = (schemeFiber f b₁ ↘ Spec (.of ℂ)) := by
    intro 𝒳 f X₀ f₀ gA hpbA
    have hpb_b₁ : IsPullback (Limits.pullback.fst (Limits.pullback.snd f gU)
          (Spec.map (CommRingCat.ofHom ev)) ≫ Limits.pullback.fst f gU)
        (Limits.pullback.snd (Limits.pullback.snd f gU) (Spec.map (CommRingCat.ofHom ev)))
        f b₁.1 := by
      have h := (IsPullback.of_hasPullback (Limits.pullback.snd f gU)
        (Spec.map (CommRingCat.ofHom ev))).paste_horiz (IsPullback.of_hasPullback f gU)
      simpa only [gU, hev_eq] using h
    have hpb_A₀ : IsPullback (Limits.pullback.fst (Limits.pullback.snd f gU)
          (Spec.map (CommRingCat.ofHom ev)) ≫ gA)
        (Limits.pullback.snd (Limits.pullback.snd f gU) (Spec.map (CommRingCat.ofHom ev)))
        f₀ (Spec.map (CommRingCat.ofHom (ev.comp A₀.subtype))) := by
      have h := (IsPullback.of_hasPullback (Limits.pullback.snd f gU)
        (Spec.map (CommRingCat.ofHom ev))).paste_horiz hpbA
      simpa only [← Spec.map_comp, ← CommRingCat.ofHom_comp] using h
    have hpb_K₀ : IsPullback
        (Limits.pullback.fst (Limits.pullback.snd f₀
            (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
          (Spec.map (CommRingCat.ofHom (algebraMap K₀ ℂ))) ≫
          Limits.pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
        (Limits.pullback.snd (Limits.pullback.snd f₀
            (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
          (Spec.map (CommRingCat.ofHom (algebraMap K₀ ℂ))))
        f₀ (Spec.map (CommRingCat.ofHom (ev.comp A₀.subtype))) := by
      have h := (IsPullback.of_hasPullback
        (Limits.pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
        (Spec.map (CommRingCat.ofHom (algebraMap K₀ ℂ)))).paste_horiz
        (IsPullback.of_hasPullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
      simpa only [← Spec.map_comp, ← CommRingCat.ofHom_comp,
        show (algebraMap K₀ ℂ).comp (algebraMap A₀ K₀) = ev.comp A₀.subtype from hι₀_comp] using h
    let e : schemeFiber f b₁ ≅
        Limits.pullback
          (Limits.pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
          (Spec.map (CommRingCat.ofHom (algebraMap K₀ ℂ))) :=
      hpb_b₁.isoPullback.symm ≪≫ hpb_A₀.isoPullback ≪≫ hpb_K₀.isoPullback.symm
    refine ⟨e, ?_⟩
    change (hpb_b₁.isoPullback.inv ≫ hpb_A₀.isoPullback.hom ≫ hpb_K₀.isoPullback.inv) ≫
      Limits.pullback.snd _ _ = Limits.pullback.snd f b₁.1
    rw [Category.assoc, Category.assoc]
    have h1 : hpb_K₀.isoPullback.inv ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ := by
      rw [Iso.inv_comp_eq]; exact hpb_K₀.isoPullback_hom_snd.symm
    have h2 : hpb_A₀.isoPullback.hom ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ :=
      hpb_A₀.isoPullback_hom_snd
    have h3 : hpb_b₁.isoPullback.inv ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ := by
      rw [Iso.inv_comp_eq]; exact hpb_b₁.isoPullback_hom_snd.symm
    rw [h1, h2, h3]
  have hpb₁₀' : IsPullback g₁₀ (Limits.pullback.snd f₁ gU) f₁₀
      (Spec.map (CommRingCat.ofHom A₀.subtype)) := by
    simpa only [hj₁_over] using hpb₁₀
  have hpb₂₀' : IsPullback g₂₀ (Limits.pullback.snd f₂ gU) f₂₀
      (Spec.map (CommRingCat.ofHom A₀.subtype)) := by
    simpa only [hj₂_over] using hpb₂₀
  obtain ⟨e₁ℂ, he₁ℂ⟩ :=
    hfib_iso 𝒳₁ f₁ I₁₀.subscheme f₁₀ g₁₀ hpb₁₀'
  obtain ⟨e₂ℂ, he₂ℂ⟩ :=
    hfib_iso 𝒳₂ f₂ I₂₀.subscheme f₂₀ g₂₀ hpb₂₀'
  obtain ⟨eFib, heFib⟩ := hb₁_iso
  let eℂ : Limits.pullback (Limits.pullback.snd f₁₀
        (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
        (Spec.map (CommRingCat.ofHom (algebraMap K₀ ℂ))) ≅
      Limits.pullback (Limits.pullback.snd f₂₀
        (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
        (Spec.map (CommRingCat.ofHom (algebraMap K₀ ℂ))) :=
    e₁ℂ.symm ≪≫ eFib ≪≫ e₂ℂ
  have heℂ : eℂ.hom ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ := by
    dsimp only [eℂ, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, he₂ℂ, heFib, Iso.inv_comp_eq, he₁ℂ]
  -- 5. Spread the `ℂ`-iso to `C ⊆ ℂ`, quotient to `L = C ⧸ 𝔫`, set `K' = (ℂ(B) ⊗ L) ⧸ 𝔮`.
  obtain ⟨C, eC, heC⟩ := exists_fgSubalg_iso_of_complex_iso K₀
    (Limits.pullback.snd f₁₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
    (Limits.pullback.snd f₂₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
    eℂ heℂ
  let ιK₀F : K₀ →+* B.functionField := IsLocalization.lift (M := nonZeroDivisors A₀)
    (g := (algebraMap A B.functionField).comp A₀.subtype) (fun y ↦
      isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors _
        (IsFractionRing.injective A B.functionField)
        (mem_nonZeroDivisors_of_ne_zero fun h ↦
          nonZeroDivisors.ne_zero y.2 (Subtype.ext h))))
  let _ : Algebra K₀ B.functionField := ιK₀F.toAlgebra
  have hιK₀F_comp :
      ιK₀F.comp (algebraMap A₀ K₀) = (algebraMap A B.functionField).comp A₀.subtype := by
    ext a
    exact IsLocalization.lift_eq _ a
  have _ : Algebra.FiniteType K₀ C.1 := C.2
  obtain ⟨K', _, _, _, σC, hσ_compat⟩ :=
    exists_finite_extension_of_fgSubalg K₀ B.functionField C.1
  let g : Spec (.of K') ⟶ B :=
    Spec.map (CommRingCat.ofHom (algebraMap B.functionField K')) ≫
      B.fromSpecStalk (genericPoint B)
  have hgenU :
      Spec.map (B.presheaf.germ U (genericPoint B) hgen_mem) ≫ gU =
        B.fromSpecStalk (genericPoint B) :=
    hU.fromSpecStalk_eq_fromSpecStalk hgen_mem
  let σA : A →+* K' := (algebraMap B.functionField K').comp (algebraMap A B.functionField)
  have hg_eq : Spec.map (CommRingCat.ofHom σA) ≫ gU = g := by
    dsimp only [g]
    let germA : CommRingCat.of A ⟶ CommRingCat.of B.functionField :=
      B.presheaf.germ U (genericPoint B) hgen_mem
    have hgerm : CommRingCat.ofHom σA =
        germA ≫ CommRingCat.ofHom (algebraMap B.functionField K') := rfl
    rw [hgerm, Spec.map_comp, Category.assoc]
    exact congrArg (Spec.map (CommRingCat.ofHom (algebraMap B.functionField K')) ≫ ·) hgenU
  have hσ_A₀ :
      (σC.comp (algebraMap K₀ C.1)).comp (algebraMap A₀ K₀) = σA.comp A₀.subtype := by
    rw [hσ_compat, RingHom.comp_assoc]
    exact congrArg (RingHom.comp (algebraMap B.functionField K')) hιK₀F_comp
  have hbase_iso : ∀ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ B) (X₀ : Scheme.{0})
      (f₀ : X₀ ⟶ Spec (.of A₀)) (gA : Limits.pullback f gU ⟶ X₀)
      (hpbA : IsPullback gA (Limits.pullback.snd f gU) f₀
        (Spec.map (CommRingCat.ofHom A₀.subtype))),
      ∃ e : Limits.pullback f g ≅
          Limits.pullback
            (Limits.pullback.snd
              (Limits.pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
              (Spec.map (CommRingCat.ofHom (algebraMap K₀ C.1))))
            (Spec.map (CommRingCat.ofHom σC)),
        e.hom ≫ Limits.pullback.snd _ _ = Limits.pullback.snd f g := by
    intro 𝒳 f X₀ f₀ gA hpbA
    have hpb_g : IsPullback (Limits.pullback.fst (Limits.pullback.snd f gU)
          (Spec.map (CommRingCat.ofHom σA)) ≫ Limits.pullback.fst f gU)
        (Limits.pullback.snd (Limits.pullback.snd f gU) (Spec.map (CommRingCat.ofHom σA)))
        f g := by
      have h := (IsPullback.of_hasPullback (Limits.pullback.snd f gU)
        (Spec.map (CommRingCat.ofHom σA))).paste_horiz (IsPullback.of_hasPullback f gU)
      simpa only [hg_eq] using h
    have hpb_A₀ : IsPullback (Limits.pullback.fst (Limits.pullback.snd f gU)
          (Spec.map (CommRingCat.ofHom σA)) ≫ gA)
        (Limits.pullback.snd (Limits.pullback.snd f gU) (Spec.map (CommRingCat.ofHom σA)))
        f₀ (Spec.map (CommRingCat.ofHom (σA.comp A₀.subtype))) := by
      have h := (IsPullback.of_hasPullback (Limits.pullback.snd f gU)
        (Spec.map (CommRingCat.ofHom σA))).paste_horiz hpbA
      simpa only [← Spec.map_comp, ← CommRingCat.ofHom_comp] using h
    have hpb_C : IsPullback
        (Limits.pullback.fst _ (Spec.map (CommRingCat.ofHom σC)) ≫
          Limits.pullback.fst _ (Spec.map (CommRingCat.ofHom (algebraMap K₀ C.1))) ≫
          Limits.pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
        (Limits.pullback.snd
          (Limits.pullback.snd
            (Limits.pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
            (Spec.map (CommRingCat.ofHom (algebraMap K₀ C.1))))
          (Spec.map (CommRingCat.ofHom σC)))
        f₀ (Spec.map (CommRingCat.ofHom (σA.comp A₀.subtype))) := by
      have h1 := (IsPullback.of_hasPullback
        (Limits.pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
        (Spec.map (CommRingCat.ofHom (algebraMap K₀ C.1)))).paste_horiz
        (IsPullback.of_hasPullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
      have h2 := (IsPullback.of_hasPullback
        (Limits.pullback.snd
          (Limits.pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
          (Spec.map (CommRingCat.ofHom (algebraMap K₀ C.1))))
        (Spec.map (CommRingCat.ofHom σC))).paste_horiz h1
      simpa only [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← RingHom.comp_assoc, hσ_A₀] using h2
    let e := hpb_g.isoPullback.symm ≪≫ hpb_A₀.isoPullback ≪≫ hpb_C.isoPullback.symm
    refine ⟨e, ?_⟩
    dsimp only [e, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc]
    have h1 : hpb_C.isoPullback.inv ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ := by
      rw [Iso.inv_comp_eq]; exact hpb_C.isoPullback_hom_snd.symm
    have h2 : hpb_A₀.isoPullback.hom ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ :=
      hpb_A₀.isoPullback_hom_snd
    have h3 : hpb_g.isoPullback.inv ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ := by
      rw [Iso.inv_comp_eq]; exact hpb_g.isoPullback_hom_snd.symm
    rw [h1, h2, h3]
  obtain ⟨e₁K', he₁K'⟩ :=
    hbase_iso 𝒳₁ f₁ I₁₀.subscheme f₁₀ g₁₀ hpb₁₀'
  obtain ⟨e₂K', he₂K'⟩ :=
    hbase_iso 𝒳₂ f₂ I₂₀.subscheme f₂₀ g₂₀ hpb₂₀'
  let eMid : Limits.pullback
        (Limits.pullback.snd
          (Limits.pullback.snd f₁₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
          (Spec.map (CommRingCat.ofHom (algebraMap K₀ C.1))))
        (Spec.map (CommRingCat.ofHom σC)) ≅
      Limits.pullback
        (Limits.pullback.snd
          (Limits.pullback.snd f₂₀ (Spec.map (CommRingCat.ofHom (algebraMap A₀ K₀))))
          (Spec.map (CommRingCat.ofHom (algebraMap K₀ C.1))))
        (Spec.map (CommRingCat.ofHom σC)) :=
    { hom := Limits.pullback.map _ _ _ _ eC.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]; exact heC.symm) (by simp)
      inv := Limits.pullback.map _ _ _ _ eC.inv (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]; exact ((Iso.inv_comp_eq eC).mpr heC.symm).symm) (by simp)
      hom_inv_id := by apply Limits.pullback.hom_ext <;> simp
      inv_hom_id := by apply Limits.pullback.hom_ext <;> simp }
  refine ⟨K', inferInstance, inferInstance, inferInstance,
    e₁K' ≪≫ eMid ≪≫ e₂K'.symm, ?_⟩
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Category.assoc]
  have h2 : e₂K'.inv ≫ Limits.pullback.snd f₂ g = Limits.pullback.snd _ _ := by
    rw [Iso.inv_comp_eq, he₂K']
  rw [h2]
  dsimp only [eMid]
  rw [Limits.pullback.lift_snd, Category.comp_id, he₁K']

end SpreadingOut

end AlgebraicGeometry

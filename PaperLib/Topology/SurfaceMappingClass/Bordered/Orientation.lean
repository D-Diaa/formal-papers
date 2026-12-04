module

public import PaperLib.Topology.SurfaceMappingClass.Bordered.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear

/-!
# Capping Homomorphism and Local-Homology Orientation Character on Bordered Surfaces

This module builds the (under standard Lean axioms) capping homomorphism
$\mathrm{Mod}(\Sigma_g^1) \to \mathrm{Mod}^\pm(\Sigma_{g,1})$ and the (under standard Lean axioms)
orientation
character $\varepsilon : \mathrm{Mod}^\pm(\Sigma_{g,1}) \to \{\pm 1\}$ via one-point
compactification extension and local singular homology at the puncture
$H_2(\Sigma_g, \Sigma_g \setminus \{p_0\}; \mathbb{Z}) \cong \mathbb{Z}$.

## Main declarations

- `TopologicalSpace.cappingHomeo`, `TopologicalSpace.cappingHomeoHom`,
  `TopologicalSpace.cappingHom`, `TopologicalSpace.cappingHom_boundaryTwist`,
  `TopologicalSpace.cappingHom_conjReflBorderedAut`
- `TopologicalSpace.puncturePointClosed`, `TopologicalSpace.extendPuncture`,
  `TopologicalSpace.extendPunctureHom`, `TopologicalSpace.puncturedOrientationHom`,
  `TopologicalSpace.orientedPuncturedMod`, `TopologicalSpace.cappingHom_mem_orientedPuncturedMod`,
  `TopologicalSpace.cappingOrientedHom`,
  `TopologicalSpace.puncturedOrientationHom_conjReflPunctured`,
  `TopologicalSpace.conjReflPunctured_notMem_orientedPuncturedMod`,
  `TopologicalSpace.index_orientedPuncturedMod`,
  `TopologicalSpace.closure_orientedPuncturedMod_conjReflPunctured`,
  `TopologicalSpace.conjPuncturedAut`,
  `TopologicalSpace.cappingOrientedHom_conjReflBorderedAut`

## Source correspondence

- Capping homomorphism, boundary-twist annihilation, and reflection equivariance:
  `TopologicalSpace.cappingHomeo`, `TopologicalSpace.cappingHomeoHom`,
  `TopologicalSpace.cappingHom`, `TopologicalSpace.cappingHom_boundaryTwist`,
  `TopologicalSpace.cappingHom_conjReflBorderedAut`.
- One-point compactification extension, local-homology orientation character, index-2 oriented
  subgroup, and conjugation action:
  `TopologicalSpace.puncturePointClosed`, `TopologicalSpace.extendPuncture`,
  `TopologicalSpace.extendPunctureHom`, `TopologicalSpace.puncturedOrientationHom`,
  `TopologicalSpace.orientedPuncturedMod`, `TopologicalSpace.cappingHom_mem_orientedPuncturedMod`,
  `TopologicalSpace.cappingOrientedHom`,
  `TopologicalSpace.puncturedOrientationHom_conjReflPunctured`,
  `TopologicalSpace.index_orientedPuncturedMod`,
  `TopologicalSpace.closure_orientedPuncturedMod_conjReflPunctured`,
  `TopologicalSpace.conjPuncturedAut`,
  `TopologicalSpace.cappingOrientedHom_conjReflBorderedAut`.
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### 1. The Capping Homomorphism -/

private abbrev BorderedFix (g : ℕ) : Type :=
  fixingSubgroup (StandardSurface g 1 0 ≃ₜ StandardSurface g 1 0) (standardBoundary g 1 0)

private def borderedToPunctured (g : ℕ) (x : StandardSurface g 1 0) : StandardSurface g 0 1 :=
  ⟨x.1, standardSurfaceSet_one_zero_subset_zero_one g x.2⟩

private lemma continuous_borderedToPunctured (g : ℕ) : Continuous (borderedToPunctured g) :=
  continuous_subtype_val.subtype_mk _

private def outerRegion (g : ℕ) : Set (StandardSurface g 0 1) :=
  {x | x.1 ∈ standardSurfaceSet g 1 0}

private def innerCapRegion (g : ℕ) : Set (StandardSurface g 0 1) :=
  {x | x.1.1.2 = 1 ∧ x.1.1.1 ∈ Metric.closedBall (diskCenter g 1 0 0) (diskRadius 1 0)}

private lemma isClosed_outerRegion (g : ℕ) : IsClosed (outerRegion g) := by
  have heq : outerRegion g =
      ({x : StandardSurface g 0 1 |
        0 < x.1.1.2 ∧ x.1.1.1 ∈ Metric.ball (diskCenter g 1 0 0) (diskRadius 1 0)})ᶜ := by
    ext x
    simp only [outerRegion, mem_ofPred_eq, mem_standardSurfaceSet_iff, Fin.forall_fin_one,
      Fin.forall_fin_zero, and_true, mem_compl_iff]
    refine not_congr ⟨fun ⟨ht, hb⟩ ↦ ⟨ht ▸ zero_lt_one, hb⟩, fun ⟨ht, hb⟩ ↦ ⟨?_, hb⟩⟩
    exact snd_eq_one_of_mem_closedBall_diskCenter (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [diskRadius_pos 1 0]) hb)) ht.le
  rw [heq]
  have hfst : Continuous fun x : StandardSurface g 0 1 ↦ x.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hsnd : Continuous fun x : StandardSurface g 0 1 ↦ x.1.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact ((isOpen_lt continuous_const hsnd).inter (Metric.isOpen_ball.preimage hfst)).isClosed_compl

private lemma isClosed_innerCapRegion (g : ℕ) : IsClosed (innerCapRegion g) := by
  have hfst : Continuous fun x : StandardSurface g 0 1 ↦ x.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hsnd : Continuous fun x : StandardSurface g 0 1 ↦ x.1.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact (isClosed_eq hsnd continuous_const).inter (Metric.isClosed_closedBall.preimage hfst)

private lemma outerRegion_union_innerCapRegion (g : ℕ) :
    outerRegion g ∪ innerCapRegion g = Set.univ := by
  ext x
  simp only [mem_union, outerRegion, innerCapRegion, mem_ofPred_eq, mem_univ, iff_true]
  by_cases h : x.1 ∈ standardSurfaceSet g 1 0
  · exact Or.inl h
  · right
    by_contra hnot
    refine h ((mem_standardSurfaceSet_iff g 1 0 x.1).mpr
      ⟨fun i ⟨ht, hball⟩ ↦ ?_, fun j ↦ Fin.elim0 j⟩)
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact hnot ⟨ht, Metric.ball_subset_closedBall hball⟩

private lemma mem_standardBoundary_of_mem_outer_inter_inner {g : ℕ}
    {x : StandardSurface g 0 1} (hx₁ : x ∈ outerRegion g) (hx₂ : x ∈ innerCapRegion g) :
    (⟨x.1, hx₁⟩ : StandardSurface g 1 0) ∈ standardBoundary g 1 0 := by
  rw [mem_standardBoundary_iff]
  refine ⟨0, hx₂.1, ?_⟩
  have hnb : x.1.1.1 ∉ Metric.ball (diskCenter g 1 0 0) (diskRadius 1 0) :=
    fun hb ↦ ((mem_standardSurfaceSet_iff g 1 0 x.1).mp hx₁).1 0 ⟨hx₂.1, hb⟩
  have hle : dist x.1.1.1 (diskCenter g 1 0 0) ≤ diskRadius 1 0 := Metric.mem_closedBall.mp hx₂.2
  have hge : diskRadius 1 0 ≤ dist x.1.1.1 (diskCenter g 1 0 0) :=
    not_lt.mp (Metric.mem_ball.not.mp hnb)
  exact Metric.mem_sphere.mpr (le_antisymm hle hge)

private def cappingFun (g : ℕ) (f : BorderedFix g) (x : StandardSurface g 0 1) :
    StandardSurface g 0 1 :=
  @dite _ (x.1 ∈ standardSurfaceSet g 1 0) (Classical.propDecidable _)
    (fun hx ↦ borderedToPunctured g (f.1 ⟨x.1, hx⟩)) (fun _ ↦ x)

private lemma cappingFun_of_mem_outer (g : ℕ) (f : BorderedFix g)
    {x : StandardSurface g 0 1} (hx : x ∈ outerRegion g) :
    cappingFun g f x = borderedToPunctured g (f.1 ⟨x.1, hx⟩) :=
  dite_eq_left hx

private lemma cappingFun_of_mem_inner (g : ℕ) (f : BorderedFix g)
    {x : StandardSurface g 0 1} (hx : x ∈ innerCapRegion g) :
    cappingFun g f x = x := by
  by_cases ho : x ∈ outerRegion g
  · rw [cappingFun_of_mem_outer g f ho]
    have hbd := mem_standardBoundary_of_mem_outer_inter_inner ho hx
    have hfix : f.1 ⟨x.1, ho⟩ = ⟨x.1, ho⟩ :=
      (mem_fixingSubgroup_iff (StandardSurface g 1 0 ≃ₜ StandardSurface g 1 0)).mp f.2 _ hbd
    exact Subtype.ext (congrArg (fun y : StandardSurface g 1 0 ↦ y.1) hfix)
  · exact dite_eq_right ho

private lemma cappingFun_one (g : ℕ) (x : StandardSurface g 0 1) : cappingFun g 1 x = x := by
  by_cases ho : x ∈ outerRegion g
  · rw [cappingFun_of_mem_outer g 1 ho]; rfl
  · exact dite_eq_right ho

private lemma cappingFun_mul (g : ℕ) (f₁ f₂ : BorderedFix g) (x : StandardSurface g 0 1) :
    cappingFun g (f₁ * f₂) x = cappingFun g f₁ (cappingFun g f₂ x) := by
  by_cases ho : x ∈ outerRegion g
  · have h2 : cappingFun g f₂ x = borderedToPunctured g (f₂.1 ⟨x.1, ho⟩) :=
      cappingFun_of_mem_outer g f₂ ho
    have ho2 : cappingFun g f₂ x ∈ outerRegion g := by rw [h2]; exact (f₂.1 ⟨x.1, ho⟩).2
    rw [cappingFun_of_mem_outer g (f₁ * f₂) ho, cappingFun_of_mem_outer g f₁ ho2]
    have hsub : (⟨(cappingFun g f₂ x).1, ho2⟩ : StandardSurface g 1 0) = f₂.1 ⟨x.1, ho⟩ :=
      Subtype.ext (congrArg (fun y : StandardSurface g 0 1 ↦ y.1) h2)
    rw [hsub]; rfl
  · have hi : x ∈ innerCapRegion g :=
      (outerRegion_union_innerCapRegion g ▸ Set.mem_univ x).resolve_left ho
    rw [cappingFun_of_mem_inner g (f₁ * f₂) hi, cappingFun_of_mem_inner g f₂ hi,
      cappingFun_of_mem_inner g f₁ hi]

private lemma continuous_cappingFun (g : ℕ) (f : BorderedFix g) : Continuous (cappingFun g f) := by
  have hcont_out : ContinuousOn (cappingFun g f) (outerRegion g) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (outerRegion g).domRestrict (cappingFun g f) =
        fun y : outerRegion g ↦ borderedToPunctured g (f.1 ⟨y.1.1, y.2⟩) := by
      ext y : 1; exact cappingFun_of_mem_outer g f y.2
    rw [heq]
    exact (continuous_borderedToPunctured g).comp
      (f.1.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  have hcont_in : ContinuousOn (cappingFun g f) (innerCapRegion g) :=
    continuousOn_id.congr fun _ hx ↦ cappingFun_of_mem_inner g f hx
  exact continuousOn_univ.mp (outerRegion_union_innerCapRegion g ▸
    hcont_out.union_of_isClosed hcont_in (isClosed_outerRegion g) (isClosed_innerCapRegion g))

/-- Capping a boundary-fixing self-homeomorphism `f` of `StandardSurface g 1 0` by the identity on
the punctured disk `0 < ‖z - c₀‖ < r` to obtain a self-homeomorphism of
`StandardSurface g 0 1`. -/
def cappingHomeo (g : ℕ)
    (f : fixingSubgroup (StandardSurface g 1 0 ≃ₜ StandardSurface g 1 0) (standardBoundary g 1 0)) :
    StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1 where
  toFun := cappingFun g f
  invFun := cappingFun g f⁻¹
  left_inv x := by rw [← cappingFun_mul, inv_mul_cancel, cappingFun_one]
  right_inv x := by rw [← cappingFun_mul, mul_inv_cancel, cappingFun_one]
  continuous_toFun := continuous_cappingFun g f
  continuous_invFun := continuous_cappingFun g f⁻¹

/-- On the outer bordered surface `StandardSurface g 1 0`, `cappingHomeo g f` agrees with `f`. -/
theorem cappingHomeo_apply_of_mem (g : ℕ)
    (f : fixingSubgroup (StandardSurface g 1 0 ≃ₜ StandardSurface g 1 0) (standardBoundary g 1 0))
    (x : StandardSurface g 1 0) :
    (cappingHomeo g f ⟨x.1, standardSurfaceSet_one_zero_subset_zero_one g x.2⟩).1 = (f.1 x).1 :=
  congrArg Subtype.val (cappingFun_of_mem_outer g f x.2)

/-- On the punctured closed cap disk `‖z - c₀‖ ≤ r, t = 1`, `cappingHomeo g f` is the identity. -/
theorem cappingHomeo_apply_of_closedBall (g : ℕ)
    (f : fixingSubgroup (StandardSurface g 1 0 ≃ₜ StandardSurface g 1 0) (standardBoundary g 1 0))
    {x : StandardSurface g 0 1} (ht : x.1.1.2 = 1)
    (hball : x.1.1.1 ∈ Metric.closedBall (diskCenter g 1 0 0) (diskRadius 1 0)) :
    cappingHomeo g f x = x :=
  cappingFun_of_mem_inner g f ⟨ht, hball⟩

/-- Group homomorphism `cappingHomeoHom g` sending `f ∈ Homeo(Σ_g^1, ∂Σ_g^1)` to
`cappingHomeo g f ∈ Homeo(Σ_{g,1})`. -/
def cappingHomeoHom (g : ℕ) :
    fixingSubgroup (StandardSurface g 1 0 ≃ₜ StandardSurface g 1 0) (standardBoundary g 1 0) →*
      (StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1) where
  toFun := cappingHomeo g
  map_one' := Homeomorph.ext fun x ↦ cappingFun_one g x
  map_mul' f₁ f₂ := Homeomorph.ext fun x ↦ cappingFun_mul g f₁ f₂ x

private lemma continuous_cappingAmbientSlice (g : ℕ)
    (Ψ : TauCeti.AmbientIsotopy (StandardSurface g 1 0))
    (hfix : ∀ t : I, ∀ a ∈ standardBoundary g 1 0, Ψ.toContinuousMap (t, a) = a) :
    Continuous fun p : I × StandardSurface g 0 1 ↦
      cappingHomeo g ⟨Ψ.homeomorph p.1,
        (mem_fixingSubgroup_iff _).mpr fun a ha ↦ by
          change Ψ.homeomorph p.1 a = a
          rw [TauCeti.AmbientIsotopy.homeomorph_apply]; exact hfix p.1 a ha⟩ p.2 := by
  let H : I × StandardSurface g 0 1 → StandardSurface g 0 1 := fun p ↦
    cappingHomeo g ⟨Ψ.homeomorph p.1,
      (mem_fixingSubgroup_iff _).mpr fun a ha ↦ by
        change Ψ.homeomorph p.1 a = a
        rw [TauCeti.AmbientIsotopy.homeomorph_apply]; exact hfix p.1 a ha⟩ p.2
  have hcov : ((Set.univ : Set I) ×ˢ outerRegion g) ∪
      ((Set.univ : Set I) ×ˢ innerCapRegion g) = Set.univ := by
    rw [← Set.prod_union, outerRegion_union_innerCapRegion, Set.univ_prod_univ]
  have hcont_out : ContinuousOn H ((Set.univ : Set I) ×ˢ outerRegion g) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : ((Set.univ : Set I) ×ˢ outerRegion g).domRestrict H =
        fun y : ((Set.univ : Set I) ×ˢ outerRegion g) ↦
          borderedToPunctured g (Ψ.toContinuousMap (y.1.1, ⟨y.1.2.1, y.2.2⟩)) := by
      ext y : 1
      change cappingFun g _ y.1.2 = _
      rw [cappingFun_of_mem_outer g _ y.2.2]; exact congrArg (borderedToPunctured g)
        (TauCeti.AmbientIsotopy.homeomorph_apply Ψ y.1.1 ⟨y.1.2.1, y.2.2⟩)
    rw [heq]
    exact (continuous_borderedToPunctured g).comp (Ψ.toContinuousMap.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)))
  have hcont_in : ContinuousOn H ((Set.univ : Set I) ×ˢ innerCapRegion g) :=
    continuous_snd.continuousOn.congr fun p hp ↦ cappingFun_of_mem_inner g _ hp.2
  exact continuousOn_univ.mp (hcov ▸ hcont_out.union_of_isClosed hcont_in
    (isClosed_univ.prod (isClosed_outerRegion g))
    (isClosed_univ.prod (isClosed_innerCapRegion g)))

private lemma cappingHomeo_mem_isotopyIdentitySubgroup_of_relIsotopic (g : ℕ) {f : BorderedFix g}
    (hf : f ∈ Homeomorph.relIsotopyIdentitySubgroup
      (StandardSurface g 1 0) (standardBoundary g 1 0)) :
    cappingHomeo g f ∈ Homeomorph.isotopyIdentitySubgroup (StandardSurface g 0 1) := by
  rw [Homeomorph.mem_relIsotopyIdentitySubgroup_iff,
    Homeomorph.isRelIsotopic_one_left_iff_exists_ambientIsotopy] at hf
  rw [Homeomorph.mem_isotopyIdentitySubgroup_iff]
  obtain ⟨Φ, hΦ_fin, hΦ_fix⟩ := hf
  have hΦ_symm_fix : ∀ t : I, ∀ a ∈ standardBoundary g 1 0,
      Φ.symm.toContinuousMap (t, a) = a := fun t a ha ↦ by
    have h' := congrArg (fun z ↦ Φ.symm.toContinuousMap (t, z)) (hΦ_fix t a ha)
    simpa [TauCeti.AmbientIsotopy.symm_apply_apply_slice] using h'.symm
  let capSlice (t : I) : BorderedFix g :=
    ⟨Φ.homeomorph t, (mem_fixingSubgroup_iff _).mpr fun a ha ↦ by
      change Φ.homeomorph t a = a
      rw [TauCeti.AmbientIsotopy.homeomorph_apply]; exact hΦ_fix t a ha⟩
  let capSliceSymm (t : I) : BorderedFix g :=
    ⟨Φ.symm.homeomorph t, (mem_fixingSubgroup_iff _).mpr fun a ha ↦ by
      change Φ.symm.homeomorph t a = a
      rw [TauCeti.AmbientIsotopy.homeomorph_apply]; exact hΦ_symm_fix t a ha⟩
  have hsymm_eq (t : I) : capSliceSymm t = (capSlice t)⁻¹ := by
    apply Subtype.ext; apply Homeomorph.ext; intro x
    change Φ.symm.homeomorph t x = (Φ.homeomorph t).symm x
    apply (Φ.homeomorph t).injective
    rw [(Φ.homeomorph t).apply_symm_apply, TauCeti.AmbientIsotopy.homeomorph_apply,
      TauCeti.AmbientIsotopy.homeomorph_apply]
    exact Φ.apply_symm_apply_slice t x
  have hcont_H := continuous_cappingAmbientSlice g Φ hΦ_fix
  have hcont_Hinv := continuous_cappingAmbientSlice g Φ.symm hΦ_symm_fix
  let totHomeo : (I × StandardSurface g 0 1) ≃ₜ (I × StandardSurface g 0 1) :=
    { toFun := fun p ↦ (p.1, cappingHomeo g (capSlice p.1) p.2)
      invFun := fun p ↦ (p.1, cappingHomeo g (capSliceSymm p.1) p.2)
      left_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl (by
        dsimp only; rw [hsymm_eq t]; exact (cappingHomeo g (capSlice t)).left_inv x)
      right_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl (by
        dsimp only; rw [hsymm_eq t]; exact (cappingHomeo g (capSlice t)).right_inv x)
      continuous_toFun := continuous_fst.prodMk hcont_H
      continuous_invFun := continuous_fst.prodMk hcont_Hinv }
  refine ⟨{ toContinuousMap := ⟨fun p ↦ cappingHomeo g (capSlice p.1) p.2, hcont_H⟩
            isHomeomorph_total' := totHomeo.isHomeomorph
            map_zero_left' := fun x ↦ ?_ }, ?_⟩
  · have h0 : capSlice 0 = 1 := Subtype.ext (Homeomorph.ext fun y ↦ by
      change Φ.homeomorph 0 y = y
      rw [TauCeti.AmbientIsotopy.homeomorph_apply]; exact Φ.map_zero_left y)
    change cappingHomeo g (capSlice 0) x = x
    rw [h0]
    exact congrArg (fun e : StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1 ↦ e x)
      (cappingHomeoHom g).map_one
  · apply Homeomorph.ext; intro x
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    have h1 : capSlice 1 = f := Subtype.ext <| Homeomorph.ext fun y ↦ by
      change Φ.homeomorph 1 y = f.1 y
      rw [TauCeti.AmbientIsotopy.homeomorph_apply, ← TauCeti.AmbientIsotopy.final_apply,
        ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ_fin]
    change cappingHomeo g (capSlice 1) x = cappingHomeo g f x
    rw [h1]

/-- The (under standard Lean axioms) capping homomorphism
`BorderedMappingClassGroup g 1 0 →* Homeomorph.MappingClassGroup (StandardSurface g 0 1)`,
obtained by capping the boundary circle with a once-punctured disk. -/
def cappingHom (g : ℕ) :
    BorderedMappingClassGroup g 1 0 →* Homeomorph.MappingClassGroup (StandardSurface g 0 1) :=
  QuotientGroup.lift
    (Homeomorph.relIsotopyIdentitySubgroup (StandardSurface g 1 0) (standardBoundary g 1 0))
    ((Homeomorph.MappingClassGroup.mk (X := StandardSurface g 0 1)).comp (cappingHomeoHom g))
    (fun _ hf ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Homeomorph.MappingClassGroup.mk_eq_one_iff,
        ← Homeomorph.mem_isotopyIdentitySubgroup_iff]
      exact cappingHomeo_mem_isotopyIdentitySubgroup_of_relIsotopic g hf)

/-- Evaluation of `cappingHom g` on a bordered mapping class `mk f`. -/
@[simp, grind =]
theorem cappingHom_mk (g : ℕ)
    (f : fixingSubgroup (StandardSurface g 1 0 ≃ₜ StandardSurface g 1 0) (standardBoundary g 1 0)) :
    cappingHom g (Homeomorph.RelMappingClassGroup.mk f) =
      Homeomorph.MappingClassGroup.mk (cappingHomeo g f) := by rfl

/-! ### 2. Boundary-Twist Annihilation and Reflection Equivariance -/

private def twistBump (r ρ : ℝ) : ℝ := max 0 (min 1 (2 - ρ / r))

private def twistRot (r s ρ : ℝ) : ℂ :=
  (AddCircle.toCircle ((s * twistBump r ρ : ℝ) : AddCircle (1 : ℝ)) : ℂ)

private lemma twistBump_of_le_r {r ρ : ℝ} (hr : 0 < r) (hρ : ρ ≤ r) :
    twistBump r ρ = 1 := by
  have h1 : ρ / r ≤ 1 := (div_le_one hr).mpr hρ
  rw [twistBump, min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma twistBump_of_ge_two_r {r ρ : ℝ} (hr : 0 < r) (hρ : 2 * r ≤ ρ) :
    twistBump r ρ = 0 := by
  have h2 : 2 ≤ ρ / r := (le_div_iff₀ hr).mpr hρ
  rw [twistBump, min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma twistBump_of_collar {r ρ : ℝ} (hr : 0 < r) (hlo : r ≤ ρ) (hhi : ρ ≤ 2 * r) :
    twistBump r ρ = 2 - ρ / r := by
  have h1 : 1 ≤ ρ / r := (one_le_div hr).mpr hlo
  have h2 : ρ / r ≤ 2 := (div_le_iff₀ hr).mpr hhi
  rw [twistBump, min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma norm_twistRot (r s ρ : ℝ) : ‖twistRot r s ρ‖ = 1 := by
  simp [twistRot]

private def capCollarBall (g : ℕ) : Set (StandardSurface g 0 1) :=
  {x | ‖x.1.1.1 - diskCenter g 1 0 0‖ ≤ 2 * diskRadius 1 0 ∧ 0 ≤ x.1.1.2}

private def capCollarOut (g : ℕ) : Set (StandardSurface g 0 1) :=
  {x | 2 * diskRadius 1 0 ≤ ‖x.1.1.1 - diskCenter g 1 0 0‖ ∨ x.1.1.2 ≤ 0}

private lemma isClosed_capCollarBall (g : ℕ) : IsClosed (capCollarBall g) :=
  (isClosed_le ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).sub
    continuous_const).norm continuous_const).inter
    (isClosed_le continuous_const
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))

private lemma isClosed_capCollarOut (g : ℕ) : IsClosed (capCollarOut g) :=
  (isClosed_le continuous_const
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).sub
      continuous_const).norm).union
    (isClosed_le (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      continuous_const)

private lemma capCollarBall_union_out (g : ℕ) : capCollarBall g ∪ capCollarOut g = Set.univ := by
  ext x; simp only [mem_union, capCollarBall, capCollarOut, mem_ofPred_eq, mem_univ, iff_true]
  by_cases h1 : ‖x.1.1.1 - diskCenter g 1 0 0‖ ≤ 2 * diskRadius 1 0
  · by_cases h2 : 0 ≤ x.1.1.2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (le_of_not_ge h2))
  · exact Or.inr (Or.inl (le_of_not_ge h1))

private lemma rotPoint_mem (g : ℕ) (s : ℝ) {x : StandardSurface g 0 1} (hx : x ∈ capCollarBall g) :
    let c₀ := diskCenter g 1 0 0
    let w : ℂ := c₀ + twistRot (diskRadius 1 0) s ‖x.1.1.1 - c₀‖ * (x.1.1.1 - c₀)
    (w, (1 : ℝ)) ∈ frontier (TauCeti.handlebody g) ∧
      ⟨(w, 1), mem_frontier_handlebody_top (interior_subset
        (closedBall_diskCenter_subset_interior_planarSurface g 1 0 0 (by
          rw [Metric.mem_closedBall, Complex.dist_eq, add_sub_cancel_left, norm_mul,
            norm_twistRot, one_mul]; exact hx.1)))⟩ ∈ standardSurfaceSet g 0 1 := by
  intro c₀ w
  have hnorm : ‖w - c₀‖ = ‖x.1.1.1 - c₀‖ := by simp [w, norm_twistRot]
  have hcb : w ∈ Metric.closedBall c₀ (2 * diskRadius 1 0) := by
    rw [Metric.mem_closedBall, Complex.dist_eq, hnorm]; exact hx.1
  refine ⟨mem_frontier_handlebody_top (interior_subset
    (closedBall_diskCenter_subset_interior_planarSurface g 1 0 0 hcb)), ?_⟩
  rw [mem_standardSurfaceSet_iff]
  refine ⟨fun i ↦ Fin.elim0 i, fun j heq ↦ ?_⟩
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  have hw_eq : w = c₀ := (congrArg Prod.fst heq).trans
    (diskCenter_one_zero_eq_puncturePt_zero_one g).symm
  have hx_eq : x.1.1.1 = c₀ :=
    sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hnorm, hw_eq, sub_self, norm_zero]))
  have ht1 : x.1.1.2 = 1 := snd_eq_one_of_mem_closedBall_diskCenter
    (by rw [Metric.mem_closedBall, Complex.dist_eq]; exact hx.1) hx.2
  exact ((mem_standardSurfaceSet_iff g 0 1 x.1).mp x.2).2 0
    (Prod.ext (hx_eq.trans (diskCenter_one_zero_eq_puncturePt_zero_one g)) ht1)

private def capRotMap (g : ℕ) (s : ℝ) (x : StandardSurface g 0 1) : StandardSurface g 0 1 :=
  @dite _ (x ∈ capCollarBall g) (Classical.propDecidable _)
    (fun hx ↦ ⟨⟨(diskCenter g 1 0 0 +
      twistRot (diskRadius 1 0) s ‖x.1.1.1 - diskCenter g 1 0 0‖ *
        (x.1.1.1 - diskCenter g 1 0 0), 1), (rotPoint_mem g s hx).1⟩, (rotPoint_mem g s hx).2⟩)
    (fun _ ↦ x)

private lemma capRotMap_of_ball (g : ℕ) (s : ℝ) {x : StandardSurface g 0 1}
    (hx : x ∈ capCollarBall g) :
    ((capRotMap g s x).1 : ℂ × ℝ) =
      (diskCenter g 1 0 0 +
        twistRot (diskRadius 1 0) s ‖x.1.1.1 - diskCenter g 1 0 0‖ *
          (x.1.1.1 - diskCenter g 1 0 0), 1) := by
  dsimp only [capRotMap]; rw [dite_eq_left hx]

private lemma capRotMap_of_out (g : ℕ) (s : ℝ) {x : StandardSurface g 0 1}
    (hx : x ∈ capCollarOut g) : capRotMap g s x = x := by
  by_cases hb : x ∈ capCollarBall g
  · have ht1 : x.1.1.2 = 1 := snd_eq_one_of_mem_closedBall_diskCenter
      (by rw [Metric.mem_closedBall, Complex.dist_eq]; exact hb.1) hb.2
    have hge : 2 * diskRadius 1 0 ≤ ‖x.1.1.1 - diskCenter g 1 0 0‖ := hx.resolve_right (by linarith)
    have hrot1 : twistRot (diskRadius 1 0) s ‖x.1.1.1 - diskCenter g 1 0 0‖ = 1 := by
      simp [twistRot, twistBump_of_ge_two_r (diskRadius_pos 1 0) hge]
    apply Subtype.ext; apply Subtype.ext
    rw [capRotMap_of_ball g s hb, hrot1]
    exact Prod.ext (by simp) ht1.symm
  · exact dite_eq_right hb

private lemma capRotMap_add (g : ℕ) (s₁ s₂ : ℝ) (x : StandardSurface g 0 1) :
    capRotMap g s₁ (capRotMap g s₂ x) = capRotMap g (s₁ + s₂) x := by
  by_cases hb : x ∈ capCollarBall g
  · have hval2 := capRotMap_of_ball g s₂ hb
    have hnorm2 : ‖(capRotMap g s₂ x).1.1.1 - diskCenter g 1 0 0‖ =
        ‖x.1.1.1 - diskCenter g 1 0 0‖ := by
      rw [congrArg Prod.fst hval2]; simp [norm_twistRot]
    have hb2 : capRotMap g s₂ x ∈ capCollarBall g :=
      ⟨by rw [hnorm2]; exact hb.1, by rw [congrArg Prod.snd hval2]; exact zero_le_one⟩
    apply Subtype.ext; apply Subtype.ext
    rw [capRotMap_of_ball g s₁ hb2, capRotMap_of_ball g (s₁ + s₂) hb,
      hnorm2, congrArg Prod.fst hval2]
    apply Prod.ext
    · rw [add_sub_cancel_left, ← mul_assoc]
      congr 2
      simp only [twistRot, ← Circle.coe_mul, ← AddCircle.toCircle_add, ← AddCircle.coe_add,
        add_mul]
    · rfl
  · have ho : x ∈ capCollarOut g := (capCollarBall_union_out g ▸ Set.mem_univ x).resolve_left hb
    rw [capRotMap_of_out g s₂ ho, capRotMap_of_out g s₁ ho, capRotMap_of_out g (s₁ + s₂) ho]

private lemma capRotMap_zero (g : ℕ) (x : StandardSurface g 0 1) : capRotMap g 0 x = x := by
  by_cases hb : x ∈ capCollarBall g
  · have ht1 : x.1.1.2 = 1 := snd_eq_one_of_mem_closedBall_diskCenter
      (by rw [Metric.mem_closedBall, Complex.dist_eq]; exact hb.1) hb.2
    apply Subtype.ext; apply Subtype.ext
    rw [capRotMap_of_ball g 0 hb]
    exact Prod.ext (by simp [twistRot]) ht1.symm
  · exact dite_eq_right hb

private lemma continuous_capRotMap (g : ℕ) :
    Continuous fun p : ℝ × StandardSurface g 0 1 ↦ capRotMap g p.1 p.2 := by
  have hcov' : ((Set.univ : Set ℝ) ×ˢ capCollarBall g) ∪
      ((Set.univ : Set ℝ) ×ˢ capCollarOut g) = Set.univ := by
    rw [← Set.prod_union, capCollarBall_union_out, Set.univ_prod_univ]
  have hcont_b : ContinuousOn (fun p : ℝ × StandardSurface g 0 1 ↦ capRotMap g p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ capCollarBall g) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : ((Set.univ : Set ℝ) ×ˢ capCollarBall g).domRestrict
          (fun p : ℝ × StandardSurface g 0 1 ↦ capRotMap g p.1 p.2) =
        fun y : ((Set.univ : Set ℝ) ×ˢ capCollarBall g) ↦
          ⟨⟨(diskCenter g 1 0 0 +
            twistRot (diskRadius 1 0) y.1.1 ‖y.1.2.1.1.1 - diskCenter g 1 0 0‖ *
              (y.1.2.1.1.1 - diskCenter g 1 0 0), 1),
            (rotPoint_mem g y.1.1 y.2.2).1⟩, (rotPoint_mem g y.1.1 y.2.2).2⟩ := by
      ext y : 1; exact dite_eq_left y.2.2
    rw [heq]
    have hz : Continuous fun y : ((Set.univ : Set ℝ) ×ˢ capCollarBall g) ↦ y.1.2.1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
    have hs : Continuous fun y : ((Set.univ : Set ℝ) ×ˢ capCollarBall g) ↦ y.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hbump : Continuous fun y : ((Set.univ : Set ℝ) ×ˢ capCollarBall g) ↦
        twistBump (diskRadius 1 0) ‖y.1.2.1.1.1 - diskCenter g 1 0 0‖ :=
      continuous_const.max (continuous_const.min
        (continuous_const.sub ((hz.sub continuous_const).norm.div_const (diskRadius 1 0))))
    have hrot : Continuous fun y : ((Set.univ : Set ℝ) ×ˢ capCollarBall g) ↦
        twistRot (diskRadius 1 0) y.1.1 ‖y.1.2.1.1.1 - diskCenter g 1 0 0‖ :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
        ((AddCircle.continuous_mk' (1 : ℝ)).comp (hs.mul hbump)))
    exact (((continuous_const.add (hrot.mul (hz.sub continuous_const))).prodMk
      continuous_const).subtype_mk _).subtype_mk _
  have hcont_o : ContinuousOn (fun p : ℝ × StandardSurface g 0 1 ↦ capRotMap g p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ capCollarOut g) :=
    continuous_snd.continuousOn.congr fun p hp ↦ capRotMap_of_out g p.1 hp.2
  exact continuousOn_univ.mp (hcov' ▸ hcont_b.union_of_isClosed hcont_o
    (isClosed_univ.prod (isClosed_capCollarBall g))
    (isClosed_univ.prod (isClosed_capCollarOut g)))

/-- The boundary Dehn twist lies in the kernel of `cappingHom g`. -/
theorem cappingHom_boundaryTwist (g : ℕ) : cappingHom g (boundaryTwist g 1 0 0) = 1 := by
  rw [boundaryTwist_def, IsAnnularCollar.dehnTwistClass_def, cappingHom_mk,
    Homeomorph.MappingClassGroup.mk_eq_one_iff]
  set c₀ : ℂ := diskCenter g 1 0 0
  set r : ℝ := diskRadius 1 0
  have hr : 0 < r := diskRadius_pos 1 0
  have hcont_rot := continuous_capRotMap g
  let totHomeo : (I × StandardSurface g 0 1) ≃ₜ (I × StandardSurface g 0 1) :=
    { toFun := fun p ↦ (p.1, capRotMap g (-p.1.1) p.2)
      invFun := fun p ↦ (p.1, capRotMap g p.1.1 p.2)
      left_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl (by
        change capRotMap g t.1 (capRotMap g (-t.1) x) = x
        rw [capRotMap_add, add_neg_cancel, capRotMap_zero])
      right_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl (by
        change capRotMap g (-t.1) (capRotMap g t.1 x) = x
        rw [capRotMap_add, neg_add_cancel, capRotMap_zero])
      continuous_toFun := continuous_fst.prodMk (hcont_rot.comp
        ((continuous_subtype_val.comp continuous_fst).neg.prodMk continuous_snd))
      continuous_invFun := continuous_fst.prodMk (hcont_rot.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) }
  refine ⟨{ toContinuousMap := ⟨fun p ↦ capRotMap g (-p.1.1) p.2,
              hcont_rot.comp
                ((continuous_subtype_val.comp continuous_fst).neg.prodMk continuous_snd)⟩
            isHomeomorph_total' := totHomeo.isHomeomorph
            map_zero_left' := fun x ↦ by
              change capRotMap g (-(0 : ℝ)) x = x; rw [neg_zero, capRotMap_zero] }, ?_⟩
  apply Homeomorph.ext; intro x
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
  change capRotMap g (-(1 : ℝ)) x =
    cappingHomeo g ((isAnnularCollar_boundaryCollar g 1 0 0).relTwist 1) x
  by_cases hb : x ∈ capCollarBall g
  · have ht1 : x.1.1.2 = 1 := snd_eq_one_of_mem_closedBall_diskCenter
      (by rw [Metric.mem_closedBall, Complex.dist_eq]; exact hb.1) hb.2
    by_cases hle : ‖x.1.1.1 - c₀‖ ≤ r
    · rw [cappingHomeo_apply_of_closedBall g _ ht1 (by
        rw [Metric.mem_closedBall, Complex.dist_eq]; exact hle)]
      have hrot1 : twistRot r (-1) ‖x.1.1.1 - c₀‖ = 1 := by
        rw [twistRot, twistBump_of_le_r hr hle, mul_one]
        have hneg1 : ((-1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
          rw [AddCircle.coe_neg, AddCircle.coe_period, neg_zero]
        rw [hneg1, AddCircle.toCircle_zero, Circle.coe_one]
      apply Subtype.ext; apply Subtype.ext
      rw [capRotMap_of_ball g (-1) hb, hrot1]
      exact Prod.ext (by simp) ht1.symm
    · have hgt : r < ‖x.1.1.1 - c₀‖ := lt_of_not_ge hle
      have ho : x ∈ outerRegion g := by
        rw [outerRegion, mem_ofPred_eq, mem_standardSurfaceSet_iff]
        refine ⟨fun i ⟨_, hball⟩ ↦ ?_, fun j ↦ Fin.elim0 j⟩
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; rw [Metric.mem_ball, Complex.dist_eq] at hball; linarith
      set ρ : ℝ := ‖x.1.1.1 - c₀‖
      have hρ_pos : 0 < ρ := lt_trans hr hgt
      let s : Set.Icc (0 : ℝ) 1 := ⟨ρ / r - 1,
        by rw [sub_nonneg, one_le_div hr]; exact hgt.le,
        by rw [sub_le_iff_le_add, div_le_iff₀ hr]; linarith [hb.1]⟩
      let u : Circle := ⟨((ρ⁻¹ : ℝ) : ℂ) * (x.1.1.1 - c₀), by
        change dist (((ρ⁻¹ : ℝ) : ℂ) * (x.1.1.1 - c₀)) 0 = 1
        rw [dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
        exact inv_mul_cancel₀ hρ_pos.ne'⟩
      let θ : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm u
      have hu : AddCircle.toCircle θ = u := by
        rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
        exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply u
      have h1s : (1 + s.1) * r = ρ := by
        change (1 + (ρ / r - 1)) * r = ρ; field_simp [hr.ne']; ring
      have hmul : (((ρ : ℝ) : ℂ) * (u : ℂ)) = x.1.1.1 - c₀ := by
        change ((ρ : ℝ) : ℂ) * (((ρ⁻¹ : ℝ) : ℂ) * (x.1.1.1 - c₀)) = x.1.1.1 - c₀
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ_pos.ne', Complex.ofReal_one,
          one_mul]
      have hx_col : boundaryCollar g 1 0 0 (θ, s) = ⟨x.1, ho⟩ := by
        apply Subtype.ext; apply Subtype.ext; rw [boundaryCollar_val_val]
        exact Prod.ext (by change c₀ + (((1 + s.1) * r : ℝ) : ℂ) * _ = _; rw [h1s, hu, hmul]; ring)
          ht1.symm
      apply Subtype.ext
      rw [cappingHomeo_apply_of_mem g _ ⟨x.1, ho⟩, ← hx_col, IsAnnularCollar.coe_relTwist,
        IsAnnularCollar.twistHomeomorph_apply_collar]
      apply Subtype.ext
      rw [capRotMap_of_ball g (-1) hb, boundaryCollar_val_val]
      refine Prod.ext ?_ rfl
      have hrot_s : twistRot r (-1) ρ = (AddCircle.toCircle (s.1 : AddCircle (1 : ℝ)) : ℂ) := by
        rw [twistRot, twistBump_of_collar hr hgt.le hb.1]
        congr 2
        have hEq : (-1 : ℝ) * (2 - ρ / r) = (ρ / r - 1) + (-1 : ℝ) := by ring
        rw [hEq, AddCircle.coe_add, AddCircle.coe_neg, AddCircle.coe_period, neg_zero, add_zero]
      change c₀ + twistRot r (-1) ρ * (x.1.1.1 - c₀) =
        c₀ + (((1 + s.1) * r : ℝ) : ℂ) *
          (AddCircle.toCircle (θ + (((1 : ℤ) * s.1 : ℝ) : AddCircle (1 : ℝ))) : ℂ)
      rw [hrot_s, h1s, Int.cast_one, one_mul, AddCircle.toCircle_add, hu, Circle.coe_mul, ← hmul]
      ring
  · have ho_col : x ∈ capCollarOut g := (capCollarBall_union_out g ▸ Set.mem_univ x).resolve_left hb
    rw [capRotMap_of_out g (-1) ho_col]
    have ho : x ∈ outerRegion g := by
      rw [outerRegion, mem_ofPred_eq, mem_standardSurfaceSet_iff]
      refine ⟨fun i ⟨ht, hball⟩ ↦ hb ?_, fun j ↦ Fin.elim0 j⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; rw [Metric.mem_ball, Complex.dist_eq] at hball
      exact ⟨by linarith, ht ▸ zero_le_one⟩
    have hnot_range : (⟨x.1, ho⟩ : StandardSurface g 1 0) ∉ Set.range (boundaryCollar g 1 0 0) := by
      rintro ⟨p, hp⟩
      have hcb := boundaryCollar_mem_closedBall g 1 0 0 p
      rw [Metric.mem_closedBall, Complex.dist_eq] at hcb
      have hfst : (boundaryCollar g 1 0 0 p).1.1.1 = x.1.1.1 :=
        congrArg (fun y : StandardSurface g 1 0 ↦ y.1.1.1) hp
      have hsnd : x.1.1.2 = 1 :=
        (congrArg (fun y : StandardSurface g 1 0 ↦ y.1.1.2) hp.symm).trans
          (congrArg Prod.snd (boundaryCollar_val_val g 1 0 0 p))
      exact hb ⟨by change ‖x.1.1.1 - c₀‖ ≤ 2 * r; rw [← hfst]; exact hcb, hsnd ▸ zero_le_one⟩
    apply Subtype.ext
    rw [cappingHomeo_apply_of_mem g _ ⟨x.1, ho⟩, IsAnnularCollar.coe_relTwist,
      IsAnnularCollar.twistHomeomorph_apply_of_notMem_range _ _ hnot_range]

private lemma conjReflHomeo_val_eq_conjReflClosedHomeo (g b n : ℕ) (x : StandardSurface g b n) :
    (conjReflHomeo g b n x).1 = conjReflClosedHomeo g x.1 :=
  Subtype.ext ((conjReflHomeo_val_val g b n x).trans (conjReflClosedHomeo_val g x.1).symm)

/-- `cappingHom g` is equivariant with respect to the complex-conjugation involutions. -/
theorem cappingHom_conjReflBorderedAut (g : ℕ) (x : BorderedMappingClassGroup g 1 0) :
    cappingHom g (conjReflBorderedAut g x) =
      conjReflPunctured g * cappingHom g x * (conjReflPunctured g)⁻¹ := by
  obtain ⟨f, rfl⟩ := Homeomorph.RelMappingClassGroup.mk_surjective (standardBoundary g 1 0) x
  rw [conjReflBorderedAut_mk, cappingHom_mk, cappingHom_mk, conjReflPunctured_def, ← map_inv,
    ← map_mul, ← map_mul]
  congr 1; apply Homeomorph.ext; intro y
  change cappingHomeo g ⟨Homeomorph.homeoCongr (conjReflBorderedHomeo g) f.1, _⟩ y =
    conjReflPuncturedHomeo g (cappingHomeo g f ((conjReflPuncturedHomeo g).symm y))
  by_cases ho : y ∈ outerRegion g
  · have hcy : conjReflPuncturedHomeo g y ∈ outerRegion g := by
      change (conjReflPuncturedHomeo g y).1 ∈ standardSurfaceSet g 1 0
      rw [conjReflHomeo_val_eq_conjReflClosedHomeo]
      exact conjReflClosedHomeo_mem_standardSurfaceSet ho
    apply Subtype.ext
    have h1 := cappingHomeo_apply_of_mem g
      ⟨Homeomorph.homeoCongr (conjReflBorderedHomeo g) f.1,
        homeoCongr_conjReflBorderedHomeo_mem_fixingSubgroup g f⟩ ⟨y.1, ho⟩
    have h2 := cappingHomeo_apply_of_mem g f ⟨(conjReflPuncturedHomeo g y).1, hcy⟩
    rw [conjReflHomeo_symm, conjReflHomeo_val_eq_conjReflClosedHomeo]
    change (cappingHomeo g ⟨Homeomorph.homeoCongr (conjReflBorderedHomeo g) f.1, _⟩
        ⟨y.1, standardSurfaceSet_one_zero_subset_zero_one g ho⟩).1 =
      conjReflClosedHomeo g (cappingHomeo g f
        ⟨(conjReflPuncturedHomeo g y).1,
          standardSurfaceSet_one_zero_subset_zero_one g hcy⟩).1
    rw [h1, h2]
    change (Homeomorph.homeoCongr (conjReflBorderedHomeo g) f.1 ⟨y.1, ho⟩).1 = _
    rw [Homeomorph.homeoCongr_apply_apply, conjReflHomeo_val_eq_conjReflClosedHomeo,
      conjReflHomeo_symm]
    refine congrArg (fun z : StandardSurface g 1 0 ↦ conjReflClosedHomeo g (f.1 z).1)
      (Subtype.ext ?_)
    exact (conjReflHomeo_val_eq_conjReflClosedHomeo g 1 0 ⟨y.1, ho⟩).trans
      (conjReflHomeo_val_eq_conjReflClosedHomeo g 0 1 y).symm
  · have hi : y ∈ innerCapRegion g :=
      (outerRegion_union_innerCapRegion g ▸ Set.mem_univ y).resolve_left ho
    have hci : conjReflPuncturedHomeo g y ∈ innerCapRegion g := by
      refine ⟨?_, ?_⟩
      · rw [conjReflHomeo_val_val]; exact hi.1
      · rw [Metric.mem_closedBall, Complex.dist_eq]
        change ‖((conjReflPuncturedHomeo g y).1 : ℂ × ℝ).1 - diskCenter g 1 0 0‖ ≤ diskRadius 1 0
        rw [conjReflHomeo_val_val, ← star_diskCenter g 1 0 0, ← map_sub, Complex.norm_conj]
        simpa [Metric.mem_closedBall, Complex.dist_eq] using hi.2
    rw [conjReflHomeo_symm, cappingHomeo_apply_of_closedBall g _ hi.1 hi.2,
      cappingHomeo_apply_of_closedBall g f hci.1 hci.2]
    exact (congrArg (fun e : StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1 ↦ e y)
      (conjReflHomeo_mul_self g 0 1)).symm

/-! ### 3. One-Point Compactification Extension at the Puncture -/

/-- The closed handlebody frontier `closedSurface g` is compact. -/
instance instCompactSpaceClosedSurface (g : ℕ) : CompactSpace (closedSurface g) :=
  isCompact_iff_compactSpace.mp <|
    (TauCeti.isCompact_handlebody g).of_isClosed_subset isClosed_frontier (by
      rw [frontier, (TauCeti.isClosed_handlebody g).closure_eq]; exact sdiff_subset)

/-- The unique puncture point `(puncturePt g 0 1 0, 1)` viewed on `closedSurface g`. -/
def puncturePointClosed (g : ℕ) : closedSurface g :=
  ⟨(puncturePt g 0 1 0, 1), mem_frontier_handlebody_top (interior_subset
    (closedBall_puncturePt_subset_interior_planarSurface g 0 1 0
      (Metric.mem_closedBall_self (by linarith [diskRadius_pos 0 1]))))⟩

/-- Coordinates of `puncturePointClosed g` in `ℂ × ℝ`. -/
@[simp, grind =]
theorem puncturePointClosed_val (g : ℕ) :
    (puncturePointClosed g).1 = (puncturePt g 0 1 0, 1) := by rfl

/-- Complex conjugation on `closedSurface g` fixes `puncturePointClosed g`. -/
@[simp] theorem conjReflClosedHomeo_puncturePointClosed (g : ℕ) :
    conjReflClosedHomeo g (puncturePointClosed g) = puncturePointClosed g := by
  apply Subtype.ext; rw [conjReflClosedHomeo_val, puncturePointClosed_val, star_puncturePt]

private lemma mem_standardSurfaceSet_zero_one_iff (g : ℕ) (p : closedSurface g) :
    p ∈ standardSurfaceSet g 0 1 ↔ p ≠ puncturePointClosed g := by
  rw [mem_standardSurfaceSet_iff]
  simp only [Fin.forall_fin_zero, true_and, Fin.forall_fin_one, ne_eq, Subtype.ext_iff,
    puncturePointClosed_val]

private lemma isOpen_standardSurfaceSet_zero_one (g : ℕ) : IsOpen (standardSurfaceSet g 0 1) := by
  have heq : standardSurfaceSet g 0 1 = ({puncturePointClosed g} : Set (closedSurface g))ᶜ := by
    ext p; exact mem_standardSurfaceSet_zero_one_iff g p
  rw [heq]; exact isClosed_singleton.isOpen_compl

private lemma isCompact_preimage_compl_of_open_mem (g : ℕ) {U : Set (closedSurface g)}
    (hU : IsOpen U) (hpU : puncturePointClosed g ∈ U) :
    IsCompact ((Subtype.val : StandardSurface g 0 1 → closedSurface g) ⁻¹' Uᶜ) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : Subtype.val '' ((Subtype.val : StandardSurface g 0 1 → closedSurface g) ⁻¹' Uᶜ) =
      Uᶜ := Set.image_preimage_eq_iff.mpr fun q hq ↦
    ⟨⟨q, (mem_standardSurfaceSet_zero_one_iff g q).mpr fun heq ↦ hq (heq ▸ hpU)⟩, rfl⟩
  rw [himg]; exact hU.isClosed_compl.isCompact

private def extendPunctureFun (g : ℕ) (f : StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1)
    (p : closedSurface g) : closedSurface g :=
  @dite _ (p ∈ standardSurfaceSet g 0 1) (Classical.propDecidable _)
    (fun hp ↦ (f ⟨p, hp⟩).1) (fun _ ↦ puncturePointClosed g)

private lemma extendPunctureFun_of_mem (g : ℕ) (f : StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1)
    {p : closedSurface g} (hp : p ∈ standardSurfaceSet g 0 1) :
    extendPunctureFun g f p = (f ⟨p, hp⟩).1 := dite_eq_left hp

private lemma extendPunctureFun_puncture (g : ℕ)
    (f : StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1) :
    extendPunctureFun g f (puncturePointClosed g) = puncturePointClosed g :=
  dite_eq_right fun h ↦ ((mem_standardSurfaceSet_zero_one_iff g _).mp h) rfl

private lemma extendPunctureFun_one (g : ℕ) (p : closedSurface g) :
    extendPunctureFun g 1 p = p := by
  by_cases hp : p ∈ standardSurfaceSet g 0 1
  · exact extendPunctureFun_of_mem g 1 hp
  · have hp0 : p = puncturePointClosed g :=
      by_contra fun hne ↦ hp ((mem_standardSurfaceSet_zero_one_iff g p).mpr hne)
    rw [hp0, extendPunctureFun_puncture]

private lemma extendPunctureFun_mul (g : ℕ)
    (f₁ f₂ : StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1) (p : closedSurface g) :
    extendPunctureFun g (f₁ * f₂) p = extendPunctureFun g f₁ (extendPunctureFun g f₂ p) := by
  by_cases hp : p ∈ standardSurfaceSet g 0 1
  · rw [extendPunctureFun_of_mem g (f₁ * f₂) hp, extendPunctureFun_of_mem g f₂ hp,
      extendPunctureFun_of_mem g f₁ (f₂ ⟨p, hp⟩).2]; rfl
  · have hp0 : p = puncturePointClosed g :=
      by_contra fun hne ↦ hp ((mem_standardSurfaceSet_zero_one_iff g p).mpr hne)
    rw [hp0, extendPunctureFun_puncture, extendPunctureFun_puncture, extendPunctureFun_puncture]

private lemma continuous_extendPunctureFun (g : ℕ)
    (f : StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1) :
    Continuous (extendPunctureFun g f) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ standardSurfaceSet g 0 1
  · have hj : IsOpenEmbedding (Subtype.val : StandardSurface g 0 1 → closedSurface g) :=
      (isOpen_standardSurfaceSet_zero_one g).isOpenEmbedding_subtypeVal
    have hcont : Filter.Tendsto (fun z : StandardSurface g 0 1 ↦ (f z).1)
        (𝓝 ⟨p, hp⟩) (𝓝 (extendPunctureFun g f p)) := by
      rw [extendPunctureFun_of_mem g f hp]
      exact (continuous_subtype_val.comp f.continuous).continuousAt
    rw [ContinuousAt, ← hj.map_nhds_eq ⟨p, hp⟩, Filter.tendsto_map'_iff]
    exact hcont.congr fun z ↦ (extendPunctureFun_of_mem g f z.2).symm
  · have hp0 : p = puncturePointClosed g :=
      by_contra fun hne ↦ hp ((mem_standardSurfaceSet_zero_one_iff g p).mpr hne)
    subst hp0
    rw [ContinuousAt, extendPunctureFun_puncture, _root_.tendsto_nhds]
    intro U hU hpU
    let K : Set (StandardSurface g 0 1) := Subtype.val ⁻¹' Uᶜ
    let L : Set (closedSurface g) := Subtype.val '' (f.symm '' K)
    have hL_closed : IsClosed L :=
      (((isCompact_preimage_compl_of_open_mem g hU hpU).image f.symm.continuous).image
        continuous_subtype_val).isClosed
    have hp0_notL : puncturePointClosed g ∉ L := by
      rintro ⟨z, -, hz⟩; exact ((mem_standardSurfaceSet_zero_one_iff g z.1).mp z.2) hz
    refine Filter.mem_of_superset (hL_closed.isOpen_compl.mem_nhds hp0_notL) fun q hq ↦ ?_
    change extendPunctureFun g f q ∈ U
    by_cases hqm : q ∈ standardSurfaceSet g 0 1
    · rw [extendPunctureFun_of_mem g f hqm]
      by_contra hnotU
      exact hq ⟨⟨q, hqm⟩, ⟨f ⟨q, hqm⟩, hnotU, f.symm_apply_apply ⟨q, hqm⟩⟩, rfl⟩
    · have hq0 : q = puncturePointClosed g :=
        by_contra fun hne ↦ hqm ((mem_standardSurfaceSet_zero_one_iff g q).mpr hne)
      rw [hq0, extendPunctureFun_puncture]; exact hpU

/-- One-point compactification extension of `f : StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1`
to a self-homeomorphism of `closedSurface g` fixing `puncturePointClosed g`. -/
def extendPuncture (g : ℕ) (f : StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1) :
    closedSurface g ≃ₜ closedSurface g where
  toFun := extendPunctureFun g f
  invFun := extendPunctureFun g f⁻¹
  left_inv p := by rw [← extendPunctureFun_mul, inv_mul_cancel, extendPunctureFun_one]
  right_inv p := by rw [← extendPunctureFun_mul, mul_inv_cancel, extendPunctureFun_one]
  continuous_toFun := continuous_extendPunctureFun g f
  continuous_invFun := continuous_extendPunctureFun g f⁻¹

/-- `extendPuncture g f` fixes `puncturePointClosed g`. -/
@[simp] theorem extendPuncture_puncturePointClosed (g : ℕ)
    (f : StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1) :
    extendPuncture g f (puncturePointClosed g) = puncturePointClosed g :=
  extendPunctureFun_puncture g f

/-- On `StandardSurface g 0 1`, `extendPuncture g f` agrees with `f`. -/
@[simp] theorem extendPuncture_coe (g : ℕ) (f : StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1)
    (x : StandardSurface g 0 1) :
    extendPuncture g f x.1 = (f x).1 :=
  extendPunctureFun_of_mem g f x.2

/-- Group homomorphism `(StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1) →*
(closedSurface g ≃ₜ closedSurface g)` given by one-point compactification extension. -/
def extendPunctureHom (g : ℕ) :
    (StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1) →* (closedSurface g ≃ₜ closedSurface g) where
  toFun := extendPuncture g
  map_one' := Homeomorph.ext fun p ↦ extendPunctureFun_one g p
  map_mul' f₁ f₂ := Homeomorph.ext fun p ↦ extendPunctureFun_mul g f₁ f₂ p

private lemma extendPuncture_conjReflPuncturedHomeo (g : ℕ) :
    extendPuncture g (conjReflPuncturedHomeo g) = conjReflClosedHomeo g := by
  apply Homeomorph.ext; intro p
  by_cases hp : p ∈ standardSurfaceSet g 0 1
  · rw [extendPuncture_coe g (conjReflPuncturedHomeo g) ⟨p, hp⟩,
      conjReflHomeo_val_eq_conjReflClosedHomeo]
  · have hp0 : p = puncturePointClosed g :=
      by_contra fun hne ↦ hp ((mem_standardSurfaceSet_zero_one_iff g p).mpr hne)
    rw [hp0, extendPuncture_puncturePointClosed, conjReflClosedHomeo_puncturePointClosed]

private lemma continuous_extendPunctureIsotopy (g : ℕ)
    (Φ : TauCeti.AmbientIsotopy (StandardSurface g 0 1)) :
    Continuous fun q : I × closedSurface g ↦ extendPuncture g (Φ.homeomorph q.1) q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, p₀⟩
  by_cases hp : p₀ ∈ standardSurfaceSet g 0 1
  · have hj : IsOpenEmbedding (Subtype.val : StandardSurface g 0 1 → closedSurface g) :=
      (isOpen_standardSurfaceSet_zero_one g).isOpenEmbedding_subtypeVal
    let e : I × StandardSurface g 0 1 → I × closedSurface g := fun q ↦ (q.1, q.2.1)
    have he : IsOpenEmbedding e := IsOpenEmbedding.id.prodMap hj
    rw [ContinuousAt, ← he.map_nhds_eq (t₀, ⟨p₀, hp⟩), Filter.tendsto_map'_iff]
    have hcont : Filter.Tendsto (fun q : I × StandardSurface g 0 1 ↦ (Φ.toContinuousMap q).1)
        (𝓝 (t₀, ⟨p₀, hp⟩)) (𝓝 (extendPuncture g (Φ.homeomorph t₀) p₀)) := by
      rw [extendPuncture_coe g (Φ.homeomorph t₀) ⟨p₀, hp⟩, TauCeti.AmbientIsotopy.homeomorph_apply]
      exact (continuous_subtype_val.comp Φ.toContinuousMap.continuous).continuousAt
    exact hcont.congr fun q ↦ by
      change (Φ.toContinuousMap q).1 = extendPuncture g (Φ.homeomorph q.1) q.2.1
      rw [extendPuncture_coe, TauCeti.AmbientIsotopy.homeomorph_apply]
  · have hp0 : p₀ = puncturePointClosed g :=
      by_contra fun hne ↦ hp ((mem_standardSurfaceSet_zero_one_iff g p₀).mpr hne)
    subst hp0
    rw [ContinuousAt, extendPuncture_puncturePointClosed, _root_.tendsto_nhds]
    intro U hU hpU
    let K : Set (StandardSurface g 0 1) := Subtype.val ⁻¹' Uᶜ
    let L : Set (closedSurface g) :=
      (fun q : I × StandardSurface g 0 1 ↦ (Φ.symm.toContinuousMap q).1) ''
        ((Set.univ : Set I) ×ˢ K)
    have hL_closed : IsClosed L :=
      ((isCompact_univ.prod (isCompact_preimage_compl_of_open_mem g hU hpU)).image
        (continuous_subtype_val.comp Φ.symm.toContinuousMap.continuous)).isClosed
    have hp0_notL : puncturePointClosed g ∉ L := by
      rintro ⟨q, -, hq⟩
      exact ((mem_standardSurfaceSet_zero_one_iff g _).mp (Φ.symm.toContinuousMap q).2) hq
    refine Filter.mem_of_superset
      (prod_mem_nhds Filter.univ_mem (hL_closed.isOpen_compl.mem_nhds hp0_notL)) ?_
    rintro ⟨t, q⟩ ⟨-, hqL⟩
    by_cases hqm : q ∈ standardSurfaceSet g 0 1
    · change extendPuncture g (Φ.homeomorph t) q ∈ U
      rw [extendPuncture_coe g (Φ.homeomorph t) ⟨q, hqm⟩]
      by_contra hnotU
      exact hqL ⟨(t, Φ.homeomorph t ⟨q, hqm⟩), ⟨trivial, hnotU⟩, by
        rw [TauCeti.AmbientIsotopy.homeomorph_apply]
        exact congrArg Subtype.val (Φ.symm_apply_apply_slice t ⟨q, hqm⟩)⟩
    · have hq0 : q = puncturePointClosed g :=
        by_contra fun hne ↦ hqm ((mem_standardSurfaceSet_zero_one_iff g q).mpr hne)
      change extendPuncture g (Φ.homeomorph t) q ∈ U
      rw [hq0, extendPuncture_puncturePointClosed]; exact hpU

/-! ### 4. Local-Homology Orientation Character and Oriented Punctured Subgroup -/

private lemma punctureChart_inv_mem (g : ℕ) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (2 * diskRadius 0 1)) :
    (puncturePt g 0 1 0 + w, (1 : ℝ)) ∈ frontier (TauCeti.handlebody g) := by
  refine mem_frontier_handlebody_top (interior_subset
    (closedBall_puncturePt_subset_interior_planarSurface g 0 1 0 ?_))
  rw [Metric.mem_closedBall, Complex.dist_eq, add_sub_cancel_left]
  exact (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < 2 * diskRadius 0 1).le

private def punctureChart (g : ℕ) : OpenPartialHomeomorph (closedSurface g) ℂ where
  toFun p := p.1.1 - puncturePt g 0 1 0
  invFun w :=
    @dite _ (w ∈ Metric.ball (0 : ℂ) (2 * diskRadius 0 1)) (Classical.propDecidable _)
      (fun hw ↦ ⟨(puncturePt g 0 1 0 + w, 1), punctureChart_inv_mem g hw⟩)
      (fun _ ↦ puncturePointClosed g)
  source := {p : closedSurface g |
    p.1.1 ∈ Metric.ball (puncturePt g 0 1 0) (2 * diskRadius 0 1) ∧ 0 < p.1.2}
  target := Metric.ball (0 : ℂ) (2 * diskRadius 0 1)
  map_source' p hp := by
    rw [Metric.mem_ball, dist_zero_right]
    simpa [Metric.mem_ball, Complex.dist_eq] using hp.1
  map_target' w hw := by
    simp only [mem_ofPred_eq]; rw [dite_eq_left hw]
    refine ⟨?_, zero_lt_one⟩
    rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left]
    simpa [Metric.mem_ball, dist_zero_right] using hw
  left_inv' p hp := by
    have hball : p.1.1 - puncturePt g 0 1 0 ∈ Metric.ball (0 : ℂ) (2 * diskRadius 0 1) := by
      rw [Metric.mem_ball, dist_zero_right]
      simpa [Metric.mem_ball, Complex.dist_eq] using hp.1
    rw [dite_eq_left hball]
    exact Subtype.ext (Prod.ext (add_sub_cancel _ _)
      (snd_eq_one_of_mem_closedBall_puncturePt (Metric.ball_subset_closedBall hp.1) hp.2.le).symm)
  right_inv' w hw := by rw [dite_eq_left hw]; exact add_sub_cancel_left _ _
  open_source := (Metric.isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))
  open_target := Metric.isOpen_ball
  continuousOn_toFun :=
    ((continuous_fst.comp continuous_subtype_val).sub continuous_const).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Metric.ball (0 : ℂ) (2 * diskRadius 0 1)).domRestrict
          (fun w : ℂ ↦ @dite _ (w ∈ Metric.ball (0 : ℂ) (2 * diskRadius 0 1))
            (Classical.propDecidable _)
            (fun hw ↦ ⟨(puncturePt g 0 1 0 + w, 1), punctureChart_inv_mem g hw⟩)
            (fun _ ↦ puncturePointClosed g)) =
        fun w : Metric.ball (0 : ℂ) (2 * diskRadius 0 1) ↦
          ⟨(puncturePt g 0 1 0 + w.1, 1), punctureChart_inv_mem g w.2⟩ := by
      ext w : 1; exact dite_eq_left w.2
    rw [heq]
    exact ((continuous_const.add continuous_subtype_val).prodMk continuous_const).subtype_mk _

private lemma puncturePointClosed_mem_chartSource (g : ℕ) :
    puncturePointClosed g ∈ (punctureChart g).source :=
  ⟨Metric.mem_ball_self (by linarith [diskRadius_pos 0 1]), zero_lt_one⟩

private lemma punctureChart_puncturePointClosed (g : ℕ) :
    punctureChart g (puncturePointClosed g) = 0 := sub_self (puncturePt g 0 1 0)

private def localHomIso (g : ℕ) :
    (TopPair.ofSubset ({puncturePointClosed g}ᶜ :
      Set (TopCat.of (closedSurface g)))).singularHomology (ModuleCat.of ℤ ℤ) 2 ≅
      ModuleCat.of ℤ ℤ :=
  TauCeti.singularHomologyComplSingletonIsoOfFinrankEq (ModuleCat.of ℤ ℤ) (punctureChart g)
    (puncturePointClosed_mem_chartSource g) (n := 1) Complex.finrank_real_complex

private lemma mapsTo_compl_puncture {g : ℕ} (h : closedSurface g ≃ₜ closedSurface g)
    (hh : h (puncturePointClosed g) = puncturePointClosed g) :
    Set.MapsTo (TopCat.ofHom (h : C(closedSurface g, closedSurface g)))
      ({puncturePointClosed g}ᶜ : Set (TopCat.of (closedSurface g)))
      ({puncturePointClosed g}ᶜ : Set (TopCat.of (closedSurface g))) :=
  fun _ hx hfx ↦ hx (h.injective (hfx.trans hh.symm))

private def puncturePairMap {g : ℕ} (h : closedSurface g ≃ₜ closedSurface g)
    (hh : h (puncturePointClosed g) = puncturePointClosed g) :
    TopPair.ofSubset ({puncturePointClosed g}ᶜ : Set (TopCat.of (closedSurface g))) ⟶
      TopPair.ofSubset ({puncturePointClosed g}ᶜ : Set (TopCat.of (closedSurface g))) :=
  TopPair.ofSubsetMap (TopCat.ofHom (h : C(closedSurface g, closedSurface g)))
    (mapsTo_compl_puncture h hh)

private def localHomEndo {g : ℕ} (h : closedSurface g ≃ₜ closedSurface g)
    (hh : h (puncturePointClosed g) = puncturePointClosed g) :
    ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  (localHomIso g).inv ≫
    TopPair.singularHomologyMap (puncturePairMap h hh) (ModuleCat.of ℤ ℤ) 2 ≫
    (localHomIso g).hom

private def localDegreeInt {g : ℕ} (h : closedSurface g ≃ₜ closedSurface g)
    (hh : h (puncturePointClosed g) = puncturePointClosed g) : ℤ :=
  (localHomEndo h hh) (1 : ℤ)

private lemma localHomEndo_one (g : ℕ) :
    localHomEndo (1 : closedSurface g ≃ₜ closedSurface g) rfl = 𝟙 (ModuleCat.of ℤ ℤ) := by
  have h1 : puncturePairMap (1 : closedSurface g ≃ₜ closedSurface g) rfl = 𝟙 _ := by
    apply TopPair.hom_ext_of_fst
    dsimp only [puncturePairMap]
    rw [TopPair.ofSubsetMap_fst, TopPair.Hom.fst_id]
    ext x : 1; rfl
  simp [localHomEndo, h1]

private lemma localHomEndo_mul {g : ℕ} (h₁ h₂ : closedSurface g ≃ₜ closedSurface g)
    (hh₁ : h₁ (puncturePointClosed g) = puncturePointClosed g)
    (hh₂ : h₂ (puncturePointClosed g) = puncturePointClosed g) :
    localHomEndo (h₁ * h₂) (by change h₁ (h₂ _) = _; rw [hh₂, hh₁]) =
      localHomEndo h₂ hh₂ ≫ localHomEndo h₁ hh₁ := by
  have hcomp : puncturePairMap (h₁ * h₂) (by change h₁ (h₂ _) = _; rw [hh₂, hh₁]) =
      puncturePairMap h₂ hh₂ ≫ puncturePairMap h₁ hh₁ :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext x : 1; rfl)).symm
  simp [localHomEndo, hcomp, TopPair.singularHomologyMap_comp, Category.assoc]

private lemma moduleCat_int_comp_one (u v : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) :
    (u ≫ v) (1 : ℤ) = u (1 : ℤ) * v (1 : ℤ) := by
  change v (u 1) = u 1 * v 1
  have hsmul : u 1 = (u 1) • (1 : ℤ) := (mul_one (u 1)).symm
  conv_lhs => rw [hsmul]
  rw [map_zsmul, smul_eq_mul]

private lemma localDegreeInt_one (g : ℕ) :
    localDegreeInt (1 : closedSurface g ≃ₜ closedSurface g) rfl = 1 := by
  simp [localDegreeInt, localHomEndo_one]

private lemma localDegreeInt_mul {g : ℕ} (h₁ h₂ : closedSurface g ≃ₜ closedSurface g)
    (hh₁ : h₁ (puncturePointClosed g) = puncturePointClosed g)
    (hh₂ : h₂ (puncturePointClosed g) = puncturePointClosed g) :
    localDegreeInt (h₁ * h₂) (by change h₁ (h₂ _) = _; rw [hh₂, hh₁]) =
      localDegreeInt h₁ hh₁ * localDegreeInt h₂ hh₂ := by
  rw [localDegreeInt, localHomEndo_mul, moduleCat_int_comp_one, mul_comm]; rfl

private lemma localDegreeInt_congr {g : ℕ} {h₁ h₂ : closedSurface g ≃ₜ closedSurface g}
    (heq : h₁ = h₂) (hh₁ : h₁ (puncturePointClosed g) = puncturePointClosed g)
    (hh₂ : h₂ (puncturePointClosed g) = puncturePointClosed g) :
    localDegreeInt h₁ hh₁ = localDegreeInt h₂ hh₂ := by subst heq; rfl

private def puncturedHomeoOrientationHom (g : ℕ) :
    (StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1) →* ℤˣ where
  toFun f :=
    ⟨localDegreeInt (extendPuncture g f) (extendPuncture_puncturePointClosed g f),
      localDegreeInt (extendPuncture g f⁻¹) (extendPuncture_puncturePointClosed g f⁻¹),
      by
        rw [← localDegreeInt_mul]
        refine (localDegreeInt_congr ?_ _ rfl).trans (localDegreeInt_one g)
        change extendPunctureHom g f * extendPunctureHom g f⁻¹ = 1
        rw [← map_mul, mul_inv_cancel, map_one],
      by
        rw [← localDegreeInt_mul]
        refine (localDegreeInt_congr ?_ _ rfl).trans (localDegreeInt_one g)
        change extendPunctureHom g f⁻¹ * extendPunctureHom g f = 1
        rw [← map_mul, inv_mul_cancel, map_one]⟩
  map_one' := Units.ext <|
    (localDegreeInt_congr (extendPunctureHom g).map_one _ rfl).trans (localDegreeInt_one g)
  map_mul' f₁ f₂ := Units.ext <|
    (localDegreeInt_congr ((extendPunctureHom g).map_mul f₁ f₂) _
      (by change extendPuncture g f₁ (extendPuncture g f₂ _) = _; simp)).trans
      (localDegreeInt_mul _ _ _ _)

private lemma isotopyIdentitySubgroup_le_ker_puncturedHomeoOrientationHom (g : ℕ) :
    Homeomorph.isotopyIdentitySubgroup (StandardSurface g 0 1) ≤
      (puncturedHomeoOrientationHom g).ker := by
  intro f hf
  rw [Homeomorph.mem_isotopyIdentitySubgroup_iff] at hf
  obtain ⟨Φ, rfl⟩ := hf
  rw [MonoidHom.mem_ker]
  apply Units.ext
  change localDegreeInt (extendPuncture g Φ.finalHomeomorph)
      (extendPuncture_puncturePointClosed g Φ.finalHomeomorph) = 1
  let H : ContinuousMap.Homotopy (ContinuousMap.id (closedSurface g))
      (extendPuncture g Φ.finalHomeomorph : C(closedSurface g, closedSurface g)) :=
    { toFun := fun q ↦ extendPuncture g (Φ.homeomorph q.1) q.2
      continuous_toFun := continuous_extendPunctureIsotopy g Φ
      map_zero_left := fun p ↦ by
        have h0 : Φ.homeomorph 0 = 1 := Homeomorph.ext fun y ↦ by
          change Φ.homeomorph 0 y = y
          rw [TauCeti.AmbientIsotopy.homeomorph_apply]; exact Φ.map_zero_left y
        rw [h0]
        exact congrArg (fun e : closedSurface g ≃ₜ closedSurface g ↦ e p)
          (extendPunctureHom g).map_one
      map_one_left := fun p ↦ by
        have h1 : Φ.homeomorph 1 = Φ.finalHomeomorph := Homeomorph.ext fun y ↦ by
          rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
            TauCeti.AmbientIsotopy.final_apply]
        change extendPuncture g (Φ.homeomorph 1) p = extendPuncture g Φ.finalHomeomorph p
        rw [h1] }
  have hH_maps : ∀ (τ : I) (p : closedSurface g),
      p ∈ ({puncturePointClosed g}ᶜ : Set (closedSurface g)) →
        H (τ, p) ∈ ({puncturePointClosed g}ᶜ : Set (closedSurface g)) := fun τ p hp hEq ↦
    hp ((extendPuncture g (Φ.homeomorph τ)).injective
      (hEq.trans (extendPuncture_puncturePointClosed g (Φ.homeomorph τ)).symm))
  have hhom := (TopPair.ofSubsetHomotopy
      (g₀ := 𝟙 (TopCat.of (closedSurface g)))
      (g₁ := TopCat.ofHom
        (extendPuncture g Φ.finalHomeomorph : C(closedSurface g, closedSurface g)))
      H hH_maps).congr_singularHomologyMap (ModuleCat.of ℤ ℤ) 2
  have hleft : TopPair.ofSubsetMap (𝟙 (TopCat.of (closedSurface g)))
      (fun x hx ↦ H.apply_zero x ▸ hH_maps 0 x hx) = 𝟙 _ :=
    TopPair.ofSubsetMap_id _
  have hright : TopPair.ofSubsetMap
      (TopCat.ofHom (extendPuncture g Φ.finalHomeomorph : C(closedSurface g, closedSurface g)))
      (fun x hx ↦ H.apply_one x ▸ hH_maps 1 x hx) =
      puncturePairMap (extendPuncture g Φ.finalHomeomorph)
        (extendPuncture_puncturePointClosed g Φ.finalHomeomorph) := by
    apply TopPair.hom_ext_of_fst; rfl
  rw [hleft, hright, TopPair.singularHomologyMap_id] at hhom
  simp [localDegreeInt, localHomEndo, ← hhom]

/-- The (under standard Lean axioms) orientation character
`Homeomorph.MappingClassGroup (StandardSurface g 0 1) →* ℤˣ`, defined via the induced action of
the one-point compactification extension on the local homology
$H_2(\Sigma_g, \Sigma_g \setminus \{p_0\}; \mathbb{Z}) \cong \mathbb{Z}$ at the puncture. -/
def puncturedOrientationHom (g : ℕ) :
    Homeomorph.MappingClassGroup (StandardSurface g 0 1) →* ℤˣ :=
  QuotientGroup.lift (Homeomorph.isotopyIdentitySubgroup (StandardSurface g 0 1))
    (puncturedHomeoOrientationHom g)
    (isotopyIdentitySubgroup_le_ker_puncturedHomeoOrientationHom g)

private lemma puncturedOrientationHom_mk_val (g : ℕ)
    (f : StandardSurface g 0 1 ≃ₜ StandardSurface g 0 1) :
    ((puncturedOrientationHom g (Homeomorph.MappingClassGroup.mk f) : ℤˣ) : ℤ) =
      localDegreeInt (extendPuncture g f) (extendPuncture_puncturePointClosed g f) := by
  rw [puncturedOrientationHom, Homeomorph.MappingClassGroup.mk_def]; rfl

/-- The oriented punctured mapping class group $\mathrm{Mod}^+(\Sigma_{g,1})$, defined as the
kernel of `puncturedOrientationHom g`. -/
def orientedPuncturedMod (g : ℕ) :
    Subgroup (Homeomorph.MappingClassGroup (StandardSurface g 0 1)) :=
  (puncturedOrientationHom g).ker

/-- Definitional unfolding of `orientedPuncturedMod`. -/
theorem orientedPuncturedMod_def (g : ℕ) :
    orientedPuncturedMod g = (puncturedOrientationHom g).ker := by rfl

/-- Membership criterion for `orientedPuncturedMod g`. -/
@[simp, grind =]
theorem mem_orientedPuncturedMod_iff (g : ℕ)
    (x : Homeomorph.MappingClassGroup (StandardSurface g 0 1)) :
    x ∈ orientedPuncturedMod g ↔ puncturedOrientationHom g x = 1 := by rfl

/-- `orientedPuncturedMod g` is a normal subgroup of
`Homeomorph.MappingClassGroup (StandardSurface g 0 1)`. -/
instance instNormalOrientedPuncturedMod (g : ℕ) : (orientedPuncturedMod g).Normal :=
  (puncturedOrientationHom g).normal_ker

/-- Every capped bordered mapping class preserves orientation at the puncture. -/
theorem cappingHom_mem_orientedPuncturedMod (g : ℕ) (x : BorderedMappingClassGroup g 1 0) :
    cappingHom g x ∈ orientedPuncturedMod g := by
  obtain ⟨f, rfl⟩ := Homeomorph.RelMappingClassGroup.mk_surjective (standardBoundary g 1 0) x
  rw [mem_orientedPuncturedMod_iff, cappingHom_mk]
  apply Units.ext; rw [puncturedOrientationHom_mk_val, Units.val_one]
  let U : Set (closedSurface g) :=
    {p | p.1.1 ∈ Metric.ball (diskCenter g 1 0 0) (diskRadius 1 0) ∧ 0 < p.1.2}
  have hUo : IsOpen U :=
    (Metric.isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))
  have hp0U : puncturePointClosed g ∈ U := by
    refine ⟨?_, zero_lt_one⟩
    change puncturePt g 0 1 0 ∈ Metric.ball (diskCenter g 1 0 0) (diskRadius 1 0)
    rw [← diskCenter_one_zero_eq_puncturePt_zero_one]
    exact Metric.mem_ball_self (diskRadius_pos 1 0)
  have hfixU : ∀ p ∈ U, extendPuncture g (cappingHomeo g f) p = p := by
    intro p hp
    by_cases hpm : p ∈ standardSurfaceSet g 0 1
    · rw [extendPuncture_coe g (cappingHomeo g f) ⟨p, hpm⟩]
      have ht1 : p.1.2 = 1 := snd_eq_one_of_mem_closedBall_diskCenter
        (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith [diskRadius_pos 1 0]) hp.1)) hp.2.le
      exact congrArg Subtype.val (cappingHomeo_apply_of_closedBall g f (x := ⟨p, hpm⟩) ht1
        (Metric.ball_subset_closedBall hp.1))
    · have hp0 : p = puncturePointClosed g :=
        by_contra fun hne ↦ hpm ((mem_standardSurfaceSet_zero_one_iff g p).mpr hne)
      rw [hp0, extendPuncture_puncturePointClosed]
  let gTop : TopCat.of (closedSurface g) ⟶ TopCat.of (closedSurface g) :=
    TopCat.ofHom (extendPuncture g (cappingHomeo g f) : C(closedSurface g, closedSurface g))
  have hmapsU : Set.MapsTo gTop U U := fun p hp ↦ by
    change extendPuncture g (cappingHomeo g f) p ∈ U; rwa [hfixU p hp]
  have hcompl := mapsTo_compl_puncture (extendPuncture g (cappingHomeo g f))
    (extendPuncture_puncturePointClosed g (cappingHomeo g f))
  have hinter_id : TopPair.interPairMap gTop hmapsU hcompl = 𝟙 _ := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_id]
    ext z : 1
    exact Subtype.ext ((TopPair.interPairMap_fst_apply gTop hmapsU hcompl z).trans (hfixU z.1 z.2))
  have hnat := TopPair.interPairMap_comp_excisionMap gTop hmapsU hcompl
  rw [hinter_id, Category.id_comp] at hnat
  have hmap_eq := congrArg (TopPair.singularHomologyMap · (ModuleCat.of ℤ ℤ) 2) hnat
  rw [TopPair.singularHomologyMap_comp] at hmap_eq
  have : IsIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of (closedSurface g)) U {puncturePointClosed g}ᶜ)
      (ModuleCat.of ℤ ℤ) 2) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset (ModuleCat.of ℤ ℤ)
      hUo isClosed_singleton (Set.singleton_subset_iff.mpr hp0U) 2
  have h1 : TopPair.singularHomologyMap
      (puncturePairMap (extendPuncture g (cappingHomeo g f))
        (extendPuncture_puncturePointClosed g (cappingHomeo g f)))
      (ModuleCat.of ℤ ℤ) 2 = 𝟙 _ :=
    (cancel_epi (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of (closedSurface g)) U {puncturePointClosed g}ᶜ)
      (ModuleCat.of ℤ ℤ) 2)).mp (by rw [Category.comp_id]; exact hmap_eq.symm)
  simp [localDegreeInt, localHomEndo, h1]

/-- The capped homomorphism lifted into the oriented punctured mapping class group:
`BorderedMappingClassGroup g 1 0 →* orientedPuncturedMod g`. -/
def cappingOrientedHom (g : ℕ) : BorderedMappingClassGroup g 1 0 →* orientedPuncturedMod g :=
  (cappingHom g).codRestrict (orientedPuncturedMod g) (cappingHom_mem_orientedPuncturedMod g)

/-- Underlying mapping class of `cappingOrientedHom g x`. -/
@[simp, grind =]
theorem coe_cappingOrientedHom_apply (g : ℕ) (x : BorderedMappingClassGroup g 1 0) :
    (cappingOrientedHom g x : Homeomorph.MappingClassGroup (StandardSurface g 0 1)) =
      cappingHom g x := by rfl

private lemma det_conjCLE_neg : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det < 0 := by
  have hdet : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
  linarith

/-- The complex-conjugation reflection reverses orientation at the puncture:
`puncturedOrientationHom g (conjReflPunctured g) = -1`. -/
theorem puncturedOrientationHom_conjReflPunctured (g : ℕ) :
    puncturedOrientationHom g (conjReflPunctured g) = -1 := by
  rw [conjReflPunctured_def]
  apply Units.ext
  rw [puncturedOrientationHom_mk_val, Units.val_neg, Units.val_one,
    localDegreeInt_congr (extendPuncture_conjReflPuncturedHomeo g) _
      (conjReflClosedHomeo_puncturePointClosed g)]
  let φ := punctureChart g
  have hp0 : puncturePointClosed g ∈ φ.source := puncturePointClosed_mem_chartSource g
  let R := ModuleCat.of ℤ ℤ
  let chartIso := TauCeti.singularHomologyComplSingletonIsoOfChart R φ hp0 2
  let fS : TopCat.of (closedSurface g) ⟶ TopCat.of (closedSurface g) :=
    TopCat.ofHom (conjReflClosedHomeo g : C(closedSurface g, closedSurface g))
  let fC : TopCat.of ℂ ⟶ TopCat.of ℂ :=
    TopCat.ofHom ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : C(ℂ, ℂ))
  have hsrc : Set.MapsTo fS φ.source φ.source := fun p hp ↦ by
    have hval : (fS p).1 = (starRingEnd ℂ p.1.1, p.1.2) := conjReflClosedHomeo_val g p
    refine ⟨?_, by rw [hval]; exact hp.2⟩
    rw [Metric.mem_ball, Complex.dist_eq, hval, ← star_puncturePt g 0 1 0, ← map_sub,
      Complex.norm_conj]
    simpa [Metric.mem_ball, Complex.dist_eq] using hp.1
  have htgt : Set.MapsTo fC φ.target φ.target := fun w hw ↦ by
    have hw' : w ∈ Metric.ball (0 : ℂ) (2 * diskRadius 0 1) := hw
    rw [Metric.mem_ball, dist_zero_right] at hw'
    change fC w ∈ Metric.ball (0 : ℂ) (2 * diskRadius 0 1)
    rw [Metric.mem_ball, dist_zero_right]
    simpa [fC, Complex.norm_conj] using hw'
  have hcomplC : Set.MapsTo fC ({(0 : ℂ)}ᶜ : Set (TopCat.of ℂ)) ({(0 : ℂ)}ᶜ : Set (TopCat.of ℂ)) :=
    fun w hw h0 ↦ hw (Complex.conjCLE.injective (by simpa [fC] using h0))
  have hcomplC' : Set.MapsTo fC ({φ (puncturePointClosed g)}ᶜ : Set (TopCat.of ℂ))
      ({φ (puncturePointClosed g)}ᶜ : Set (TopCat.of ℂ)) := by
    rw [punctureChart_puncturePointClosed]; exact hcomplC
  have hφ_conj : ∀ p : closedSurface g, φ (conjReflClosedHomeo g p) = Complex.conjCLE (φ p) :=
    fun p ↦ by
      change (conjReflClosedHomeo g p).1.1 - puncturePt g 0 1 0 =
        starRingEnd ℂ (p.1.1 - puncturePt g 0 1 0)
      rw [conjReflClosedHomeo_val, map_sub, star_puncturePt]
  have hcomplS := mapsTo_compl_puncture (conjReflClosedHomeo g)
    (conjReflClosedHomeo_puncturePointClosed g)
  have hφ_iff : ∀ z : TopCat.of φ.source,
      z ∈ (Subtype.val ⁻¹' {puncturePointClosed g}ᶜ : Set (TopCat.of φ.source)) ↔
        φ.toHomeomorphSourceTarget z ∈
          (Subtype.val ⁻¹' {φ (puncturePointClosed g)}ᶜ : Set (TopCat.of φ.target)) :=
    fun z ↦ (φ.injOn.eq_iff z.2 hp0).not.symm
  let φIso := TopPair.ofSubsetIso (X := TopCat.of φ.source) (Y := TopCat.of φ.target)
    φ.toHomeomorphSourceTarget hφ_iff
  let eSrc := TopPair.excisionMap (X := TopCat.of (closedSurface g)) φ.source
    {puncturePointClosed g}ᶜ
  let eTgt := TopPair.excisionMap (X := TopCat.of ℂ) φ.target {φ (puncturePointClosed g)}ᶜ
  have hsq_src : TopPair.interPairMap fS hsrc hcomplS ≫ eSrc =
      eSrc ≫ puncturePairMap (conjReflClosedHomeo g) (conjReflClosedHomeo_puncturePointClosed g) :=
    TopPair.interPairMap_comp_excisionMap fS hsrc hcomplS
  have hsq_tgt : TopPair.interPairMap fC htgt hcomplC' ≫ eTgt =
      eTgt ≫ TopPair.ofSubsetMap fC hcomplC' :=
    TopPair.interPairMap_comp_excisionMap fC htgt hcomplC'
  have hsq_mid : TopPair.interPairMap fS hsrc hcomplS ≫ φIso.hom =
      φIso.hom ≫ TopPair.interPairMap fC htgt hcomplC' := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    have hφfst : TopPair.Hom.fst φIso.hom =
        TopCat.ofHom (φ.toHomeomorphSourceTarget : C(φ.source, φ.target)) := by
      dsimp only [φIso]; rw [TopPair.ofSubsetIso_hom]; exact TopPair.ofSubsetMap_fst _ _
    rw [hφfst]
    ext z : 1
    apply Subtype.ext
    change φ (TopPair.Hom.fst (TopPair.interPairMap fS hsrc hcomplS) z).1 =
      (TopPair.Hom.fst (TopPair.interPairMap fC htgt hcomplC') (φ.toHomeomorphSourceTarget z)).1
    exact (congrArg φ (TopPair.interPairMap_fst_apply fS hsrc hcomplS z)).trans
      ((hφ_conj z.1).trans
        (TopPair.interPairMap_fst_apply fC htgt hcomplC' (φ.toHomeomorphSourceTarget z)).symm)
  have hexc : TopPair.singularHomologyMap eSrc R 2 ≫ chartIso.hom =
      TopPair.singularHomologyMap φIso.hom R 2 ≫ TopPair.singularHomologyMap eTgt R 2 :=
    TauCeti.singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom
      R φ hp0 2
  have hconj_hom : TopPair.singularHomologyMap
        (puncturePairMap (conjReflClosedHomeo g) (conjReflClosedHomeo_puncturePointClosed g)) R 2 ≫
        chartIso.hom =
      chartIso.hom ≫ TopPair.singularHomologyMap (TopPair.ofSubsetMap fC hcomplC') R 2 := by
    have : IsIso (TopPair.singularHomologyMap eSrc R 2) :=
      TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset R
        φ.open_source isClosed_singleton (Set.singleton_subset_iff.mpr hp0) 2
    refine (cancel_epi (TopPair.singularHomologyMap eSrc R 2)).mp ?_
    calc TopPair.singularHomologyMap eSrc R 2 ≫
          TopPair.singularHomologyMap
            (puncturePairMap (conjReflClosedHomeo g) (conjReflClosedHomeo_puncturePointClosed g))
            R 2 ≫ chartIso.hom
        = TopPair.singularHomologyMap (TopPair.interPairMap fS hsrc hcomplS) R 2 ≫
          TopPair.singularHomologyMap eSrc R 2 ≫ chartIso.hom := by
          rw [← Category.assoc, ← TopPair.singularHomologyMap_comp, ← hsq_src,
            TopPair.singularHomologyMap_comp, Category.assoc]
      _ = TopPair.singularHomologyMap (TopPair.interPairMap fS hsrc hcomplS) R 2 ≫
          TopPair.singularHomologyMap φIso.hom R 2 ≫ TopPair.singularHomologyMap eTgt R 2 := by
          rw [hexc]
      _ = TopPair.singularHomologyMap φIso.hom R 2 ≫
          TopPair.singularHomologyMap (TopPair.interPairMap fC htgt hcomplC') R 2 ≫
          TopPair.singularHomologyMap eTgt R 2 := by
          rw [← Category.assoc, ← TopPair.singularHomologyMap_comp, hsq_mid,
            TopPair.singularHomologyMap_comp, Category.assoc]
      _ = TopPair.singularHomologyMap φIso.hom R 2 ≫
          TopPair.singularHomologyMap eTgt R 2 ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetMap fC hcomplC') R 2 := by
          rw [← TopPair.singularHomologyMap_comp, hsq_tgt, TopPair.singularHomologyMap_comp]
      _ = TopPair.singularHomologyMap eSrc R 2 ≫
          chartIso.hom ≫ TopPair.singularHomologyMap (TopPair.ofSubsetMap fC hcomplC') R 2 := by
          rw [← Category.assoc, ← hexc, Category.assoc]
  have hlin :
      TopPair.singularHomologyMap (TopPair.ofSubsetMap fC hcomplC') R 2 = (-1 : ℤ) • 𝟙 _ := by
    have h0 := TauCeti.singularHomologyMap_continuousLinearMap_compl_zero R
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) hcomplC 2
    rw [sign_neg det_conjCLE_neg, SignType.coe_neg_one] at h0
    have hEq : φ (puncturePointClosed g) = 0 := punctureChart_puncturePointClosed g
    have hgen : ∀ (z : ℂ) (hz : z = 0)
        (hm : Set.MapsTo fC ({z}ᶜ : Set (TopCat.of ℂ)) ({z}ᶜ : Set (TopCat.of ℂ))),
        TopPair.singularHomologyMap (TopPair.ofSubsetMap fC hm) R 2 = (-1 : ℤ) • 𝟙 _ := by
      rintro _ rfl _; exact h0
    exact hgen (φ (puncturePointClosed g)) hEq hcomplC'
  have hneg : TopPair.singularHomologyMap
      (puncturePairMap (conjReflClosedHomeo g) (conjReflClosedHomeo_puncturePointClosed g)) R 2 =
      (-1 : ℤ) • 𝟙 _ := by
    rw [hlin, Preadditive.comp_zsmul, Category.comp_id] at hconj_hom
    exact (cancel_mono chartIso.hom).mp
      (by rw [hconj_hom, Preadditive.zsmul_comp, Category.id_comp])
  have hendo : localHomEndo (conjReflClosedHomeo g) (conjReflClosedHomeo_puncturePointClosed g) =
      (-1 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ) := by
    dsimp only [localHomEndo]
    change (localHomIso g).inv ≫
        TopPair.singularHomologyMap
          (puncturePairMap (conjReflClosedHomeo g) (conjReflClosedHomeo_puncturePointClosed g))
          R 2 ≫ (localHomIso g).hom = (-1 : ℤ) • 𝟙 R
    rw [hneg, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Iso.inv_hom_id]
  simp [localDegreeInt, hendo]

/-- The complex-conjugation reflection does not lie in `orientedPuncturedMod g`. -/
theorem conjReflPunctured_notMem_orientedPuncturedMod (g : ℕ) :
    conjReflPunctured g ∉ orientedPuncturedMod g := by
  rw [mem_orientedPuncturedMod_iff, puncturedOrientationHom_conjReflPunctured]
  decide

/-- The oriented punctured mapping class group `orientedPuncturedMod g` has index `2` in
`Homeomorph.MappingClassGroup (StandardSurface g 0 1)`. -/
theorem index_orientedPuncturedMod (g : ℕ) : (orientedPuncturedMod g).index = 2 := by
  rw [orientedPuncturedMod_def, Subgroup.index_ker]
  have htop : (puncturedOrientationHom g).range = ⊤ := by
    ext u; simp only [Subgroup.mem_top, iff_true]
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact one_mem _
    · exact ⟨conjReflPunctured g, puncturedOrientationHom_conjReflPunctured g⟩
  rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]; decide

/-- `Homeomorph.MappingClassGroup (StandardSurface g 0 1)` is generated by
`orientedPuncturedMod g` and `conjReflPunctured g`. -/
theorem closure_orientedPuncturedMod_conjReflPunctured (g : ℕ) :
    Subgroup.closure
        ((orientedPuncturedMod g : Set (Homeomorph.MappingClassGroup (StandardSurface g 0 1))) ∪
          {conjReflPunctured g}) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rcases Int.units_eq_one_or (puncturedOrientationHom g y) with h1 | hneg
  · exact Subgroup.subset_closure (Or.inl h1)
  · have hprod : y * conjReflPunctured g ∈ orientedPuncturedMod g := by
      rw [mem_orientedPuncturedMod_iff, map_mul, hneg, puncturedOrientationHom_conjReflPunctured]
      decide
    have hy : y = (y * conjReflPunctured g) * conjReflPunctured g := by
      rw [mul_assoc, ← sq, conjReflPunctured_sq, mul_one]
    rw [hy]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl hprod))
      (Subgroup.subset_closure (Or.inr rfl))

/-- Conjugation action of `Homeomorph.MappingClassGroup (StandardSurface g 0 1)` on its normal
index-`2` subgroup `orientedPuncturedMod g`. -/
def conjPuncturedAut (g : ℕ) :
    Homeomorph.MappingClassGroup (StandardSurface g 0 1) →* MulAut (orientedPuncturedMod g) where
  toFun y :=
    { toFun := fun x ↦ ⟨y * x.1 * y⁻¹, (instNormalOrientedPuncturedMod g).conj_mem x.1 x.2 y⟩
      invFun := fun x ↦ ⟨y⁻¹ * x.1 * y, by
        simpa using (instNormalOrientedPuncturedMod g).conj_mem x.1 x.2 y⁻¹⟩
      left_inv := fun x ↦ Subtype.ext (by group)
      right_inv := fun x ↦ Subtype.ext (by group)
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (by
        change y * (x₁.1 * x₂.1) * y⁻¹ = (y * x₁.1 * y⁻¹) * (y * x₂.1 * y⁻¹); group) }
  map_one' := by ext x : 1; apply Subtype.ext; simp
  map_mul' y₁ y₂ := by
    ext x : 1; apply Subtype.ext
    change y₁ * y₂ * x.1 * (y₁ * y₂)⁻¹ = y₁ * (y₂ * x.1 * y₂⁻¹) * y₁⁻¹; group

/-- Underlying mapping class of `conjPuncturedAut g y x`. -/
@[simp, grind =]
theorem coe_conjPuncturedAut_apply (g : ℕ)
    (y : Homeomorph.MappingClassGroup (StandardSurface g 0 1)) (x : orientedPuncturedMod g) :
    (conjPuncturedAut g y x : Homeomorph.MappingClassGroup (StandardSurface g 0 1)) =
      y * x.1 * y⁻¹ := by rfl

/-- `cappingOrientedHom g` intertwines `conjReflBorderedAut g` with conjugation by
`conjReflPunctured g` on `orientedPuncturedMod g`. -/
theorem cappingOrientedHom_conjReflBorderedAut (g : ℕ) (x : BorderedMappingClassGroup g 1 0) :
    cappingOrientedHom g (conjReflBorderedAut g x) =
      conjPuncturedAut g (conjReflPunctured g) (cappingOrientedHom g x) := by
  apply Subtype.ext
  rw [coe_cappingOrientedHom_apply, coe_conjPuncturedAut_apply, coe_cappingOrientedHom_apply]
  exact cappingHom_conjReflBorderedAut g x

end TopologicalSpace

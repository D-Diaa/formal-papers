module

public import PaperLib.Topology.SurfaceMappingClass.BaseCases

import PaperLib.Topology.SurfaceMappingClass.DehnNielsenBaer
import PaperLib.Topology.SurfaceMappingClass.SymplecticRepresentation
import TauCeti.GroupTheory.SurfaceGroup.LowGenus

/-!
# Homeomorphism Transport and Genus-1 Torus Dehn Twist Generation

Under standard Lean axioms, homeomorphism transport of homological degree, oriented mapping class
subgroups, and
finite Dehn twist generation, together with the genus-$1$ torus Dehn–Lickorish theorem:

1. **Homeomorphism invariance and transport**:
   - `TauCeti.HomologicalOrientation.degree_homeoCongr`: conjugating a self-homeomorphism $f$ along
     any homeomorphism $e : S \simeq_t S'$ between closed connected oriented $n$-manifolds preserves
     homological degree.
     - `TauCeti.HomologicalOrientation.mappingClassOrientationHom_congr` and
       `TauCeti.HomologicalOrientation.map_congr_orientedMappingClassSubgroup`: transport of the
       orientation character and `orientedMappingClassSubgroup` under `MappingClassGroup.congr e`.
     - `TauCeti.HomologicalOrientation.lickorish_dehnTwist_generation_of_homeomorph`: transports
       finite Dehn twist generation of `orientedMappingClassSubgroup` along any homeomorphism
       $e : S \simeq_t S'$ between closed connected oriented surfaces.
2. **Genus-$1$ torus Dehn twist generation**:
   - `TauCeti.HomologicalOrientation.lickorish_dehnTwist_generation_torus`: on `Circle × Circle`
     equipped with any $2$-dimensional charted space and homological orientation, the two implanted
     Dehn twists `[torusMeridianTwist]` and `[torusLongitudeTwist]` generate
     `o.orientedMappingClassSubgroup hE`.

## Main declarations

- `TauCeti.HomologicalOrientation.degree_homeoCongr`
- `TauCeti.HomologicalOrientation.mappingClassOrientationHom_congr`
- `TauCeti.HomologicalOrientation.map_congr_orientedMappingClassSubgroup`
- `TauCeti.HomologicalOrientation.lickorish_dehnTwist_generation_of_homeomorph`
- `TauCeti.HomologicalOrientation.lickorish_dehnTwist_generation_torus`
-/

public section

open Matrix Set Topology
open scoped MatrixGroups

namespace TauCeti.HomologicalOrientation

/-! ### 1. Homeomorphism Transport of Degree, Oriented Subgroups, and Twist Generation -/

section HomeomorphTransport

variable {S S' E E' : Type}
  [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [TopologicalSpace S'] [T2Space S'] [CompactSpace S'] [ConnectedSpace S']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' S']

/-- Conjugating a self-homeomorphism $f : S \simeq_t S$ along a homeomorphism $e : S \simeq_t S'$
between compact connected oriented $n$-manifolds preserves homological degree. -/
theorem degree_homeoCongr {n : ℕ}
    (o : HomologicalOrientation S E n) (o' : HomologicalOrientation S' E' n)
    (hE : Module.finrank ℝ E = n) (hE' : Module.finrank ℝ E' = n)
    (e : S ≃ₜ S') (f : S ≃ₜ S) :
    o'.degree o' hE' ((Homeomorph.homeoCongr e f : S' ≃ₜ S') : C(S', S')) =
      o.degree o hE (f : C(S, S)) := by
  have hcomp_id : ((e : C(S, S')).comp (e.symm : C(S', S))) = ContinuousMap.id S' :=
    ContinuousMap.ext fun y ↦ e.apply_symm_apply y
  have hprod : o.degree o' hE (e : C(S, S')) * o'.degree o hE' (e.symm : C(S', S)) = 1 := by
    rw [← o'.degree_comp o o' hE' hE hE' e.continuous.isProperMap e.symm.continuous.isProperMap,
      hcomp_id, o'.degree_id hE']
  have hcongr : ((Homeomorph.homeoCongr e f : S' ≃ₜ S') : C(S', S')) =
      ((e : C(S, S')).comp (f : C(S, S))).comp (e.symm : C(S', S)) :=
    ContinuousMap.ext fun y ↦ by simp [Homeomorph.homeoCongr_apply_apply]
  rw [hcongr,
    o'.degree_comp o o' hE' hE hE' (e.continuous.comp f.continuous).isProperMap
      e.symm.continuous.isProperMap,
    o.degree_comp o o' hE hE hE' e.continuous.isProperMap f.continuous.isProperMap,
    mul_right_comm, hprod, one_mul]

/-- The orientation character `mappingClassOrientationHom` is invariant under homeomorphism
conjugation `Homeomorph.MappingClassGroup.congr e`. -/
theorem mappingClassOrientationHom_congr {n : ℕ}
    (o : HomologicalOrientation S E n) (o' : HomologicalOrientation S' E' n)
    (hE : Module.finrank ℝ E = n) (hE' : Module.finrank ℝ E' = n)
    (e : S ≃ₜ S') (x : Homeomorph.MappingClassGroup S) :
    o'.mappingClassOrientationHom hE' (Homeomorph.MappingClassGroup.congr e x) =
      o.mappingClassOrientationHom hE x := by
  obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective S x
  rw [Homeomorph.MappingClassGroup.congr_mk, mappingClassOrientationHom_mk,
    mappingClassOrientationHom_mk, Units.ext_iff, coe_homeomorphOrientationHom_apply,
    coe_homeomorphOrientationHom_apply]
  exact o.degree_homeoCongr o' hE hE' e f

/-- Transporting `o.orientedMappingClassSubgroup hE` along `Homeomorph.MappingClassGroup.congr e`
yields `o'.orientedMappingClassSubgroup hE'`. -/
theorem map_congr_orientedMappingClassSubgroup {n : ℕ}
    (o : HomologicalOrientation S E n) (o' : HomologicalOrientation S' E' n)
    (hE : Module.finrank ℝ E = n) (hE' : Module.finrank ℝ E' = n)
    (e : S ≃ₜ S') :
    (o.orientedMappingClassSubgroup hE).map (Homeomorph.MappingClassGroup.congr e).toMonoidHom =
      o'.orientedMappingClassSubgroup hE' := by
  ext y
  rw [Subgroup.mem_map, mem_orientedMappingClassSubgroup_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, mappingClassOrientationHom_congr o o' hE hE' e x]
    exact (mem_orientedMappingClassSubgroup_iff o hE).mp hx
  · intro hy
    refine ⟨(Homeomorph.MappingClassGroup.congr e).symm y, ?_,
      (Homeomorph.MappingClassGroup.congr e).apply_symm_apply y⟩
    rw [mem_orientedMappingClassSubgroup_iff, ← mappingClassOrientationHom_congr o o' hE hE' e,
      MulEquiv.apply_symm_apply]
    exact hy

/-- Transport of Dehn–Lickorish finite Dehn twist generation along a homeomorphism $e : S \simeq_t
S'$ between compact connected oriented topological surfaces. -/
theorem lickorish_dehnTwist_generation_of_homeomorph
    (o : HomologicalOrientation S E 2) (o' : HomologicalOrientation S' E' 2)
    (hE : Module.finrank ℝ E = 2) (hE' : Module.finrank ℝ E' = 2)
    (e : S ≃ₜ S')
    (hgen : ∃ F : Finset (Homeomorph.MappingClassGroup S'),
      (F : Set (Homeomorph.MappingClassGroup S')) ⊆
        Homeomorph.MappingClassGroup.dehnTwistGeneratorSet S' ∧
      Subgroup.closure (F : Set (Homeomorph.MappingClassGroup S')) =
        o'.orientedMappingClassSubgroup hE') :
    ∃ F : Finset (Homeomorph.MappingClassGroup S),
      (F : Set (Homeomorph.MappingClassGroup S)) ⊆
        Homeomorph.MappingClassGroup.dehnTwistGeneratorSet S ∧
      Subgroup.closure (F : Set (Homeomorph.MappingClassGroup S)) =
        o.orientedMappingClassSubgroup hE := by
  obtain ⟨F', hF'sub, hF'cl⟩ := hgen
  let φ := Homeomorph.MappingClassGroup.congr e.symm
  refine ⟨F'.map φ.toEquiv.toEmbedding, ?_, ?_⟩
  · rw [Finset.coe_map]
    exact (Set.image_mono hF'sub).trans (Homeomorph.MappingClassGroup.congr_dehnTwistGeneratorSet
      e.symm).subset
  · rw [Finset.coe_map]
    change Subgroup.closure (φ.toMonoidHom '' (F' : Set _)) = o.orientedMappingClassSubgroup hE
    rw [← MonoidHom.map_closure φ.toMonoidHom, hF'cl]
    exact o'.map_congr_orientedMappingClassSubgroup o hE' hE e.symm

end HomeomorphTransport

/-! ### 2. Genus-1 Torus Dehn Twist Generation -/

section TorusTwistGeneration

open Homeomorph.MappingClassGroup TauCeti.SurfaceGroup TauCeti.SurfaceGroup.Orientable

private def torusOrientationReversingAut : MulAut (TauCeti.SurfaceGroup.Orientable 1 0) :=
  MulAut.congr torusEquiv.symm
    { toFun := fun g ↦ Multiplicative.ofAdd ![g.toAdd 0, -g.toAdd 1]
      invFun := fun g ↦ Multiplicative.ofAdd ![g.toAdd 0, -g.toAdd 1]
      left_inv := fun g ↦ Multiplicative.toAdd.injective (by
        ext i; fin_cases i <;> simp)
      right_inv := fun g ↦ Multiplicative.toAdd.injective (by
        ext i; fin_cases i <;> simp)
      map_mul' := fun g₁ g₂ ↦ Multiplicative.toAdd.injective (by
        ext i; fin_cases i <;> simp [add_comm]) }

private lemma surfaceGroupSymplecticSign_torusOrientationReversingAut :
    surfaceGroupSymplecticSign 1 le_rfl (MulAut.outAutMk _ torusOrientationReversingAut) = -1 := by
  rw [surfaceGroupSymplecticSign_eq_iff]
  have hmat : (surfaceGroupAbMatrixHom 1
      (MulAut.outAutMk _ torusOrientationReversingAut)).val = ![![1, 0], ![0, -1]] := by
    have ha : torusOrientationReversingAut (a 1 0 0) = a 1 0 0 := by
      apply torusEquiv.injective
      simp [torusOrientationReversingAut, MulAut.congr_apply, torusEquiv_a]
    have hb : torusOrientationReversingAut (b 1 0 0) = (b 1 0 0)⁻¹ := by
      apply torusEquiv.injective
      simp [torusOrientationReversingAut, MulAut.congr_apply, torusEquiv_b]
    have h0 : (surfaceGroupAbMatrixHom 1
        (MulAut.outAutMk _ torusOrientationReversingAut)).val *ᵥ Pi.single (0 : Fin 2) 1 =
        Pi.single (0 : Fin 2) 1 := by
      have hinl : finSumFinEquiv (Sum.inl (0 : Fin 1)) = (0 : Fin (1 + 1)) := by decide
      rw [← hinl, surfaceGroupAbMatrixHom_outAutMk_mulVec, abEnd_single_inl, ha, abHom_a,
        toAdd_ofAdd]
    have h1 : (surfaceGroupAbMatrixHom 1
        (MulAut.outAutMk _ torusOrientationReversingAut)).val *ᵥ Pi.single (1 : Fin 2) 1 =
        -(Pi.single (1 : Fin 2) 1) := by
      have hinr : finSumFinEquiv (Sum.inr (0 : Fin 1)) = (1 : Fin (1 + 1)) := by decide
      rw [← hinr, surfaceGroupAbMatrixHom_outAutMk_mulVec, abEnd_single_inr, hb, map_inv, abHom_b,
        toAdd_inv, toAdd_ofAdd]
    ext i j
    fin_cases j
    · have := congrFun h0 i; rw [Matrix.mulVec_single] at this; fin_cases i <;> simpa using this
    · have := congrFun h1 i; rw [Matrix.mulVec_single] at this; fin_cases i <;> simpa using this
  rw [hmat]
  have hJ : TauCeti.JFin 1 ℤ = ![![(0 : ℤ), -1], ![1, 0]] := by
    ext i j
    rw [TauCeti.JFin_eq_submatrix, Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;> decide
  rw [hJ]
  decide

private lemma exists_mappingClassOrientationHom_torus_eq_neg_one
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E (Circle × Circle)]
    (o : HomologicalOrientation (Circle × Circle) E 2) (hE : Module.finrank ℝ E = 2) :
    ∃ r : Homeomorph.MappingClassGroup (Circle × Circle),
      o.mappingClassOrientationHom hE r = -1 := by
  obtain ⟨eπ⟩ := exists_fundamentalGroupMulEquiv_orientable hE ⟨o⟩
    TauCeti.surfaceGenus_circle_prod_circle le_rfl ((1 : Circle), (1 : Circle))
  obtain ⟨r, hr⟩ := surjective_toOutFundamentalGroup_torus
    ((MulAut.OutAut.congr eπ).symm (MulAut.outAutMk _ torusOrientationReversingAut))
  refine ⟨r, ?_⟩
  rw [o.mappingClassOrientationHom_eq_surfaceGroupSymplecticSign hE
    TauCeti.surfaceGenus_circle_prod_circle le_rfl ((1 : Circle), (1 : Circle)) eπ r,
    hr, MulEquiv.apply_symm_apply]
  exact surfaceGroupSymplecticSign_torusOrientationReversingAut

/-- **Genus-$1$ Dehn–Lickorish theorem**: on the $2$-torus `Circle × Circle` with any
$2$-dimensional charted space and homological orientation, the oriented mapping class group
`o.orientedMappingClassSubgroup hE` is generated by the two implanted Dehn twists
`[torusMeridianTwist]` and `[torusLongitudeTwist]`. -/
theorem lickorish_dehnTwist_generation_torus
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E (Circle × Circle)]
    (o : HomologicalOrientation (Circle × Circle) E 2) (hE : Module.finrank ℝ E = 2) :
    ∃ F : Finset (Homeomorph.MappingClassGroup (Circle × Circle)),
      (F : Set (Homeomorph.MappingClassGroup (Circle × Circle))) ⊆
        Homeomorph.MappingClassGroup.dehnTwistGeneratorSet (Circle × Circle) ∧
      Subgroup.closure (F : Set (Homeomorph.MappingClassGroup (Circle × Circle))) =
        o.orientedMappingClassSubgroup hE := by
  classical
  let F : Finset (Homeomorph.MappingClassGroup (Circle × Circle)) :=
    {Homeomorph.MappingClassGroup.mk Homeomorph.torusMeridianTwist,
      Homeomorph.MappingClassGroup.mk Homeomorph.torusLongitudeTwist}
  have hFset : (F : Set (Homeomorph.MappingClassGroup (Circle × Circle))) =
      {Homeomorph.MappingClassGroup.mk Homeomorph.torusMeridianTwist,
        Homeomorph.MappingClassGroup.mk Homeomorph.torusLongitudeTwist} := by
    simp [F]
  have hFsub : (F : Set (Homeomorph.MappingClassGroup (Circle × Circle))) ⊆
      dehnTwistGeneratorSet (Circle × Circle) := by
    rw [hFset]
    exact Set.pair_subset Homeomorph.mk_torusMeridianTwist_mem_dehnTwistGeneratorSet
      Homeomorph.mk_torusLongitudeTwist_mem_dehnTwistGeneratorSet
  have hH₁_eq : Matrix.SpecialLinearGroup.toGL.range.comap torusGLHom =
      Subgroup.closure (F : Set (Homeomorph.MappingClassGroup (Circle × Circle))) := by
    rw [hFset, comap_sl2_torusGLHom_eq_closure]
  have hle : Matrix.SpecialLinearGroup.toGL.range.comap torusGLHom ≤
      o.orientedMappingClassSubgroup hE := by
    rw [hH₁_eq]
    exact (Subgroup.closure_mono hFsub).trans
      (o.closure_dehnTwistGeneratorSet_le_orientedMappingClassSubgroup hE)
  have hmem_sl : ∀ y : Homeomorph.MappingClassGroup (Circle × Circle),
      y ∈ Matrix.SpecialLinearGroup.toGL.range.comap torusGLHom ↔
        Matrix.GeneralLinearGroup.det (torusGLHom y) = 1 := fun y ↦ by
    rw [Subgroup.mem_comap, MonoidHom.mem_range]
    refine ⟨fun ⟨A, hA⟩ ↦ by rw [← hA]; exact Units.ext A.prop, fun hdet ↦ ?_⟩
    refine ⟨⟨(torusGLHom y).val, congrArg Units.val hdet⟩, ?_⟩
    exact Units.ext rfl
  obtain ⟨r, hr⟩ := exists_mappingClassOrientationHom_torus_eq_neg_one o hE
  have hr_notMem : r ∉ o.orientedMappingClassSubgroup hE := by
    rw [mem_orientedMappingClassSubgroup_iff, hr]; decide
  have hr_det : Matrix.GeneralLinearGroup.det (torusGLHom r) = -1 :=
    (Int.units_eq_one_or _).resolve_left fun h1 ↦
      hr_notMem (hle ((hmem_sl r).mpr h1))
  refine ⟨F, hFsub, le_antisymm (hH₁_eq ▸ hle) fun x hx ↦ ?_⟩
  rw [← hH₁_eq, hmem_sl]
  rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det (torusGLHom x)) with h1 | hm1
  · exact h1
  · exfalso
    have hrx : r⁻¹ * x ∈ Matrix.SpecialLinearGroup.toGL.range.comap torusGLHom := by
      rw [hmem_sl, map_mul, map_inv, map_mul, map_inv, hr_det, hm1]; decide
    have hr_mem : r ∈ o.orientedMappingClassSubgroup hE := by
      have := mul_mem hx (inv_mem (hle hrx))
      simpa [mul_assoc] using this
    exact hr_notMem hr_mem

end TorusTwistGeneration

end TauCeti.HomologicalOrientation

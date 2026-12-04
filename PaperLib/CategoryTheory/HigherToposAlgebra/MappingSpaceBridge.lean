module

public import PaperLib.CategoryTheory.HigherToposAlgebra.TrivialFibration

import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Left–Right Mapping Space Contractibility Bridge

This module proves that in any quasicategory `E`, the right mapping space `E.rightMappingSpace x y`
is weakly contractible if and only if the left mapping space `E.leftMappingSpace x y` is weakly
contractible (`SSet.isWeaklyContractible_rightMappingSpace_iff_leftMappingSpace`), together with
the resulting terminal and initial vertex criteria in terms of left and right mapping spaces.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra
  MorphismProperty

open scoped SSet.modelCategoryQuillen

namespace SSet

section LeftRightMappingSpaceBridge

/-- The fiber of `coslice.π (const x : A ⟶ E)` over `y`, i.e., `A`-shaped left mapping space
from `x` to `y`. -/
noncomputable abbrev LSpace {E : SSet.{u}} (x y : E _⦋0⦌) (A : SSet.{u}) : SSet.{u} :=
  (fiber (coslice.π (SSet.const x : A ⟶ E)) y : SSet.{u})

/-- The fiber of `slice.π (const y : P ⟶ E)` over `x`, i.e., `P`-shaped right mapping space
from `x` to `y`. -/
noncomputable abbrev RSpace {E : SSet.{u}} (x y : E _⦋0⦌) (P : SSet.{u}) : SSet.{u} :=
  (fiber (slice.π (SSet.const y : P ⟶ E)) x : SSet.{u})

/-- Restriction `LSpace x y B ⟶ LSpace x y A` along a map `j : A ⟶ B`. -/
noncomputable def LMap {E : SSet.{u}} (x y : E _⦋0⦌) {A B : SSet.{u}} (j : A ⟶ B) :
    LSpace x y B ⟶ LSpace x y A :=
  Subcomplex.lift
    ((fiber (coslice.π (SSet.const x : B ⟶ E)) y).ι ≫
      coslice.map (p := SSet.const x) (q := SSet.const x) j (𝟙 E) (by simp [comp_const]))
    (by
      rw [range_le_fiber_iff, Category.assoc, coslice.map_π, Category.comp_id]
      have hfq : (fiber (coslice.π (SSet.const x : B ⟶ E)) y).ι ≫
          coslice.π (SSet.const x : B ⟶ E) = SSet.const y := by
        rw [← range_le_fiber_iff]; rintro _ _ ⟨z, rfl⟩; exact z.2
      exact hfq)

@[reassoc (attr := simp)]
lemma LMap_ι {E : SSet.{u}} (x y : E _⦋0⦌) {A B : SSet.{u}} (j : A ⟶ B) :
    LMap x y j ≫ (fiber (coslice.π (SSet.const x : A ⟶ E)) y).ι =
      (fiber (coslice.π (SSet.const x : B ⟶ E)) y).ι ≫
        coslice.map (p := SSet.const x) (q := SSet.const x) j (𝟙 E) (by simp [comp_const]) :=
  Subcomplex.lift_ι _ _

/-- Restriction `RSpace x y Q ⟶ RSpace x y P` along a map `u : P ⟶ Q`. -/
noncomputable def RMap {E : SSet.{u}} (x y : E _⦋0⦌) {P Q : SSet.{u}} (u : P ⟶ Q) :
    RSpace x y Q ⟶ RSpace x y P :=
  Subcomplex.lift
    ((fiber (slice.π (SSet.const y : Q ⟶ E)) x).ι ≫
      slice.map (p := SSet.const y) (q := SSet.const y) u (𝟙 E) (by simp [comp_const]))
    (by
      rw [range_le_fiber_iff, Category.assoc, slice.map_π, Category.comp_id]
      have hfq : (fiber (slice.π (SSet.const y : Q ⟶ E)) x).ι ≫
          slice.π (SSet.const y : Q ⟶ E) = SSet.const x := by
        rw [← range_le_fiber_iff]; rintro _ _ ⟨z, rfl⟩; exact z.2
      exact hfq)

@[reassoc (attr := simp)]
lemma RMap_ι {E : SSet.{u}} (x y : E _⦋0⦌) {P Q : SSet.{u}} (u : P ⟶ Q) :
    RMap x y u ≫ (fiber (slice.π (SSet.const y : P ⟶ E)) x).ι =
      (fiber (slice.π (SSet.const y : Q ⟶ E)) x).ι ≫
        slice.map (p := SSet.const y) (q := SSet.const y) u (𝟙 E) (by simp [comp_const]) :=
  Subcomplex.lift_ι _ _

private lemma LSpace_hom_join {E : SSet.{u}} {x y : E _⦋0⦌} {A P : SSet.{u}}
    (a : P ⟶ LSpace x y A) :
    join.inl A P ≫
        (coslice.homEquiv (a ≫ (fiber (coslice.π (SSet.const x : A ⟶ E)) y).ι)).1 =
      SSet.const x ∧
    join.inr A P ≫
        (coslice.homEquiv (a ≫ (fiber (coslice.π (SSet.const x : A ⟶ E)) y).ι)).1 =
      SSet.const y := by
  refine ⟨(coslice.homEquiv _).2, ?_⟩
  rw [← coslice.comp_π, Category.assoc]
  have hfq : (fiber (coslice.π (SSet.const x : A ⟶ E)) y).ι ≫
      coslice.π (SSet.const x : A ⟶ E) = SSet.const y := by
    rw [← range_le_fiber_iff]; rintro _ _ ⟨z, rfl⟩; exact z.2
  rw [hfq, comp_const]

private lemma RSpace_hom_join {E : SSet.{u}} {x y : E _⦋0⦌} {A P : SSet.{u}}
    (a : A ⟶ RSpace x y P) :
    join.inl A P ≫ (slice.homEquiv (a ≫ (fiber (slice.π (SSet.const y : P ⟶ E)) x).ι)).1 =
      SSet.const x ∧
    join.inr A P ≫ (slice.homEquiv (a ≫ (fiber (slice.π (SSet.const y : P ⟶ E)) x).ι)).1 =
      SSet.const y := by
  refine ⟨?_, (slice.homEquiv _).2⟩
  rw [← slice.comp_π, Category.assoc]
  have hfq : (fiber (slice.π (SSet.const y : P ⟶ E)) x).ι ≫
      slice.π (SSet.const y : P ⟶ E) = SSet.const x := by
    rw [← range_le_fiber_iff]; rintro _ _ ⟨z, rfl⟩; exact z.2
  rw [hfq, comp_const]

private lemma slice_homEquiv_RMap {E : SSet.{u}} {x y : E _⦋0⦌} {A P Q : SSet.{u}}
    (f : A ⟶ RSpace x y Q) (u : P ⟶ Q) :
    (slice.homEquiv ((f ≫ RMap x y u) ≫ Subcomplex.ι _)).1 =
      join.map (𝟙 A) u ≫ (slice.homEquiv (f ≫ Subcomplex.ι _)).1 := by
  rw [Category.assoc, RMap, Subcomplex.lift_ι, ← Category.assoc,
    slice.homEquiv_comp_map_coe, Category.comp_id]

private lemma coslice_homEquiv_LMap {E : SSet.{u}} {x y : E _⦋0⦌} {A B P : SSet.{u}}
    (f : P ⟶ LSpace x y B) (j : A ⟶ B) :
    (coslice.homEquiv ((f ≫ LMap x y j) ≫ Subcomplex.ι _)).1 =
      join.map j (𝟙 P) ≫ (coslice.homEquiv (f ≫ Subcomplex.ι _)).1 := by
  rw [Category.assoc, LMap, Subcomplex.lift_ι, ← Category.assoc,
    coslice.homEquiv_comp_map_coe, Category.comp_id]

private lemma hasLiftingProperty_LMap_iff_RMap {E : SSet.{u}} (x y : E _⦋0⦌)
    {A B P Q : SSet.{u}} (j : A ⟶ B) (u : P ⟶ Q) :
    HasLiftingProperty u (LMap x y j) ↔ HasLiftingProperty j (RMap x y u) := by
  constructor
  · intro hL
    refine ⟨fun {a b} sq ↦ ?_⟩
    let fa : join A Q ⟶ E :=
      (slice.homEquiv (a ≫ (fiber (slice.π (SSet.const y : Q ⟶ E)) x).ι)).1
    let fb : join B P ⟶ E :=
      (slice.homEquiv (b ≫ (fiber (slice.π (SSet.const y : P ⟶ E)) x).ι)).1
    have hfa := RSpace_hom_join a
    have hfb := RSpace_hom_join b
    have hcomm : join.map (𝟙 A) u ≫ fa = join.map j (𝟙 P) ≫ fb := by
      have h1 := congrArg (fun F ↦ (slice.homEquiv (F ≫ Subcomplex.ι _)).1) sq.w
      rw [slice_homEquiv_RMap] at h1
      conv_rhs at h1 => rw [Category.assoc, slice.homEquiv_comp_coe]
      exact h1
    let a' : P ⟶ LSpace x y B :=
      Subcomplex.lift (coslice.homEquiv.symm ⟨fb, hfb.1⟩) (by
        rw [range_le_fiber_iff, coslice.comp_π, Equiv.apply_symm_apply]; exact hfb.2)
    let b' : Q ⟶ LSpace x y A :=
      Subcomplex.lift (coslice.homEquiv.symm ⟨fa, hfa.1⟩) (by
        rw [range_le_fiber_iff, coslice.comp_π, Equiv.apply_symm_apply]; exact hfa.2)
    have hsq' : CommSq a' u (LMap x y j) b' := ⟨by
      rw [← cancel_mono (Subcomplex.ι _)]
      apply coslice.hom_ext
      rw [coslice_homEquiv_LMap]
      conv_rhs => rw [Category.assoc, coslice.homEquiv_comp_coe]
      dsimp only [a', b']
      rw [Subcomplex.lift_ι, Subcomplex.lift_ι]
      simp only [Equiv.apply_symm_apply]
      exact hcomm.symm⟩
    let l' : Q ⟶ LSpace x y B := hsq'.lift
    let fl : join B Q ⟶ E :=
      (coslice.homEquiv (l' ≫ (fiber (coslice.π (SSet.const x : B ⟶ E)) y).ι)).1
    have hfl := LSpace_hom_join l'
    refine ⟨⟨{ l := Subcomplex.lift (slice.homEquiv.symm ⟨fl, hfl.2⟩) (by
                 rw [range_le_fiber_iff, slice.comp_π, Equiv.apply_symm_apply]; exact hfl.1)
               fac_left := by
                 rw [← cancel_mono (Subcomplex.ι _)]
                 apply slice.hom_ext
                 rw [Category.assoc, Subcomplex.lift_ι, slice.homEquiv_comp_coe]
                 simp only [Equiv.apply_symm_apply]
                 have h := congrArg (fun F ↦ (coslice.homEquiv (F ≫ Subcomplex.ι _)).1)
                   hsq'.fac_right
                 rw [coslice_homEquiv_LMap] at h
                 dsimp only [b'] at h
                 rw [Subcomplex.lift_ι] at h
                 simp only [Equiv.apply_symm_apply] at h
                 exact h
               fac_right := by
                 rw [← cancel_mono (Subcomplex.ι _)]
                 apply slice.hom_ext
                 rw [slice_homEquiv_RMap, Subcomplex.lift_ι]
                 simp only [Equiv.apply_symm_apply]
                 have h := congrArg (fun F ↦ (coslice.homEquiv (F ≫ Subcomplex.ι _)).1)
                   hsq'.fac_left
                 rw [Category.assoc, coslice.homEquiv_comp_coe] at h
                 dsimp only [a'] at h
                 rw [Subcomplex.lift_ι] at h
                 simp only [Equiv.apply_symm_apply] at h
                 exact h }⟩⟩
  · intro hR
    refine ⟨fun {a b} sq ↦ ?_⟩
    let fa : join B P ⟶ E :=
      (coslice.homEquiv (a ≫ (fiber (coslice.π (SSet.const x : B ⟶ E)) y).ι)).1
    let fb : join A Q ⟶ E :=
      (coslice.homEquiv (b ≫ (fiber (coslice.π (SSet.const x : A ⟶ E)) y).ι)).1
    have hfa := LSpace_hom_join a
    have hfb := LSpace_hom_join b
    have hcomm : join.map j (𝟙 P) ≫ fa = join.map (𝟙 A) u ≫ fb := by
      have h1 := congrArg (fun F ↦ (coslice.homEquiv (F ≫ Subcomplex.ι _)).1) sq.w
      rw [coslice_homEquiv_LMap] at h1
      conv_rhs at h1 => rw [Category.assoc, coslice.homEquiv_comp_coe]
      exact h1
    let a' : A ⟶ RSpace x y Q :=
      Subcomplex.lift (slice.homEquiv.symm ⟨fb, hfb.2⟩) (by
        rw [range_le_fiber_iff, slice.comp_π, Equiv.apply_symm_apply]; exact hfb.1)
    let b' : B ⟶ RSpace x y P :=
      Subcomplex.lift (slice.homEquiv.symm ⟨fa, hfa.2⟩) (by
        rw [range_le_fiber_iff, slice.comp_π, Equiv.apply_symm_apply]; exact hfa.1)
    have hsq' : CommSq a' j (RMap x y u) b' := ⟨by
      rw [← cancel_mono (Subcomplex.ι _)]
      apply slice.hom_ext
      rw [slice_homEquiv_RMap]
      conv_rhs => rw [Category.assoc, slice.homEquiv_comp_coe]
      dsimp only [a', b']
      rw [Subcomplex.lift_ι, Subcomplex.lift_ι]
      simp only [Equiv.apply_symm_apply]
      exact hcomm.symm⟩
    let l' : B ⟶ RSpace x y Q := hsq'.lift
    let fl : join B Q ⟶ E :=
      (slice.homEquiv (l' ≫ (fiber (slice.π (SSet.const y : Q ⟶ E)) x).ι)).1
    have hfl := RSpace_hom_join l'
    refine ⟨⟨{ l := Subcomplex.lift (coslice.homEquiv.symm ⟨fl, hfl.1⟩) (by
                 rw [range_le_fiber_iff, coslice.comp_π, Equiv.apply_symm_apply]; exact hfl.2)
               fac_left := by
                 rw [← cancel_mono (Subcomplex.ι _)]
                 apply coslice.hom_ext
                 rw [Category.assoc, Subcomplex.lift_ι, coslice.homEquiv_comp_coe]
                 simp only [Equiv.apply_symm_apply]
                 have h := congrArg (fun F ↦ (slice.homEquiv (F ≫ Subcomplex.ι _)).1)
                   hsq'.fac_right
                 rw [slice_homEquiv_RMap] at h
                 dsimp only [b'] at h
                 rw [Subcomplex.lift_ι] at h
                 simp only [Equiv.apply_symm_apply] at h
                 exact h
               fac_right := by
                 rw [← cancel_mono (Subcomplex.ι _)]
                 apply coslice.hom_ext
                 rw [coslice_homEquiv_LMap, Subcomplex.lift_ι]
                 simp only [Equiv.apply_symm_apply]
                 have h := congrArg (fun F ↦ (slice.homEquiv (F ≫ Subcomplex.ι _)).1)
                   hsq'.fac_left
                 rw [Category.assoc, slice.homEquiv_comp_coe] at h
                 dsimp only [a'] at h
                 rw [Subcomplex.lift_ι] at h
                 simp only [Equiv.apply_symm_apply] at h
                 exact h }⟩⟩

private noncomputable def isTerminal_coslice_terminal (K : SSet.{u}) :
    IsTerminal (coslice (stdSimplex.isTerminalObj₀.from K)) :=
  IsTerminal.ofUniqueHom (fun _ ↦ coslice.homEquiv.symm
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    (fun _ _ ↦ coslice.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

private noncomputable def isTerminal_slice_terminal (K : SSet.{u}) :
    IsTerminal (slice (stdSimplex.isTerminalObj₀.from K)) :=
  IsTerminal.ofUniqueHom (fun _ ↦ slice.homEquiv.symm
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    (fun _ _ ↦ slice.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

private lemma leftFibration_LMap {E : SSet.{u}} [Quasicategory E] (x y : E _⦋0⦌)
    {A B : SSet.{u}} (j : A ⟶ B) [Mono j] :
    LeftFibration (LMap x y j) := by
  let p : E ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from E
  have : InnerFibration p :=
    (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 ‹_›
  let f : coslice (SSet.const x : B ⟶ E) ⟶ coslice (SSet.const x : A ⟶ E) :=
    coslice.map (p := SSet.const x) (q := SSet.const x) j (𝟙 E) (by simp [comp_const])
  have hf_lf : LeftFibration f := by
    let r := coslice.restrictionMap j p (SSet.const x : B ⟶ E)
    have : LeftFibration r := coslice.leftFibration_restrictionMap p (SSet.const x : B ⟶ E) j
    have hT₁ : IsTerminal (coslice ((SSet.const x : B ⟶ E) ≫ p)) := by
      rw [show (SSet.const x : B ⟶ E) ≫ p = stdSimplex.isTerminalObj₀.from B from
        stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact isTerminal_coslice_terminal B
    have hT₂ : IsTerminal (coslice (j ≫ (SSet.const x : B ⟶ E) ≫ p)) := by
      rw [show j ≫ (SSet.const x : B ⟶ E) ≫ p = stdSimplex.isTerminalObj₀.from A from
        stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact isTerminal_coslice_terminal A
    let eT : coslice ((SSet.const x : B ⟶ E) ≫ p) ≅
        coslice (j ≫ (SSet.const x : B ⟶ E) ≫ p) :=
      IsTerminal.uniqueUpToIso hT₁ hT₂
    have hiso_right : IsIso (coslice.map (p := (SSet.const x : B ⟶ E) ≫ p)
        (q := j ≫ (SSet.const x : B ⟶ E) ≫ p) j (𝟙 Δ[0]) (by simp)) := by
      rw [show coslice.map (p := (SSet.const x : B ⟶ E) ≫ p)
          (q := j ≫ (SSet.const x : B ⟶ E) ≫ p) j (𝟙 Δ[0]) (by simp) = eT.hom from
        hT₂.hom_ext _ _]
      infer_instance
    have : IsIso (Limits.pullback.fst
        (coslice.map (p := j ≫ SSet.const x) (q := j ≫ SSet.const x ≫ p) (𝟙 A) p (by simp))
        (coslice.map (p := SSet.const x ≫ p)
          (q := j ≫ SSet.const x ≫ p) j (𝟙 Δ[0]) (by simp))) :=
      (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
    have hfac : r ≫ Limits.pullback.fst _ _ =
        coslice.map (p := SSet.const x) (q := j ≫ SSet.const x) j (𝟙 E) (by simp) :=
      coslice.restrictionMap_fst j p (SSet.const x : B ⟶ E)
    have hcomp : f = r ≫ Limits.pullback.fst _ _ ≫
        eqToHom (by rw [comp_const]) := by
      rw [← Category.assoc, hfac]
      apply coslice.hom_ext
      simp [f]
    rw [hcomp]
    infer_instance
  have hpre : fiber (coslice.π (SSet.const x : B ⟶ E)) y =
      (fiber (coslice.π (SSet.const x : A ⟶ E)) y).preimage f := by
    ext ⟨m⟩ s
    simp only [mem_fiber_iff, Subcomplex.preimage_obj, Set.mem_preimage]
    have hπ := congrArg (fun u ↦ u.app (op m) s) (coslice.map_π (p := SSet.const x)
      (q := SSet.const x) j (𝟙 E) (by simp [comp_const]))
    simp only [NatTrans.comp_app, types_comp_apply, Category.comp_id] at hπ
    exact ⟨fun h ↦ by simpa [f, hπ] using h, fun h ↦ by simpa [f, hπ] using h⟩
  rw [leftFibration_iff_hasLiftingProperty]
  intro m i hi
  have := (leftFibration_iff_hasLiftingProperty f).1 hf_lf i hi
  have hfrom : HasLiftingProperty Λ[m, i].ι
      ((fiber (coslice.π (SSet.const x : A ⟶ E)) y).fromPreimage f) :=
    Subcomplex.hasLiftingProperty_fromPreimage Λ[m, i].ι f _
  let e : LSpace x y B ≅
      ((fiber (coslice.π (SSet.const x : A ⟶ E)) y).preimage f : SSet.{u}) :=
    Subcomplex.eqToIso hpre
  have hL : LMap x y j =
      e.hom ≫ (fiber (coslice.π (SSet.const x : A ⟶ E)) y).fromPreimage f := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.fromPreimage_ι, LMap,
      Subcomplex.lift_ι]
    rfl
  rw [hL]
  infer_instance

private lemma rightFibration_RMap {E : SSet.{u}} [Quasicategory E] (x y : E _⦋0⦌)
    {P Q : SSet.{u}} (u : P ⟶ Q) [Mono u] :
    RightFibration (RMap x y u) := by
  let p : E ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from E
  have : InnerFibration p :=
    (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 ‹_›
  let f : slice (SSet.const y : Q ⟶ E) ⟶ slice (SSet.const y : P ⟶ E) :=
    slice.map (p := SSet.const y) (q := SSet.const y) u (𝟙 E) (by simp [comp_const])
  have hf_rf : RightFibration f := by
    let r := slice.restrictionMap u p (SSet.const y : Q ⟶ E)
    have : RightFibration r := slice.rightFibration_restrictionMap p (SSet.const y : Q ⟶ E) u
    have hT₁ : IsTerminal (slice ((SSet.const y : Q ⟶ E) ≫ p)) := by
      rw [show (SSet.const y : Q ⟶ E) ≫ p = stdSimplex.isTerminalObj₀.from Q from
        stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact isTerminal_slice_terminal Q
    have hT₂ : IsTerminal (slice (u ≫ (SSet.const y : Q ⟶ E) ≫ p)) := by
      rw [show u ≫ (SSet.const y : Q ⟶ E) ≫ p = stdSimplex.isTerminalObj₀.from P from
        stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact isTerminal_slice_terminal P
    let eT : slice ((SSet.const y : Q ⟶ E) ≫ p) ≅
        slice (u ≫ (SSet.const y : Q ⟶ E) ≫ p) :=
      IsTerminal.uniqueUpToIso hT₁ hT₂
    have hiso_right : IsIso (slice.map (p := (SSet.const y : Q ⟶ E) ≫ p)
        (q := u ≫ (SSet.const y : Q ⟶ E) ≫ p) u (𝟙 Δ[0]) (by simp)) := by
      rw [show slice.map (p := (SSet.const y : Q ⟶ E) ≫ p)
          (q := u ≫ (SSet.const y : Q ⟶ E) ≫ p) u (𝟙 Δ[0]) (by simp) = eT.hom from
        hT₂.hom_ext _ _]
      infer_instance
    have : IsIso (Limits.pullback.fst
        (slice.map (p := u ≫ SSet.const y) (q := u ≫ SSet.const y ≫ p) (𝟙 P) p (by simp))
        (slice.map (p := SSet.const y ≫ p)
          (q := u ≫ SSet.const y ≫ p) u (𝟙 Δ[0]) (by simp))) :=
      (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
    have hfac : r ≫ Limits.pullback.fst _ _ =
        slice.map (p := SSet.const y) (q := u ≫ SSet.const y) u (𝟙 E) (by simp) :=
      slice.restrictionMap_fst u p (SSet.const y : Q ⟶ E)
    have hcomp : f = r ≫ Limits.pullback.fst _ _ ≫
        eqToHom (by rw [comp_const]) := by
      rw [← Category.assoc, hfac]
      apply slice.hom_ext
      simp [f]
    rw [hcomp]
    infer_instance
  have hpre : fiber (slice.π (SSet.const y : Q ⟶ E)) x =
      (fiber (slice.π (SSet.const y : P ⟶ E)) x).preimage f := by
    ext ⟨m⟩ s
    simp only [mem_fiber_iff, Subcomplex.preimage_obj, Set.mem_preimage]
    have hπ := congrArg (fun u ↦ u.app (op m) s) (slice.map_π (p := SSet.const y)
      (q := SSet.const y) u (𝟙 E) (by simp [comp_const]))
    simp only [NatTrans.comp_app, types_comp_apply, Category.comp_id] at hπ
    exact ⟨fun h ↦ by simpa [f, hπ] using h, fun h ↦ by simpa [f, hπ] using h⟩
  rw [rightFibration_iff_hasLiftingProperty]
  intro m i hi
  have := (rightFibration_iff_hasLiftingProperty f).1 hf_rf i hi
  have hfrom : HasLiftingProperty Λ[m, i].ι
      ((fiber (slice.π (SSet.const y : P ⟶ E)) x).fromPreimage f) :=
    Subcomplex.hasLiftingProperty_fromPreimage Λ[m, i].ι f _
  let e : RSpace x y Q ≅
      ((fiber (slice.π (SSet.const y : P ⟶ E)) x).preimage f : SSet.{u}) :=
    Subcomplex.eqToIso hpre
  have hR : RMap x y u =
      e.hom ≫ (fiber (slice.π (SSet.const y : P ⟶ E)) x).fromPreimage f := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.fromPreimage_ι, RMap,
      Subcomplex.lift_ι]
    rfl
  rw [hR]
  infer_instance

/-- Restriction `LMap x y j` along a right anodyne morphism `j` is a trivial fibration. -/
theorem rlp_monomorphisms_LMap_of_rightAnodyne {E : SSet.{u}} [Quasicategory E]
    (x y : E _⦋0⦌) {A B : SSet.{u}} (j : A ⟶ B) (hj : rightAnodyneExtensions j) :
    (monomorphisms SSet.{u}).rlp (LMap x y j) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [hasLiftingProperty_LMap_iff_RMap]
  have : RightFibration (RMap x y ∂Δ[n].ι) := rightFibration_RMap x y ∂Δ[n].ι
  rw [rightAnodyneExtensions_eq_llp] at hj
  exact hj (RMap x y ∂Δ[n].ι) (mem_rightFibrations _)

private lemma hasLiftingProperty_of_hasDimensionLT {X Y P Q : SSet.{u}} (i : X ⟶ Y) [Mono i]
    (p : P ⟶ Q) (m : ℕ) [HasDimensionLT Y m]
    (h : ∀ k < m, HasLiftingProperty ∂Δ[k].ι p) :
    HasLiftingProperty i p := by
  have hstep : ∀ d < m, HasLiftingProperty (relativeCellComplexOfMono.r i d) p := by
    intro d hd
    have hcoprod : HasLiftingProperty (relativeCellComplexOfMono.l i d) p := by
      refine ⟨fun {a b} sq ↦ ?_⟩
      have := h d hd
      have hsq_c (c : relativeCellComplexOfMono.Cell i d) :
          CommSq (c.ιSigmaBoundary ≫ a) ∂Δ[d].ι p (c.ιSigmaStdSimplex ≫ b) :=
        ⟨by rw [Category.assoc, sq.w, ← Category.assoc, c.ι_l, Category.assoc]⟩
      refine ⟨⟨{ l := Sigma.desc fun c ↦ (hsq_c c).lift
                 fac_left := by
                   ext c : 1
                   change (c.ιSigmaBoundary ≫ relativeCellComplexOfMono.l i d) ≫ _ = _
                   rw [c.ι_l, Category.assoc]
                   exact (congrArg (∂Δ[d].ι ≫ ·)
                     (Sigma.ι_comp_desc _ c)).trans (hsq_c c).fac_left
                 fac_right := by
                   ext c : 1
                   rw [Sigma.ι_comp_desc_assoc]
                   exact (hsq_c c).fac_right }⟩⟩
    refine ⟨fun {a b} sq ↦ ?_⟩
    have hpo := relativeCellComplexOfMono.isPushout i d
    have hsq' : CommSq (relativeCellComplexOfMono.t i d ≫ a)
        (relativeCellComplexOfMono.l i d) p (relativeCellComplexOfMono.b i d ≫ b) :=
      ⟨by
        rw [Category.assoc, sq.w, ← Category.assoc, relativeCellComplexOfMono.w,
          Category.assoc]⟩
    refine ⟨⟨{ l := hpo.desc a hsq'.lift hsq'.fac_left.symm
               fac_left := hpo.inl_desc _ _ _
               fac_right := hpo.hom_ext
                 (by rw [hpo.inl_desc_assoc, sq.w])
                 (by rw [hpo.inr_desc_assoc, hsq'.fac_right]) }⟩⟩
  have hind : ∀ k ≤ m,
      HasLiftingProperty (Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le k))) p := by
    intro k hk
    induction k with
    | zero =>
      have heq : Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le 0)) =
          𝟙 (skeletonOfMono i 0 : SSet.{u}) := rfl
      rw [heq]; infer_instance
    | succ k ih =>
      have hcomp : Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le (k + 1))) =
          Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le k)) ≫
            relativeCellComplexOfMono.r i k := rfl
      rw [hcomp]
      have := ih (Nat.le_of_succ_le hk)
      have := hstep k hk
      infer_instance
  have htop : skeletonOfMono i m = ⊤ := by
    apply le_antisymm le_top
    rintro ⟨d⟩ s _
    cases d using SimplexCategory.rec with | _ d =>
    obtain ⟨j, f, _, y, rfl⟩ := Y.exists_nonDegenerate s
    have hj : j < m := by
      by_contra hlt
      have hempty := Y.nonDegenerate_eq_empty_of_hasDimensionLT m j (by omega)
      exact Set.notMem_empty y.1 (hempty ▸ y.2)
    have hmem : Y.map f.op y.1 ∈ (Y.skeleton m).obj (op ⦋d⦌) :=
      (Y.skeleton m).map f.op (Y.mem_skeleton y.1 hj)
    exact (le_sup_right : Y.skeleton m ≤ skeletonOfMono i m) (op ⦋d⦌) hmem
  let e₀ : X ≅ (skeletonOfMono i 0 : SSet.{u}) :=
    asIso (Subcomplex.toRange i) ≪≫ Subcomplex.eqToIso (by simp)
  let eₘ : (skeletonOfMono i m : SSet.{u}) ≅ Y :=
    Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso Y
  have hfac : i = e₀.hom ≫ Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le m)) ≫
      eₘ.hom := by
    ext ⟨d⟩ x; rfl
  rw [hfac]
  have := hind m le_rfl
  infer_instance

private lemma isTerminalVertex_of_rlp_monomorphisms_to_stdSimplex_zero
    {B : SSet.{u}} (hB : (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from B))
    (b : B _⦋0⦌) : B.IsTerminalVertex b := by
  rw [isTerminalVertex_iff]
  intro n σ₀ _
  have := hB ∂Δ[n + 1].ι (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq σ₀ ∂Δ[n + 1].ι (stdSimplex.isTerminalObj₀.from B)
      (stdSimplex.isTerminalObj₀.from Δ[n + 1]) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left.symm⟩

private noncomputable def fiberIsoOfArrowIso {X₁ Y₁ X₂ Y₂ : SSet.{u}}
    {p₁ : X₁ ⟶ Y₁} {p₂ : X₂ ⟶ Y₂} (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂)
    (hw : p₁ ≫ eY.hom = eX.hom ≫ p₂) (y : Y₁ _⦋0⦌) :
    (fiber p₁ y : SSet.{u}) ≅ (fiber p₂ (eY.hom.app (op ⦋0⦌) y) : SSet.{u}) where
  hom := Subcomplex.lift ((fiber p₁ y).ι ≫ eX.hom) (by
    rw [range_le_fiber_iff, Category.assoc, ← hw]
    have hfq : (fiber p₁ y).ι ≫ p₁ = SSet.const y := by
      rw [← range_le_fiber_iff]; rintro _ _ ⟨z, rfl⟩; exact z.2
    rw [reassoc_of% hfq, const_comp])
  inv := Subcomplex.lift ((fiber p₂ (eY.hom.app (op ⦋0⦌) y)).ι ≫ eX.inv) (by
    rw [range_le_fiber_iff, Category.assoc]
    have hw' : eX.inv ≫ p₁ = p₂ ≫ eY.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hw, Category.assoc, eY.hom_inv_id,
        Category.comp_id]
    rw [hw']
    have hfq : (fiber p₂ (eY.hom.app (op ⦋0⦌) y)).ι ≫ p₂ =
        SSet.const (eY.hom.app (op ⦋0⦌) y) := by
      rw [← range_le_fiber_iff]; rintro _ _ ⟨z, rfl⟩; exact z.2
    rw [reassoc_of% hfq, const_comp]
    have hy : eY.inv.app (op ⦋0⦌) (eY.hom.app (op ⦋0⦌) y) = y :=
      congrArg (fun u ↦ u.app (op ⦋0⦌) y) eY.hom_inv_id
    rw [hy])
  hom_inv_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, Category.assoc, eX.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, Category.assoc, eX.inv_hom_id, Category.comp_id, Category.id_comp]

private noncomputable def isTerminal_LSpace_boundary_zero {E : SSet.{u}} (x y : E _⦋0⦌) :
    IsTerminal (LSpace x y (∂Δ[0] : SSet.{u})) := by
  have hbot : ¬ ((∂Δ[0] : SSet.{u})).Nonempty := by
    rintro ⟨z⟩; rw [boundary_zero] at z; exact z.2
  have : IsIso (coslice.π (SSet.const x : (∂Δ[0] : SSet.{u}) ⟶ E)) :=
    coslice.isIso_π _ hbot
  let e : LSpace x y (∂Δ[0] : SSet.{u}) ≅ (fiber (𝟙 E) y : SSet.{u}) :=
    fiberIsoOfArrowIso
      (asIso (coslice.π (SSet.const x : (∂Δ[0] : SSet.{u}) ⟶ E))) (Iso.refl E)
      (by simp) y
  let e' : (fiber (𝟙 E) y : SSet.{u}) ≅ Δ[0] :=
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := Subcomplex.lift (SSet.const y) (by rw [range_le_fiber_iff, Category.comp_id])
      hom_inv_id := by
        rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, Category.id_comp,
          comp_const]
        have hfq : (fiber (𝟙 E) y).ι ≫ 𝟙 E = SSet.const y := by
          rw [← range_le_fiber_iff]; rintro _ _ ⟨z, rfl⟩; exact z.2
        simpa using hfq.symm
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  exact stdSimplex.isTerminalObj₀.ofIso (e ≪≫ e').symm

private noncomputable def isTerminal_RSpace_boundary_zero {E : SSet.{u}} (x y : E _⦋0⦌) :
    IsTerminal (RSpace x y (∂Δ[0] : SSet.{u})) := by
  have hbot : ¬ ((∂Δ[0] : SSet.{u})).Nonempty := by
    rintro ⟨z⟩; rw [boundary_zero] at z; exact z.2
  have : IsIso (slice.π (SSet.const y : (∂Δ[0] : SSet.{u}) ⟶ E)) :=
    slice.isIso_π _ hbot
  let e : RSpace x y (∂Δ[0] : SSet.{u}) ≅ (fiber (𝟙 E) x : SSet.{u}) :=
    fiberIsoOfArrowIso (asIso (slice.π (SSet.const y : (∂Δ[0] : SSet.{u}) ⟶ E))) (Iso.refl E)
      (by simp) x
  let e' : (fiber (𝟙 E) x : SSet.{u}) ≅ Δ[0] :=
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := Subcomplex.lift (SSet.const x) (by rw [range_le_fiber_iff, Category.comp_id])
      hom_inv_id := by
        rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, Category.id_comp,
          comp_const]
        have hfq : (fiber (𝟙 E) x).ι ≫ 𝟙 E = SSet.const x := by
          rw [← range_le_fiber_iff]; rintro _ _ ⟨z, rfl⟩; exact z.2
        simpa using hfq.symm
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  exact stdSimplex.isTerminalObj₀.ofIso (e ≪≫ e').symm

private lemma rlp_monomorphisms_LMap_boundary_of_isWeaklyContractible
    {E : SSet.{u}} [Quasicategory E] {x y : E _⦋0⦌}
    (hL : IsWeaklyContractible (E.leftMappingSpace x y)) :
    ∀ m : ℕ, (monomorphisms SSet.{u}).rlp (LMap x y ∂Δ[m].ι) := by
  have hL₀ : (monomorphisms SSet.{u}).rlp
      (stdSimplex.isTerminalObj₀.from (LSpace x y Δ[0])) := by
    have h1 := (rlp_monomorphisms_to_stdSimplex_zero_iff_isWeaklyContractible
      (E.leftMappingSpace x y)).2 hL
    exact (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (CategoryTheory.Arrow.isoMk (leftMappingSpace.fiberCosliceIso x y) (Iso.refl Δ[0])
        (stdSimplex.isTerminalObj₀.hom_ext _ _)) |>.1 h1
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      let e : LSpace x y (∂Δ[0] : SSet.{u}) ≅ Δ[0] :=
        IsTerminal.uniqueUpToIso (isTerminal_LSpace_boundary_zero x y) stdSimplex.isTerminalObj₀
      exact (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
        (CategoryTheory.Arrow.isoMk (Iso.refl (LSpace x y Δ[0])) e
          (stdSimplex.isTerminalObj₀.hom_ext _ _)) |>.2 hL₀
    | m' + 1 =>
      let vLast : (Δ[m' + 1] : SSet.{u}) _⦋0⦌ :=
        stdSimplex.obj₀Equiv.symm (Fin.last (m' + 1))
      let V : (Δ[m' + 1] : SSet.{u}).Subcomplex := Subcomplex.ofSimplex vLast
      have hV_le : V ≤ ∂Δ[m' + 1] := by
        rw [Subcomplex.ofSimplex_le_iff, mem_boundary_iff_notMem_range]
        refine ⟨0, ?_⟩
        rintro ⟨t, ht⟩
        fin_cases t
        change (Fin.last (m' + 1)) = 0 at ht
        exact Fin.last_pos.ne' ht
      let jV : (V : SSet.{u}) ⟶ (∂Δ[m' + 1] : SSet.{u}) := Subcomplex.homOfLE hV_le
      let eV : (V : SSet.{u}) ≅ Δ[0] :=
        IsTerminal.uniqueUpToIso (Subcomplex.isTerminalOfSimplex vLast) stdSimplex.isTerminalObj₀
      have hLV_triv : (monomorphisms SSet.{u}).rlp
          (stdSimplex.isTerminalObj₀.from (LSpace x y (V : SSet.{u}))) := by
        let eL : LSpace x y (V : SSet.{u}) ≅ LSpace x y Δ[0] :=
          { hom := LMap x y eV.inv
            inv := LMap x y eV.hom
            hom_inv_id := by
              rw [← cancel_mono (Subcomplex.ι _), Category.id_comp]
              apply coslice.hom_ext
              rw [coslice_homEquiv_LMap, ← Category.id_comp (LMap x y eV.inv),
                coslice_homEquiv_LMap, ← join.map_comp_assoc]
              simp
            inv_hom_id := by
              rw [← cancel_mono (Subcomplex.ι _), Category.id_comp]
              apply coslice.hom_ext
              rw [coslice_homEquiv_LMap, ← Category.id_comp (LMap x y eV.hom),
                coslice_homEquiv_LMap, ← join.map_comp_assoc]
              simp }
        exact (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
          (CategoryTheory.Arrow.isoMk eL (Iso.refl Δ[0])
            (stdSimplex.isTerminalObj₀.hom_ext _ _)) |>.2 hL₀
      have hV_ra : rightAnodyneExtensions V.ι := by
        have hconst : eV.inv ≫ V.ι = SSet.const vLast := by
          ext ⟨k⟩ z; cases k using SimplexCategory.rec with | _ k =>
          have hmem := (eV.inv.app (op ⦋k⦌) z).2
          rw [Subcomplex.mem_ofSimplex₀_obj_iff] at hmem
          exact hmem
        have hra : rightAnodyneExtensions (SSet.const vLast : Δ[0] ⟶ Δ[m' + 1]) :=
          (stdSimplex.isTerminalVertex_last (m' + 1)).rightAnodyneExtensions_const
        rw [← hconst] at hra
        have hfac : V.ι = eV.hom ≫ (eV.inv ≫ V.ι) := by simp
        rw [hfac, rightAnodyneExtensions_eq_llp]
        exact rightFibrations.llp.comp_mem _ _
          (fun _ _ _ _ ↦ inferInstance) (rightAnodyneExtensions_eq_llp ▸ hra)
      have hLΔ_triv : (monomorphisms SSet.{u}).rlp
          (stdSimplex.isTerminalObj₀.from (LSpace x y Δ[m' + 1])) := by
        have h1 : (monomorphisms SSet.{u}).rlp (LMap x y V.ι) :=
          rlp_monomorphisms_LMap_of_rightAnodyne x y V.ι hV_ra
        have hcomp : stdSimplex.isTerminalObj₀.from (LSpace x y Δ[m' + 1]) =
            LMap x y V.ι ≫ stdSimplex.isTerminalObj₀.from (LSpace x y (V : SSet.{u})) :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hcomp]
        exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ h1 hLV_triv
      have hLbdy_triv : (monomorphisms SSet.{u}).rlp
          (stdSimplex.isTerminalObj₀.from (LSpace x y (∂Δ[m' + 1] : SSet.{u}))) := by
        have h1 : (monomorphisms SSet.{u}).rlp (LMap x y jV) := by
          rw [rlp_monomorphisms]
          rintro _ _ _ ⟨n⟩
          rw [hasLiftingProperty_LMap_iff_RMap]
          refine hasLiftingProperty_of_hasDimensionLT jV
            (RMap x y ∂Δ[n].ι) (m' + 1) fun k hk ↦ ?_
          rw [← hasLiftingProperty_LMap_iff_RMap]
          exact ih k hk ∂Δ[n].ι (MorphismProperty.monomorphisms.infer_property _)
        have hcomp : stdSimplex.isTerminalObj₀.from (LSpace x y (∂Δ[m' + 1] : SSet.{u})) =
            LMap x y jV ≫ stdSimplex.isTerminalObj₀.from (LSpace x y (V : SSet.{u})) :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hcomp]
        exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ h1 hLV_triv
      have : LeftFibration (LMap x y ∂Δ[m' + 1].ι) := leftFibration_LMap x y ∂Δ[m' + 1].ι
      refine rlp_monomorphisms_of_leftFibration (LMap x y ∂Δ[m' + 1].ι) fun b ↦ ?_
      have hb_term : (LSpace x y (∂Δ[m' + 1] : SSet.{u})).IsTerminalVertex b :=
        isTerminalVertex_of_rlp_monomorphisms_to_stdSimplex_zero hLbdy_triv b
      have hfib_we : WeakEquivalence (fiber (LMap x y ∂Δ[m' + 1].ι) b).ι :=
        (weakEquivalence_fiber_terminal_of_leftFibration (LMap x y ∂Δ[m' + 1].ι) hb_term).1
      have hLΔ_we : WeakEquivalence (stdSimplex.isTerminalObj₀.from (LSpace x y Δ[m' + 1])) :=
        modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms hLΔ_triv
      have hfib_term_we : WeakEquivalence
          (stdSimplex.isTerminalObj₀.from (fiber (LMap x y ∂Δ[m' + 1].ι) b : SSet.{u})) := by
        rw [show stdSimplex.isTerminalObj₀.from (fiber (LMap x y ∂Δ[m' + 1].ι) b : SSet.{u}) =
          (fiber (LMap x y ∂Δ[m' + 1].ι) b).ι ≫
            stdSimplex.isTerminalObj₀.from (LSpace x y Δ[m' + 1]) from
          stdSimplex.isTerminalObj₀.hom_ext _ _]
        exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u}).comp_mem _ _
          ((weakEquivalence_iff _).1 hfib_we) ((weakEquivalence_iff _).1 hLΔ_we))
      have : KanComplex (fiber (LMap x y ∂Δ[m' + 1].ι) b : SSet.{u}) :=
        fiber.kanComplex_of_leftFibration (LMap x y ∂Δ[m' + 1].ι) b
      exact isWeaklyContractible_of_weakEquivalence_terminal hfib_term_we

/-- If `E.leftMappingSpace x y` is weakly contractible in a quasicategory `E`, then for every
`n : ℕ` the boundary restriction `RMap x y ∂Δ[n].ι : RSpace x y Δ[n] ⟶ RSpace x y ∂Δ[n]`
has the right lifting property with respect to all monomorphisms. -/
theorem rlp_monomorphisms_RMap_boundary_of_isWeaklyContractible
    {E : SSet.{u}} [Quasicategory E] {x y : E _⦋0⦌}
    (hL : IsWeaklyContractible (E.leftMappingSpace x y)) (n : ℕ) :
    (monomorphisms SSet.{u}).rlp (RMap x y ∂Δ[n].ι) := by
  have hInd := rlp_monomorphisms_LMap_boundary_of_isWeaklyContractible hL
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  rw [← hasLiftingProperty_LMap_iff_RMap]
  exact hInd m ∂Δ[n].ι (MorphismProperty.monomorphisms.infer_property _)

private lemma isWeaklyContractible_rightMappingSpace_of_leftMappingSpace
    {E : SSet.{u}} [Quasicategory E] {x y : E _⦋0⦌}
    (hL : IsWeaklyContractible (E.leftMappingSpace x y)) :
    IsWeaklyContractible (E.rightMappingSpace x y : SSet.{u}) := by
  have hR₀ : (monomorphisms SSet.{u}).rlp
      (stdSimplex.isTerminalObj₀.from (RSpace x y Δ[0])) := by
    let e : RSpace x y (∂Δ[0] : SSet.{u}) ≅ Δ[0] :=
      IsTerminal.uniqueUpToIso (isTerminal_RSpace_boundary_zero x y) stdSimplex.isTerminalObj₀
    have hRmap : (monomorphisms SSet.{u}).rlp (RMap x y ∂Δ[0].ι) :=
      rlp_monomorphisms_RMap_boundary_of_isWeaklyContractible hL 0
    exact (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (CategoryTheory.Arrow.isoMk (Iso.refl (RSpace x y Δ[0])) e
        (stdSimplex.isTerminalObj₀.hom_ext _ _)) |>.1 hRmap
  have hrm : (monomorphisms SSet.{u}).rlp
      (stdSimplex.isTerminalObj₀.from (E.rightMappingSpace x y : SSet.{u})) :=
    (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (CategoryTheory.Arrow.isoMk (rightMappingSpace.fiberSliceIso x y) (Iso.refl Δ[0])
        (stdSimplex.isTerminalObj₀.hom_ext _ _)) |>.2 hR₀
  exact (rlp_monomorphisms_to_stdSimplex_zero_iff_isWeaklyContractible _).1 hrm

/-- In any quasicategory `E`, the right mapping space `E.rightMappingSpace x y` is weakly
contractible if and only if the left mapping space `E.leftMappingSpace x y` is weakly
contractible. -/
theorem isWeaklyContractible_rightMappingSpace_iff_leftMappingSpace
    {E : SSet.{u}} [Quasicategory E] (x y : E _⦋0⦌) :
    IsWeaklyContractible (E.rightMappingSpace x y : SSet.{u}) ↔
      IsWeaklyContractible (E.leftMappingSpace x y) := by
  refine ⟨fun hR ↦ ?_, isWeaklyContractible_rightMappingSpace_of_leftMappingSpace⟩
  have : Quasicategory E.op := (quasicategory_op_iff E).2 ‹_›
  let x' : E.op _⦋0⦌ := E.opObjEquiv.symm x
  let y' : E.op _⦋0⦌ := E.opObjEquiv.symm y
  have hL_op : IsWeaklyContractible (E.op.leftMappingSpace y' x') := by
    let eE : E.op.op ≅ E := opFunctorCompOpFunctorIso.app E
    have hx : eE.hom.app (op ⦋0⦌) (E.op.opObjEquiv.symm x') = x := rfl
    have hy : eE.hom.app (op ⦋0⦌) (E.op.opObjEquiv.symm y') = y := rfl
    have hx' : eE.inv.app (op ⦋0⦌) x = E.op.opObjEquiv.symm x' := by
      rw [← hx]
      exact congrArg (fun u ↦ u.app (op ⦋0⦌) (E.op.opObjEquiv.symm x')) eE.hom_inv_id
    have hy' : eE.inv.app (op ⦋0⦌) y = E.op.opObjEquiv.symm y' := by
      rw [← hy]
      exact congrArg (fun u ↦ u.app (op ⦋0⦌) (E.op.opObjEquiv.symm y')) eE.hom_inv_id
    let eR : (E.op.op.rightMappingSpace (E.op.opObjEquiv.symm x')
        (E.op.opObjEquiv.symm y') : SSet.{u}) ≅ (E.rightMappingSpace x y : SSet.{u}) :=
      { hom :=
          { app := fun ⟨k⟩ ↦ TypeCat.ofHom fun s ↦
              ⟨eE.hom.app (op (SimplexCategory.joinVertex.obj k)) s.1, by
                cases k using SimplexCategory.rec with | _ n =>
                have h := ((rightMappingSpace.map (E.op.opObjEquiv.symm x')
                  (E.op.opObjEquiv.symm y') eE.hom).app (op ⦋n⦌) s).2
                rw [rightMappingSpace.map_app_coe] at h
                rwa [hx, hy] at h⟩
            naturality := fun _ _ f ↦ by
              ext s; apply Subtype.ext
              exact congrArg (fun u ↦ u s.1)
                (eE.hom.naturality (SimplexCategory.joinVertex.op.map f)) }
        inv :=
          { app := fun ⟨k⟩ ↦ TypeCat.ofHom fun s ↦
              ⟨eE.inv.app (op (SimplexCategory.joinVertex.obj k)) s.1, by
                cases k using SimplexCategory.rec with | _ n =>
                have h := ((rightMappingSpace.map x y eE.inv).app (op ⦋n⦌) s).2
                rw [rightMappingSpace.map_app_coe] at h
                rwa [hx', hy'] at h⟩
            naturality := fun _ _ f ↦ by
              ext s; apply Subtype.ext
              exact congrArg (fun u ↦ u s.1)
                (eE.inv.naturality (SimplexCategory.joinVertex.op.map f)) }
        hom_inv_id := by
          ext ⟨k⟩ s
          apply Subtype.ext
          exact congrArg
            (fun u ↦ u.app (op (SimplexCategory.joinVertex.obj k)) s.1) eE.hom_inv_id
        inv_hom_id := by
          ext ⟨k⟩ s
          apply Subtype.ext
          exact congrArg
            (fun u ↦ u.app (op (SimplexCategory.joinVertex.obj k)) s.1) eE.inv_hom_id }
    have := hR
    have hwc_opop : IsWeaklyContractible (E.op.op.rightMappingSpace (E.op.opObjEquiv.symm x')
        (E.op.opObjEquiv.symm y') : SSet.{u}) :=
      IsWeaklyContractible.of_iso eR.symm
    rw [leftMappingSpace_def]
    exact isWeaklyContractible_op_iff.2 hwc_opop
  have hR_op : IsWeaklyContractible (E.op.rightMappingSpace y' x' : SSet.{u}) :=
    isWeaklyContractible_rightMappingSpace_of_leftMappingSpace hL_op
  rw [leftMappingSpace_def]
  exact isWeaklyContractible_op_iff.2 hR_op

/-- In a quasicategory `E`, a vertex `t` is terminal if every left mapping space
`E.leftMappingSpace x t` is weakly contractible. -/
theorem isTerminalVertex_of_forall_isWeaklyContractible_leftMappingSpace
    {E : SSet.{u}} [Quasicategory E] {t : E _⦋0⦌}
    (ht : ∀ x : E _⦋0⦌, IsWeaklyContractible (E.leftMappingSpace x t)) :
    E.IsTerminalVertex t :=
  isTerminalVertex_of_forall_isWeaklyContractible_rightMappingSpace fun x ↦
    (isWeaklyContractible_rightMappingSpace_iff_leftMappingSpace x t).2 (ht x)

/-- In a quasicategory `E`, a vertex `s` is initial if every right mapping space
`E.rightMappingSpace s y` is weakly contractible. -/
theorem isInitialVertex_of_forall_isWeaklyContractible_rightMappingSpace
    {E : SSet.{u}} [Quasicategory E] {s : E _⦋0⦌}
    (hs : ∀ y : E _⦋0⦌, IsWeaklyContractible (E.rightMappingSpace s y : SSet.{u})) :
    E.IsInitialVertex s :=
  isInitialVertex_of_forall_isWeaklyContractible_leftMappingSpace fun y ↦
    (isWeaklyContractible_rightMappingSpace_iff_leftMappingSpace s y).1 (hs y)

end LeftRightMappingSpaceBridge

end SSet

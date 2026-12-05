module

public import TauCeti.CategoryTheory.DG.Functor.Basic

import TauCeti.CategoryTheory.DG.HomComplexData

/-!
# Differential Graded Two-Sided Morphism Ideals and Their Complete Lattice

This module defines differential graded two-sided morphism ideals (`TauCeti.DGMorphismIdeal`) of a
differential graded category `C` over a commutative ring `R`, constructs their subcomplexes
`TauCeti.DGMorphismIdeal.homComplex` with canonical monomorphic inclusions `homComplexIncl`,
characterizes acyclicity (`TauCeti.DGMorphismIdeal.IsAcyclic`), defines functorial pullbacks
`TauCeti.DGMorphismIdeal.comap` and functor kernel ideals
`CategoryTheory.EnrichedFunctor.dgKerIdeal`, and equips `DGMorphismIdeal R C` with its pointwise
complete lattice structure.

## Main declarations

- `TauCeti.DGMorphismIdeal`, `TauCeti.DGMorphismIdeal.eq_iff_forall_mem`,
  `TauCeti.DGMorphismIdeal.castDeg_mem`, `TauCeti.DGMorphismIdeal.d_mem`.
- `TauCeti.DGMorphismIdeal.homComplex`, `TauCeti.DGMorphismIdeal.homComplexXEquiv`,
  `TauCeti.DGMorphismIdeal.homComplexIncl`, `TauCeti.DGMorphismIdeal.exactAt_homComplex_iff`.
- `TauCeti.DGMorphismIdeal.IsAcyclic`, `TauCeti.DGMorphismIdeal.isAcyclic_def`,
  `TauCeti.DGMorphismIdeal.isAcyclic_iff`,
  `TauCeti.DGMorphismIdeal.isAcyclic_iff_castDeg_dgDifferential`,
  `TauCeti.DGMorphismIdeal.isAcyclic_iff_forall_exists_dgDifferential_eq`,
  `TauCeti.DGMorphismIdeal.isAcyclic_iff_acyclic_homComplex`.
- `TauCeti.DGMorphismIdeal.comap`, `TauCeti.DGMorphismIdeal.comap_id`,
  `TauCeti.DGMorphismIdeal.comap_comp`, `CategoryTheory.EnrichedFunctor.dgKerIdeal`,
  `CategoryTheory.EnrichedFunctor.dgKerIdeal_eq_comap_bot`,
  `CategoryTheory.EnrichedFunctor.dgKerIdeal_eq_bot_iff`.
- `TauCeti.DGMorphismIdeal.instCompleteLattice`, `TauCeti.DGMorphismIdeal.isAcyclic_bot`.
-/

@[expose] public section

open CategoryTheory HomologicalComplex

universe v u u₁ u₂

namespace TauCeti

/-! ### Differential graded morphism ideals, subcomplexes, and acyclicity -/

/-- A **differential graded two-sided morphism ideal** of a differential graded category `C` over a
commutative ring `R` assigns to every pair of objects `X, Y : C` and degree `n : ℤ` an
`R`-submodule `hom X Y n` of `DGHom R n X Y` closed under `dgDifferential` and homogeneous
composition `dgComp` on both sides. -/
@[ext]
structure DGMorphismIdeal (R : Type v) [CommRing R] (C : Type u) [DGCategory R C] where
  /-- The `R`-submodule of degree-`n` morphisms `X ⟶ Y` belonging to the ideal. -/
  hom (X Y : C) (n : ℤ) : Submodule R (DGHom R n X Y)
  /-- Differential stability: `d f` lies in degree `n + 1` whenever `f` lies in degree `n`. -/
  dgDifferential_mem {X Y : C} {n : ℤ} {f : DGHom R n X Y} :
    f ∈ hom X Y n → dgDifferential R n f ∈ hom X Y (n + 1)
  /-- Left absorption under homogeneous composition `dgComp`. -/
  dgComp_mem_left {X Y Z : C} {p q n : ℤ} (f : DGHom R p X Y) {g : DGHom R q Y Z}
    (h : p + q = n) : g ∈ hom Y Z q → dgComp R f g h ∈ hom X Z n
  /-- Right absorption under homogeneous composition `dgComp`. -/
  dgComp_mem_right {X Y Z : C} {p q n : ℤ} {f : DGHom R p X Y} (g : DGHom R q Y Z)
    (h : p + q = n) : f ∈ hom X Y p → dgComp R f g h ∈ hom X Z n

namespace DGMorphismIdeal
section SubcomplexAndAcyclic
variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]
/-- Elementwise equality criterion for differential graded morphism ideals. -/
theorem eq_iff_forall_mem {I J : DGMorphismIdeal R C} :
    I = J ↔ ∀ (X Y : C) (n : ℤ) (f : DGHom R n X Y), f ∈ I.hom X Y n ↔ f ∈ J.hom X Y n :=
  ⟨fun h _ _ _ _ ↦ by rw [h], fun h ↦ DGMorphismIdeal.ext <| funext fun X ↦ funext fun Y ↦
    funext fun n ↦ Submodule.ext (h X Y n)⟩

/-- Stability of a differential graded morphism ideal under degree transport `castDeg`. -/
theorem castDeg_mem (I : DGMorphismIdeal R C) {X Y : C} {p p' : ℤ} (hp : p = p')
    {f : DGHom R p X Y} (hf : f ∈ I.hom X Y p) : castDeg R hp f ∈ I.hom X Y p' := by
  subst hp; simpa only [castDeg_self] using hf

/-- Stability of `I` under `((dgHomComplex R X Y).d i j).hom` for arbitrary `i, j : ℤ`. -/
theorem d_mem (I : DGMorphismIdeal R C) {X Y : C} {i j : ℤ} {f : DGHom R i X Y}
    (hf : f ∈ I.hom X Y i) : ((dgHomComplex R X Y).d i j).hom f ∈ I.hom X Y j := by
  by_cases hij : i + 1 = j
  · subst hij; exact I.dgDifferential_mem hf
  · rw [(dgHomComplex R X Y).shape i j hij]; exact (I.hom X Y j).zero_mem

/-- The cochain complex `I.homComplex X Y` of homogeneous morphisms in `I` from `X` to `Y`, with
degree-`n` term `ModuleCat.of R (I.hom X Y n)` and restricted differential. -/
noncomputable def homComplex (I : DGMorphismIdeal R C) (X Y : C) :
    CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (I.hom X Y n))
    (fun n ↦ ModuleCat.ofHom ((dgDifferential R n).restrict fun _ hf ↦ I.dgDifferential_mem hf))
    (fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun f ↦ Subtype.ext <|
      dgDifferential_dgDifferential R f.1)

/-- Definitional formula for `DGMorphismIdeal.homComplex`. -/
theorem homComplex_def (I : DGMorphismIdeal R C) (X Y : C) :
    I.homComplex X Y = CochainComplex.of (fun n ↦ ModuleCat.of R (I.hom X Y n))
      (fun n ↦ ModuleCat.ofHom ((dgDifferential R n).restrict fun _ hf ↦ I.dgDifferential_mem hf))
      (fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun f ↦ Subtype.ext <|
        dgDifferential_dgDifferential R f.1) := rfl

/-- The degree-`n` object of `I.homComplex X Y` is `ModuleCat.of R (I.hom X Y n)`. -/
@[simp, grind =] theorem homComplex_X (I : DGMorphismIdeal R C) (X Y : C) (n : ℤ) :
    (I.homComplex X Y).X n = ModuleCat.of R (I.hom X Y n) := rfl

/-- Linear identification of `(I.homComplex X Y).X n` with `I.hom X Y n`. -/
noncomputable def homComplexXEquiv (I : DGMorphismIdeal R C) (X Y : C) (n : ℤ) :
    (I.homComplex X Y).X n ≃ₗ[R] I.hom X Y n := LinearEquiv.refl R (I.hom X Y n)

/-- Evaluation of the consecutive differential of `I.homComplex X Y` in `DGHom`. -/
@[grind =] theorem coe_homComplexXEquiv_d (I : DGMorphismIdeal R C) {X Y : C} (n : ℤ)
    (f : (I.homComplex X Y).X n) :
    ((I.homComplexXEquiv X Y (n + 1) (((I.homComplex X Y).d n (n + 1)).hom f) :
      I.hom X Y (n + 1)) : DGHom R (n + 1) X Y) =
      dgDifferential R n ((I.homComplexXEquiv X Y n f : I.hom X Y n) : DGHom R n X Y) := by
  have hd : (I.homComplex X Y).d n (n + 1) =
      ModuleCat.ofHom ((dgDifferential R n).restrict fun _ hf ↦ I.dgDifferential_mem hf) :=
    CochainComplex.of_d (fun k ↦ ModuleCat.of R (I.hom X Y k))
      (fun k ↦ ModuleCat.ofHom ((dgDifferential R k).restrict fun _ hf ↦ I.dgDifferential_mem hf)) n
  exact congrArg (fun φ : (I.homComplex X Y).X n ⟶ (I.homComplex X Y).X (n + 1) ↦
    ((I.homComplexXEquiv X Y (n + 1) (φ.hom f) : I.hom X Y (n + 1)) : DGHom R (n + 1) X Y)) hd

/-- Evaluation of the differential of `I.homComplex X Y` between arbitrary indices `i, j : ℤ`. -/
theorem coe_homComplexXEquiv_d_of_rel (I : DGMorphismIdeal R C) {X Y : C} (i j : ℤ)
    (f : (I.homComplex X Y).X i) :
    ((I.homComplexXEquiv X Y j (((I.homComplex X Y).d i j).hom f) : I.hom X Y j) : DGHom R j X Y) =
      ((dgHomComplex R X Y).d i j).hom ((I.homComplexXEquiv X Y i f : I.hom X Y i) :
        DGHom R i X Y) := by
  by_cases hij : i + 1 = j
  · subst hij; exact I.coe_homComplexXEquiv_d i f
  · rw [(I.homComplex X Y).shape i j hij, (dgHomComplex R X Y).shape i j hij]; rfl

/-- The canonical cochain-map inclusion `I.homComplex X Y ⟶ dgHomComplex R X Y`. -/
noncomputable def homComplexIncl (I : DGMorphismIdeal R C) (X Y : C) :
    I.homComplex X Y ⟶ dgHomComplex R X Y :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (I.hom X Y n).subtype)
    (fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun f ↦ (I.coe_homComplexXEquiv_d n f).symm)

/-- Definitional formula for `DGMorphismIdeal.homComplexIncl`. -/
theorem homComplexIncl_def (I : DGMorphismIdeal R C) (X Y : C) :
    I.homComplexIncl X Y = CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (I.hom X Y n).subtype)
      (fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun f ↦ (I.coe_homComplexXEquiv_d n f).symm) :=
  rfl

/-- Degree-`n` component of `I.homComplexIncl X Y` is `ModuleCat.ofHom (I.hom X Y n).subtype`. -/
@[simp, grind =] theorem homComplexIncl_f (I : DGMorphismIdeal R C) (X Y : C) (n : ℤ) :
    (I.homComplexIncl X Y).f n = ModuleCat.ofHom (I.hom X Y n).subtype := rfl

/-- Application of `(I.homComplexIncl X Y).f n` to a morphism in `I`. -/
@[grind =] theorem homComplexIncl_f_apply (I : DGMorphismIdeal R C) {X Y : C} (n : ℤ)
    (f : (I.homComplex X Y).X n) :
    ((I.homComplexIncl X Y).f n).hom f =
      ((I.homComplexXEquiv X Y n f : I.hom X Y n) : DGHom R n X Y) := rfl

/-- Each degree component of `I.homComplexIncl X Y` is injective. -/
theorem homComplexIncl_f_injective (I : DGMorphismIdeal R C) (X Y : C) (n : ℤ) :
    Function.Injective ((I.homComplexIncl X Y).f n).hom := Submodule.subtype_injective (I.hom X Y n)

/-- Each degree component of `I.homComplexIncl X Y` is a monomorphism in `ModuleCat R`. -/
instance mono_homComplexIncl_f (I : DGMorphismIdeal R C) (X Y : C) (n : ℤ) :
    Mono ((I.homComplexIncl X Y).f n) :=
  (ModuleCat.mono_iff_injective _).mpr (I.homComplexIncl_f_injective X Y n)

/-- `I.homComplexIncl X Y` is a monomorphism in `CochainComplex (ModuleCat R) ℤ`. -/
instance mono_homComplexIncl (I : DGMorphismIdeal R C) (X Y : C) : Mono (I.homComplexIncl X Y) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦ I.mono_homComplexIncl_f X Y n

/-- Exactness of `I.homComplex X Y` in degree `n` holds iff every cocycle in `I.hom X Y n` bounds
an element of `I.hom X Y (n - 1)`. -/
theorem exactAt_homComplex_iff (I : DGMorphismIdeal R C) (X Y : C) (n : ℤ) :
    (I.homComplex X Y).ExactAt n ↔ ∀ f ∈ I.hom X Y n, dgDifferential R n f = 0 →
      ∃ h ∈ I.hom X Y (n - 1), ((dgHomComplex R X Y).d (n - 1) n).hom h = f := by
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  refine ⟨fun hex f hf hdf ↦ ?_, fun hex f hdf ↦ ?_⟩
  · let f' : (I.homComplex X Y).X n := (I.homComplexXEquiv X Y n).symm ⟨f, hf⟩
    obtain ⟨h, hh⟩ := hex f' ((I.homComplexXEquiv X Y (n + 1)).injective <| Subtype.ext <|
      (I.coe_homComplexXEquiv_d n f').trans hdf)
    exact ⟨(I.homComplexXEquiv X Y (n - 1) h).1, (I.homComplexXEquiv X Y (n - 1) h).2,
      (I.coe_homComplexXEquiv_d_of_rel (n - 1) n h).symm.trans
        (congrArg (fun z ↦ (I.homComplexXEquiv X Y n z).1) hh)⟩
  · obtain ⟨h, hh, hdh⟩ := hex (I.homComplexXEquiv X Y n f).1 (I.homComplexXEquiv X Y n f).2
      ((I.coe_homComplexXEquiv_d n f).symm.trans
        (congrArg (fun z ↦ (I.homComplexXEquiv X Y (n + 1) z).1) hdf))
    let h' : (I.homComplex X Y).X (n - 1) := (I.homComplexXEquiv X Y (n - 1)).symm ⟨h, hh⟩
    exact ⟨h', (I.homComplexXEquiv X Y n).injective <| Subtype.ext <|
      (I.coe_homComplexXEquiv_d_of_rel (n - 1) n h').trans hdh⟩

/-- A differential graded morphism ideal `I` is **acyclic** if for every `X, Y : C` and `n : ℤ`,
every cocycle `f ∈ I.hom X Y n` (`dgDifferential R n f = 0`) is the differential of an element
`h ∈ I.hom X Y (n - 1)`. -/
def IsAcyclic (I : DGMorphismIdeal R C) : Prop :=
  ∀ (X Y : C) (n : ℤ) ⦃f : DGHom R n X Y⦄, f ∈ I.hom X Y n → dgDifferential R n f = 0 →
    ∃ h ∈ I.hom X Y (n - 1), ((dgHomComplex R X Y).d (n - 1) n).hom h = f

/-- Definitional equality for `DGMorphismIdeal.IsAcyclic`. -/
theorem isAcyclic_def (I : DGMorphismIdeal R C) :
    I.IsAcyclic = ∀ (X Y : C) (n : ℤ) ⦃f : DGHom R n X Y⦄,
      f ∈ I.hom X Y n → dgDifferential R n f = 0 →
        ∃ h ∈ I.hom X Y (n - 1), ((dgHomComplex R X Y).d (n - 1) n).hom h = f := rfl

/-- Characterization of `DGMorphismIdeal.IsAcyclic` via coboundaries in `I`. -/
@[grind =] theorem isAcyclic_iff {I : DGMorphismIdeal R C} :
    I.IsAcyclic ↔ ∀ (X Y : C) (n : ℤ) ⦃f : DGHom R n X Y⦄,
      f ∈ I.hom X Y n → dgDifferential R n f = 0 →
        ∃ h ∈ I.hom X Y (n - 1), ((dgHomComplex R X Y).d (n - 1) n).hom h = f := Iff.rfl

/-- Characterization of `DGMorphismIdeal.IsAcyclic` via `castDeg` and `dgDifferential R (n - 1)`. -/
theorem isAcyclic_iff_castDeg_dgDifferential {I : DGMorphismIdeal R C} :
    I.IsAcyclic ↔ ∀ (X Y : C) (n : ℤ) ⦃f : DGHom R n X Y⦄,
      f ∈ I.hom X Y n → dgDifferential R n f = 0 → ∃ h ∈ I.hom X Y (n - 1),
        castDeg R (sub_add_cancel n 1) (dgDifferential R (n - 1) h) = f := by
  have hd_eq : ∀ (X Y : C) (n : ℤ) (h : DGHom R (n - 1) X Y),
      castDeg R (sub_add_cancel n 1) (dgDifferential R (n - 1) h) =
        ((dgHomComplex R X Y).d (n - 1) n).hom h := fun _ _ n h ↦ by
    simpa only [castDeg_self] using (d_castDeg R (rfl : n - 1 = n - 1) (sub_add_cancel n 1) h).symm
  simp only [isAcyclic_iff, hd_eq]

/-- Characterization of `DGMorphismIdeal.IsAcyclic` on consecutive degrees `p` and `p + 1` via
`dgDifferential R p`. -/
theorem isAcyclic_iff_forall_exists_dgDifferential_eq {I : DGMorphismIdeal R C} :
    I.IsAcyclic ↔ ∀ (X Y : C) (p : ℤ) ⦃f : DGHom R (p + 1) X Y⦄,
      f ∈ I.hom X Y (p + 1) → dgDifferential R (p + 1) f = 0 →
        ∃ h ∈ I.hom X Y p, dgDifferential R p h = f := by
  refine ⟨fun hac X Y p f hf hdf ↦ ?_, fun hac X Y n f hf hdf ↦ ?_⟩
  · obtain ⟨h, hh, hdh⟩ := hac X Y (p + 1) hf hdf
    have hd := d_castDeg R (add_sub_cancel_right p 1) (rfl : p + 1 = p + 1) h
    rw [castDeg_self] at hd; exact ⟨castDeg R _ h, I.castDeg_mem _ hh, hd.trans hdh⟩
  · have hdf' : dgDifferential R (n - 1 + 1) (castDeg R (sub_add_cancel n 1).symm f) = 0 := by
      rw [d_castDeg R (sub_add_cancel n 1).symm (congrArg (· + 1) (sub_add_cancel n 1).symm), hdf,
        map_zero]
    obtain ⟨h, hh, hdh⟩ := hac X Y (n - 1) (I.castDeg_mem _ hf) hdf'
    have key := congrArg (castDeg R (sub_add_cancel n 1)) hdh
    rw [castDeg_castDeg, castDeg_self] at key
    have hd := d_castDeg R (rfl : n - 1 = n - 1) (sub_add_cancel n 1) h
    rw [castDeg_self] at hd; exact ⟨h, hh, hd.trans key⟩

/-- `I` is acyclic iff `I.homComplex X Y` is acyclic for all `X, Y : C`. -/
theorem isAcyclic_iff_acyclic_homComplex {I : DGMorphismIdeal R C} :
    I.IsAcyclic ↔ ∀ X Y : C, (I.homComplex X Y).Acyclic := by
  simp only [isAcyclic_iff, HomologicalComplex.acyclic_iff, exactAt_homComplex_iff]
end SubcomplexAndAcyclic

section Functorial
variable {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂}
  [DGCategory R C] [DGCategory R D]
/-- Preimage `DGMorphismIdeal.comap F J` of a differential graded morphism ideal `J` along `F`. -/
def comap (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (J : DGMorphismIdeal R D) : DGMorphismIdeal R C where
  hom X Y n := (J.hom (F.obj X) (F.obj Y) n).comap (F.dgMap n)
  dgDifferential_mem hf := by
    rw [Submodule.mem_comap] at hf ⊢; rw [F.dgMap_dgDifferential]; exact J.dgDifferential_mem hf
  dgComp_mem_left {_ _ _ p _ _} f {_} h hg := by
    rw [Submodule.mem_comap] at hg ⊢; rw [F.dgMap_dgComp]
    exact J.dgComp_mem_left (F.dgMap p f) h hg
  dgComp_mem_right {_ _ _ _ q _ _} g h hf := by
    rw [Submodule.mem_comap] at hf ⊢; rw [F.dgMap_dgComp]
    exact J.dgComp_mem_right (F.dgMap q g) h hf

/-- Definitional formula for `(DGMorphismIdeal.comap F J).hom`. -/
theorem comap_hom_def (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (J : DGMorphismIdeal R D) (X Y : C) (n : ℤ) :
    (comap F J).hom X Y n = (J.hom (F.obj X) (F.obj Y) n).comap (F.dgMap n) := rfl

/-- Membership in `(comap F J).hom X Y n` holds iff `F.dgMap n f` lies in `J`. -/
@[simp, grind =] theorem mem_comap_hom
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (J : DGMorphismIdeal R D) {X Y : C} {n : ℤ} {f : DGHom R n X Y} :
    f ∈ (comap F J).hom X Y n ↔ F.dgMap n f ∈ J.hom (F.obj X) (F.obj Y) n := Iff.rfl

/-- Pulling back a morphism ideal along the identity DG functor leaves it unchanged. -/
@[simp] theorem comap_id (I : DGMorphismIdeal R C) :
    comap (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) C) I = I := by
  rw [eq_iff_forall_mem]; intro X Y n f; rw [mem_comap_hom, EnrichedFunctor.id_dgMap]; rfl

/-- Preimage of morphism ideals is contravariantly functorial under functor composition. -/
theorem comap_comp {E : Type*} [DGCategory R E]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D E) (K : DGMorphismIdeal R E) :
    comap (F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G) K = comap F (comap G K) := by
  rw [eq_iff_forall_mem]; intro X Y n f
  rw [mem_comap_hom, mem_comap_hom, mem_comap_hom, EnrichedFunctor.comp_dgMap]; rfl
end Functorial

end DGMorphismIdeal

end TauCeti

namespace CategoryTheory.EnrichedFunctor
open TauCeti
variable {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂}
  [DGCategory R C] [DGCategory R D]
/-- The **kernel differential graded morphism ideal** `F.dgKerIdeal` of a differential graded
functor `F`, consisting in each degree `n` of morphisms killed by `F.dgMap n`. -/
noncomputable def dgKerIdeal
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) : DGMorphismIdeal R C where
  hom X Y n := LinearMap.ker (F.dgMap (X := X) (Y := Y) n)
  dgDifferential_mem hf := by
    rw [LinearMap.mem_ker] at hf ⊢; rw [F.dgMap_dgDifferential, hf, map_zero]
  dgComp_mem_left {_ _ _ _ _ _} _ {_} _ hg := by
    rw [LinearMap.mem_ker] at hg ⊢; rw [F.dgMap_dgComp, hg, dgComp_zero]
  dgComp_mem_right {_ _ _ _ _ _ _} _ _ hf := by
    rw [LinearMap.mem_ker] at hf ⊢; rw [F.dgMap_dgComp, hf, zero_dgComp]

/-- Definitional formula for `(F.dgKerIdeal).hom`. -/
theorem dgKerIdeal_hom_def
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) (X Y : C) (n : ℤ) :
    F.dgKerIdeal.hom X Y n = LinearMap.ker (F.dgMap (X := X) (Y := Y) n) := rfl

/-- A degree-`n` morphism lies in `F.dgKerIdeal` iff `F.dgMap n f = 0`. -/
@[simp, grind =] theorem mem_dgKerIdeal_hom
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    {X Y : C} {n : ℤ} {f : DGHom R n X Y} :
    f ∈ F.dgKerIdeal.hom X Y n ↔ F.dgMap n f = 0 := Iff.rfl
end CategoryTheory.EnrichedFunctor

namespace TauCeti.DGMorphismIdeal

/-! ### Complete lattice of differential graded morphism ideals -/

section Lattice
variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]
/-- Pointwise inclusion partial order on `DGMorphismIdeal R C`. -/
instance instPartialOrder : PartialOrder (DGMorphismIdeal R C) :=
  PartialOrder.lift hom fun _ _ ↦ DGMorphismIdeal.ext

/-- Pointwise characterization of inclusion `I ≤ J` of differential graded morphism ideals. -/
theorem le_def {I J : DGMorphismIdeal R C} :
    I ≤ J ↔ ∀ (X Y : C) (n : ℤ), I.hom X Y n ≤ J.hom X Y n :=
  ⟨fun h X Y n ↦ h X Y n, fun h X Y n ↦ h X Y n⟩

/-- Monotonicity of `DGMorphismIdeal.comap` with respect to ideal inclusion. -/
theorem comap_mono {D : Type u₂} [DGCategory R D]
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    {J₁ J₂ : DGMorphismIdeal R D} (h : J₁ ≤ J₂) : comap F J₁ ≤ comap F J₂ :=
  fun X Y n ↦ Submodule.comap_mono (h (F.obj X) (F.obj Y) n)

/-- The zero differential graded morphism ideal `⊥`. -/
instance instBot : Bot (DGMorphismIdeal R C) where
  bot := { hom _ _ _ := ⊥
           dgDifferential_mem hf := by rw [Submodule.mem_bot] at hf ⊢; rw [hf, map_zero]
           dgComp_mem_left {_ _ _ _ _ _} _ {_} _ hg := by
             rw [Submodule.mem_bot] at hg ⊢; rw [hg, dgComp_zero]
           dgComp_mem_right {_ _ _ _ _ _ _} _ _ hf := by
             rw [Submodule.mem_bot] at hf ⊢; rw [hf, zero_dgComp] }

/-- The improper differential graded morphism ideal `⊤` containing all morphisms. -/
instance instTop : Top (DGMorphismIdeal R C) where
  top := { hom _ _ _ := ⊤, dgDifferential_mem _ := Submodule.mem_top,
           dgComp_mem_left {_ _ _ _ _ _} _ {_} _ _ := Submodule.mem_top,
           dgComp_mem_right {_ _ _ _ _ _ _} _ _ _ := Submodule.mem_top }

/-- Binary intersection `I ⊓ J` of differential graded morphism ideals. -/
instance instMin : Min (DGMorphismIdeal R C) where
  min I J :=
    { hom X Y n := I.hom X Y n ⊓ J.hom X Y n
      dgDifferential_mem hf := ⟨I.dgDifferential_mem hf.1, J.dgDifferential_mem hf.2⟩
      dgComp_mem_left {_ _ _ _ _ _} f {_} h hg :=
        ⟨I.dgComp_mem_left f h hg.1, J.dgComp_mem_left f h hg.2⟩
      dgComp_mem_right {_ _ _ _ _ _ _} g h hf :=
        ⟨I.dgComp_mem_right g h hf.1, J.dgComp_mem_right g h hf.2⟩ }

/-- Binary sum `I ⊔ J` of differential graded morphism ideals. -/
instance instMax : Max (DGMorphismIdeal R C) where
  max I J :=
    { hom X Y n := I.hom X Y n ⊔ J.hom X Y n
      dgDifferential_mem hf := by
        rcases Submodule.mem_sup.mp hf with ⟨u, hu, w, hw, rfl⟩; rw [map_add]
        exact Submodule.add_mem_sup (I.dgDifferential_mem hu) (J.dgDifferential_mem hw)
      dgComp_mem_left {_ _ _ _ _ _} f {_} h hg := by
        rcases Submodule.mem_sup.mp hg with ⟨u, hu, w, hw, rfl⟩; rw [dgComp_add]
        exact Submodule.add_mem_sup (I.dgComp_mem_left f h hu) (J.dgComp_mem_left f h hw)
      dgComp_mem_right {_ _ _ _ _ _ _} g h hf := by
        rcases Submodule.mem_sup.mp hf with ⟨u, hu, w, hw, rfl⟩; rw [add_dgComp]
        exact Submodule.add_mem_sup (I.dgComp_mem_right g h hu) (J.dgComp_mem_right g h hw) }

/-- Arbitrary infimum `sInf S` of differential graded morphism ideals. -/
instance instInfSet : InfSet (DGMorphismIdeal R C) where
  sInf S :=
    { hom X Y n := ⨅ I ∈ S, I.hom X Y n
      dgDifferential_mem hf := by
        simp only [Submodule.mem_iInf] at hf ⊢; exact fun I hI ↦ I.dgDifferential_mem (hf I hI)
      dgComp_mem_left {_ _ _ _ _ _} f {_} h hg := by
        simp only [Submodule.mem_iInf] at hg ⊢; exact fun I hI ↦ I.dgComp_mem_left f h (hg I hI)
      dgComp_mem_right {_ _ _ _ _ _ _} g h hf := by
        simp only [Submodule.mem_iInf] at hf ⊢
        exact fun I hI ↦ I.dgComp_mem_right g h (hf I hI) }

/-- Arbitrary supremum `sSup S` of differential graded morphism ideals. -/
instance instSupSet : SupSet (DGMorphismIdeal R C) where
  sSup S :=
    { hom X Y n := ⨆ I ∈ S, I.hom X Y n
      dgDifferential_mem {X Y n _} hf :=
        (iSup₂_le fun I hI _ hg ↦ Submodule.mem_iSup_of_mem I
          (Submodule.mem_iSup_of_mem hI (I.dgDifferential_mem hg)) :
          ⨆ I ∈ S, I.hom X Y n ≤ (⨆ I ∈ S, I.hom X Y (n + 1)).comap (dgDifferential R n)) hf
      dgComp_mem_left {X Y Z p q n} f {_} h hg := by
        exact (iSup₂_le fun I hI _ hk ↦ Submodule.mem_iSup_of_mem I
          (Submodule.mem_iSup_of_mem hI (I.dgComp_mem_left f h hk)) :
          ⨆ I ∈ S, I.hom Y Z q ≤
            (⨆ I ∈ S, I.hom X Z n).comap ((dgCategoryData R C).comp p q n h f)) hg
      dgComp_mem_right {X Y Z p q n _} g h hf := by
        exact (iSup₂_le fun I hI _ hk ↦ Submodule.mem_iSup_of_mem I
          (Submodule.mem_iSup_of_mem hI (I.dgComp_mem_right g h hk)) :
          ⨆ I ∈ S, I.hom X Y p ≤
            (⨆ I ∈ S, I.hom X Z n).comap (((dgCategoryData R C).comp p q n h).flip g)) hf }

/-- Pointwise complete lattice structure on `DGMorphismIdeal R C`. -/
instance instCompleteLattice : CompleteLattice (DGMorphismIdeal R C) where
  __ := instPartialOrder
  sup := Max.max
  le_sup_left _ _ _ _ _ := le_sup_left
  le_sup_right _ _ _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ X Y n := sup_le (h₁ X Y n) (h₂ X Y n)
  inf := Min.min
  inf_le_left _ _ _ _ _ := inf_le_left
  inf_le_right _ _ _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ X Y n := le_inf (h₁ X Y n) (h₂ X Y n)
  sSup := SupSet.sSup
  isLUB_sSup _ := ⟨fun _ hI X Y n ↦ le_biSup (fun J : DGMorphismIdeal R C ↦ J.hom X Y n) hI,
    fun _ hJ X Y n ↦ iSup₂_le fun _ hI ↦ hJ hI X Y n⟩
  sInf := InfSet.sInf
  isGLB_sInf _ := ⟨fun _ hI X Y n ↦ biInf_le (fun J : DGMorphismIdeal R C ↦ J.hom X Y n) hI,
    fun _ hJ X Y n ↦ le_iInf₂ fun _ hI ↦ hJ hI X Y n⟩
  top := Top.top
  le_top _ _ _ _ := le_top
  bot := Bot.bot
  bot_le _ _ _ _ := bot_le

/-- Degree-`n` morphism submodule of `⊥` is `⊥`. -/
@[simp, grind =] theorem bot_hom (X Y : C) (n : ℤ) : (⊥ : DGMorphismIdeal R C).hom X Y n = ⊥ := rfl

/-- A morphism belongs to the zero ideal `⊥` iff it equals `0`. -/
@[grind =] theorem mem_bot_hom {X Y : C} {n : ℤ} {f : DGHom R n X Y} :
    f ∈ (⊥ : DGMorphismIdeal R C).hom X Y n ↔ f = 0 := Submodule.mem_bot R

/-- The zero differential graded morphism ideal `⊥` is acyclic. -/
theorem isAcyclic_bot : (⊥ : DGMorphismIdeal R C).IsAcyclic := by
  intro X Y n f hf _; rw [mem_bot_hom] at hf; exact ⟨0, zero_mem _, by rw [hf, map_zero]⟩

/-- Degree-`n` morphism submodule of `⊤` is `⊤`. -/
@[simp, grind =] theorem top_hom (X Y : C) (n : ℤ) : (⊤ : DGMorphismIdeal R C).hom X Y n = ⊤ := rfl

/-- Every homogeneous morphism belongs to the improper ideal `⊤`. -/
theorem mem_top_hom {X Y : C} {n : ℤ} (f : DGHom R n X Y) :
    f ∈ (⊤ : DGMorphismIdeal R C).hom X Y n := Submodule.mem_top

/-- Binary infimum `I ⊓ J` acts pointwise on morphism submodules. -/
@[simp, grind =] theorem inf_hom (I J : DGMorphismIdeal R C) (X Y : C) (n : ℤ) :
    (I ⊓ J).hom X Y n = I.hom X Y n ⊓ J.hom X Y n := rfl

/-- Binary supremum `I ⊔ J` acts pointwise on morphism submodules. -/
@[simp, grind =] theorem sup_hom (I J : DGMorphismIdeal R C) (X Y : C) (n : ℤ) :
    (I ⊔ J).hom X Y n = I.hom X Y n ⊔ J.hom X Y n := rfl

/-- Set infimum `sInf S` acts pointwise on morphism submodules. -/
@[simp, grind =] theorem sInf_hom (S : Set (DGMorphismIdeal R C)) (X Y : C) (n : ℤ) :
    (sInf S).hom X Y n = ⨅ I ∈ S, I.hom X Y n := rfl

/-- Set supremum `sSup S` acts pointwise on morphism submodules. -/
@[simp, grind =] theorem sSup_hom (S : Set (DGMorphismIdeal R C)) (X Y : C) (n : ℤ) :
    (sSup S).hom X Y n = ⨆ I ∈ S, I.hom X Y n := rfl

/-- Indexed infimum `⨅ i, f i` acts pointwise on morphism submodules. -/
@[simp, grind =] theorem iInf_hom {ι : Sort*} (f : ι → DGMorphismIdeal R C) (X Y : C) (n : ℤ) :
    (⨅ i, f i).hom X Y n = ⨅ i, (f i).hom X Y n := by
  change (sInf (Set.range f)).hom X Y n = ⨅ i, (f i).hom X Y n; rw [sInf_hom, iInf_range]

/-- Indexed supremum `⨆ i, f i` acts pointwise on morphism submodules. -/
@[simp, grind =] theorem iSup_hom {ι : Sort*} (f : ι → DGMorphismIdeal R C) (X Y : C) (n : ℤ) :
    (⨆ i, f i).hom X Y n = ⨆ i, (f i).hom X Y n := by
  change (sSup (Set.range f)).hom X Y n = ⨆ i, (f i).hom X Y n; rw [sSup_hom, iSup_range]
end Lattice

end TauCeti.DGMorphismIdeal

namespace CategoryTheory.EnrichedFunctor
open TauCeti
variable {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂}
  [DGCategory R C] [DGCategory R D]
/-- The kernel ideal `F.dgKerIdeal` equals the preimage of `⊥` along `F`. -/
theorem dgKerIdeal_eq_comap_bot (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.dgKerIdeal = DGMorphismIdeal.comap F ⊥ := by
  rw [DGMorphismIdeal.eq_iff_forall_mem]; intro X Y n f; simp

/-- `F.dgKerIdeal` vanishes iff `F.dgMap n` is injective for every `X, Y : C` and `n : ℤ`. -/
theorem dgKerIdeal_eq_bot_iff (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.dgKerIdeal = ⊥ ↔ ∀ (X Y : C) (n : ℤ), Function.Injective (F.dgMap n (X := X) (Y := Y)) := by
  simp only [DGMorphismIdeal.ext_iff, funext_iff, dgKerIdeal_hom_def, DGMorphismIdeal.bot_hom,
    LinearMap.ker_eq_bot]
end CategoryTheory.EnrichedFunctor

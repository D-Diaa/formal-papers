module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.WallCrossing
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic
public import TauCeti.RepresentationTheory.Quiver.Preprojective.MomentMap
public import TauCeti.RepresentationTheory.Quiver.Radical
public import TauCeti.RepresentationTheory.Quiver.Representation.Subrepresentation

/-!
# Bound Quiver Categories and Preprojective and Jacobian Module Equivalences

For a field `k`, a finite-vertex quiver `Q`, and an ideal `I : Ideal (TauCeti.pathAlgebra k Q)`
(in particular, any two-sided ideal), bound representations of `(Q, I)` form the full subcategory
of `TauCeti.QuiverRep k Q` annihilating `I`. When `I` is two-sided (`[I.IsTwoSided]`), scalar
restriction along `pathAlgebra k Q → pathAlgebra k Q ⧸ I` and torsion-module descent identify
`(AnnihilatesIdeal k Q I).FullSubcategory` `k`-linearly with `ModuleCat (pathAlgebra k Q ⧸ I)`,
specializing to the zero moment-map fiber over `TauCeti.preprojectiveAlgebra k Q` and to
cyclic-derivative-annihilated representations over `TauCeti.PathAlgebra.JacobianAlgebra k W`.

## Main declarations

- `TauCeti.QuiverRep.AnnihilatesIdeal`, `TauCeti.QuiverRep.annihilatesIdeal_def`,
  `TauCeti.QuiverRep.annihilatesIdeal_iff_toEnd`,
  `TauCeti.QuiverRep.annihilatesIdeal_iff_le_ker_toEnd`: bound-quiver predicate and `toEnd`/kernel
  characterizations.
- `TauCeti.QuiverRep.annihilatesIdeal_twoSidedSpan_iff`,
  `TauCeti.QuiverRep.annihilatesIdeal_twoSidedSpan_iff_toEnd`,
  `TauCeti.QuiverRep.annihilatesIdeal_of_iso`, `TauCeti.QuiverRep.annihilatesIdeal_congr`,
  `TauCeti.QuiverRep.annihilatesIdeal_of_isZero`, `TauCeti.QuiverRep.annihilatesIdeal_zero`,
  `TauCeti.QuiverRep.annihilatesIdeal_biprod_iff`,
  `TauCeti.QuiverRep.annihilatesIdeal_biproduct_iff`,
  `TauCeti.QuiverRep.annihilatesIdeal_of_mono`, `TauCeti.QuiverRep.annihilatesIdeal_subrep`,
  `TauCeti.QuiverRep.annihilatesIdeal_of_epi`: generator criteria and subcategory closure.
- `TauCeti.QuiverRep.boundQuiverRepEquivalence`,
  `TauCeti.QuiverRep.boundQuiverRepEquivalence_inverse_comp_ι`,
  `TauCeti.QuiverRep.boundQuiverRepEquivalence_inverse_obj_obj`,
  `TauCeti.QuiverRep.annihilatesIdeal_preprojectiveIdeal_iff`,
  `TauCeti.QuiverRep.preprojectiveZeroMomentEquivalence`,
  `TauCeti.QuiverRep.preprojectiveZeroMomentEquivalence_inverse_comp_ι`,
  `TauCeti.QuiverRep.preprojectiveZeroMomentEquivalence_inverse_obj_obj`,
  `TauCeti.QuiverRep.annihilatesIdeal_jacobianRelIdeal_iff`,
  `TauCeti.QuiverRep.annihilatesIdeal_jacobianRelIdeal_iff_toEnd`,
  `TauCeti.QuiverRep.jacobianBoundRepEquivalence`,
  `TauCeti.QuiverRep.jacobianBoundRepEquivalence_def`,
  `TauCeti.QuiverRep.jacobianBoundRepEquivalence_inverse_comp_ι`,
  `TauCeti.QuiverRep.jacobianBoundRepEquivalence_inverse_obj_obj`: `k`-linear categorical
  equivalence and preprojective/Jacobian specializations.
- `TauCeti.QuiverRep.exists_nontrivial_annihilatesIdeal_arrowIdeal_sq`,
  `TauCeti.QuiverRep.exists_not_annihilatesIdeal_arrowIdeal_sq`: `[Nontrivial]` witnesses over `ℚ`.
-/

public section

namespace TauCeti.QuiverRep

open scoped ZeroObject
open CategoryTheory CategoryTheory.Limits _root_.Quiver TauCeti.PathAlgebra

universe u v w t

private theorem functorAdditiveOfInverse {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (e : C ≌ D) [e.inverse.Additive] : e.functor.Additive := by
  let es := e.symm
  have : es.functor.Additive := inferInstanceAs e.inverse.Additive
  exact inferInstanceAs es.inverse.Additive

private theorem functorLinearOfInverse {R C D : Type*} [Semiring R] [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D] (e : C ≌ D)
    [e.inverse.Linear R] : e.functor.Linear R := by
  let es := e.symm
  have : es.functor.Linear R := inferInstanceAs (e.inverse.Linear R)
  exact inferInstanceAs (es.inverse.Linear R)

/-! ### Bound Quiver Representations, Closure Properties, and Categorical Equivalence -/

section BoundQuiver

variable (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q] [Finite Q]

/-- For any ideal `I : Ideal (pathAlgebra k Q)` (in particular, any two-sided ideal),
decidability-free object property asserting that every `r ∈ I` acts as zero on the left
`pathAlgebra k Q`-module `(quiverRepEquivalence k Q).functor.obj M`, cutting out the bound-quiver
full subcategory $\mathrm{Rep}_k(Q, I)$. -/
def AnnihilatesIdeal (I : Ideal (pathAlgebra k Q)) :
    ObjectProperty (QuiverRep.{u, v, w, t} k Q) :=
  fun M ↦ ∀ r ∈ I, ∀ x : ((quiverRepEquivalence k Q).functor.obj M : Type t), r • x = 0

/-- Definitional unfolding of `TauCeti.QuiverRep.AnnihilatesIdeal`. -/
theorem annihilatesIdeal_def (I : Ideal (pathAlgebra k Q)) (M : QuiverRep.{u, v, w, t} k Q) :
    AnnihilatesIdeal k Q I M ↔
      ∀ r ∈ I, ∀ x : ((quiverRepEquivalence k Q).functor.obj M : Type t), r • x = 0 := Iff.rfl

variable {k Q}

private theorem forall_smul_eq_zero_iff_toEnd [DecidableEq Q]
    (M : QuiverRep.{u, v, w, t} k Q) (r : pathAlgebra k Q) :
    (∀ x : ((quiverRepEquivalence k Q).functor.obj M : Type t), r • x = 0) ↔
      toEnd k Q M r = 0 := by
  let e := quiverRepEquivalenceFunctorObjShrinkIso k Q M
  refine ⟨fun h ↦ LinearMap.ext fun z ↦ ?_, fun h x ↦ ?_⟩
  · rw [LinearMap.zero_apply]
    let y := (asModuleShrinkEquiv k Q M).symm ((asModuleEquiv k Q M).symm z)
    have hy : r • y = 0 := (ModuleCat.mono_iff_injective e.inv).mp inferInstance <| by
      rw [map_smul, map_zero]; exact h (e.inv.hom y)
    simpa [Function.comp_apply, asModuleEquiv_map_smul, y] using
      congrArg (asModuleEquiv k Q M ∘ asModuleShrinkEquiv k Q M) hy
  · have hy : r • (e.hom.hom x) = 0 := (asModuleShrinkEquiv k Q M).injective <|
      (asModuleEquiv k Q M).injective <| by simp [asModuleEquiv_map_smul, h]
    calc r • x
      _ = r • e.inv.hom (e.hom.hom x) :=
        congrArg (r • ·) (congrArg (fun g ↦ ModuleCat.Hom.hom g x) e.hom_inv_id).symm
      _ = e.inv.hom (r • e.hom.hom x) := (e.inv.hom.map_smul r (e.hom.hom x)).symm
      _ = 0 := by rw [hy, map_zero]

/-- Under `[DecidableEq Q]`, a representation `M` annihilates `I` if and only if
`toEnd k Q M r = 0` for every `r ∈ I`. -/
theorem annihilatesIdeal_iff_toEnd [DecidableEq Q] {I : Ideal (pathAlgebra k Q)}
    {M : QuiverRep.{u, v, w, t} k Q} :
    AnnihilatesIdeal k Q I M ↔ ∀ r ∈ I, toEnd k Q M r = 0 :=
  forall₂_congr fun r _ ↦ forall_smul_eq_zero_iff_toEnd M r

/-- Under `[DecidableEq Q]`, a representation `M` annihilates `I` if and only if `I` is contained
in `RingHom.ker (toEnd k Q M)`. -/
theorem annihilatesIdeal_iff_le_ker_toEnd [DecidableEq Q] {I : Ideal (pathAlgebra k Q)}
    {M : QuiverRep.{u, v, w, t} k Q} :
    AnnihilatesIdeal k Q I M ↔ I ≤ RingHom.ker (toEnd k Q M) := by
  rw [annihilatesIdeal_iff_toEnd]; rfl

/-- `AnnihilatesIdeal` is antitone in the ideal `I`. -/
theorem annihilatesIdeal_anti {I J : Ideal (pathAlgebra k Q)} (hIJ : I ≤ J)
    {M : QuiverRep.{u, v, w, t} k Q} (hM : AnnihilatesIdeal k Q J M) :
    AnnihilatesIdeal k Q I M := fun r hr ↦ hM r (hIJ hr)

/-- Every quiver representation annihilates the zero ideal `⊥`. -/
@[simp, grind =] theorem annihilatesIdeal_bot (M : QuiverRep.{u, v, w, t} k Q) :
    AnnihilatesIdeal k Q ⊥ M := fun r hr x ↦ by rw [(Submodule.mem_bot _).mp hr, zero_smul]

/-- A representation annihilates `I ⊔ J` if and only if it annihilates both `I` and `J`. -/
@[simp, grind =] theorem annihilatesIdeal_sup_iff {I J : Ideal (pathAlgebra k Q)}
    {M : QuiverRep.{u, v, w, t} k Q} :
    AnnihilatesIdeal k Q (I ⊔ J) M ↔ AnnihilatesIdeal k Q I M ∧ AnnihilatesIdeal k Q J M :=
  ⟨fun h ↦ ⟨annihilatesIdeal_anti le_sup_left h, annihilatesIdeal_anti le_sup_right h⟩,
    fun ⟨hI, hJ⟩ r hr x ↦ by
      rcases Submodule.mem_sup.mp hr with ⟨a, ha, b, hb, rfl⟩
      rw [add_smul, hI a ha x, hJ b hb x, add_zero]⟩

/-- Under `[DecidableEq Q]`, `M` annihilates `(TwoSidedIdeal.span S).asIdeal` if and only if
`toEnd k Q M s = 0` for every generator `s ∈ S`. -/
theorem annihilatesIdeal_twoSidedSpan_iff_toEnd [DecidableEq Q] (S : Set (pathAlgebra k Q))
    (M : QuiverRep.{u, v, w, t} k Q) :
    AnnihilatesIdeal k Q (TwoSidedIdeal.span S).asIdeal M ↔ ∀ s ∈ S, toEnd k Q M s = 0 := by
  rw [annihilatesIdeal_iff_toEnd]
  exact (Iff.intro
    (fun h r hr ↦ (TwoSidedIdeal.mem_ker _).mpr (h r (TwoSidedIdeal.mem_asIdeal.mpr hr)))
    (fun h r hr ↦ (TwoSidedIdeal.mem_ker _).mp (h (TwoSidedIdeal.mem_asIdeal.mp hr)))).trans
    (TwoSidedIdeal.span_le.trans ⟨fun h s hs ↦ (TwoSidedIdeal.mem_ker _).mp (h hs),
      fun h s hs ↦ (TwoSidedIdeal.mem_ker _).mpr (h s hs)⟩)

/-- Decidability-free generator criterion: `M` annihilates `(TwoSidedIdeal.span S).asIdeal` if and
only if every `s ∈ S` acts as zero on `(quiverRepEquivalence k Q).functor.obj M`. -/
theorem annihilatesIdeal_twoSidedSpan_iff (S : Set (pathAlgebra k Q))
    (M : QuiverRep.{u, v, w, t} k Q) :
    AnnihilatesIdeal k Q (TwoSidedIdeal.span S).asIdeal M ↔
      ∀ s ∈ S, ∀ x : ((quiverRepEquivalence k Q).functor.obj M : Type t), s • x = 0 := by
  classical
  exact (annihilatesIdeal_twoSidedSpan_iff_toEnd S M).trans
    (forall₂_congr fun s _ ↦ (forall_smul_eq_zero_iff_toEnd M s).symm)

/-- Additivity of `(quiverRepEquivalence k Q).functor`. -/
instance instAdditiveQuiverRepEquivalenceFunctor :
    (quiverRepEquivalence.{u, v, w, t} k Q).functor.Additive := by
  have : (quiverRepEquivalence.{u, v, w, t} k Q).inverse.Additive := by
    rw [quiverRepEquivalence_inverse]; infer_instance
  exact functorAdditiveOfInverse (quiverRepEquivalence.{u, v, w, t} k Q)

/-- `k`-linearity of `(quiverRepEquivalence k Q).functor`. -/
instance instLinearQuiverRepEquivalenceFunctor :
    (quiverRepEquivalence.{u, v, w, t} k Q).functor.Linear k := by
  have : (quiverRepEquivalence.{u, v, w, t} k Q).inverse.Linear k := by
    rw [quiverRepEquivalence_inverse]; infer_instance
  exact functorLinearOfInverse (quiverRepEquivalence.{u, v, w, t} k Q)

/-- `AnnihilatesIdeal` is preserved along isomorphisms of quiver representations. -/
theorem annihilatesIdeal_of_iso {I : Ideal (pathAlgebra k Q)}
    {M M' : QuiverRep.{u, v, w, t} k Q} (e : M ≅ M') (hM : AnnihilatesIdeal k Q I M) :
    AnnihilatesIdeal k Q I M' := fun r hr x ↦ by
  let eMod := (quiverRepEquivalence k Q).functor.mapIso e
  calc r • x
    _ = r • eMod.hom.hom (eMod.inv.hom x) :=
      congrArg (r • ·) (congrArg (fun g ↦ ModuleCat.Hom.hom g x) eMod.inv_hom_id).symm
    _ = eMod.hom.hom (r • eMod.inv.hom x) := (eMod.hom.hom.map_smul r (eMod.inv.hom x)).symm
    _ = 0 := by rw [hM r hr (eMod.inv.hom x), map_zero]

/-- Isomorphic quiver representations annihilate the same ideals of `pathAlgebra k Q`. -/
theorem annihilatesIdeal_congr {I : Ideal (pathAlgebra k Q)} {M M' : QuiverRep.{u, v, w, t} k Q}
    (e : M ≅ M') : AnnihilatesIdeal k Q I M ↔ AnnihilatesIdeal k Q I M' :=
  ⟨annihilatesIdeal_of_iso e, annihilatesIdeal_of_iso e.symm⟩

/-- `AnnihilatesIdeal` is closed under isomorphisms as an `ObjectProperty`. -/
instance instIsClosedUnderIsomorphismsAnnihilatesIdeal (I : Ideal (pathAlgebra k Q)) :
    ObjectProperty.IsClosedUnderIsomorphisms (AnnihilatesIdeal.{u, v, w, t} k Q I) :=
  ⟨fun e h ↦ annihilatesIdeal_of_iso e h⟩

/-- Every zero quiver representation annihilates `I`. -/
theorem annihilatesIdeal_of_isZero {I : Ideal (pathAlgebra k Q)} {M : QuiverRep.{u, v, w, t} k Q}
    (hM : IsZero M) : AnnihilatesIdeal k Q I M := fun r _ x ↦ by
  have hZ := (quiverRepEquivalence k Q).functor.map_isZero hM
  have hx : x = 0 := congrArg (fun g ↦ ModuleCat.Hom.hom g x) (hZ.eq_of_src (𝟙 _) 0)
  rw [hx, smul_zero]

/-- The chosen zero object `0 : QuiverRep k Q` annihilates every ideal `I`. -/
theorem annihilatesIdeal_zero (I : Ideal (pathAlgebra k Q)) :
    AnnihilatesIdeal k Q I (0 : QuiverRep.{u, v, w, t} k Q) :=
  annihilatesIdeal_of_isZero (Limits.isZero_zero _)

/-- Simp-normal form stating that the zero representation annihilates every ideal `I`. -/
@[simp, grind =] theorem annihilatesIdeal_zero_iff (I : Ideal (pathAlgebra k Q)) :
    AnnihilatesIdeal k Q I (0 : QuiverRep.{u, v, w, t} k Q) ↔ True :=
  iff_true_intro (annihilatesIdeal_zero I)

/-- `AnnihilatesIdeal` contains zero objects as an `ObjectProperty`. -/
instance instContainsZeroAnnihilatesIdeal (I : Ideal (pathAlgebra k Q)) :
    ObjectProperty.ContainsZero (AnnihilatesIdeal.{u, v, w, t} k Q I) :=
  ⟨⟨0, Limits.isZero_zero _, annihilatesIdeal_zero I⟩⟩

/-- Any subobject (source of a monomorphism) of a bound representation is a bound representation. -/
theorem annihilatesIdeal_of_mono {I : Ideal (pathAlgebra k Q)}
    {N M : QuiverRep.{u, v, w, t} k Q} (f : N ⟶ M) [Mono f]
    (hM : AnnihilatesIdeal k Q I M) : AnnihilatesIdeal k Q I N := fun r hr x ↦ by
  let φ := (quiverRepEquivalence k Q).functor.map f
  exact (ModuleCat.mono_iff_injective φ).mp inferInstance
    (by rw [map_smul, map_zero, hM r hr (φ.hom x)])

/-- Every subrepresentation `N : QuiverSubrep M` of a bound representation `M` annihilates `I`. -/
theorem annihilatesIdeal_subrep {I : Ideal (pathAlgebra k Q)} {M : QuiverRep.{u, v, w, t} k Q}
    (hM : AnnihilatesIdeal k Q I M) (N : QuiverSubrep M) : AnnihilatesIdeal k Q I N.toQuiverRep :=
  annihilatesIdeal_of_mono N.ι hM

/-- Any quotient (target of an epimorphism) of a bound representation is a bound representation. -/
theorem annihilatesIdeal_of_epi {I : Ideal (pathAlgebra k Q)}
    {M M' : QuiverRep.{u, v, w, t} k Q} (f : M ⟶ M') [Epi f]
    (hM : AnnihilatesIdeal k Q I M) : AnnihilatesIdeal k Q I M' := fun r hr y ↦ by
  let φ := (quiverRepEquivalence k Q).functor.map f
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective φ).mp inferInstance y
  rw [← map_smul, hM r hr x, map_zero]

/-- A finite biproduct `⨁ j, f j` of quiver representations annihilates `I` if and only if every
summand `f j` annihilates `I`. -/
@[simp, grind =] theorem annihilatesIdeal_biproduct_iff {J : Type*} [Finite J]
    {I : Ideal (pathAlgebra k Q)} (f : J → QuiverRep.{u, v, w, t} k Q) :
    AnnihilatesIdeal k Q I (⨁ f) ↔ ∀ j : J, AnnihilatesIdeal k Q I (f j) := by
  cases nonempty_fintype J; classical
  refine ⟨fun h j ↦ annihilatesIdeal_of_mono (biproduct.ι f j) h, fun h r hr x ↦ ?_⟩
  let F := (quiverRepEquivalence k Q).functor
  have hid : F.map (∑ j : J, biproduct.π f j ≫ biproduct.ι f j) = 𝟙 (F.obj (⨁ f)) := by
    rw [biproduct.total, F.map_id]
  have hx : ∑ j : J, (F.map (biproduct.ι f j)).hom ((F.map (biproduct.π f j)).hom x) = x := by
    have happ := congrArg (fun g ↦ ModuleCat.Hom.hom g x) hid
    rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply] at happ
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [Functor.map_comp]; rfl).trans happ
  rw [← hx, Finset.smul_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← LinearMap.map_smul, h j r hr _, map_zero]

/-- A binary biproduct `M₁ ⊞ M₂` annihilates `I` iff both `M₁` and `M₂` annihilate `I`. -/
@[simp, grind =] theorem annihilatesIdeal_biprod_iff {I : Ideal (pathAlgebra k Q)}
    (M₁ M₂ : QuiverRep.{u, v, w, t} k Q) :
    AnnihilatesIdeal k Q I (M₁ ⊞ M₂) ↔ AnnihilatesIdeal k Q I M₁ ∧ AnnihilatesIdeal k Q I M₂ := by
  refine ⟨fun h ↦ ⟨annihilatesIdeal_of_mono biprod.inl h,
    annihilatesIdeal_of_mono biprod.inr h⟩, fun ⟨h₁, h₂⟩ r hr x ↦ ?_⟩
  let F := (quiverRepEquivalence k Q).functor
  have hid : F.map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : M₁ ⊞ M₂ ⟶ M₁ ⊞ M₂) =
      𝟙 (F.obj (M₁ ⊞ M₂)) := by rw [biprod.total, F.map_id]
  have hx : (F.map biprod.inl).hom ((F.map biprod.fst).hom x) +
      (F.map biprod.inr).hom ((F.map biprod.snd).hom x) = x := by
    have happ := congrArg (fun g ↦ ModuleCat.Hom.hom g x) hid
    rwa [Functor.map_add, Functor.map_comp, Functor.map_comp] at happ
  rw [← hx, smul_add, ← (F.map biprod.inl).hom.map_smul, ← (F.map biprod.inr).hom.map_smul,
    h₁ r hr _, h₂ r hr _, map_zero, map_zero, add_zero]

private def AnnihilatedModules {A : Type*} [Ring A] (I : Ideal A) :
    ObjectProperty (ModuleCat.{t} A) := fun X ↦ ∀ r ∈ I, ∀ x : X, r • x = 0

private instance instClosedIsoAnnihilatedModules {A : Type*} [Ring A] (I : Ideal A) :
    ObjectProperty.IsClosedUnderIsomorphisms (AnnihilatedModules.{t} I) where
  of_iso e h r hr x := by
    calc r • x
      _ = r • e.hom.hom (e.inv.hom x) :=
        congrArg (r • ·) (congrArg (fun g ↦ ModuleCat.Hom.hom g x) e.inv_hom_id).symm
      _ = e.hom.hom (r • e.inv.hom x) := (e.hom.hom.map_smul r (e.inv.hom x)).symm
      _ = 0 := by rw [h r hr (e.inv.hom x), map_zero]

private noncomputable def quotientToAnnihilatedFunctor {A : Type*} [Ring A] (I : Ideal A)
    [I.IsTwoSided] : ModuleCat.{t} (A ⧸ I) ⥤ (AnnihilatedModules.{t} I).FullSubcategory :=
  (AnnihilatedModules.{t} I).lift (ModuleCat.restrictScalars (Ideal.Quotient.mk I))
    (fun _ r hr x ↦ (ModuleCat.restrictScalars.smul_def (Ideal.Quotient.mk I) r x).trans <| by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_smul]; rfl)

private def annihilatedDescentObj {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]
    (Y : (AnnihilatedModules.{t} I).FullSubcategory) : ModuleCat.{t} (A ⧸ I) :=
  let htor : Module.IsTorsionBySet A Y.obj (I : Set A) := fun x r ↦ Y.property r.1 r.2 x
  let _ : Module (A ⧸ I) Y.obj := htor.module
  ModuleCat.of (A ⧸ I) Y.obj

private theorem annihilatedDescentObj_mk_smul {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]
    (Y : (AnnihilatedModules.{t} I).FullSubcategory) (r : A) (x : Y.obj) :
    @SMul.smul (A ⧸ I) (annihilatedDescentObj.{t} I Y)
      (annihilatedDescentObj.{t} I Y).isModule.toSMul (Ideal.Quotient.mk I r) x = r • x := rfl

private theorem restrictScalars_annihilatedDescentObj_smul {A : Type*} [Ring A] (I : Ideal A)
    [I.IsTwoSided] (Y : (AnnihilatedModules.{t} I).FullSubcategory) (r : A) (x : Y.obj) :
    @SMul.smul A
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj (annihilatedDescentObj.{t} I Y))
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj
        (annihilatedDescentObj.{t} I Y)).isModule.toSMul r x = r • x :=
  (ModuleCat.restrictScalars.smul_def' (M := annihilatedDescentObj.{t} I Y)
    (Ideal.Quotient.mk I) r x).trans (annihilatedDescentObj_mk_smul I Y r x)

private def annihilatedToQuotientFunctor {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided] :
    (AnnihilatedModules.{t} I).FullSubcategory ⥤ ModuleCat.{t} (A ⧸ I) where
  obj Y := annihilatedDescentObj.{t} I Y
  map {Y₁ Y₂} f := ModuleCat.ofHom
    (X := annihilatedDescentObj.{t} I Y₁) (Y := annihilatedDescentObj.{t} I Y₂)
    { toFun := f.hom.hom, map_add' := f.hom.hom.map_add
      map_smul' := fun q x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact (congrArg f.hom.hom (annihilatedDescentObj_mk_smul I Y₁ r x)).trans
          ((f.hom.hom.map_smul r x).trans
            (annihilatedDescentObj_mk_smul I Y₂ r (f.hom.hom x)).symm) }

private theorem counit_smul_eq {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]
    (X : ModuleCat.{t} (A ⧸ I)) (q : A ⧸ I) (m : X) :
    @SMul.smul (A ⧸ I)
      ((quotientToAnnihilatedFunctor.{t} I ⋙ annihilatedToQuotientFunctor.{t} I).obj X)
      ((quotientToAnnihilatedFunctor.{t} I ⋙
        annihilatedToQuotientFunctor.{t} I).obj X).isModule.toSMul q m = q • m := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact (annihilatedDescentObj_mk_smul I ((quotientToAnnihilatedFunctor.{t} I).obj X) r m).trans
    (ModuleCat.restrictScalars.smul_def' (M := X) (Ideal.Quotient.mk I) r m)

private noncomputable def annihilatedModulesEquivalence {A : Type*} [Ring A] (I : Ideal A)
    [I.IsTwoSided] : (AnnihilatedModules.{t} I).FullSubcategory ≌ ModuleCat.{t} (A ⧸ I) where
  functor := annihilatedToQuotientFunctor.{t} I
  inverse := quotientToAnnihilatedFunctor.{t} I
  unitIso := NatIso.ofComponents fun Y ↦
    { hom := ObjectProperty.homMk (ModuleCat.ofHom (X := Y.obj)
        (Y := ((annihilatedToQuotientFunctor.{t} I ⋙ quotientToAnnihilatedFunctor.{t} I).obj Y).obj)
        { toFun := id, map_add' := fun _ _ ↦ rfl
          map_smul' := fun r m ↦ (restrictScalars_annihilatedDescentObj_smul I Y r m).symm })
      inv := ObjectProperty.homMk (ModuleCat.ofHom
        (X := ((annihilatedToQuotientFunctor.{t} I ⋙ quotientToAnnihilatedFunctor.{t} I).obj Y).obj)
        (Y := Y.obj)
        { toFun := id, map_add' := fun _ _ ↦ rfl
          map_smul' := fun r m ↦ restrictScalars_annihilatedDescentObj_smul I Y r m }) }
  counitIso := NatIso.ofComponents fun X ↦
    { hom := ModuleCat.ofHom
        (X := (quotientToAnnihilatedFunctor.{t} I ⋙ annihilatedToQuotientFunctor.{t} I).obj X)
        (Y := X) { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := counit_smul_eq I X }
      inv := ModuleCat.ofHom (X := X)
        (Y := (quotientToAnnihilatedFunctor.{t} I ⋙ annihilatedToQuotientFunctor.{t} I).obj X)
        { toFun := id, map_add' := fun _ _ ↦ rfl
          map_smul' := fun q m ↦ (counit_smul_eq I X q m).symm } }

/-- Preadditive category structure on `(AnnihilatesIdeal k Q I).FullSubcategory`. -/
instance instPreadditiveFullSubcategoryAnnihilatesIdeal (I : Ideal (pathAlgebra k Q)) :
    Preadditive ((AnnihilatesIdeal.{u, v, w, t} k Q I).FullSubcategory) :=
  inferInstanceAs (Preadditive (InducedCategory _ ObjectProperty.FullSubcategory.obj))

/-- `k`-linear category structure on `(AnnihilatesIdeal k Q I).FullSubcategory`. -/
instance instLinearFullSubcategoryAnnihilatesIdeal (I : Ideal (pathAlgebra k Q)) :
    Linear k ((AnnihilatesIdeal.{u, v, w, t} k Q I).FullSubcategory) :=
  inferInstanceAs (Linear k (InducedCategory _ ObjectProperty.FullSubcategory.obj))

variable (k Q) in
/-- Equivalence of categories between bound representations of `(Q, I)` and
`ModuleCat (pathAlgebra k Q ⧸ I)` induced by `quiverRepEquivalence` and scalar restriction/descent
along `Ideal.Quotient.mk I`. -/
noncomputable def boundQuiverRepEquivalence (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] :
    (AnnihilatesIdeal.{u, v, w, t} k Q I).FullSubcategory ≌
      ModuleCat.{t} (pathAlgebra k Q ⧸ I) :=
  ((quiverRepEquivalence.{u, v, w, t} k Q).congrFullSubcategory
    (Q := AnnihilatedModules.{t} I) rfl).trans (annihilatedModulesEquivalence.{t} I)

/-- The inverse of `boundQuiverRepEquivalence k Q I` composed with the full-subcategory inclusion
factors scalar restriction along `Ideal.Quotient.mk I` followed by `quiverRepFunctor k Q`. -/
theorem boundQuiverRepEquivalence_inverse_comp_ι (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] :
    (boundQuiverRepEquivalence.{u, v, w, t} k Q I).inverse ⋙
        (AnnihilatesIdeal.{u, v, w, t} k Q I).ι =
      ModuleCat.restrictScalars (Ideal.Quotient.mk I) ⋙ quiverRepFunctor.{u, v, w, t} k Q := by
  change ModuleCat.restrictScalars (Ideal.Quotient.mk I) ⋙
      (quiverRepEquivalence.{u, v, w, t} k Q).inverse = _
  rw [quiverRepEquivalence_inverse]

/-- On objects, the underlying quiver representation of
`(boundQuiverRepEquivalence k Q I).inverse.obj X` is obtained by restricting scalars along
`Ideal.Quotient.mk I` and applying `quiverRepFunctor k Q`. -/
@[simp, grind =] theorem boundQuiverRepEquivalence_inverse_obj_obj {I : Ideal (pathAlgebra k Q)}
    [I.IsTwoSided] (X : ModuleCat.{t} (pathAlgebra k Q ⧸ I)) :
    ((boundQuiverRepEquivalence.{u, v, w, t} k Q I).inverse.obj X).obj =
      (quiverRepFunctor.{u, v, w, t} k Q).obj
        ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj X) :=
  congrArg (fun F ↦ F.obj X) (boundQuiverRepEquivalence_inverse_comp_ι I)

/-- Additivity of `(boundQuiverRepEquivalence k Q I).inverse`. -/
instance instAdditiveBoundQuiverRepEquivalenceInverse
    (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] :
    (boundQuiverRepEquivalence.{u, v, w, t} k Q I).inverse.Additive where
  map_add {X₁ X₂ f g} := by
    apply ObjectProperty.hom_ext
    have : (quiverRepEquivalence.{u, v, w, t} k Q).inverse.Additive := by
      rw [quiverRepEquivalence_inverse]; infer_instance
    change (quiverRepEquivalence k Q).inverse.map
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).map (f + g)) = _
    rw [Functor.map_add, Functor.map_add]; rfl

/-- `k`-linearity of `(boundQuiverRepEquivalence k Q I).inverse`. -/
instance instLinearBoundQuiverRepEquivalenceInverse
    (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] :
    (boundQuiverRepEquivalence.{u, v, w, t} k Q I).inverse.Linear k where
  map_smul {X₁ X₂} f c := by
    apply ObjectProperty.hom_ext
    have : (quiverRepEquivalence.{u, v, w, t} k Q).inverse.Additive := by
      rw [quiverRepEquivalence_inverse]; infer_instance
    have : (quiverRepEquivalence.{u, v, w, t} k Q).inverse.Linear k := by
      rw [quiverRepEquivalence_inverse]; infer_instance
    change (quiverRepEquivalence k Q).inverse.map
      ((ModuleCat.restrictScalars (Ideal.Quotient.mkₐ k I).toRingHom).map (c • f)) = _
    rw [Functor.Linear.map_smul, Functor.Linear.map_smul]; rfl

/-- Additivity of `(boundQuiverRepEquivalence k Q I).functor`. -/
instance instAdditiveBoundQuiverRepEquivalenceFunctor
    (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] :
    (boundQuiverRepEquivalence.{u, v, w, t} k Q I).functor.Additive :=
  functorAdditiveOfInverse (boundQuiverRepEquivalence.{u, v, w, t} k Q I)

/-- `k`-linearity of `(boundQuiverRepEquivalence k Q I).functor`. -/
instance instLinearBoundQuiverRepEquivalenceFunctor
    (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] :
    (boundQuiverRepEquivalence.{u, v, w, t} k Q I).functor.Linear k :=
  functorLinearOfInverse (boundQuiverRepEquivalence.{u, v, w, t} k Q I)

end BoundQuiver

/-! ### Preprojective and Jacobian Specializations -/

section Preprojective

variable (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w + 1} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

variable {k Q} in
/-- A representation `M` of the doubled quiver `Symmetrify Q` annihilates
`(preprojectiveIdeal k Q).asIdeal` if and only if its moment map vanishes at every vertex. -/
@[simp, grind =] theorem annihilatesIdeal_preprojectiveIdeal_iff
    (M : QuiverRep.{u, v, w + 1, t} k (Symmetrify Q)) :
    AnnihilatesIdeal k (Symmetrify Q) (preprojectiveIdeal k Q).asIdeal M ↔
      ∀ v : Q, momentMap k M v = 0 := by
  classical
  rw [preprojectiveIdeal_eq_span, annihilatesIdeal_twoSidedSpan_iff_toEnd,
    Set.forall_mem_singleton, toEnd_preprojectiveRelator_eq_zero_iff]

/-- Preadditive category structure on the zero-moment-map full subcategory. -/
instance instPreadditiveZeroMomentFullSubcategory :
    Preadditive (ObjectProperty.FullSubcategory
      (fun M : QuiverRep.{u, v, w + 1, t} k (Symmetrify Q) ↦ ∀ v : Q, momentMap k M v = 0)) :=
  inferInstanceAs (Preadditive (InducedCategory _ ObjectProperty.FullSubcategory.obj))

/-- `k`-linear category structure on the zero-moment-map full subcategory. -/
instance instLinearZeroMomentFullSubcategory :
    Linear k (ObjectProperty.FullSubcategory
      (fun M : QuiverRep.{u, v, w + 1, t} k (Symmetrify Q) ↦ ∀ v : Q, momentMap k M v = 0)) :=
  inferInstanceAs (Linear k (InducedCategory _ ObjectProperty.FullSubcategory.obj))

/-- Equivalence of categories between the zero fiber of the moment map in
`QuiverRep k (Symmetrify Q)` and `ModuleCat (preprojectiveAlgebra k Q)`. -/
noncomputable def preprojectiveZeroMomentEquivalence :
    ObjectProperty.FullSubcategory
      (fun M : QuiverRep.{u, v, w + 1, t} k (Symmetrify Q) ↦ ∀ v : Q, momentMap k M v = 0) ≌
      ModuleCat.{t} (preprojectiveAlgebra k Q) :=
  (CategoryTheory.Equivalence.congrFullSubcategory CategoryTheory.Equivalence.refl
    (Q := AnnihilatesIdeal.{u, v, w + 1, t} k (Symmetrify Q) (preprojectiveIdeal k Q).asIdeal)
    (funext fun M ↦ propext (annihilatesIdeal_preprojectiveIdeal_iff M))).trans
    (boundQuiverRepEquivalence k (Symmetrify Q) (preprojectiveIdeal k Q).asIdeal)

/-- The inverse of `preprojectiveZeroMomentEquivalence k Q` composed with the full-subcategory
inclusion factors scalar restriction followed by `quiverRepFunctor k (Symmetrify Q)`. -/
theorem preprojectiveZeroMomentEquivalence_inverse_comp_ι :
    (preprojectiveZeroMomentEquivalence.{u, v, w, t} k Q).inverse ⋙
        ObjectProperty.ι
          (fun M : QuiverRep.{u, v, w + 1, t} k (Symmetrify Q) ↦ ∀ v : Q, momentMap k M v = 0) =
      ModuleCat.restrictScalars (Ideal.Quotient.mk (preprojectiveIdeal k Q).asIdeal) ⋙
        quiverRepFunctor.{u, v, w + 1, t} k (Symmetrify Q) :=
  boundQuiverRepEquivalence_inverse_comp_ι (preprojectiveIdeal k Q).asIdeal

variable {k Q} in
/-- On objects, the underlying doubled-quiver representation of
`(preprojectiveZeroMomentEquivalence k Q).inverse.obj X` is obtained by restricting scalars along
`Ideal.Quotient.mk (preprojectiveIdeal k Q).asIdeal` and applying
`quiverRepFunctor k (Symmetrify Q)`. -/
@[simp, grind =] theorem preprojectiveZeroMomentEquivalence_inverse_obj_obj
    (X : ModuleCat.{t} (preprojectiveAlgebra k Q)) :
    ((preprojectiveZeroMomentEquivalence.{u, v, w, t} k Q).inverse.obj X).obj =
      (quiverRepFunctor.{u, v, w + 1, t} k (Symmetrify Q)).obj
        ((ModuleCat.restrictScalars (Ideal.Quotient.mk (preprojectiveIdeal k Q).asIdeal)).obj X) :=
  congrArg (fun F ↦ F.obj X) (preprojectiveZeroMomentEquivalence_inverse_comp_ι k Q)

/-- Additivity of `(preprojectiveZeroMomentEquivalence k Q).inverse`. -/
instance instAdditivePreprojectiveZeroMomentEquivalenceInverse :
    (preprojectiveZeroMomentEquivalence.{u, v, w, t} k Q).inverse.Additive where
  map_add {X₁ X₂ f g} := by
    apply ObjectProperty.hom_ext
    change ((boundQuiverRepEquivalence k (Symmetrify Q)
      (preprojectiveIdeal k Q).asIdeal).inverse.map (f + g)).hom = _
    rw [Functor.map_add]; rfl

/-- `k`-linearity of `(preprojectiveZeroMomentEquivalence k Q).inverse`. -/
instance instLinearPreprojectiveZeroMomentEquivalenceInverse :
    (preprojectiveZeroMomentEquivalence.{u, v, w, t} k Q).inverse.Linear k where
  map_smul {X₁ X₂} f c := by
    apply ObjectProperty.hom_ext
    change ((boundQuiverRepEquivalence k (Symmetrify Q)
      (preprojectiveIdeal k Q).asIdeal).inverse.map (c • f)).hom = _
    rw [Functor.Linear.map_smul]; rfl

/-- Additivity of `(preprojectiveZeroMomentEquivalence k Q).functor`. -/
instance instAdditivePreprojectiveZeroMomentEquivalenceFunctor :
    (preprojectiveZeroMomentEquivalence.{u, v, w, t} k Q).functor.Additive :=
  functorAdditiveOfInverse (preprojectiveZeroMomentEquivalence.{u, v, w, t} k Q)

/-- `k`-linearity of `(preprojectiveZeroMomentEquivalence k Q).functor`. -/
instance instLinearPreprojectiveZeroMomentEquivalenceFunctor :
    (preprojectiveZeroMomentEquivalence.{u, v, w, t} k Q).functor.Linear k :=
  functorLinearOfInverse (preprojectiveZeroMomentEquivalence.{u, v, w, t} k Q)

end Preprojective

section Jacobian

variable (k : Type u) {Q : Type v} [Field k] [_root_.Quiver.{w} Q] [Finite Q]

variable {k} in
/-- A representation `M` of a finite-vertex quiver `Q` annihilates `(jacobianRelIdeal k W).asIdeal`
if and only if every cyclic derivative `cyclicDerivative k a W` acts as zero on
`(quiverRepEquivalence k Q).functor.obj M`. -/
@[simp, grind =] theorem annihilatesIdeal_jacobianRelIdeal_iff (W : pathAlgebra k Q)
    (M : QuiverRep.{u, v, w, t} k Q) :
    AnnihilatesIdeal k Q (jacobianRelIdeal k W).asIdeal M ↔
      ∀ (i j : Q) (a : i ⟶ j) (x : ((quiverRepEquivalence k Q).functor.obj M : Type t)),
        cyclicDerivative k a W • x = 0 := by
  rw [jacobianRelIdeal_def, annihilatesIdeal_twoSidedSpan_iff]
  refine ⟨fun h i j a x ↦ h (cyclicDerivative k a W) ⟨i, j, a, Eq.refl (cyclicDerivative k a W)⟩ x,
    ?_⟩
  rintro h _ ⟨i, j, a, rfl⟩ x; exact h i j a x

variable {k} in
/-- Under `[DecidableEq Q]`, a representation `M` of `Q` annihilates
`(jacobianRelIdeal k W).asIdeal` if and only if `toEnd k Q M (cyclicDerivative k a W) = 0` for
every arrow `a` of `Q`. -/
theorem annihilatesIdeal_jacobianRelIdeal_iff_toEnd [DecidableEq Q] (W : pathAlgebra k Q)
    (M : QuiverRep.{u, v, w, t} k Q) :
    AnnihilatesIdeal k Q (jacobianRelIdeal k W).asIdeal M ↔
      ∀ (i j : Q) (a : i ⟶ j), toEnd k Q M (cyclicDerivative k a W) = 0 := by
  rw [jacobianRelIdeal_def, annihilatesIdeal_twoSidedSpan_iff_toEnd]
  refine ⟨fun h i j a ↦ h (cyclicDerivative k a W) ⟨i, j, a, Eq.refl (cyclicDerivative k a W)⟩,
    ?_⟩
  rintro h _ ⟨i, j, a, rfl⟩; exact h i j a

/-- Equivalence of categories between cyclic-derivative-annihilated representations of `Q` and
`ModuleCat (JacobianAlgebra k W)`. -/
noncomputable def jacobianBoundRepEquivalence (W : pathAlgebra k Q) :
    (AnnihilatesIdeal.{u, v, w, t} k Q (jacobianRelIdeal k W).asIdeal).FullSubcategory ≌
      ModuleCat.{t} (JacobianAlgebra k W) :=
  boundQuiverRepEquivalence k Q (jacobianRelIdeal k W).asIdeal

/-- Definitional unfolding of `TauCeti.QuiverRep.jacobianBoundRepEquivalence`. -/
theorem jacobianBoundRepEquivalence_def (W : pathAlgebra k Q) :
    jacobianBoundRepEquivalence.{u, v, w, t} k W =
      boundQuiverRepEquivalence k Q (jacobianRelIdeal k W).asIdeal := by
  rw [jacobianBoundRepEquivalence]

/-- The inverse of `jacobianBoundRepEquivalence k W` composed with the full-subcategory
inclusion factors scalar restriction along `Ideal.Quotient.mk (jacobianRelIdeal k W).asIdeal`
followed by `quiverRepFunctor k Q`. -/
theorem jacobianBoundRepEquivalence_inverse_comp_ι (W : pathAlgebra k Q) :
    (jacobianBoundRepEquivalence.{u, v, w, t} k W).inverse ⋙
        (AnnihilatesIdeal.{u, v, w, t} k Q (jacobianRelIdeal k W).asIdeal).ι =
      ModuleCat.restrictScalars (Ideal.Quotient.mk (jacobianRelIdeal k W).asIdeal) ⋙
        quiverRepFunctor.{u, v, w, t} k Q :=
  boundQuiverRepEquivalence_inverse_comp_ι (jacobianRelIdeal k W).asIdeal

variable {k} in
/-- On objects, the underlying quiver representation of
`(jacobianBoundRepEquivalence k W).inverse.obj X` is obtained by restricting scalars along
`Ideal.Quotient.mk (jacobianRelIdeal k W).asIdeal` and applying `quiverRepFunctor k Q`. -/
@[simp, grind =] theorem jacobianBoundRepEquivalence_inverse_obj_obj {W : pathAlgebra k Q}
    (X : ModuleCat.{t} (JacobianAlgebra k W)) :
    ((jacobianBoundRepEquivalence.{u, v, w, t} k W).inverse.obj X).obj =
      (quiverRepFunctor.{u, v, w, t} k Q).obj
        ((ModuleCat.restrictScalars (Ideal.Quotient.mk (jacobianRelIdeal k W).asIdeal)).obj X) :=
  congrArg (fun F ↦ F.obj X) (jacobianBoundRepEquivalence_inverse_comp_ι k W)

/-- Additivity of `(jacobianBoundRepEquivalence k W).functor`. -/
instance instAdditiveJacobianBoundRepEquivalenceFunctor (W : pathAlgebra k Q) :
    (jacobianBoundRepEquivalence.{u, v, w, t} k W).functor.Additive :=
  inferInstanceAs
    (boundQuiverRepEquivalence.{u, v, w, t} k Q (jacobianRelIdeal k W).asIdeal).functor.Additive

/-- `k`-linearity of `(jacobianBoundRepEquivalence k W).functor`. -/
instance instLinearJacobianBoundRepEquivalenceFunctor (W : pathAlgebra k Q) :
    (jacobianBoundRepEquivalence.{u, v, w, t} k W).functor.Linear k :=
  inferInstanceAs
    ((boundQuiverRepEquivalence.{u, v, w, t} k Q (jacobianRelIdeal k W).asIdeal).functor.Linear k)

/-- Additivity of `(jacobianBoundRepEquivalence k W).inverse`. -/
instance instAdditiveJacobianBoundRepEquivalenceInverse (W : pathAlgebra k Q) :
    (jacobianBoundRepEquivalence.{u, v, w, t} k W).inverse.Additive :=
  inferInstanceAs
    (boundQuiverRepEquivalence.{u, v, w, t} k Q (jacobianRelIdeal k W).asIdeal).inverse.Additive

/-- `k`-linearity of `(jacobianBoundRepEquivalence k W).inverse`. -/
instance instLinearJacobianBoundRepEquivalenceInverse (W : pathAlgebra k Q) :
    (jacobianBoundRepEquivalence.{u, v, w, t} k W).inverse.Linear k :=
  inferInstanceAs
    ((boundQuiverRepEquivalence.{u, v, w, t} k Q (jacobianRelIdeal k W).asIdeal).inverse.Linear k)

end Jacobian

/-! ### Non-Vacuity Witnesses over `ℚ` -/

section Witnesses

private def nilpotentShift : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v i := if i = 0 then v 1 else 0
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

private def oneLoopPrefunctor (f : ModuleCat.of ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of ℚ (Fin 2 → ℚ)) :
    @Prefunctor TauCeti.Quiver.OneLoop TauCeti.Quiver.OneLoop.instQuiver.{0}
      (ModuleCat.{0} ℚ) inferInstance where
  obj _ := ModuleCat.of ℚ (Fin 2 → ℚ)
  map _ := f

private noncomputable def nilpotentOneLoopRep : QuiverRep.{0, 0, 0, 0} ℚ TauCeti.Quiver.OneLoop :=
  Paths.lift (oneLoopPrefunctor (ModuleCat.ofHom nilpotentShift))

private noncomputable def idOneLoopRep : QuiverRep.{0, 0, 0, 0} ℚ TauCeti.Quiver.OneLoop :=
  Paths.lift (oneLoopPrefunctor (𝟙 _))

private noncomputable abbrev nilpotentVertexEquiv :
    vertexSpace ℚ TauCeti.Quiver.OneLoop nilpotentOneLoopRep .vertex ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearEquiv.refl ℚ (Fin 2 → ℚ)

private noncomputable abbrev idVertexEquiv :
    vertexSpace ℚ TauCeti.Quiver.OneLoop idOneLoopRep .vertex ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearEquiv.refl ℚ (Fin 2 → ℚ)

/-- Positive non-vacuity witness: there exists a nonzero representation of `OneLoop` over `ℚ`
annihilating `arrowIdeal ℚ OneLoop ^ 2`. -/
theorem exists_nontrivial_annihilatesIdeal_arrowIdeal_sq :
    ∃ M : QuiverRep.{0, 0, 0, 0} ℚ TauCeti.Quiver.OneLoop, ¬ IsZero M ∧
      AnnihilatesIdeal ℚ TauCeti.Quiver.OneLoop (arrowIdeal ℚ TauCeti.Quiver.OneLoop ^ 2) M := by
  refine ⟨nilpotentOneLoopRep, fun hzero ↦ (one_ne_zero : (1 : ℚ) ≠ 0) <|
    congrArg (fun φ : nilpotentOneLoopRep ⟶ nilpotentOneLoopRep ↦ nilpotentVertexEquiv
      (ModuleCat.Hom.hom (φ.app ((Paths.of.{0, 0} TauCeti.Quiver.OneLoop).obj .vertex))
        (nilpotentVertexEquiv.symm (fun _ ↦ 1))) 0) (hzero.eq_of_src (𝟙 _) 0),
    annihilatesIdeal_iff_toEnd.mpr ?_⟩
  have hsq : (mapₗ ℚ TauCeti.Quiver.OneLoop nilpotentOneLoopRep
      (TauCeti.Quiver.OneLoop.loop.{0}).toPath).comp
      (mapₗ ℚ TauCeti.Quiver.OneLoop nilpotentOneLoopRep
        (TauCeti.Quiver.OneLoop.loop.{0}).toPath) = 0 := by
    have hloop : ∀ v, nilpotentVertexEquiv (mapₗ ℚ TauCeti.Quiver.OneLoop nilpotentOneLoopRep
        (TauCeti.Quiver.OneLoop.loop.{0}).toPath v) = nilpotentShift (nilpotentVertexEquiv v) :=
      fun v ↦ congrArg (fun φ ↦ nilpotentVertexEquiv (ModuleCat.Hom.hom φ v))
        (Paths.lift_toPath (oneLoopPrefunctor (ModuleCat.ofHom nilpotentShift))
          TauCeti.Quiver.OneLoop.loop.{0})
    refine LinearMap.ext fun v ↦ nilpotentVertexEquiv.injective ?_
    rw [LinearMap.zero_apply, map_zero, LinearMap.comp_apply, hloop, hloop]
    ext i; fin_cases i <;> simp [nilpotentShift]
  have hpath2 : ∀ (a b : TauCeti.Quiver.OneLoop) (p : _root_.Quiver.Path a b),
      2 ≤ p.length → mapₗ ℚ TauCeti.Quiver.OneLoop nilpotentOneLoopRep p = 0 := by
    intro a b p hp
    rcases p with _ | @⟨b₁, _, p₁, e₁⟩; · simp at hp
    rcases p₁ with _ | @⟨b₂, _, q, e₂⟩; · simp at hp
    cases a; cases b; cases b₁; cases b₂
    obtain rfl : e₁ = TauCeti.Quiver.OneLoop.loop.{0} := Subsingleton.elim _ _
    obtain rfl : e₂ = TauCeti.Quiver.OneLoop.loop.{0} := Subsingleton.elim _ _
    rw [← _root_.Quiver.Path.comp_toPath_eq_cons, ← _root_.Quiver.Path.comp_toPath_eq_cons,
      _root_.Quiver.Path.comp_assoc, mapₗ_comp, mapₗ_comp, hsq, LinearMap.zero_comp]
  intro r hr; rw [mem_arrowIdeal_pow, pathSpan_eq_span_image_basis] at hr
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hr
  rintro _ ⟨⟨a, b, p⟩, hp, rfl⟩; rw [coe_pathAlgebraBasis, toEnd_ofPath_mk, hpath2 a b p hp]; simp

/-- Negative non-vacuity witness: there exists a representation of `OneLoop` over `ℚ` that does not
annihilate `arrowIdeal ℚ OneLoop ^ 2`. -/
theorem exists_not_annihilatesIdeal_arrowIdeal_sq :
    ∃ M : QuiverRep.{0, 0, 0, 0} ℚ TauCeti.Quiver.OneLoop,
      ¬ AnnihilatesIdeal ℚ TauCeti.Quiver.OneLoop (arrowIdeal ℚ TauCeti.Quiver.OneLoop ^ 2) M := by
  refine ⟨idOneLoopRep, fun hAnn ↦ ?_⟩
  let p2 := (TauCeti.Quiver.OneLoop.loop.{0}.toPath).comp (TauCeti.Quiver.OneLoop.loop.{0}.toPath)
  have hp2 : ofPath ⟨.vertex, .vertex, p2⟩ ∈
      (arrowIdeal ℚ TauCeti.Quiver.OneLoop ^ 2 : Ideal (pathAlgebra ℚ TauCeti.Quiver.OneLoop)) := by
    rw [ofPath_mem_arrowIdeal_pow_iff]; simp [p2]
  let v1 := idVertexEquiv.symm (fun _ : Fin 2 ↦ (1 : ℚ))
  have hval := congrArg (fun φ ↦ idVertexEquiv (DirectSum.component ℚ TauCeti.Quiver.OneLoop
    (vertexSpace ℚ TauCeti.Quiver.OneLoop idOneLoopRep) .vertex
      (φ (DirectSum.lof ℚ TauCeti.Quiver.OneLoop
        (vertexSpace ℚ TauCeti.Quiver.OneLoop idOneLoopRep) .vertex v1))) 0)
    (annihilatesIdeal_iff_toEnd.mp hAnn _ hp2)
  simp only [toEnd_ofPath_mk, LinearMap.comp_apply, DirectSum.component.lof_self,
    LinearMap.zero_apply, map_zero, Pi.zero_apply] at hval
  have hid : mapₗ ℚ TauCeti.Quiver.OneLoop idOneLoopRep
      (TauCeti.Quiver.OneLoop.loop.{0}).toPath = LinearMap.id :=
    LinearMap.ext fun v ↦ congrArg (fun φ ↦ ModuleCat.Hom.hom φ v)
      (Paths.lift_toPath (oneLoopPrefunctor (𝟙 _)) TauCeti.Quiver.OneLoop.loop.{0})
  have hp2map : mapₗ ℚ TauCeti.Quiver.OneLoop idOneLoopRep p2 v1 = v1 := by
    change mapₗ ℚ TauCeti.Quiver.OneLoop idOneLoopRep
      ((TauCeti.Quiver.OneLoop.loop.{0}.toPath).comp
        (TauCeti.Quiver.OneLoop.loop.{0}.toPath)) v1 = v1
    rw [mapₗ_comp, hid, LinearMap.id_comp, LinearMap.id_apply]
  rw [hp2map] at hval; exact (one_ne_zero : (1 : ℚ) ≠ 0) hval

end Witnesses

end TauCeti.QuiverRep

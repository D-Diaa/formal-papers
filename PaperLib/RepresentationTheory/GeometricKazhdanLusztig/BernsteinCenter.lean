module

public import PaperLib.CategoryTheory.Preadditive.CatCenter
public import PaperLib.RepresentationTheory.SmoothAdmissible.DiscreteBridge
public import PaperLib.RepresentationTheory.SmoothAdmissible.Schur
public import PaperLib.RingTheory.Morita.Invariants
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.CategoryTheory.Abelian.Ext

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Topology.Instances.ZMod

/-!
# Categorical Bernstein Center, Higher $\mathrm{Ext}^\bullet$-Orthogonality, and Orbit Separation

Foundations (under standard Lean axioms) for the categorical Bernstein center and block
decompositions in abelian
categories and categories of smooth representations:

1. **Central idempotent blocks and $\mathrm{Ext}^\bullet$-orthogonality**: Using Mathlib's
   `CategoryTheory.CatCenter C` (`End (𝟭 C)`) with its `CommRing` and `Algebra R` structures
   (`PaperLib.CategoryTheory.Preadditive.CatCenter`, `PaperLib.RingTheory.Morita.Invariants`),
   we define central blocks `InCentralBlock e X` (`e.app X = 𝟙 X`), prove closure under zero
   objects, isomorphisms, subobjects, quotients, biproducts, and extensions (`e * e = e`), prove
   `Hom`-orthogonality, short-exact splitting, higher $\mathrm{Ext}^\bullet$-vanishing for both
   `Abelian.Ext X Y n` (`[HasExt C]`) and `Ext R C n`, and construct the finite central-idempotent
   block decomposition `X ≅ ⨁ i, Limits.image ((e i).app X)`.
2. **Bernstein center of `Rep.Smooth k G` and infinitesimal characters**: We define
   `Rep.Smooth.BernsteinCenter k G := CatCenter (Rep.Smooth k G)`, construct the Bernstein Schur
   infinitesimal character `Rep.Smooth.bernsteinInfinitesimalChar A hA` for real-type smooth
   representations, prove its uniqueness, block evaluation, invariance under nonzero intertwiners,
   and specialization to irreducible admissible representations over algebraically closed fields.
3. **Characteristic-free finite-group invariant orbit separation and `[Nontrivial]` witnesses**:
   We prove `MulAction.mem_orbit_iff_forall_invariant_eval_eq` over an arbitrary field `E` and give
   (under standard Lean axioms) separation witnesses on `Rep.Smooth ℚ (Multiplicative (ZMod 2))` and
   `Equiv.Perm (Fin 2)` acting on `Fin 2 → ℚ`.

## Main declarations

* `CategoryTheory.InCentralBlock`, `inCentralBlock_iff`, `inCentralBlock_of_isZero`,
  `inCentralBlock_zero`, `inCentralBlock_of_iso`, `inCentralBlock_iff_of_iso`,
  `inCentralBlock_of_mono`, `inCentralBlock_of_epi`, `inCentralBlock_biprod`,
  `inCentralBlock_biprod_iff`, `inCentralBlock_biproduct_iff`, `not_inCentralBlock_of_app_eq_zero`,
  `inCentralBlock_of_shortExact`.
* `CategoryTheory.hom_eq_zero_of_natEnd_id_zero`, `hom_eq_zero_of_natEnd_zero_id`,
  `ShortComplex.ShortExact.splittingOfNatEndIdZero`, `split_of_natEnd_id_zero`,
  `splittingOfNatEndZeroId`, `split_of_natEnd_zero_id`.
* `CategoryTheory.Abelian.Ext.comp_mk₀_catCenter_eq_mk₀_comp`, `ext_eq_zero_of_natEnd_id_zero`,
  `ext_eq_zero_of_natEnd_zero_id`, `subsingleton_ext_of_natEnd_id_zero`,
  `subsingleton_ext_of_natEnd_zero_id`, `isZero_ext_of_natEnd_id_zero`,
  `isZero_ext_of_natEnd_zero_id`, `inCentralBlock_image_of_centralIdempotent`,
  `app_image_eq_zero_of_mul_eq_zero`, `isoBiproductOfCentralIdempotents`.
* `Rep.Smooth.BernsteinCenter`, `evalIntertwiningAlgHom`, `bernsteinInfinitesimalChar`,
  `bernsteinInfinitesimalChar_spec`, `bernsteinInfinitesimalChar_unique`,
  `bernsteinInfinitesimalChar_apply_of_inCentralBlock`,
  `bernsteinInfinitesimalChar_apply_of_app_eq_zero`,
  `bernsteinInfinitesimalChar_eq_of_nonzero_hom`,
  `bernsteinInfinitesimalCharOfAdmissible`.
* `MulAction.mem_orbit_iff_forall_invariant_eval_eq`,
  `Rep.Smooth.exists_bernsteinCenter_block_separation_zmod2`,
  `Rep.Smooth.exists_inCentralBlock_and_not_inCentralBlock_zmod2`,
  `MulAction.exists_invariant_orbit_separation_perm_fin2`.
-/

public section

open CategoryTheory Limits
open scoped ZeroObject

universe u v w

/-! ### 1. Central idempotent blocks, orthogonality, and $\mathrm{Ext}^\bullet$-vanishing -/

namespace CategoryTheory

section CentralBlockBasic

variable {C : Type*} [Category* C]

/-- An object `X` lies in the central block cut out by `e : CatCenter C` if `e.app X = 𝟙 X`. -/
def InCentralBlock (e : CatCenter C) (X : C) : Prop :=
  e.app X = 𝟙 X

/-- Definitional characterization of membership in the central block of `e : CatCenter C`. -/
theorem inCentralBlock_iff (e : CatCenter C) (X : C) :
    InCentralBlock e X ↔ e.app X = 𝟙 X := Iff.rfl

/-- Every zero object lies in every central block. -/
theorem inCentralBlock_of_isZero (e : CatCenter C) {X : C} (hX : IsZero X) :
    InCentralBlock e X :=
  hX.eq_of_src _ _

/-- The canonical zero object lies in every central block. -/
@[simp]
theorem inCentralBlock_zero [HasZeroObject C] (e : CatCenter C) :
    InCentralBlock e (0 : C) :=
  inCentralBlock_of_isZero e (isZero_zero C)

/-- Central blocks are closed under isomorphism. -/
theorem inCentralBlock_of_iso {e : CatCenter C} {X Y : C} (i : X ≅ Y)
    (hX : InCentralBlock e X) : InCentralBlock e Y := by
  rw [inCentralBlock_iff] at hX ⊢
  rw [← Iso.inv_hom_id_assoc i (e.app Y), e.naturality i.hom, hX, Category.id_comp, Iso.inv_hom_id]

/-- Central-block membership is invariant under isomorphism. -/
theorem inCentralBlock_iff_of_iso (e : CatCenter C) {X Y : C} (i : X ≅ Y) :
    InCentralBlock e X ↔ InCentralBlock e Y :=
  ⟨inCentralBlock_of_iso i, inCentralBlock_of_iso i.symm⟩

/-- Central blocks are closed under subobjects (monomorphisms). -/
theorem inCentralBlock_of_mono {e : CatCenter C} {X Y : C} (f : X ⟶ Y) [Mono f]
    (hY : InCentralBlock e Y) : InCentralBlock e X := by
  rw [inCentralBlock_iff] at hY ⊢
  rw [← cancel_mono f, ← e.naturality f, hY, Category.comp_id, Category.id_comp]

/-- Central blocks are closed under quotients (epimorphisms). -/
theorem inCentralBlock_of_epi {e : CatCenter C} {X Y : C} (f : X ⟶ Y) [Epi f]
    (hX : InCentralBlock e X) : InCentralBlock e Y := by
  rw [inCentralBlock_iff] at hX ⊢
  rw [← cancel_epi f, e.naturality f, hX, Category.id_comp, Category.comp_id]

end CentralBlockBasic

section CentralBlockPreadditive

variable {C : Type*} [Category* C] [Preadditive C]

/-- Central blocks are closed under binary biproducts. -/
theorem inCentralBlock_biprod [HasBinaryBiproducts C] {e : CatCenter C} {X Y : C}
    (hX : InCentralBlock e X) (hY : InCentralBlock e Y) : InCentralBlock e (X ⊞ Y) := by
  rw [inCentralBlock_iff] at hX hY ⊢
  apply biprod.hom_ext'
  · rw [e.naturality biprod.inl, hX, Category.id_comp, Category.comp_id]
  · rw [e.naturality biprod.inr, hY, Category.id_comp, Category.comp_id]

/-- A binary biproduct lies in the central block of `e` iff both summands do. -/
theorem inCentralBlock_biprod_iff [HasBinaryBiproducts C] (e : CatCenter C) (X Y : C) :
    InCentralBlock e (X ⊞ Y) ↔ InCentralBlock e X ∧ InCentralBlock e Y :=
  ⟨fun h ↦ ⟨inCentralBlock_of_mono biprod.inl h, inCentralBlock_of_mono biprod.inr h⟩,
    fun ⟨hX, hY⟩ ↦ inCentralBlock_biprod hX hY⟩

/-- A biproduct `⨁ f` lies in the central block of `e` iff every summand `f i` does. -/
theorem inCentralBlock_biproduct_iff {ι : Type*} {f : ι → C} [HasBiproduct f] (e : CatCenter C) :
    InCentralBlock e (⨁ f) ↔ ∀ i, InCentralBlock e (f i) :=
  ⟨fun h i ↦ inCentralBlock_of_mono (biproduct.ι f i) h, fun h ↦ by
    rw [inCentralBlock_iff]
    apply biproduct.hom_ext'; intro i
    rw [e.naturality (biproduct.ι f i), (inCentralBlock_iff e (f i)).mp (h i),
      Category.id_comp, Category.comp_id]⟩

/-- If `e : CatCenter C` vanishes on a nonzero object `X`, then `X` does not lie in
`InCentralBlock e`. -/
theorem not_inCentralBlock_of_app_eq_zero {e : CatCenter C} {X : C}
    (hX : ¬ IsZero X) (he : e.app X = 0) : ¬ InCentralBlock e X := fun h ↦
  hX ((IsZero.iff_id_eq_zero X).mpr (((inCentralBlock_iff e X).mp h).symm.trans he))

/-- **Hom-orthogonality (identity on source, zero on target)**: if `τ : CatCenter C` acts as `𝟙 X`
on `X` and as `0` on `Y`, then every morphism `X ⟶ Y` vanishes. -/
theorem hom_eq_zero_of_natEnd_id_zero {τ : CatCenter C} {X Y : C}
    (hX : τ.app X = 𝟙 X) (hY : τ.app Y = 0) (f : X ⟶ Y) : f = 0 := by
  rw [← Category.id_comp f, ← hX, ← τ.naturality f, hY, Limits.comp_zero]

/-- **Hom-orthogonality (zero on source, identity on target)**: if `τ : CatCenter C` acts as `0`
on `X` and as `𝟙 Y` on `Y`, then every morphism `X ⟶ Y` vanishes. -/
theorem hom_eq_zero_of_natEnd_zero_id {τ : CatCenter C} {X Y : C}
    (hX : τ.app X = 0) (hY : τ.app Y = 𝟙 Y) (f : X ⟶ Y) : f = 0 := by
  rw [← Category.comp_id f, ← hY, τ.naturality f, hX, Limits.zero_comp]

end CentralBlockPreadditive

section CentralBlockAbelian

variable {C : Type*} [Category* C] [Abelian C]

/-- For a central idempotent `e : CatCenter C` (`e * e = e`), the central block `InCentralBlock e`
is closed under extensions in an abelian category. -/
theorem inCentralBlock_of_shortExact {e : CatCenter C} (he : e * e = e)
    {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : InCentralBlock e S.X₁) (h₃ : InCentralBlock e S.X₃) : InCentralBlock e S.X₂ := by
  rw [inCentralBlock_iff] at h₁ h₃ ⊢
  have : Mono S.f := hS.mono_f
  let d : S.X₂ ⟶ S.X₂ := 𝟙 S.X₂ - e.app S.X₂
  have hdg : d ≫ S.g = 0 := by
    simp only [d, Preadditive.sub_comp, Category.id_comp, ← e.naturality S.g, h₃,
      Category.comp_id, sub_self]
  have hfd : S.f ≫ d = 0 := by
    simp only [d, Preadditive.comp_sub, Category.comp_id, e.naturality S.f, h₁,
      Category.id_comp, sub_self]
  have hdd_zero : d ≫ d = 0 := by
    calc d ≫ d = (hS.exact.lift d hdg ≫ S.f) ≫ d := by rw [hS.exact.lift_f]
      _ = hS.exact.lift d hdg ≫ (S.f ≫ d) := Category.assoc _ _ _
      _ = 0 := by rw [hfd, Limits.comp_zero]
  have he2 : e.app S.X₂ ≫ e.app S.X₂ = e.app S.X₂ := by rw [← CatCenter.mul_app', he]
  have hdd_self : d ≫ d = d := by
    simp only [d, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      he2, sub_self, sub_zero]
  exact (sub_eq_zero.mp (hdd_self.symm.trans hdd_zero)).symm

/-- Explicit splitting of a short exact sequence `0 → X₁ → X₂ → X₃ → 0` when `τ : CatCenter C` acts
as `𝟙 X₁` on `X₁` and as `0` on `X₃`. -/
noncomputable def ShortComplex.ShortExact.splittingOfNatEndIdZero
    {τ : CatCenter C} {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : τ.app S.X₁ = 𝟙 S.X₁) (h₃ : τ.app S.X₃ = 0) : S.Splitting := by
  have : Mono S.f := hS.mono_f
  have hτg : τ.app S.X₂ ≫ S.g = 0 := by rw [← τ.naturality S.g, h₃, Limits.comp_zero]
  let r : S.X₂ ⟶ S.X₁ := hS.exact.lift (τ.app S.X₂) hτg
  have hfr : S.f ≫ r = 𝟙 S.X₁ := by
    rw [← cancel_mono S.f, Category.assoc, hS.exact.lift_f, τ.naturality S.f, h₁]
  exact ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hfr hS.epi_g

/-- Every short exact sequence `0 → X₁ → X₂ → X₃ → 0` splits when `τ : CatCenter C` acts as `𝟙`
on `X₁` and as `0` on `X₃`. -/
theorem ShortComplex.ShortExact.split_of_natEnd_id_zero
    {τ : CatCenter C} {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : τ.app S.X₁ = 𝟙 S.X₁) (h₃ : τ.app S.X₃ = 0) : Nonempty S.Splitting :=
  ⟨hS.splittingOfNatEndIdZero h₁ h₃⟩

/-- Explicit splitting of a short exact sequence `0 → X₁ → X₂ → X₃ → 0` when `τ : CatCenter C` acts
as `0` on `X₁` and as `𝟙 X₃` on `X₃`. -/
noncomputable def ShortComplex.ShortExact.splittingOfNatEndZeroId
    {τ : CatCenter C} {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : τ.app S.X₁ = 0) (h₃ : τ.app S.X₃ = 𝟙 S.X₃) : S.Splitting := by
  have : Epi S.g := hS.epi_g
  have hfτ : S.f ≫ τ.app S.X₂ = 0 := by rw [τ.naturality S.f, h₁, Limits.zero_comp]
  let s : S.X₃ ⟶ S.X₂ := hS.exact.desc (τ.app S.X₂) hfτ
  have hsg : s ≫ S.g = 𝟙 S.X₃ := by
    rw [← cancel_epi S.g, hS.exact.g_desc_assoc, ← τ.naturality S.g, h₃]
  exact ShortComplex.Splitting.ofExactOfSection S hS.exact s hsg hS.mono_f

/-- Every short exact sequence `0 → X₁ → X₂ → X₃ → 0` splits when `τ : CatCenter C` acts as `0`
on `X₁` and as `𝟙` on `X₃`. -/
theorem ShortComplex.ShortExact.split_of_natEnd_zero_id
    {τ : CatCenter C} {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : τ.app S.X₁ = 0) (h₃ : τ.app S.X₃ = 𝟙 S.X₃) : Nonempty S.Splitting :=
  ⟨hS.splittingOfNatEndZeroId h₁ h₃⟩

/-! #### Higher $\mathrm{Ext}^\bullet$-block orthogonality -/

/-- The left and right actions of any central natural transformation `τ : CatCenter C` on
derived-category `Abelian.Ext X Y n` coincide. -/
theorem Abelian.Ext.comp_mk₀_catCenter_eq_mk₀_comp [HasExt.{w} C]
    {X Y : C} {n : ℕ} (τ : CatCenter C) (α : Abelian.Ext.{w} X Y n) :
    α.comp (Abelian.Ext.mk₀ (τ.app Y)) (add_zero n) =
      (Abelian.Ext.mk₀ (τ.app X)).comp α (zero_add n) := by
  simpa only [Abelian.Ext.id_mapExactFunctor] using
    Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp α τ.asHom

/-- **Higher $\mathrm{Ext}^\bullet$-block orthogonality (identity on source, zero on target)**:
in any abelian category `C` with `[HasExt C]`, if `τ : CatCenter C` acts as `𝟙 X` on `X` and as
`0` on `Y`, then every class `α : Abelian.Ext X Y n` vanishes for all `n : ℕ`. -/
theorem ext_eq_zero_of_natEnd_id_zero [HasExt.{w} C]
    {τ : CatCenter C} {X Y : C} (hX : τ.app X = 𝟙 X) (hY : τ.app Y = 0)
    (n : ℕ) (α : Abelian.Ext.{w} X Y n) : α = 0 := by
  rw [← Abelian.Ext.mk₀_id_comp α, ← hX, ← Abelian.Ext.comp_mk₀_catCenter_eq_mk₀_comp τ α,
    hY, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

/-- Subsingleton form of `ext_eq_zero_of_natEnd_id_zero`. -/
theorem subsingleton_ext_of_natEnd_id_zero [HasExt.{w} C]
    {τ : CatCenter C} {X Y : C} (hX : τ.app X = 𝟙 X) (hY : τ.app Y = 0) (n : ℕ) :
    Subsingleton (Abelian.Ext.{w} X Y n) :=
  ⟨fun α β ↦ (ext_eq_zero_of_natEnd_id_zero hX hY n α).trans
    (ext_eq_zero_of_natEnd_id_zero hX hY n β).symm⟩

/-- **Higher $\mathrm{Ext}^\bullet$-block orthogonality (zero on source, identity on target)**:
in any abelian category `C` with `[HasExt C]`, if `τ : CatCenter C` acts as `0` on `X` and as
`𝟙 Y` on `Y`, then every class `α : Abelian.Ext X Y n` vanishes for all `n : ℕ`. -/
theorem ext_eq_zero_of_natEnd_zero_id [HasExt.{w} C]
    {τ : CatCenter C} {X Y : C} (hX : τ.app X = 0) (hY : τ.app Y = 𝟙 Y)
    (n : ℕ) (α : Abelian.Ext.{w} X Y n) : α = 0 := by
  rw [← Abelian.Ext.comp_mk₀_id α, ← hY, Abelian.Ext.comp_mk₀_catCenter_eq_mk₀_comp τ α,
    hX, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]

/-- Subsingleton form of `ext_eq_zero_of_natEnd_zero_id`. -/
theorem subsingleton_ext_of_natEnd_zero_id [HasExt.{w} C]
    {τ : CatCenter C} {X Y : C} (hX : τ.app X = 0) (hY : τ.app Y = 𝟙 Y) (n : ℕ) :
    Subsingleton (Abelian.Ext.{w} X Y n) :=
  ⟨fun α β ↦ (ext_eq_zero_of_natEnd_zero_id hX hY n α).trans
    (ext_eq_zero_of_natEnd_zero_id hX hY n β).symm⟩

private def chainEndOfCatCenter {X : C} (P : ProjectiveResolution X) (τ : CatCenter C) :
    P.complex ⟶ P.complex where
  f k := τ.app (P.complex.X k)
  comm' i j _ := (τ.naturality (P.complex.d i j)).symm

private lemma chainEndOfCatCenter_comm {X : C} (P : ProjectiveResolution X) (τ : CatCenter C) :
    (chainEndOfCatCenter P τ).f 0 ≫ P.π.f 0 = P.π.f 0 ≫ τ.app X :=
  (τ.naturality (P.π.f 0)).symm

/-- **Projective-resolution $\mathrm{Ext}^\bullet$-block orthogonality (identity on source, zero on
target)**: for an `R`-linear abelian category `C` with enough projectives, if `τ : CatCenter C`
acts as `𝟙 X` on `X` and as `0` on `Y`, then `((Ext R C n).obj (Opposite.op X)).obj Y` is zero
for every `n : ℕ`. -/
theorem isZero_ext_of_natEnd_id_zero {R : Type*} [Ring R] [Linear R C] [EnoughProjectives C]
    {τ : CatCenter C} {X Y : C} (hX : τ.app X = 𝟙 X) (hY : τ.app Y = 0) (n : ℕ) :
    IsZero (((Ext R C n).obj (Opposite.op X)).obj Y) := by
  let F : C ⥤ (ModuleCat R)ᵒᵖ := ((linearYoneda R C).obj Y).rightOp
  let P : ProjectiveResolution X := ProjectiveResolution.of X
  have hnat := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (τ.app X) P P
    (chainEndOfCatCenter P τ) (chainEndOfCatCenter_comm P τ) F n
  have hmap :
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (chainEndOfCatCenter P τ) = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun k ↦ Quiver.Hom.unop_inj
      (ModuleCat.hom_ext (LinearMap.ext fun (u : P.complex.X k ⟶ Y) ↦ ?_))
    change τ.app (P.complex.X k) ≫ u = 0
    rw [← τ.naturality u, hY, Limits.comp_zero]
  rw [hX, Functor.map_id, Category.id_comp, Functor.comp_map, hmap, Functor.map_zero,
    Limits.comp_zero] at hnat
  have hid : 𝟙 ((F.leftDerived n).obj X) = 0 := by
    rw [← (P.isoLeftDerivedObj F n).hom_inv_id, hnat, Limits.zero_comp]
  rw [IsZero.iff_id_eq_zero]
  exact congrArg Quiver.Hom.unop hid

/-- **Projective-resolution $\mathrm{Ext}^\bullet$-block orthogonality (zero on source, identity on
target)**: for an `R`-linear abelian category `C` with enough projectives, if `τ : CatCenter C`
acts as `0` on `X` and as `𝟙 Y` on `Y`, then `((Ext R C n).obj (Opposite.op X)).obj Y` is zero
for every `n : ℕ`. -/
theorem isZero_ext_of_natEnd_zero_id {R : Type*} [Ring R] [Linear R C] [EnoughProjectives C]
    {τ : CatCenter C} {X Y : C} (hX : τ.app X = 0) (hY : τ.app Y = 𝟙 Y) (n : ℕ) :
    IsZero (((Ext R C n).obj (Opposite.op X)).obj Y) := by
  let F : C ⥤ (ModuleCat R)ᵒᵖ := ((linearYoneda R C).obj Y).rightOp
  let P : ProjectiveResolution X := ProjectiveResolution.of X
  have hnat := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (τ.app X) P P
    (chainEndOfCatCenter P τ) (chainEndOfCatCenter_comm P τ) F n
  have hzero_eq : chainEndOfCatCenter P (0 : CatCenter C) = 0 :=
    HomologicalComplex.hom_ext _ _ fun _ ↦ rfl
  have hzero := ProjectiveResolution.isoLeftDerivedObj_hom_naturality ((0 : CatCenter C).app X)
    P P (chainEndOfCatCenter P 0) (chainEndOfCatCenter_comm P 0) F n
  rw [CatCenter.app_zero, hzero_eq, Functor.comp_map] at hzero
  conv_rhs at hzero => rw [Functor.map_zero, Functor.map_zero, Limits.comp_zero]
  have hmap :
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (chainEndOfCatCenter P τ) = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun k ↦ Quiver.Hom.unop_inj
      (ModuleCat.hom_ext (LinearMap.ext fun (u : P.complex.X k ⟶ Y) ↦ ?_))
    change τ.app (P.complex.X k) ≫ u = u
    rw [← τ.naturality u, hY, Category.comp_id]
  rw [hX, hzero, Functor.comp_map, hmap, Functor.map_id, Category.comp_id] at hnat
  have hid : 𝟙 ((F.leftDerived n).obj X) = 0 := by
    rw [← (P.isoLeftDerivedObj F n).hom_inv_id, ← hnat, Limits.zero_comp]
  rw [IsZero.iff_id_eq_zero]
  exact congrArg Quiver.Hom.unop hid

/-! #### Finite central idempotent block decomposition -/

/-- If `e : CatCenter C` is idempotent, then `Limits.image (e.app X)` lies in `InCentralBlock e`. -/
theorem inCentralBlock_image_of_centralIdempotent {e : CatCenter C} (he : e * e = e) (X : C) :
    InCentralBlock e (Limits.image (e.app X)) := by
  rw [inCentralBlock_iff, ← cancel_mono (image.ι (e.app X)),
    ← cancel_epi (factorThruImage (e.app X)), Category.id_comp, ← e.naturality (image.ι (e.app X)),
    image.fac_assoc, ← CatCenter.mul_app', he, image.fac]

/-- If two central endomorphisms satisfy `e₁ * e₂ = 0`, then `e₂` vanishes on `image (e₁.app X)`. -/
theorem app_image_eq_zero_of_mul_eq_zero {e₁ e₂ : CatCenter C} (h : e₁ * e₂ = 0) (X : C) :
    e₂.app (Limits.image (e₁.app X)) = 0 := by
  rw [← cancel_mono (image.ι (e₁.app X)), ← cancel_epi (factorThruImage (e₁.app X)),
    Limits.zero_comp, Limits.comp_zero, ← e₂.naturality (image.ι (e₁.app X)), image.fac_assoc,
    ← CatCenter.mul_app, h, CatCenter.app_zero]

private lemma image_ι_comp_factorThruImage_self {e : CatCenter C} (he : e * e = e) (X : C) :
    image.ι (e.app X) ≫ factorThruImage (e.app X) = 𝟙 (Limits.image (e.app X)) := by
  rw [← cancel_mono (image.ι (e.app X)), ← cancel_epi (factorThruImage (e.app X)),
    Category.id_comp, Category.assoc, image.fac_assoc, image.fac, ← CatCenter.mul_app', he]

private lemma image_ι_comp_factorThruImage_of_mul_eq_zero {e₁ e₂ : CatCenter C}
    (h : e₁ * e₂ = 0) (X : C) :
    image.ι (e₁.app X) ≫ factorThruImage (e₂.app X) = 0 := by
  rw [← cancel_mono (image.ι (e₂.app X)), ← cancel_epi (factorThruImage (e₁.app X)),
    Limits.zero_comp, Limits.comp_zero, Category.assoc, image.fac_assoc, image.fac,
    ← CatCenter.mul_app, h, CatCenter.app_zero]

/-- **Finite central idempotent block decomposition**: given a finite family of pairwise orthogonal
central idempotents `e : ι → CatCenter C` summing to `1` in an abelian category `C`, every object
`X : C` decomposes canonically as `X ≅ ⨁ i, Limits.image ((e i).app X)`. -/
noncomputable def isoBiproductOfCentralIdempotents [HasFiniteBiproducts C] {ι : Type*} [Fintype ι]
    (e : ι → CatCenter C) (hsum : ∑ i, e i = 1)
    (horth : ∀ i j, i ≠ j → e i * e j = 0) (hidem : ∀ i, e i * e i = e i) (X : C) :
    X ≅ ⨁ fun i : ι ↦ Limits.image ((e i).app X) where
  hom := biproduct.lift fun i ↦ factorThruImage ((e i).app X)
  inv := biproduct.desc fun i ↦ image.ι ((e i).app X)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    simp only [image.fac, ← CatCenter.app_sum, hsum, CatCenter.app_one]
  inv_hom_id := by
    classical
    apply biproduct.hom_ext; intro j; apply biproduct.hom_ext'; intro i
    simp only [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, Category.id_comp,
      biproduct.ι_π]
    by_cases hij : i = j
    · subst hij
      simpa only [↓reduceDIte, eqToHom_refl, Category.comp_id] using
        image_ι_comp_factorThruImage_self (hidem i) X
    · simpa only [hij, ↓reduceDIte] using
        image_ι_comp_factorThruImage_of_mul_eq_zero (horth i j hij) X

/-- Projection component of `isoBiproductOfCentralIdempotents` onto the `i`-th central-idempotent
image summand equals `factorThruImage ((e i).app X)`. -/
@[simp]
theorem isoBiproductOfCentralIdempotents_hom_π [HasFiniteBiproducts C] {ι : Type*} [Fintype ι]
    (e : ι → CatCenter C) (hsum : ∑ i, e i = 1)
    (horth : ∀ i j, i ≠ j → e i * e j = 0) (hidem : ∀ i, e i * e i = e i) (X : C) (i : ι) :
    (isoBiproductOfCentralIdempotents e hsum horth hidem X).hom ≫
        biproduct.π (fun j : ι ↦ Limits.image ((e j).app X)) i =
      factorThruImage ((e i).app X) := by
  simp [isoBiproductOfCentralIdempotents]

/-- Inclusion component of `(isoBiproductOfCentralIdempotents ...).inv` from the `i`-th
central-idempotent image summand equals `image.ι ((e i).app X)`. -/
@[simp]
theorem isoBiproductOfCentralIdempotents_ι_inv [HasFiniteBiproducts C] {ι : Type*} [Fintype ι]
    (e : ι → CatCenter C) (hsum : ∑ i, e i = 1)
    (horth : ∀ i j, i ≠ j → e i * e j = 0) (hidem : ∀ i, e i * e i = e i) (X : C) (i : ι) :
    biproduct.ι (fun j : ι ↦ Limits.image ((e j).app X)) i ≫
        (isoBiproductOfCentralIdempotents e hsum horth hidem X).inv =
      image.ι ((e i).app X) := by
  simp [isoBiproductOfCentralIdempotents]

end CentralBlockAbelian

end CategoryTheory

/-! ### 2. Categorical Bernstein center of `Rep.Smooth k G` and infinitesimal characters -/

namespace Rep.Smooth

section BernsteinCenter

variable (k : Type u) (G : Type v) [CommRing k] [Group G] [TopologicalSpace G]

/-- The **categorical Bernstein center** of `Rep.Smooth k G`, defined as
`CatCenter (Rep.Smooth k G)` (`End (𝟭 (Rep.Smooth k G))`). It inherits canonical `CommRing` and
`Algebra k` structures from `CategoryTheory.CatCenter`. -/
abbrev BernsteinCenter : Type _ :=
  CatCenter (Rep.Smooth.{u, v, w} k G)

variable {k G}

/-- Evaluating a central element `z : BernsteinCenter k G` at a smooth representation `A` yields a
`k`-algebra homomorphism into the intertwining algebra `IntertwiningMap A.obj.ρ A.obj.ρ`. -/
@[expose] def evalIntertwiningAlgHom (A : Rep.Smooth.{u, v, w} k G) :
    BernsteinCenter.{u, v, w} k G →ₐ[k] Representation.IntertwiningMap A.obj.ρ A.obj.ρ where
  toFun z := (z.app A).hom.hom
  map_one' := rfl
  map_mul' z₁ z₂ := by
    change ((z₁ * z₂).app A).hom.hom = (z₁.app A).hom.hom * (z₂.app A).hom.hom
    rw [CatCenter.mul_app']; rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Explicit formula for `evalIntertwiningAlgHom A`. -/
theorem evalIntertwiningAlgHom_def (A : Rep.Smooth.{u, v, w} k G)
    (z : BernsteinCenter.{u, v, w} k G) : evalIntertwiningAlgHom A z = (z.app A).hom.hom := rfl

/-- Pointwise evaluation of `evalIntertwiningAlgHom A z` on a vector `v : A.obj.V`. -/
@[simp]
theorem evalIntertwiningAlgHom_apply (A : Rep.Smooth.{u, v, w} k G)
    (z : BernsteinCenter.{u, v, w} k G) (v : A.obj.V) :
    evalIntertwiningAlgHom A z v = (z.app A).hom.hom v := rfl

end BernsteinCenter

section BernsteinInfinitesimalChar

variable {k : Type u} {G : Type v} [Field k] [Group G] [TopologicalSpace G]

/-- **Bernstein Schur infinitesimal character**: for any smooth representation `A` over a field `k`
of real type (`A.obj.ρ.IsOfRealType`), every element `z` of the categorical Bernstein center acts
on `A` by a unique scalar `bernsteinInfinitesimalChar A hA z ∈ k`, yielding a `k`-algebra
homomorphism `BernsteinCenter k G →ₐ[k] k`. -/
noncomputable def bernsteinInfinitesimalChar (A : Rep.Smooth.{u, v, w} k G)
    (hA : A.obj.ρ.IsOfRealType) : BernsteinCenter.{u, v, w} k G →ₐ[k] k :=
  let hbij := (Representation.bijective_algebraMap_intertwiningMap_iff_isOfRealType A.obj.ρ).mpr hA
  let e := AlgEquiv.ofBijective (Algebra.ofId k (Representation.IntertwiningMap A.obj.ρ A.obj.ρ))
    hbij
  e.symm.toAlgHom.comp (evalIntertwiningAlgHom A)

/-- Defining scalar action of the Bernstein center through `bernsteinInfinitesimalChar`. -/
theorem bernsteinInfinitesimalChar_spec (A : Rep.Smooth.{u, v, w} k G)
    (hA : A.obj.ρ.IsOfRealType) (z : BernsteinCenter.{u, v, w} k G) :
    ((z.app A).hom.hom).toLinearMap = bernsteinInfinitesimalChar A hA z • LinearMap.id := by
  let hbij := (Representation.bijective_algebraMap_intertwiningMap_iff_isOfRealType A.obj.ρ).mpr hA
  let e := AlgEquiv.ofBijective (Algebra.ofId k (Representation.IntertwiningMap A.obj.ρ A.obj.ρ))
    hbij
  have hact : algebraMap k (Representation.IntertwiningMap A.obj.ρ A.obj.ρ)
      (bernsteinInfinitesimalChar A hA z) = (z.app A).hom.hom :=
    e.apply_symm_apply (evalIntertwiningAlgHom A z)
  ext v
  simpa only [Representation.IntertwiningMap.algebraMap_apply,
    Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.coe_one, id_eq,
    Representation.IntertwiningMap.toLinearMap_apply, LinearMap.smul_apply,
    LinearMap.id_apply] using (DFunLike.congr_fun hact v).symm

/-- Pointwise evaluation of `(z.app A).hom.hom v` via `bernsteinInfinitesimalChar A hA`. -/
theorem bernsteinInfinitesimalChar_apply_smul (A : Rep.Smooth.{u, v, w} k G)
    (hA : A.obj.ρ.IsOfRealType) (z : BernsteinCenter.{u, v, w} k G) (v : A.obj.V) :
    (z.app A).hom.hom v = bernsteinInfinitesimalChar A hA z • v := by
  simpa only [Representation.IntertwiningMap.toLinearMap_apply, LinearMap.smul_apply,
    LinearMap.id_apply] using LinearMap.congr_fun (bernsteinInfinitesimalChar_spec A hA z) v

/-- Uniqueness of the Bernstein Schur infinitesimal character: any `k`-algebra homomorphism `χ`
inducing the action of `BernsteinCenter k G` on `A` equals `bernsteinInfinitesimalChar A hA`. -/
theorem bernsteinInfinitesimalChar_unique (A : Rep.Smooth.{u, v, w} k G)
    (hA : A.obj.ρ.IsOfRealType) (χ : BernsteinCenter.{u, v, w} k G →ₐ[k] k)
    (hχ : ∀ z, ((z.app A).hom.hom).toLinearMap = χ z • LinearMap.id) :
    χ = bernsteinInfinitesimalChar A hA := by
  have : Nontrivial A.obj.V := hA.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : A.obj.V)
  ext z
  have h1' : (z.app A).hom.hom v₀ = χ z • v₀ := by
    simpa only [Representation.IntertwiningMap.toLinearMap_apply, LinearMap.smul_apply,
      LinearMap.id_apply] using LinearMap.congr_fun (hχ z) v₀
  have hsub : (χ z - bernsteinInfinitesimalChar A hA z) • v₀ = 0 := by
    rw [sub_smul, ← bernsteinInfinitesimalChar_apply_smul A hA z v₀, h1', sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)

/-- If `A` lies in the central block of `e`, then `bernsteinInfinitesimalChar A hA e = 1`. -/
theorem bernsteinInfinitesimalChar_apply_of_inCentralBlock {A : Rep.Smooth.{u, v, w} k G}
    (hA : A.obj.ρ.IsOfRealType) {e : BernsteinCenter.{u, v, w} k G} (he : InCentralBlock e A) :
    bernsteinInfinitesimalChar A hA e = 1 := by
  have : Nontrivial A.obj.V := hA.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : A.obj.V)
  have hv := bernsteinInfinitesimalChar_apply_smul A hA e v₀
  rw [(inCentralBlock_iff e A).mp he] at hv
  have hsub : (bernsteinInfinitesimalChar A hA e - 1) • v₀ = 0 := by
    rw [sub_smul, one_smul, ← hv]; exact sub_self v₀
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)

/-- If `z : BernsteinCenter k G` acts as zero on `A`, then
`bernsteinInfinitesimalChar A hA z = 0`. -/
theorem bernsteinInfinitesimalChar_apply_of_app_eq_zero {A : Rep.Smooth.{u, v, w} k G}
    (hA : A.obj.ρ.IsOfRealType) {z : BernsteinCenter.{u, v, w} k G} (hz : z.app A = 0) :
    bernsteinInfinitesimalChar A hA z = 0 := by
  have : Nontrivial A.obj.V := hA.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : A.obj.V)
  have hv := bernsteinInfinitesimalChar_apply_smul A hA z v₀
  rw [hz] at hv
  exact (smul_eq_zero.mp hv.symm).resolve_right hv₀

/-- Any nonzero intertwiner `f : A ⟶ B` between smooth representations of real type forces their
Bernstein Schur infinitesimal characters to coincide. -/
theorem bernsteinInfinitesimalChar_eq_of_nonzero_hom {A B : Rep.Smooth.{u, v, w} k G}
    (hA : A.obj.ρ.IsOfRealType) (hB : B.obj.ρ.IsOfRealType) (f : A ⟶ B) (hf : f ≠ 0) :
    bernsteinInfinitesimalChar A hA = bernsteinInfinitesimalChar B hB := by
  have hex : ∃ v : A.obj.V, f.hom.hom v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hf (ObjectProperty.hom_ext _ (Rep.hom_ext
      (Representation.IntertwiningMap.ext (LinearMap.ext hall))))
  obtain ⟨v, hv⟩ := hex
  ext z
  have hnat := congrArg (fun g : A ⟶ B ↦ g.hom.hom v) (z.naturality f)
  change (z.app B).hom.hom (f.hom.hom v) = f.hom.hom ((z.app A).hom.hom v) at hnat
  rw [bernsteinInfinitesimalChar_apply_smul B hB z (f.hom.hom v),
    bernsteinInfinitesimalChar_apply_smul A hA z v, map_smul] at hnat
  have hsub : (bernsteinInfinitesimalChar A hA z - bernsteinInfinitesimalChar B hB z) •
      f.hom.hom v = 0 := by rw [sub_smul, hnat, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)

/-- **Admissible irreducible Bernstein infinitesimal character**: over an algebraically closed
field `k` and a locally compact nonarchimedean group `G`, every irreducible admissible smooth
representation `A : Rep.Smooth k G` canonically admits a Bernstein Schur infinitesimal character
`BernsteinCenter k G →ₐ[k] k`. -/
@[expose] noncomputable def bernsteinInfinitesimalCharOfAdmissible
    [IsAlgClosed k] [NonarchimedeanGroup G] [LocallyCompactSpace G]
    (A : Rep.Smooth.{u, v, w} k G) [A.obj.ρ.IsIrreducible] (hadm : A.obj.ρ.IsAdmissible) :
    BernsteinCenter.{u, v, w} k G →ₐ[k] k :=
  bernsteinInfinitesimalChar A (Representation.IsIrreducible.isOfRealType_of_isAdmissible hadm)

/-- Definitional unfolding of `bernsteinInfinitesimalCharOfAdmissible`. -/
theorem bernsteinInfinitesimalCharOfAdmissible_def
    [IsAlgClosed k] [NonarchimedeanGroup G] [LocallyCompactSpace G]
    (A : Rep.Smooth.{u, v, w} k G) [A.obj.ρ.IsIrreducible] (hadm : A.obj.ρ.IsAdmissible) :
    bernsteinInfinitesimalCharOfAdmissible A hadm =
      bernsteinInfinitesimalChar A
        (Representation.IsIrreducible.isOfRealType_of_isAdmissible hadm) := rfl

end BernsteinInfinitesimalChar

end Rep.Smooth

/-! ### 3. Characteristic-free finite-group invariant orbit separation -/

namespace MulAction

section InvariantOrbitSeparation

variable {E W X A : Type*} [Field E] [Group W] [Finite W] [MulAction W X]
  [CommRing A] [Algebra E A] [MulSemiringAction W A]

/-- **Finite-group invariant orbit separation (characteristic-free)**: given a finite group `W`
acting on a set `X` and by ring automorphisms on a commutative `E`-algebra `A` over an arbitrary
field `E`, together with point-separating `W`-equivariant evaluations `ev : X → (A →ₐ[E] E)`,
two points `x₁, x₂ : X` lie in the same `W`-orbit if and only if every `W`-invariant element of `A`
takes the same value at `x₁` and `x₂`. -/
theorem mem_orbit_iff_forall_invariant_eval_eq (ev : X → (A →ₐ[E] E))
    (hsep : ∀ y z : X, y ≠ z → ∃ a : A, ev y a ≠ ev z a)
    (hequiv : ∀ (w : W) (x : X) (a : A), ev (w • x) a = ev x (w⁻¹ • a))
    (x₁ x₂ : X) :
    x₂ ∈ MulAction.orbit W x₁ ↔ ∀ a : A, (∀ w : W, w • a = a) → ev x₁ a = ev x₂ a := by
  refine ⟨fun ⟨w, hw⟩ a ha ↦ ?_, fun hinv ↦ ?_⟩
  · rw [← hw, hequiv, ha]
  · classical
    by_contra hnot
    let _ : Fintype W := Fintype.ofFinite W
    let S : Finset X := Finset.univ.image (fun w : W ↦ w • x₁)
    have hne : ∀ u ∈ S, x₂ ≠ u := fun u hu heq ↦ by
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
      exact hnot ⟨w, heq.symm⟩
    choose a ha using fun u : S ↦ hsep x₂ u.1 (hne u.1 u.2)
    let f : S → A := fun u ↦
      (ev x₂ (a u) - ev u.1 (a u))⁻¹ • (a u - algebraMap E A (ev u.1 (a u)))
    have hf_x₂ (u : S) : ev x₂ (f u) = 1 := by
      have hsub : ev x₂ (a u) - ev u.1 (a u) ≠ 0 := sub_ne_zero.mpr (ha u)
      simp only [f, map_smul, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, smul_eq_mul, inv_mul_cancel₀ hsub]
    have hf_u (u : S) : ev u.1 (f u) = 0 := by
      simp only [f, map_smul, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, sub_self, smul_zero]
    let h : A := ∏ u : S, f u
    have hh_x₂ : ev x₂ h = 1 := by simp only [h, map_prod, hf_x₂, Finset.prod_const_one]
    have hh_orb (w : W) : ev (w • x₁) h = 0 := by
      have hmem : w • x₁ ∈ S := Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨w • x₁, hmem⟩) (hf_u ⟨w • x₁, hmem⟩)
    let c : A := ∏ w : W, (1 - w • h)
    have hc_inv : ∀ g : W, g • c = c := fun g ↦ by
      simp only [c, Finset.smul_prod', smul_sub, smul_one, smul_smul]
      exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl
    have hc_x₁ : ev x₁ c = 1 := by
      simp only [c, map_prod, map_sub, map_one]
      refine Finset.prod_eq_one fun w _ ↦ ?_
      have hw : ev x₁ (w • h) = 0 := by
        simpa only [inv_inv] using (hequiv w⁻¹ x₁ h).symm.trans (hh_orb w⁻¹)
      rw [hw, sub_zero]
    have hc_x₂ : ev x₂ c = 0 := by
      simp only [c, map_prod, map_sub, map_one]
      refine Finset.prod_eq_zero (Finset.mem_univ (1 : W)) ?_
      rw [one_smul, hh_x₂, sub_self]
    exact one_ne_zero (hc_x₁.symm.trans ((hinv c hc_inv).trans hc_x₂))

end InvariantOrbitSeparation

end MulAction

/-! ### 4. Concrete (under standard Lean axioms) `[Nontrivial]` separation witnesses -/

namespace Rep.Smooth

section ZMod2Witness

private abbrev ZMod2Mul := Multiplicative (ZMod 2)

private def zmod2Gen : ZMod2Mul := Multiplicative.ofAdd (1 : ZMod 2)

private lemma zmod2Gen_mul_self : zmod2Gen * zmod2Gen = 1 := by
  change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd (0 : ZMod 2)
  congr 1

private def zmod2SignChar : ZMod2Mul →* ℚˣ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    change (if Multiplicative.toAdd a + Multiplicative.toAdd b = 0 then (1 : ℚˣ) else -1) =
      (if Multiplicative.toAdd a = 0 then (1 : ℚˣ) else -1) *
        (if Multiplicative.toAdd b = 0 then (1 : ℚˣ) else -1)
    rcases hcases (Multiplicative.toAdd a) with hx | hx <;>
      rcases hcases (Multiplicative.toAdd b) with hy | hy <;>
      simp [hx, hy, h11, h10]

private lemma isSmooth_of_zmod2 {V : Type} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ ZMod2Mul V) : ρ.IsSmooth := by
  rw [Representation.isSmooth_iff]
  intro v
  refine ⟨⟨⊥, isOpen_discrete _⟩, fun g hg ↦ ?_⟩
  rw [Subgroup.mem_bot.mp hg, map_one, one_apply_eq_self]

private def zmod2Projector (s : ℚ) (A : Rep.Smooth.{0, 0, 0} ℚ ZMod2Mul) : A ⟶ A :=
  ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := (1 / 2 : ℚ) • (LinearMap.id + s • A.obj.ρ zmod2Gen)
      isIntertwining' := fun g ↦ by
        ext v
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
          LinearMap.id_apply, map_smul, map_add]
        have hcomm : A.obj.ρ g (A.obj.ρ zmod2Gen v) = A.obj.ρ zmod2Gen (A.obj.ρ g v) := by
          rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]
        rw [hcomm] }

private lemma smoothHom_ext {A B : Rep.Smooth.{0, 0, 0} ℚ ZMod2Mul} {f g : A ⟶ B}
    (h : ∀ v : A.obj.V, f.hom.hom v = g.hom.hom v) : f = g :=
  ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext h)))

private def zmod2CentralIdempotent (s : ℚ) : BernsteinCenter.{0, 0, 0} ℚ ZMod2Mul :=
  End.of
    { app := zmod2Projector s
      naturality := fun {A B} f ↦ smoothHom_ext (A := A) (B := B) fun v ↦ by
        change (1 / 2 : ℚ) • (f.hom.hom v + s • B.obj.ρ zmod2Gen (f.hom.hom v)) =
          f.hom.hom ((1 / 2 : ℚ) • (v + s • A.obj.ρ zmod2Gen v))
        rw [map_smul, map_add, map_smul,
          Representation.IntertwiningMap.isIntertwining A.obj.ρ B.obj.ρ f.hom.hom zmod2Gen v] }

private lemma zmod2CentralIdempotent_app_apply (s : ℚ) (A : Rep.Smooth.{0, 0, 0} ℚ ZMod2Mul)
    (v : A.obj.V) :
    ((zmod2CentralIdempotent s).app A).hom.hom v = (1 / 2 : ℚ) • (v + s • A.obj.ρ zmod2Gen v) :=
  rfl

private lemma zmod2CentralIdempotent_mul {s₁ s₂ : ℚ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    zmod2CentralIdempotent s₁ * zmod2CentralIdempotent s₂ =
      if s₁ = s₂ then zmod2CentralIdempotent s₁ else 0 := by
  refine CatCenter.ext _ _ fun A ↦ smoothHom_ext fun v ↦ ?_
  have hsq : A.obj.ρ zmod2Gen (A.obj.ρ zmod2Gen v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, zmod2Gen_mul_self, map_one, one_apply_eq_self]
  have hcomp : ((zmod2CentralIdempotent s₁ * zmod2CentralIdempotent s₂).app A).hom.hom v =
      (1 / 4 : ℚ) • ((1 + s₁ * s₂) • v + (s₁ + s₂) • A.obj.ρ zmod2Gen v) := by
    rw [CatCenter.mul_app']
    change ((zmod2CentralIdempotent s₁).app A).hom.hom
      (((zmod2CentralIdempotent s₂).app A).hom.hom v) = _
    simp only [zmod2CentralIdempotent_app_apply, map_smul, map_add, hsq, smul_add, smul_smul,
      add_smul]
    module
  rw [hcomp]
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
  · simp only [↓reduceIte, zmod2CentralIdempotent_app_apply]; module
  · have hne : (1 : ℚ) ≠ -1 := by norm_num
    simp only [hne, ↓reduceIte]
    change (1 / 4 : ℚ) • ((1 + 1 * (-1 : ℚ)) • v + (1 + (-1 : ℚ)) • A.obj.ρ zmod2Gen v) = 0
    module
  · have hne : (-1 : ℚ) ≠ 1 := by norm_num
    simp only [hne, ↓reduceIte]
    change (1 / 4 : ℚ) • ((1 + (-1 : ℚ) * 1) • v + ((-1 : ℚ) + 1) • A.obj.ρ zmod2Gen v) = 0
    module
  · simp only [↓reduceIte, zmod2CentralIdempotent_app_apply]; module

/-- **standard Lean axioms `[Nontrivial]` smooth Bernstein-center separation witness on
`Multiplicative (ZMod 2)` over `ℚ`**: there exist orthogonal central idempotents `ePos, eNeg`
summing to `1` in `Rep.Smooth.BernsteinCenter ℚ (Multiplicative (ZMod 2))` together with smooth
real-type representations `triv, sign` (trivial and sign characters) such that
`InCentralBlock ePos triv`, `ePos.app sign = 0`, `InCentralBlock eNeg sign`, `eNeg.app triv = 0`,
their Bernstein Schur infinitesimal characters are distinct, and all intertwiners between them
vanish. -/
theorem exists_bernsteinCenter_block_separation_zmod2 :
    ∃ (ePos eNeg : BernsteinCenter.{0, 0, 0} ℚ (Multiplicative (ZMod 2)))
      (triv sign : Rep.Smooth.{0, 0, 0} ℚ (Multiplicative (ZMod 2)))
      (htriv : triv.obj.ρ.IsOfRealType) (hsign : sign.obj.ρ.IsOfRealType),
      ePos + eNeg = 1 ∧ ePos * ePos = ePos ∧ eNeg * eNeg = eNeg ∧ ePos * eNeg = 0 ∧
      InCentralBlock ePos triv ∧ ePos.app sign = 0 ∧
      InCentralBlock eNeg sign ∧ eNeg.app triv = 0 ∧
      bernsteinInfinitesimalChar triv htriv ≠ bernsteinInfinitesimalChar sign hsign ∧
      (∀ f : triv ⟶ sign, f = 0) ∧ (∀ f : sign ⟶ triv, f = 0) := by
  let ePos : BernsteinCenter.{0, 0, 0} ℚ ZMod2Mul := zmod2CentralIdempotent 1
  let eNeg : BernsteinCenter.{0, 0, 0} ℚ ZMod2Mul := zmod2CentralIdempotent (-1)
  let triv : Rep.Smooth.{0, 0, 0} ℚ ZMod2Mul :=
    ⟨Rep.of (Representation.trivial ℚ ZMod2Mul ℚ), isSmooth_of_zmod2 _⟩
  let sign : Rep.Smooth.{0, 0, 0} ℚ ZMod2Mul :=
    ⟨Rep.of (Representation.ofLinearCharacter zmod2SignChar), isSmooth_of_zmod2 _⟩
  have htriv : triv.obj.ρ.IsOfRealType :=
    Representation.isOfRealType_of_finrank_eq_one triv.obj.ρ (Module.finrank_self ℚ)
  have hsign : sign.obj.ρ.IsOfRealType :=
    Representation.isOfRealType_of_finrank_eq_one sign.obj.ρ (Module.finrank_self ℚ)
  have hsum : ePos + eNeg = 1 := CatCenter.ext _ _ fun A ↦ smoothHom_ext fun v ↦ by
    change ((zmod2CentralIdempotent 1).app A).hom.hom v +
        ((zmod2CentralIdempotent (-1)).app A).hom.hom v = v
    simp only [zmod2CentralIdempotent_app_apply]; module
  have hpp : ePos * ePos = ePos := by
    simpa only [↓reduceIte] using zmod2CentralIdempotent_mul (Or.inl rfl) (Or.inl rfl)
  have hmm : eNeg * eNeg = eNeg := by
    simpa only [↓reduceIte] using zmod2CentralIdempotent_mul (Or.inr rfl) (Or.inr rfl)
  have hpm : ePos * eNeg = 0 := by
    have hne : (1 : ℚ) ≠ -1 := by norm_num
    simpa only [hne, ↓reduceIte] using zmod2CentralIdempotent_mul (Or.inl rfl) (Or.inr rfl)
  have hpt : InCentralBlock ePos triv := smoothHom_ext fun (v : ℚ) ↦ by
    change (1 / 2 : ℚ) • (v + (1 : ℚ) • v) = v; ring
  have hps : ePos.app sign = 0 := smoothHom_ext fun (v : ℚ) ↦ by
    have hgen : (zmod2SignChar zmod2Gen : ℚ) = -1 := by
      change (((if (1 : ZMod 2) = 0 then (1 : ℚˣ) else -1) : ℚˣ) : ℚ) = -1; decide
    change (1 / 2 : ℚ) • (v + (1 : ℚ) • (sign.obj.ρ zmod2Gen v)) = 0
    have hact : sign.obj.ρ zmod2Gen v = (zmod2SignChar zmod2Gen : ℚ) • v := by
      simp only [sign, Representation.ofLinearCharacter_apply, smul_eq_mul]
    rw [hact, hgen]; ring
  have hms : InCentralBlock eNeg sign := by
    rw [inCentralBlock_iff]
    have hadd : ePos.app sign + eNeg.app sign = 𝟙 sign := by
      simpa only [CatCenter.app_add, CatCenter.app_one] using
        congrArg (fun z : BernsteinCenter.{0, 0, 0} ℚ ZMod2Mul ↦ z.app sign) hsum
    rwa [hps, zero_add] at hadd
  have hmt : eNeg.app triv = 0 := by
    have hadd : ePos.app triv + eNeg.app triv = 𝟙 triv := by
      simpa only [CatCenter.app_add, CatCenter.app_one] using
        congrArg (fun z : BernsteinCenter.{0, 0, 0} ℚ ZMod2Mul ↦ z.app triv) hsum
    rw [(inCentralBlock_iff ePos triv).mp hpt] at hadd
    exact add_eq_left.mp hadd
  have hchar_ne :
      bernsteinInfinitesimalChar triv htriv ≠ bernsteinInfinitesimalChar sign hsign := fun heq ↦ by
    have hval := DFunLike.congr_fun heq ePos
    rw [bernsteinInfinitesimalChar_apply_of_inCentralBlock htriv hpt,
      bernsteinInfinitesimalChar_apply_of_app_eq_zero hsign hps] at hval
    exact one_ne_zero hval
  exact ⟨ePos, eNeg, triv, sign, htriv, hsign, hsum, hpp, hmm, hpm, hpt, hps, hms, hmt, hchar_ne,
    hom_eq_zero_of_natEnd_id_zero ((inCentralBlock_iff ePos triv).mp hpt) hps,
    hom_eq_zero_of_natEnd_zero_id hps ((inCentralBlock_iff ePos triv).mp hpt)⟩

/-- **standard Lean axioms `[Nontrivial]` positive and negative witnesses for
`InCentralBlock`**: on
`Rep.Smooth ℚ (Multiplicative (ZMod 2))`, the central idempotent `ePos` contains the nontrivial
trivial representation (`InCentralBlock ePos triv`) and excludes the nontrivial sign
representation (`¬ InCentralBlock ePos sign`). -/
theorem exists_inCentralBlock_and_not_inCentralBlock_zmod2 :
    ∃ (e : BernsteinCenter.{0, 0, 0} ℚ (Multiplicative (ZMod 2)))
      (X Y : Rep.Smooth.{0, 0, 0} ℚ (Multiplicative (ZMod 2))),
      Nontrivial X.obj.V ∧ Nontrivial Y.obj.V ∧
        InCentralBlock e X ∧ ¬ InCentralBlock e Y := by
  obtain ⟨ePos, _, triv, sign, htriv, hsign, _, _, _, _, hpt, hps, _, _, _, _, _⟩ :=
    exists_bernsteinCenter_block_separation_zmod2
  refine ⟨ePos, triv, sign, htriv.nontrivial, hsign.nontrivial, hpt, fun h ↦ ?_⟩
  have h1 : bernsteinInfinitesimalChar sign hsign ePos = 1 :=
    bernsteinInfinitesimalChar_apply_of_inCentralBlock hsign h
  have h0 : bernsteinInfinitesimalChar sign hsign ePos = 0 :=
    bernsteinInfinitesimalChar_apply_of_app_eq_zero hsign hps
  exact one_ne_zero (h1.symm.trans h0)

end ZMod2Witness

end Rep.Smooth

namespace MulAction

section PermFin2Witness

/-- **standard Lean axioms `[Nontrivial]` orbit-separation witness**: under the
coordinate-permutation action
of `Equiv.Perm (Fin 2)` on `Fin 2 → ℚ` and on `MvPolynomial (Fin 2) ℚ`, the points `![0, 1]` and
`![1, 0]` lie in the same orbit (so every symmetric polynomial agrees on them), whereas `![0, 2]`
does not lie in the orbit of `![0, 1]` and is separated by the invariant polynomial `X 0 + X 1`. -/
theorem exists_invariant_orbit_separation_perm_fin2 :
    let _ : MulAction (Equiv.Perm (Fin 2)) (Fin 2 → ℚ) :=
      { smul σ x := fun i ↦ x (σ⁻¹ i), one_smul _ := rfl, mul_smul _ _ _ := rfl }
    let _ : MulSemiringAction (Equiv.Perm (Fin 2)) (MvPolynomial (Fin 2) ℚ) :=
      { smul σ p := MvPolynomial.rename σ p
        one_smul p := DFunLike.congr_fun MvPolynomial.rename_id p
        mul_smul σ τ p := by
          change MvPolynomial.rename (σ * τ) p = MvPolynomial.rename σ (MvPolynomial.rename τ p)
          rw [MvPolynomial.rename_rename]; rfl
        smul_zero _ := map_zero _, smul_add _ _ _ := map_add _ _ _
        smul_one _ := map_one _, smul_mul _ _ _ := map_mul _ _ _ }
    (∀ p : MvPolynomial (Fin 2) ℚ,
      (∀ σ : Equiv.Perm (Fin 2), σ • p = p) →
        MvPolynomial.aeval (![(0 : ℚ), 1]) p = MvPolynomial.aeval (![(1 : ℚ), 0]) p) ∧
    (∃ p : MvPolynomial (Fin 2) ℚ,
      (∀ σ : Equiv.Perm (Fin 2), σ • p = p) ∧
        MvPolynomial.aeval (![(0 : ℚ), 1]) p ≠ MvPolynomial.aeval (![(0 : ℚ), 2]) p) ∧
    (![(1 : ℚ), 0] ∈ MulAction.orbit (Equiv.Perm (Fin 2)) ![(0 : ℚ), 1]) ∧
    (![(0 : ℚ), 2] ∉ MulAction.orbit (Equiv.Perm (Fin 2)) ![(0 : ℚ), 1]) := by
  intro _ _
  have hsep : ∀ y z : Fin 2 → ℚ, y ≠ z →
      ∃ p : MvPolynomial (Fin 2) ℚ, MvPolynomial.aeval y p ≠ MvPolynomial.aeval z p := by
    intro y z hne
    have hex : ∃ i : Fin 2, y i ≠ z i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact ⟨MvPolynomial.X i, by simpa only [MvPolynomial.aeval_X] using hi⟩
  have hequiv : ∀ (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → ℚ) (p : MvPolynomial (Fin 2) ℚ),
      MvPolynomial.aeval (σ • x) p = MvPolynomial.aeval x (σ⁻¹ • p) := fun σ x p ↦ by
    change MvPolynomial.aeval (fun i ↦ x (σ⁻¹ i)) p =
      MvPolynomial.aeval x (MvPolynomial.rename (⇑(σ⁻¹ : Equiv.Perm (Fin 2))) p)
    rw [MvPolynomial.aeval_rename]; rfl
  have horb1 : ![(1 : ℚ), 0] ∈ MulAction.orbit (Equiv.Perm (Fin 2)) ![(0 : ℚ), 1] :=
    ⟨Equiv.swap (0 : Fin 2) 1, funext fun i ↦ by fin_cases i <;> rfl⟩
  have hsymm : ∀ σ : Equiv.Perm (Fin 2),
      σ • (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.X 0 + MvPolynomial.X 1 := fun σ ↦ by
    change MvPolynomial.rename σ (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) = _
    rw [map_add, MvPolynomial.rename_X, MvPolynomial.rename_X]
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    generalize σ 0 = a at hne ⊢; generalize σ 1 = b at hne ⊢
    fin_cases a <;> fin_cases b
    · exact (hne rfl).elim
    · rfl
    · exact add_comm _ _
    · exact (hne rfl).elim
  have hval_ne :
      MvPolynomial.aeval (![(0 : ℚ), 1])
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ≠
        MvPolynomial.aeval (![(0 : ℚ), 2])
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) := by
    simp only [map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hnotorb : ![(0 : ℚ), 2] ∉ MulAction.orbit (Equiv.Perm (Fin 2)) ![(0 : ℚ), 1] := fun hmem ↦
    hval_ne ((mem_orbit_iff_forall_invariant_eval_eq (W := Equiv.Perm (Fin 2))
      (fun x ↦ MvPolynomial.aeval x) hsep hequiv _ _).mp hmem _ hsymm)
  exact ⟨(mem_orbit_iff_forall_invariant_eval_eq (W := Equiv.Perm (Fin 2))
      (fun x ↦ MvPolynomial.aeval x) hsep hequiv _ _).mp horb1,
    ⟨MvPolynomial.X 0 + MvPolynomial.X 1, hsymm, hval_ne⟩, horb1, hnotorb⟩

end PermFin2Witness

end MulAction

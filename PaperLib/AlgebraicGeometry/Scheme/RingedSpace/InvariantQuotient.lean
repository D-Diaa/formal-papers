module

public import PaperLib.Topology.Constructions.Quotient.OrbitSeparation
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Mathlib.Topology.LocallyClosed
public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace

import Mathlib.AlgebraicGeometry.Spec
import Mathlib.RingTheory.Int.Basic
import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Equivariant Locally Ringed Spaces, Invariant Quotients, and Subspace Universality

Group actions by automorphisms (`σ : L →* CategoryTheory.Aut X`) on locally ringed spaces,
invariant morphisms and invariant section subrings, categorical/invariant/geometric/good quotients
in `AlgebraicGeometry.LocallyRingedSpace`, open-subset restriction of geometric quotients,
topological subspace saturation and local-section universality for invariant subsets, and concrete
`[Nontrivial]` positive and negative witnesses.

## Main definitions

* `PaperLib.AlgebraicGeometry.LocallyRingedSpace.autHomeomorph`, `mulActionOfAut`,
  `IsInvariantHom`, `invariantSectionPullback`, `invariantSectionSubring`.
* `PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsLRSCategoricalQuotient`,
  `categoricalQuotientIso`, `IsLRSInvariantQuotient`,
  `IsLRSInvariantQuotient.descOfFactorsThrough`.
* `PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsLRSGeometricQuotient`,
  `restrictAutToPreimage`, `restrictToPreimage`, `IsLRSGoodQuotient`,
  `IsLRSGoodQuotient.descOfT1Space`, `goodQuotientIso`.

## Main results

* `PaperLib.AlgebraicGeometry.LocallyRingedSpace.continuousConstSMulOfAut`,
  `IsLRSInvariantQuotient.existsUnique_comp_eq`, `IsLRSInvariantQuotient.restrictOpens`,
  `IsLRSGeometricQuotient.isLRSCategoricalQuotient`, `IsLRSGeometricQuotient.restrictOpens`.
* `PaperLib.MulAction.IsGeometricQuotient.isClosed_image_iff`, `isOpen_image_iff`,
  `isLocallyClosed_image_of_isOpenMap`, `isQuotientMap_restrict_image_of_isOpenMap`,
  `mem_of_section_mem_image`, `descend_on_section_eq`,
  `PaperLib.AlgebraicGeometry.LocallyRingedSpace.isLRSGeometricQuotient_of_localSections`.
* `PaperLib.AlgebraicGeometry.LocallyRingedSpace.exists_nontrivial_isInvariantHom`,
  `exists_nontrivial_not_isInvariantHom`, `exists_nontrivial_isLRSGeometricQuotient`,
  `exists_nontrivial_not_isLRSGeometricQuotient`, `exists_nontrivial_isLRSCategoricalQuotient`,
  `exists_nontrivial_not_isLRSCategoricalQuotient`.

## References

* D. Luna, *Slices étales*, Mémoires de la Société Mathématique de France 33 (1973), 81–105,
  doi:10.24033/msmf.110.
* R. Hartshorne, *Algebraic Geometry*, Springer, 1977, doi:10.1007/978-1-4757-3849-0.
* G.-M. Greuel and G. Pfister, *Geometric Quotients of Unipotent Group Actions*,
  Proc. London Math. Soc. (3) 67 (1993), 75–105, doi:10.1112/plms/s3-67.1.75.
* D. Mumford, J. Fogarty, and F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Springer, 1994,
  doi:10.1007/978-3-642-57916-5.
* D. Rydh, *Existence and properties of geometric quotients*, J. Algebraic Geom. 22 (2013),
  629–669, doi:10.1090/s1056-3911-2013-00615-3.
-/

public section

open CategoryTheory Opposite TopologicalSpace Topology

namespace PaperLib

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace LocallyRingedSpace

universe u

/-! ### Group Actions by Automorphisms on Locally Ringed Spaces -/

section AutAction

variable {L : Type*} [Group L] {X : LocallyRingedSpace.{u}}

/-- The homeomorphism of `X` induced by `g : L` under `σ : L →* Aut X`. -/
@[expose] def autHomeomorph (σ : L →* Aut X) (g : L) : X ≃ₜ X :=
  TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso (σ g).asIso)

/-- Explicit definitional formula for
`PaperLib.AlgebraicGeometry.LocallyRingedSpace.autHomeomorph`. -/
theorem autHomeomorph_def (σ : L →* Aut X) (g : L) :
    autHomeomorph σ g = TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso (σ g).asIso) :=
  rfl

/-- Applying `autHomeomorph σ g` to `x : X` gives `(σ g).asIso.hom.base x`. -/
@[simp, grind =]
theorem autHomeomorph_apply (σ : L →* Aut X) (g : L) (x : X) :
    autHomeomorph σ g x = (σ g).asIso.hom.base x := rfl

/-- Applying `(autHomeomorph σ g).symm` to `x : X` gives `(σ g).asIso.inv.base x`. -/
@[simp, grind =]
theorem autHomeomorph_symm_apply (σ : L →* Aut X) (g : L) (x : X) :
    (autHomeomorph σ g).symm x = (σ g).asIso.inv.base x := rfl

/-- `autHomeomorph σ 1` is `Homeomorph.refl X`. -/
@[simp]
theorem autHomeomorph_one (σ : L →* Aut X) : autHomeomorph σ 1 = Homeomorph.refl X := by
  ext x; change (σ 1).asIso.hom.base x = x; rw [map_one]; rfl

/-- `autHomeomorph σ (g * h)` composes `autHomeomorph σ g` and `autHomeomorph σ h`. -/
theorem autHomeomorph_mul (σ : L →* Aut X) (g h : L) (x : X) :
    autHomeomorph σ (g * h) x = autHomeomorph σ g (autHomeomorph σ h x) := by
  change (σ (g * h)).asIso.hom.base x = (σ g).asIso.hom.base ((σ h).asIso.hom.base x)
  rw [map_mul, Aut.mul_asIso]; rfl

/-- `autHomeomorph σ g⁻¹` is `(autHomeomorph σ g).symm`. -/
@[simp]
theorem autHomeomorph_inv (σ : L →* Aut X) (g : L) :
    autHomeomorph σ g⁻¹ = (autHomeomorph σ g).symm := by
  ext x; change (σ g⁻¹).asIso.hom.base x = (σ g).asIso.inv.base x; rw [map_inv, Aut.inv_asIso]; rfl

/-- The point-level `MulAction L X` induced by `σ : L →* Aut X`. -/
@[expose, instance_reducible]
def mulActionOfAut (σ : L →* Aut X) : MulAction L X where
  smul g x := (σ g).asIso.hom.base x
  one_smul x := by change (σ 1).asIso.hom.base x = x; rw [map_one]; rfl
  mul_smul g h x := autHomeomorph_mul σ g h x

/-- Scalar multiplication under `mulActionOfAut σ` evaluates as `(σ g).asIso.hom.base x`. -/
theorem smul_mulActionOfAut (σ : L →* Aut X) (g : L) (x : X) :
    @HSMul.hSMul L X X (@instHSMul L X (mulActionOfAut σ).toSMul) g x =
      (σ g).asIso.hom.base x := rfl

/-- Scalar multiplication by any fixed `g : L` under `mulActionOfAut σ` is continuous. -/
theorem continuousConstSMulOfAut (σ : L →* Aut X) :
    @ContinuousConstSMul L X _ (mulActionOfAut σ).toSMul :=
  @ContinuousConstSMul.mk L X _ (mulActionOfAut σ).toSMul fun g ↦ (autHomeomorph σ g).continuous

/-- A morphism `f : X ⟶ Y` is `L`-invariant for `σ : L →* Aut X` if `(σ g).asIso.hom ≫ f = f`
for every `g : L`. -/
@[expose] def IsInvariantHom (σ : L →* Aut X) {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) : Prop :=
  ∀ g : L, (σ g).asIso.hom ≫ f = f

/-- Explicit equational unfolding of
`PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsInvariantHom`. -/
theorem isInvariantHom_def (σ : L →* Aut X) {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) :
    IsInvariantHom σ f = ∀ g : L, (σ g).asIso.hom ≫ f = f := rfl

/-- Defining equivalence for `PaperLib.AlgebraicGeometry.LocallyRingedSpace.IsInvariantHom`. -/
theorem isInvariantHom_iff {σ : L →* Aut X} {Y : LocallyRingedSpace.{u}} {f : X ⟶ Y} :
    IsInvariantHom σ f ↔ ∀ g : L, (σ g).asIso.hom ≫ f = f := Iff.rfl

/-- Postcomposing an `L`-invariant morphism `f : X ⟶ Y` with `h : Y ⟶ Z` preserves invariance. -/
theorem IsInvariantHom.comp {σ : L →* Aut X} {Y Z : LocallyRingedSpace.{u}} {f : X ⟶ Y}
    (hf : IsInvariantHom σ f) (h : Y ⟶ Z) : IsInvariantHom σ (f ≫ h) :=
  fun g ↦ by rw [← Category.assoc, hf g]

/-- The underlying map of an `L`-invariant morphism is `L`-invariant for `mulActionOfAut σ`. -/
theorem IsInvariantHom.isInvariantMap_base {σ : L →* Aut X} {Y : LocallyRingedSpace.{u}}
    {f : X ⟶ Y} (hf : IsInvariantHom σ f) :
    @PaperLib.MulAction.IsInvariantMap L X Y (mulActionOfAut σ).toSMul f.base :=
  fun g x ↦ ConcreteCategory.congr_hom (congrArg (fun k ↦ k.base) (hf g)) x

/-- Pulling back `p⁻¹(V)` along `(σ g).asIso.hom.base` for `L`-invariant `p` recovers `p⁻¹(V)`. -/
theorem map_aut_preimage_eq {σ : L →* Aut X} {Q : LocallyRingedSpace.{u}} {p : X ⟶ Q}
    (hp : IsInvariantHom σ p) (g : L) (V : Opens Q) :
    (Opens.map (σ g).asIso.hom.base).obj ((Opens.map p.base).obj V) = (Opens.map p.base).obj V := by
  ext x; have hgx : p.base ((σ g).asIso.hom.base x) = p.base x := hp.isInvariantMap_base g x
  change p.base ((σ g).asIso.hom.base x) ∈ V ↔ p.base x ∈ V; rw [hgx]

/-- The ring endomorphism on `𝒪_X(p⁻¹(V))` induced by `σ g` for an `L`-invariant `p : X ⟶ Q`. -/
@[expose] def invariantSectionPullback (σ : L →* Aut X) {Q : LocallyRingedSpace.{u}} (p : X ⟶ Q)
    (hp : IsInvariantHom σ p) (g : L) (V : Opens Q) :
    X.presheaf.obj (op ((Opens.map p.base).obj V)) ⟶
      X.presheaf.obj (op ((Opens.map p.base).obj V)) :=
  (σ g).asIso.hom.c.app (op ((Opens.map p.base).obj V)) ≫
    X.presheaf.map (eqToHom (map_aut_preimage_eq hp g V).symm).op

/-- Explicit formula for `invariantSectionPullback`. -/
theorem invariantSectionPullback_def (σ : L →* Aut X) {Q : LocallyRingedSpace.{u}} (p : X ⟶ Q)
    (hp : IsInvariantHom σ p) (g : L) (V : Opens Q) :
    invariantSectionPullback σ p hp g V =
      (σ g).asIso.hom.c.app (op ((Opens.map p.base).obj V)) ≫
        X.presheaf.map (eqToHom (map_aut_preimage_eq hp g V).symm).op := rfl

private theorem congr_lrs_c_app {X₁ X₂ : LocallyRingedSpace.{u}} {f₁ f₂ : X₁ ⟶ X₂}
    (h : f₁ = f₂) (U : Opens X₂) :
    f₁.c.app (op U) = f₂.c.app (op U) ≫
      X₁.presheaf.map (eqToHom (congrArg (fun k : X₁ ⟶ X₂ ↦ (Opens.map k.base).obj U) h)).op := by
  subst h; simp

/-- Pullback of sections along `p.c.app (op V)` is fixed by `invariantSectionPullback`. -/
theorem c_app_comp_invariantSectionPullback {σ : L →* Aut X} {Q : LocallyRingedSpace.{u}}
    (p : X ⟶ Q) (hp : IsInvariantHom σ p) (g : L) (V : Opens Q) :
    p.c.app (op V) ≫ invariantSectionPullback σ p hp g V = p.c.app (op V) := by
  have hc := congr_lrs_c_app (hp g).symm V
  rw [LocallyRingedSpace.comp_c_app] at hc; dsimp only [unop_op] at hc
  rw [invariantSectionPullback_def, ← Category.assoc]; exact hc.symm

/-- Naturality of `invariantSectionPullback` with respect to restriction along `V ≤ W`. -/
theorem map_comp_invariantSectionPullback {σ : L →* Aut X} {Q : LocallyRingedSpace.{u}}
    (p : X ⟶ Q) (hp : IsInvariantHom σ p) (g : L) {V W : Opens Q} (hVW : V ≤ W) :
    X.presheaf.map ((Opens.map p.base).map (homOfLE hVW)).op ≫
        invariantSectionPullback σ p hp g V =
      invariantSectionPullback σ p hp g W ≫
        X.presheaf.map ((Opens.map p.base).map (homOfLE hVW)).op := by
  rw [invariantSectionPullback_def, invariantSectionPullback_def, ← Category.assoc]
  have hnat := (σ g).asIso.hom.c.naturality ((Opens.map p.base).map (homOfLE hVW)).op
  dsimp only [Functor.comp_obj, Functor.op_obj, Functor.comp_map, Functor.op_map,
    TopCat.Presheaf.pushforward_obj_obj, TopCat.Presheaf.pushforward_obj_map] at hnat
  rw [hnat, Category.assoc, Category.assoc, ← X.presheaf.map_comp, ← X.presheaf.map_comp]; congr 1

/-- The subring of `L`-invariant sections in `𝒪_X(p⁻¹(V))` for an `L`-invariant `p : X ⟶ Q`. -/
@[expose] def invariantSectionSubring (σ : L →* Aut X) {Q : LocallyRingedSpace.{u}} (p : X ⟶ Q)
    (hp : IsInvariantHom σ p) (V : Opens Q) :
    Subring (X.presheaf.obj (op ((Opens.map p.base).obj V))) where
  carrier := {s | ∀ g : L, invariantSectionPullback σ p hp g V s = s}
  mul_mem' {a b} ha hb g := by rw [map_mul, ha g, hb g]
  one_mem' g := by rw [map_one]
  add_mem' {a b} ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := by rw [map_zero]
  neg_mem' {a} ha g := by rw [map_neg, ha g]

/-- Membership criterion for `invariantSectionSubring`. -/
theorem mem_invariantSectionSubring_iff {σ : L →* Aut X} {Q : LocallyRingedSpace.{u}} (p : X ⟶ Q)
    (hp : IsInvariantHom σ p) (V : Opens Q)
    {s : X.presheaf.obj (op ((Opens.map p.base).obj V))} :
    s ∈ invariantSectionSubring σ p hp V ↔ ∀ g : L, invariantSectionPullback σ p hp g V s = s :=
  Iff.rfl

/-- Every section pulled back along `p.c.app (op V)` lies in `invariantSectionSubring`. -/
theorem c_app_mem_invariantSectionSubring {σ : L →* Aut X} {Q : LocallyRingedSpace.{u}}
    (p : X ⟶ Q) (hp : IsInvariantHom σ p) (V : Opens Q) (t : Q.presheaf.obj (op V)) :
    p.c.app (op V) t ∈ invariantSectionSubring σ p hp V :=
  fun g ↦ ConcreteCategory.congr_hom (c_app_comp_invariantSectionPullback p hp g V) t

/-- Restricting an `L`-invariant section along `V ≤ W` preserves `L`-invariance. -/
theorem map_mem_invariantSectionSubring {σ : L →* Aut X} {Q : LocallyRingedSpace.{u}}
    (p : X ⟶ Q) (hp : IsInvariantHom σ p) {V W : Opens Q} (hVW : V ≤ W)
    {s : X.presheaf.obj (op ((Opens.map p.base).obj W))}
    (hs : s ∈ invariantSectionSubring σ p hp W) :
    X.presheaf.map ((Opens.map p.base).map (homOfLE hVW)).op s ∈
      invariantSectionSubring σ p hp V := fun g ↦ by
  have h := ConcreteCategory.congr_hom (map_comp_invariantSectionPullback p hp g hVW) s
  simpa only [ConcreteCategory.comp_apply, hs g] using h

/-- For an `L`-invariant `f : X ⟶ Y` with `p.base ≫ gBase = f.base`, every section pulled back from
`Y` over `W : Opens Y` restricts to an `L`-invariant section on `p⁻¹(gBase⁻¹(W))`. -/
theorem invariantSection_of_factorsThrough {σ : L →* Aut X} {Q Y : LocallyRingedSpace.{u}}
    {p : X ⟶ Q} (hp : IsInvariantHom σ p) {f : X ⟶ Y} (hf : IsInvariantHom σ f)
    {gBase : Q.toTopCat ⟶ Y.toTopCat} (hg : p.base ≫ gBase = f.base)
    (W : Opens Y) (s : Y.presheaf.obj (op W)) :
    let hle : (Opens.map p.base).obj ((Opens.map gBase).obj W) ≤ (Opens.map f.base).obj W := by
      intro x hx; simpa [← hg] using hx
    X.presheaf.map (homOfLE hle).op (f.c.app (op W) s) ∈
      invariantSectionSubring σ p hp ((Opens.map gBase).obj W) := by
  intro hle g
  have hnat_c := (σ g).asIso.hom.c.naturality (homOfLE hle).op
  dsimp only [Functor.comp_obj, Functor.op_obj, Functor.comp_map, Functor.op_map,
    TopCat.Presheaf.pushforward_obj_obj, TopCat.Presheaf.pushforward_obj_map] at hnat_c
  have hcf := (c_app_comp_invariantSectionPullback f hf g W).symm
  rw [invariantSectionPullback_def, ← Category.assoc] at hcf
  have hstep : (f.c.app (op W) ≫ X.presheaf.map (homOfLE hle).op) ≫
      invariantSectionPullback σ p hp g ((Opens.map gBase).obj W) =
      f.c.app (op W) ≫ X.presheaf.map (homOfLE hle).op := by
    rw [invariantSectionPullback_def, Category.assoc, ← Category.assoc (X.presheaf.map _), hnat_c,
      Category.assoc]
    dsimp only [Quiver.Hom.unop_op]
    have hmerge : X.presheaf.map ((Opens.map (σ g).asIso.hom.base).map (homOfLE hle)).op ≫
        X.presheaf.map (eqToHom (map_aut_preimage_eq hp g ((Opens.map gBase).obj W)).symm).op =
        X.presheaf.map (eqToHom (map_aut_preimage_eq hf g W).symm).op ≫
          X.presheaf.map (homOfLE hle).op := by
      rw [← X.presheaf.map_comp, ← X.presheaf.map_comp]; congr 1
    rw [hmerge, ← Category.assoc ((σ g).asIso.hom.c.app _), ← Category.assoc (f.c.app _),
      ← Category.assoc (f.c.app _), ← hcf]
  exact ConcreteCategory.congr_hom hstep s

end AutAction

/-! ### Categorical, Invariant, Geometric, and Good Quotients of Locally Ringed Spaces -/

section Quotients

variable {L : Type*} [Group L] {X : LocallyRingedSpace.{u}}

/-- A morphism `p : X ⟶ Q` is a categorical quotient for `σ : L →* Aut X` if `p` is `L`-invariant
and every `L`-invariant morphism `f : X ⟶ Y` factors uniquely through `p`. -/
@[expose] def IsLRSCategoricalQuotient (σ : L →* Aut X) {Q : LocallyRingedSpace.{u}}
    (p : X ⟶ Q) : Prop :=
  IsInvariantHom σ p ∧
    ∀ ⦃Y : LocallyRingedSpace.{u}⦄ (f : X ⟶ Y), IsInvariantHom σ f → ∃! g : Q ⟶ Y, p ≫ g = f

/-- Explicit equational unfolding of `IsLRSCategoricalQuotient`. -/
theorem isLRSCategoricalQuotient_def (σ : L →* Aut X) {Q : LocallyRingedSpace.{u}} (p : X ⟶ Q) :
    IsLRSCategoricalQuotient σ p = (IsInvariantHom σ p ∧
      ∀ ⦃Y : LocallyRingedSpace.{u}⦄ (f : X ⟶ Y), IsInvariantHom σ f →
        ∃! g : Q ⟶ Y, p ≫ g = f) := rfl

/-- Defining equivalence for `IsLRSCategoricalQuotient`. -/
theorem isLRSCategoricalQuotient_iff {σ : L →* Aut X} {Q : LocallyRingedSpace.{u}} {p : X ⟶ Q} :
    IsLRSCategoricalQuotient σ p ↔ IsInvariantHom σ p ∧
      ∀ ⦃Y : LocallyRingedSpace.{u}⦄ (f : X ⟶ Y), IsInvariantHom σ f →
        ∃! g : Q ⟶ Y, p ≫ g = f := Iff.rfl

/-- Every categorical quotient in `LocallyRingedSpace` is `L`-invariant. -/
theorem IsLRSCategoricalQuotient.isInvariantHom {σ : L →* Aut X} {Q : LocallyRingedSpace.{u}}
    {p : X ⟶ Q} (hp : IsLRSCategoricalQuotient σ p) : IsInvariantHom σ p := hp.1

/-- Unique factorization of an `L`-invariant morphism through a categorical quotient. -/
theorem IsLRSCategoricalQuotient.existsUnique_comp_eq {σ : L →* Aut X}
    {Q Y : LocallyRingedSpace.{u}} {p : X ⟶ Q} (hp : IsLRSCategoricalQuotient σ p)
    {f : X ⟶ Y} (hf : IsInvariantHom σ f) : ∃! g : Q ⟶ Y, p ≫ g = f := hp.2 f hf

/-- The unique descended morphism `Q ⟶ Y` associated to an `L`-invariant `f : X ⟶ Y`. -/
noncomputable def IsLRSCategoricalQuotient.desc {σ : L →* Aut X}
    {Q Y : LocallyRingedSpace.{u}} {p : X ⟶ Q} (hp : IsLRSCategoricalQuotient σ p)
    (f : X ⟶ Y) (hf : IsInvariantHom σ f) : Q ⟶ Y := (hp.existsUnique_comp_eq hf).choose

/-- Composing `p` with `hp.desc f hf` recovers `f`. -/
@[reassoc (attr := simp)]
theorem IsLRSCategoricalQuotient.comp_desc {σ : L →* Aut X} {Q Y : LocallyRingedSpace.{u}}
    {p : X ⟶ Q} (hp : IsLRSCategoricalQuotient σ p) (f : X ⟶ Y) (hf : IsInvariantHom σ f) :
    p ≫ hp.desc f hf = f := (hp.existsUnique_comp_eq hf).choose_spec.1

/-- Uniqueness of the descended morphism `hp.desc f hf`. -/
theorem IsLRSCategoricalQuotient.eq_desc {σ : L →* Aut X} {Q Y : LocallyRingedSpace.{u}}
    {p : X ⟶ Q} (hp : IsLRSCategoricalQuotient σ p) {f : X ⟶ Y} (hf : IsInvariantHom σ f)
    {g : Q ⟶ Y} (hg : p ≫ g = f) : g = hp.desc f hf :=
  (hp.existsUnique_comp_eq hf).choose_spec.2 g hg

/-- Descending `p ≫ g` recovers `g`. -/
@[simp]
theorem IsLRSCategoricalQuotient.desc_comp {σ : L →* Aut X} {Q Y : LocallyRingedSpace.{u}}
    {p : X ⟶ Q} (hp : IsLRSCategoricalQuotient σ p) (g : Q ⟶ Y) :
    hp.desc (p ≫ g) (hp.isInvariantHom.comp g) = g :=
  (hp.eq_desc (hp.isInvariantHom.comp g) rfl).symm

/-- Canonical equivalence `{f : X ⟶ Y // IsInvariantHom σ f} ≃ (Q ⟶ Y)`. -/
@[expose] noncomputable def IsLRSCategoricalQuotient.homEquiv {σ : L →* Aut X}
    {Q : LocallyRingedSpace.{u}} {p : X ⟶ Q} (hp : IsLRSCategoricalQuotient σ p)
    (Y : LocallyRingedSpace.{u}) : {f : X ⟶ Y // IsInvariantHom σ f} ≃ (Q ⟶ Y) where
  toFun f := hp.desc f.1 f.2
  invFun g := ⟨p ≫ g, hp.isInvariantHom.comp g⟩
  left_inv f := Subtype.ext (hp.comp_desc f.1 f.2)
  right_inv g := hp.desc_comp g

/-- Forward evaluation of `IsLRSCategoricalQuotient.homEquiv`. -/
@[simp]
theorem IsLRSCategoricalQuotient.homEquiv_apply {σ : L →* Aut X} {Q Y : LocallyRingedSpace.{u}}
    {p : X ⟶ Q} (hp : IsLRSCategoricalQuotient σ p) (f : {f : X ⟶ Y // IsInvariantHom σ f}) :
    hp.homEquiv Y f = hp.desc f.1 f.2 := rfl

/-- Inverse evaluation of `IsLRSCategoricalQuotient.homEquiv`. -/
@[simp]
theorem IsLRSCategoricalQuotient.homEquiv_symm_apply {σ : L →* Aut X}
    {Q Y : LocallyRingedSpace.{u}} {p : X ⟶ Q} (hp : IsLRSCategoricalQuotient σ p) (g : Q ⟶ Y) :
    (hp.homEquiv Y).symm g = ⟨p ≫ g, hp.isInvariantHom.comp g⟩ := rfl

/-- Canonical isomorphism `Q₁ ≅ Q₂` between any two categorical quotients for `σ : L →* Aut X`. -/
noncomputable def categoricalQuotientIso {σ : L →* Aut X} {Q₁ Q₂ : LocallyRingedSpace.{u}}
    {p₁ : X ⟶ Q₁} {p₂ : X ⟶ Q₂} (h₁ : IsLRSCategoricalQuotient σ p₁)
    (h₂ : IsLRSCategoricalQuotient σ p₂) : Q₁ ≅ Q₂ where
  hom := h₁.desc p₂ h₂.isInvariantHom
  inv := h₂.desc p₁ h₁.isInvariantHom
  hom_inv_id := (h₁.eq_desc h₁.isInvariantHom
    (by rw [← Category.assoc, h₁.comp_desc, h₂.comp_desc])).trans
    (h₁.eq_desc h₁.isInvariantHom (Category.comp_id p₁)).symm
  inv_hom_id := (h₂.eq_desc h₂.isInvariantHom
    (by rw [← Category.assoc, h₂.comp_desc, h₁.comp_desc])).trans
    (h₂.eq_desc h₂.isInvariantHom (Category.comp_id p₂)).symm

/-- `categoricalQuotientIso` intertwines `p₁` with `p₂`. -/
@[reassoc (attr := simp)]
theorem comp_categoricalQuotientIso_hom {σ : L →* Aut X} {Q₁ Q₂ : LocallyRingedSpace.{u}}
    {p₁ : X ⟶ Q₁} {p₂ : X ⟶ Q₂} (h₁ : IsLRSCategoricalQuotient σ p₁)
    (h₂ : IsLRSCategoricalQuotient σ p₂) : p₁ ≫ (categoricalQuotientIso h₁ h₂).hom = p₂ :=
  h₁.comp_desc p₂ h₂.isInvariantHom

/-- The inverse of `categoricalQuotientIso` intertwines `p₂` with `p₁`. -/
@[reassoc (attr := simp)]
theorem comp_categoricalQuotientIso_inv {σ : L →* Aut X} {Q₁ Q₂ : LocallyRingedSpace.{u}}
    {p₁ : X ⟶ Q₁} {p₂ : X ⟶ Q₂} (h₁ : IsLRSCategoricalQuotient σ p₁)
    (h₂ : IsLRSCategoricalQuotient σ p₂) : p₂ ≫ (categoricalQuotientIso h₁ h₂).inv = p₁ :=
  h₂.comp_desc p₁ h₁.isInvariantHom

/-- Any two categorical quotients are related by a unique compatible isomorphism `Q₁ ≅ Q₂`. -/
theorem existsUnique_categoricalQuotientIso {σ : L →* Aut X} {Q₁ Q₂ : LocallyRingedSpace.{u}}
    {p₁ : X ⟶ Q₁} {p₂ : X ⟶ Q₂} (h₁ : IsLRSCategoricalQuotient σ p₁)
    (h₂ : IsLRSCategoricalQuotient σ p₂) : ∃! e : Q₁ ≅ Q₂, p₁ ≫ e.hom = p₂ :=
  ⟨categoricalQuotientIso h₁ h₂, comp_categoricalQuotientIso_hom h₁ h₂,
    fun _ he ↦ by ext : 1; exact h₁.eq_desc h₂.isInvariantHom he⟩

/-- A morphism `p : X ⟶ Q` is an *invariant quotient* for `σ : L →* Aut X` if `p` is `L`-invariant,
`p.base` is a topological quotient map, and for every `V : Opens Q`, `p.c.app (op V)` is injective
with range `invariantSectionSubring σ p hp V`. -/
@[expose] def IsLRSInvariantQuotient (σ : L →* Aut X) {Q : LocallyRingedSpace.{u}}
    (p : X ⟶ Q) : Prop :=
  ∃ hp : IsInvariantHom σ p,
    Topology.IsQuotientMap p.base ∧
      ∀ V : Opens Q, Function.Injective (p.c.app (op V)) ∧
        ∀ s : X.presheaf.obj (op ((Opens.map p.base).obj V)),
          s ∈ invariantSectionSubring σ p hp V → ∃ t : Q.presheaf.obj (op V), p.c.app (op V) t = s

/-- Explicit equational unfolding of `IsLRSInvariantQuotient`. -/
theorem isLRSInvariantQuotient_def (σ : L →* Aut X) {Q : LocallyRingedSpace.{u}} (p : X ⟶ Q) :
    IsLRSInvariantQuotient σ p = ∃ hp : IsInvariantHom σ p, Topology.IsQuotientMap p.base ∧
      ∀ V : Opens Q, Function.Injective (p.c.app (op V)) ∧
        ∀ s : X.presheaf.obj (op ((Opens.map p.base).obj V)),
          s ∈ invariantSectionSubring σ p hp V →
            ∃ t : Q.presheaf.obj (op V), p.c.app (op V) t = s := rfl

/-- Defining equivalence for `IsLRSInvariantQuotient`. -/
theorem isLRSInvariantQuotient_iff {σ : L →* Aut X} {Q : LocallyRingedSpace.{u}} {p : X ⟶ Q} :
    IsLRSInvariantQuotient σ p ↔ ∃ hp : IsInvariantHom σ p, Topology.IsQuotientMap p.base ∧
      ∀ V : Opens Q, Function.Injective (p.c.app (op V)) ∧
        ∀ s : X.presheaf.obj (op ((Opens.map p.base).obj V)),
          s ∈ invariantSectionSubring σ p hp V →
            ∃ t : Q.presheaf.obj (op V), p.c.app (op V) t = s := Iff.rfl

section InvariantQuotientDescent

variable {σ : L →* Aut X} {Q : LocallyRingedSpace.{u}} {p : X ⟶ Q}

/-- Every invariant quotient `p : X ⟶ Q` is `L`-invariant. -/
theorem IsLRSInvariantQuotient.isInvariantHom (hp : IsLRSInvariantQuotient σ p) :
    IsInvariantHom σ p := hp.1

/-- Every invariant quotient `p : X ⟶ Q` has a topological quotient map as its underlying map. -/
theorem IsLRSInvariantQuotient.isQuotientMap (hp : IsLRSInvariantQuotient σ p) :
    Topology.IsQuotientMap p.base := hp.2.1

/-- For an invariant quotient `p : X ⟶ Q` and `V : Opens Q`, `p.c.app (op V)` is injective. -/
theorem IsLRSInvariantQuotient.injective_c_app (hp : IsLRSInvariantQuotient σ p) (V : Opens Q) :
    Function.Injective (p.c.app (op V)) := (hp.2.2 V).1

/-- For an invariant quotient `p : X ⟶ Q` and `V : Opens Q`, every `L`-invariant section over
`p⁻¹(V)` lies in the image of `p.c.app (op V)`. -/
theorem IsLRSInvariantQuotient.exists_c_app_eq (hp : IsLRSInvariantQuotient σ p) (V : Opens Q)
    {s : X.presheaf.obj (op ((Opens.map p.base).obj V))}
    (hs : s ∈ invariantSectionSubring σ p hp.isInvariantHom V) :
    ∃ t : Q.presheaf.obj (op V), p.c.app (op V) t = s := (hp.2.2 V).2 s hs

/-- Image characterization of `p.c.app (op V)` for an invariant quotient `p : X ⟶ Q`. -/
theorem IsLRSInvariantQuotient.exists_c_app_eq_iff (hp : IsLRSInvariantQuotient σ p) (V : Opens Q)
    (s : X.presheaf.obj (op ((Opens.map p.base).obj V))) :
    (∃ t : Q.presheaf.obj (op V), p.c.app (op V) t = s) ↔
      s ∈ invariantSectionSubring σ p hp.isInvariantHom V :=
  ⟨fun ⟨t, ht⟩ ↦ ht ▸ c_app_mem_invariantSectionSubring p hp.isInvariantHom V t,
    hp.exists_c_app_eq V⟩

/-- For an invariant quotient `p : X ⟶ Q` and `V : (Opens Q)ᵒᵖ`, `p.c.app V` is a monomorphism. -/
theorem IsLRSInvariantQuotient.mono_c_app (hp : IsLRSInvariantQuotient σ p) (V : (Opens Q)ᵒᵖ) :
    Mono (p.c.app V) :=
  ⟨fun {_} _ _ h ↦ by ext r; exact hp.injective_c_app V.unop (ConcreteCategory.congr_hom h r)⟩

/-- Every invariant quotient `p : X ⟶ Q` is an epimorphism in `LocallyRingedSpace`. -/
theorem IsLRSInvariantQuotient.epi (hp : IsLRSInvariantQuotient σ p) : Epi p :=
  LocallyRingedSpace.epi_of_base_surjective_of_c_app_mono p
    hp.isQuotientMap.surjective hp.mono_c_app

/-- The ring equivalence `𝒪_Q(V) ≃+* 𝒪_X(p⁻¹(V))^L` induced by an invariant quotient `p`. -/
@[expose] noncomputable def IsLRSInvariantQuotient.sectionRingEquiv
    (hp : IsLRSInvariantQuotient σ p) (V : Opens Q) :
    Q.presheaf.obj (op V) ≃+* invariantSectionSubring σ p hp.isInvariantHom V :=
  RingEquiv.ofBijective
    ((p.c.app (op V)).hom.codRestrict (invariantSectionSubring σ p hp.isInvariantHom V)
      (c_app_mem_invariantSectionSubring p hp.isInvariantHom V))
    ⟨fun _ _ hab ↦ hp.injective_c_app V (congrArg Subtype.val hab), fun ⟨s, hs⟩ ↦ by
      obtain ⟨t, ht⟩ := hp.exists_c_app_eq V hs; exact ⟨t, Subtype.ext ht⟩⟩

/-- Forward evaluation of `IsLRSInvariantQuotient.sectionRingEquiv`. -/
@[simp, grind =]
theorem IsLRSInvariantQuotient.coe_sectionRingEquiv (hp : IsLRSInvariantQuotient σ p)
    (V : Opens Q) (t : Q.presheaf.obj (op V)) :
    (hp.sectionRingEquiv V t : X.presheaf.obj (op ((Opens.map p.base).obj V))) =
      p.c.app (op V) t := rfl

/-- Applying `p.c.app (op V)` after `(hp.sectionRingEquiv V).symm` recovers the section. -/
theorem IsLRSInvariantQuotient.c_app_sectionRingEquiv_symm (hp : IsLRSInvariantQuotient σ p)
    (V : Opens Q) (s : invariantSectionSubring σ p hp.isInvariantHom V) :
    p.c.app (op V) ((hp.sectionRingEquiv V).symm s) = s.1 :=
  congrArg Subtype.val ((hp.sectionRingEquiv V).apply_symm_apply s)

private noncomputable def descInvBase (hp : IsLRSInvariantQuotient σ p)
    {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) (hfac : Function.FactorsThrough f.base p.base) :
    Q.toTopCat ⟶ Y.toTopCat := TopCat.ofHom (hp.isQuotientMap.lift f.base.hom hfac)

private theorem comp_descInvBase (hp : IsLRSInvariantQuotient σ p)
    {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) (hfac : Function.FactorsThrough f.base p.base) :
    p.base ≫ descInvBase hp f hfac = f.base := by
  ext x; exact congr($(hp.isQuotientMap.lift_comp f.base.hom hfac) x)

private theorem preimage_descInvBase_le (hp : IsLRSInvariantQuotient σ p)
    {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) (hfac : Function.FactorsThrough f.base p.base)
    (W : Opens Y) :
    (Opens.map p.base).obj ((Opens.map (descInvBase hp f hfac)).obj W) ≤ (Opens.map f.base).obj W :=
  fun _ hx ↦ by simpa [← comp_descInvBase hp f hfac] using hx

private noncomputable def descInvApp (hp : IsLRSInvariantQuotient σ p)
    {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) (hf : IsInvariantHom σ f)
    (hfac : Function.FactorsThrough f.base p.base) (W : (Opens Y)ᵒᵖ) :
    Y.presheaf.obj W ⟶ Q.presheaf.obj (op ((Opens.map (descInvBase hp f hfac)).obj W.unop)) :=
  CommRingCat.ofHom <|
    ((hp.sectionRingEquiv _).symm.toRingHom).comp <|
      (f.c.app W ≫ X.presheaf.map (homOfLE (preimage_descInvBase_le hp f hfac W.unop)).op).hom
        |>.codRestrict _ (invariantSection_of_factorsThrough hp.isInvariantHom hf
          (comp_descInvBase hp f hfac) W.unop)

private theorem descInvApp_comp_p_c_app (hp : IsLRSInvariantQuotient σ p)
    {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) (hf : IsInvariantHom σ f)
    (hfac : Function.FactorsThrough f.base p.base) (W : (Opens Y)ᵒᵖ) :
    descInvApp hp f hf hfac W ≫
        p.c.app (op ((Opens.map (descInvBase hp f hfac)).obj W.unop)) =
      f.c.app W ≫ X.presheaf.map (homOfLE (preimage_descInvBase_le hp f hfac W.unop)).op := by
  ext s
  exact hp.c_app_sectionRingEquiv_symm _
    ⟨_, invariantSection_of_factorsThrough hp.isInvariantHom hf (comp_descInvBase hp f hfac) _ s⟩

private noncomputable def descInvPsh (hp : IsLRSInvariantQuotient σ p)
    {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) (hf : IsInvariantHom σ f)
    (hfac : Function.FactorsThrough f.base p.base) :
    Q.toPresheafedSpace ⟶ Y.toPresheafedSpace where
  base := descInvBase hp f hfac
  c := {
    app := descInvApp hp f hf hfac
    naturality W W' i := by
      have := hp.mono_c_app (op ((Opens.map (descInvBase hp f hfac)).obj W'.unop))
      rw [← cancel_mono (p.c.app (op ((Opens.map (descInvBase hp f hfac)).obj W'.unop))),
        Category.assoc, descInvApp_comp_p_c_app, Category.assoc]
      have hnat_p := p.c.naturality ((Opens.map (descInvBase hp f hfac)).map i.unop).op
      have hnat_f := f.c.naturality i
      dsimp only [Functor.comp_obj, Functor.op_obj, Functor.comp_map, Functor.op_map,
        TopCat.Presheaf.pushforward_obj_obj, TopCat.Presheaf.pushforward_obj_map] at hnat_p hnat_f ⊢
      rw [hnat_p, ← Category.assoc (descInvApp hp f hf hfac W), descInvApp_comp_p_c_app,
        Category.assoc, ← X.presheaf.map_comp, ← Category.assoc, hnat_f, Category.assoc,
        ← X.presheaf.map_comp]; congr 2 }

private theorem comp_descInvPsh (hp : IsLRSInvariantQuotient σ p)
    {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) (hf : IsInvariantHom σ f)
    (hfac : Function.FactorsThrough f.base p.base) :
    p.toHom ≫ descInvPsh hp f hf hfac = f.toHom := by
  refine PresheafedSpace.ext_of_app (comp_descInvBase hp f hfac) fun W ↦ ?_
  rw [PresheafedSpace.comp_c_app]
  change (descInvApp hp f hf hfac (op W) ≫ p.c.app _) ≫ _ = _
  rw [descInvApp_comp_p_c_app]; exact TopCat.Presheaf.comp_map_comp_map_eq_self _ _ _

private theorem isLocalHom_stalkMap_descInvPsh (hp : IsLRSInvariantQuotient σ p)
    {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) (hf : IsInvariantHom σ f)
    (hfac : Function.FactorsThrough f.base p.base) (q : Q) :
    IsLocalHom ((descInvPsh hp f hf hfac).stalkMap q).hom := by
  obtain ⟨x, rfl⟩ := hp.isQuotientMap.surjective q
  have hcomp : IsLocalHom ((p.toHom ≫ descInvPsh hp f hf hfac).stalkMap x).hom := by
    rw [PresheafedSpace.stalkMap.congr_hom _ _ (comp_descInvPsh hp f hf hfac) x,
      CommRingCat.hom_comp]
    have := isLocalHom_of_isIso (eqToHom (comp_descInvPsh hp f hf hfac ▸ rfl :
      Y.presheaf.stalk ((p.toHom ≫ descInvPsh hp f hf hfac).base x) = Y.presheaf.stalk (f.base x)))
    exact CommRingCat.isLocalHom_comp _ _
  rw [PresheafedSpace.stalkMap.comp] at hcomp
  have _ : IsLocalHom ((p.toHom.stalkMap x).hom.comp
      ((descInvPsh hp f hf hfac).stalkMap (p.base x)).hom) := hcomp
  exact isLocalHom_of_comp _ (p.toHom.stalkMap x).hom

/-- **Universal descent along an invariant quotient.** Any `L`-invariant morphism `f : X ⟶ Y`
whose underlying map factors through `p.base` descends to `Q ⟶ Y` in `LocallyRingedSpace`. -/
noncomputable def IsLRSInvariantQuotient.descOfFactorsThrough (hp : IsLRSInvariantQuotient σ p)
    {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) (hf : IsInvariantHom σ f)
    (hfac : Function.FactorsThrough f.base p.base) : Q ⟶ Y :=
  LocallyRingedSpace.homMk (InducedCategory.homMk (descInvPsh hp f hf hfac))
    (isLocalHom_stalkMap_descInvPsh hp f hf hfac)

/-- Composing `p` with `hp.descOfFactorsThrough f hf hfac` recovers `f`. -/
@[reassoc (attr := simp)]
theorem IsLRSInvariantQuotient.comp_descOfFactorsThrough (hp : IsLRSInvariantQuotient σ p)
    {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) (hf : IsInvariantHom σ f)
    (hfac : Function.FactorsThrough f.base p.base) :
    p ≫ hp.descOfFactorsThrough f hf hfac = f :=
  LocallyRingedSpace.Hom.ext' (comp_descInvPsh hp f hf hfac)

/-- On points, `hp.descOfFactorsThrough f hf hfac` sends `p.base x` to `f.base x`. -/
@[simp]
theorem IsLRSInvariantQuotient.descOfFactorsThrough_base_apply (hp : IsLRSInvariantQuotient σ p)
    {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) (hf : IsInvariantHom σ f)
    (hfac : Function.FactorsThrough f.base p.base) (x : X) :
    (hp.descOfFactorsThrough f hf hfac).base (p.base x) = f.base x := by
  rw [← ConcreteCategory.comp_apply, ← LocallyRingedSpace.comp_base, comp_descOfFactorsThrough]

/-- Uniqueness of the descended morphism `hp.descOfFactorsThrough f hf hfac`. -/
theorem IsLRSInvariantQuotient.eq_descOfFactorsThrough (hp : IsLRSInvariantQuotient σ p)
    {Y : LocallyRingedSpace.{u}} {f : X ⟶ Y} (hf : IsInvariantHom σ f)
    (hfac : Function.FactorsThrough f.base p.base) {g : Q ⟶ Y} (hg : p ≫ g = f) :
    g = hp.descOfFactorsThrough f hf hfac := by
  have := hp.epi; rw [← cancel_epi p, hg, comp_descOfFactorsThrough]

/-- Every `L`-invariant morphism `f : X ⟶ Y` factoring set-theoretically through an invariant
quotient `p : X ⟶ Q` factors uniquely through `p` in `LocallyRingedSpace`. -/
theorem IsLRSInvariantQuotient.existsUnique_comp_eq (hp : IsLRSInvariantQuotient σ p)
    {Y : LocallyRingedSpace.{u}} (f : X ⟶ Y) (hf : IsInvariantHom σ f)
    (hfac : Function.FactorsThrough f.base p.base) : ∃! g : Q ⟶ Y, p ≫ g = f :=
  ⟨hp.descOfFactorsThrough f hf hfac, hp.comp_descOfFactorsThrough f hf hfac,
    fun _ ↦ hp.eq_descOfFactorsThrough hf hfac⟩

end InvariantQuotientDescent

/-- A morphism `p : X ⟶ Q` is a *geometric quotient* for `σ : L →* Aut X` if `p.base` is a
geometric quotient for `mulActionOfAut σ` and `p` is an invariant quotient. -/
@[expose] def IsLRSGeometricQuotient (σ : L →* Aut X) {Q : LocallyRingedSpace.{u}}
    (p : X ⟶ Q) : Prop :=
  @PaperLib.MulAction.IsGeometricQuotient L X Q _ (mulActionOfAut σ) p.base ∧
    IsLRSInvariantQuotient σ p

/-- Explicit equational unfolding of `IsLRSGeometricQuotient`. -/
theorem isLRSGeometricQuotient_def (σ : L →* Aut X) {Q : LocallyRingedSpace.{u}} (p : X ⟶ Q) :
    IsLRSGeometricQuotient σ p =
      (@PaperLib.MulAction.IsGeometricQuotient L X Q _ (mulActionOfAut σ) p.base ∧
        IsLRSInvariantQuotient σ p) := rfl

/-- Defining equivalence for `IsLRSGeometricQuotient`. -/
theorem isLRSGeometricQuotient_iff {σ : L →* Aut X} {Q : LocallyRingedSpace.{u}} {p : X ⟶ Q} :
    IsLRSGeometricQuotient σ p ↔
      @PaperLib.MulAction.IsGeometricQuotient L X Q _ (mulActionOfAut σ) p.base ∧
        IsLRSInvariantQuotient σ p := Iff.rfl

/-- The underlying map of an `IsLRSGeometricQuotient` is a topological geometric quotient. -/
theorem IsLRSGeometricQuotient.isGeometricQuotient_base {σ : L →* Aut X}
    {Q : LocallyRingedSpace.{u}} {p : X ⟶ Q} (hp : IsLRSGeometricQuotient σ p) :
    @PaperLib.MulAction.IsGeometricQuotient L X Q _ (mulActionOfAut σ) p.base := hp.1

/-- Every `IsLRSGeometricQuotient` is an `IsLRSInvariantQuotient`. -/
theorem IsLRSGeometricQuotient.isLRSInvariantQuotient {σ : L →* Aut X}
    {Q : LocallyRingedSpace.{u}} {p : X ⟶ Q} (hp : IsLRSGeometricQuotient σ p) :
    IsLRSInvariantQuotient σ p := hp.2

/-- Every `IsLRSGeometricQuotient` is a categorical quotient in `LocallyRingedSpace`. -/
theorem IsLRSGeometricQuotient.isLRSCategoricalQuotient {σ : L →* Aut X}
    {Q : LocallyRingedSpace.{u}} {p : X ⟶ Q} (hp : IsLRSGeometricQuotient σ p) :
    IsLRSCategoricalQuotient σ p := by
  refine ⟨hp.isLRSInvariantQuotient.isInvariantHom, fun Y f hf ↦ ?_⟩
  let _ : MulAction L X := mulActionOfAut σ
  have hfac : Function.FactorsThrough f.base p.base := fun x₁ x₂ hpx ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp
      (PaperLib.MulAction.IsGeometricQuotient.eq_iff_mem_orbit
        hp.isGeometricQuotient_base |>.mp hpx)
    exact hf.isInvariantMap_base g x₂
  exact hp.isLRSInvariantQuotient.existsUnique_comp_eq f hf hfac

/-- The canonical orbit-space homeomorphism `X/L ≃ₜ Q` induced by an `IsLRSGeometricQuotient`. -/
noncomputable def IsLRSGeometricQuotient.orbitHomeomorph {σ : L →* Aut X}
    {Q : LocallyRingedSpace.{u}} {p : X ⟶ Q} (hp : IsLRSGeometricQuotient σ p) :
    @MulAction.orbitRel.Quotient L X _ (mulActionOfAut σ) ≃ₜ Q :=
  @PaperLib.MulAction.IsGeometricQuotient.orbitHomeomorph L X Q _ (mulActionOfAut σ) _ _ p.base
    hp.isGeometricQuotient_base hp.isLRSInvariantQuotient.isQuotientMap

/-- A morphism `p : X ⟶ Q` is a *good quotient* for `σ : L →* Aut X` if `p.base` is a good
quotient for `mulActionOfAut σ` and `p` is an invariant quotient. -/
@[expose] def IsLRSGoodQuotient (σ : L →* Aut X) {Q : LocallyRingedSpace.{u}} (p : X ⟶ Q) : Prop :=
  @PaperLib.MulAction.IsGoodQuotient L X Q _ (mulActionOfAut σ) _ _ p.base ∧
    IsLRSInvariantQuotient σ p

/-- Explicit equational unfolding of `IsLRSGoodQuotient`. -/
theorem isLRSGoodQuotient_def (σ : L →* Aut X) {Q : LocallyRingedSpace.{u}} (p : X ⟶ Q) :
    IsLRSGoodQuotient σ p =
      (@PaperLib.MulAction.IsGoodQuotient L X Q _ (mulActionOfAut σ) _ _ p.base ∧
        IsLRSInvariantQuotient σ p) := rfl

/-- Defining equivalence for `IsLRSGoodQuotient`. -/
theorem isLRSGoodQuotient_iff {σ : L →* Aut X} {Q : LocallyRingedSpace.{u}} {p : X ⟶ Q} :
    IsLRSGoodQuotient σ p ↔
      @PaperLib.MulAction.IsGoodQuotient L X Q _ (mulActionOfAut σ) _ _ p.base ∧
        IsLRSInvariantQuotient σ p := Iff.rfl

/-- Every `IsLRSGeometricQuotient` is an `IsLRSGoodQuotient`. -/
theorem IsLRSGeometricQuotient.isLRSGoodQuotient {σ : L →* Aut X} {Q : LocallyRingedSpace.{u}}
    {p : X ⟶ Q} (hp : IsLRSGeometricQuotient σ p) : IsLRSGoodQuotient σ p :=
  ⟨@PaperLib.MulAction.IsGeometricQuotient.isGoodQuotient_of_isQuotientMap L X Q _
      (mulActionOfAut σ) _ _ p.base hp.isGeometricQuotient_base
      hp.isLRSInvariantQuotient.isQuotientMap,
    hp.isLRSInvariantQuotient⟩

/-- Along an `IsLRSGoodQuotient`, every `L`-invariant `f : X ⟶ Y` into `[T1Space Y]` descends to
`Q ⟶ Y` in `LocallyRingedSpace`. -/
noncomputable def IsLRSGoodQuotient.descOfT1Space {σ : L →* Aut X} {Q Y : LocallyRingedSpace.{u}}
    [T1Space Y] {p : X ⟶ Q} (hp : IsLRSGoodQuotient σ p) (f : X ⟶ Y)
    (hf : IsInvariantHom σ f) : Q ⟶ Y :=
  hp.2.descOfFactorsThrough f hf <|
    @PaperLib.MulAction.IsGoodQuotient.factorsThrough_of_t1Space L X Q Y _ (mulActionOfAut σ)
      _ _ _ _ p.base hp.1 f.base f.base.hom.continuous hf.isInvariantMap_base

/-- Composing `p` with `hp.descOfT1Space f hf` recovers `f`. -/
@[reassoc (attr := simp)]
theorem IsLRSGoodQuotient.comp_descOfT1Space {σ : L →* Aut X} {Q Y : LocallyRingedSpace.{u}}
    [T1Space Y] {p : X ⟶ Q} (hp : IsLRSGoodQuotient σ p) (f : X ⟶ Y) (hf : IsInvariantHom σ f) :
    p ≫ hp.descOfT1Space f hf = f := hp.2.comp_descOfFactorsThrough f hf _

/-- Uniqueness of the descended morphism `hp.descOfT1Space f hf`. -/
theorem IsLRSGoodQuotient.eq_descOfT1Space {σ : L →* Aut X} {Q Y : LocallyRingedSpace.{u}}
    [T1Space Y] {p : X ⟶ Q} (hp : IsLRSGoodQuotient σ p) {f : X ⟶ Y} (hf : IsInvariantHom σ f)
    {g : Q ⟶ Y} (hg : p ≫ g = f) : g = hp.descOfT1Space f hf := hp.2.eq_descOfFactorsThrough hf _ hg

/-- Along an `IsLRSGoodQuotient`, every `L`-invariant `f : X ⟶ Y` into `[T1Space Y]` factors
uniquely through `p` in `LocallyRingedSpace`. -/
theorem IsLRSGoodQuotient.existsUnique_comp_eq_of_t1Space {σ : L →* Aut X}
    {Q Y : LocallyRingedSpace.{u}} [T1Space Y] {p : X ⟶ Q} (hp : IsLRSGoodQuotient σ p)
    {f : X ⟶ Y} (hf : IsInvariantHom σ f) : ∃! g : Q ⟶ Y, p ≫ g = f :=
  ⟨hp.descOfT1Space f hf, hp.comp_descOfT1Space f hf, fun _ ↦ hp.eq_descOfT1Space hf⟩

/-- Canonical isomorphism `Q₁ ≅ Q₂` between any two good quotients onto `T1Space` targets. -/
noncomputable def goodQuotientIso {σ : L →* Aut X} {Q₁ Q₂ : LocallyRingedSpace.{u}}
    [T1Space Q₁] [T1Space Q₂] {p₁ : X ⟶ Q₁} {p₂ : X ⟶ Q₂}
    (h₁ : IsLRSGoodQuotient σ p₁) (h₂ : IsLRSGoodQuotient σ p₂) : Q₁ ≅ Q₂ where
  hom := h₁.descOfT1Space p₂ h₂.2.isInvariantHom
  inv := h₂.descOfT1Space p₁ h₁.2.isInvariantHom
  hom_inv_id := have := h₁.2.epi; (cancel_epi p₁).mp <| by
    rw [Category.comp_id, ← Category.assoc, h₁.comp_descOfT1Space, h₂.comp_descOfT1Space]
  inv_hom_id := have := h₂.2.epi; (cancel_epi p₂).mp <| by
    rw [Category.comp_id, ← Category.assoc, h₂.comp_descOfT1Space, h₁.comp_descOfT1Space]

/-- `goodQuotientIso` intertwines `p₁` with `p₂`. -/
@[reassoc (attr := simp)]
theorem comp_goodQuotientIso_hom {σ : L →* Aut X} {Q₁ Q₂ : LocallyRingedSpace.{u}}
    [T1Space Q₁] [T1Space Q₂] {p₁ : X ⟶ Q₁} {p₂ : X ⟶ Q₂}
    (h₁ : IsLRSGoodQuotient σ p₁) (h₂ : IsLRSGoodQuotient σ p₂) :
    p₁ ≫ (goodQuotientIso h₁ h₂).hom = p₂ := h₁.comp_descOfT1Space p₂ h₂.2.isInvariantHom

/-- The inverse of `goodQuotientIso` intertwines `p₂` with `p₁`. -/
@[reassoc (attr := simp)]
theorem comp_goodQuotientIso_inv {σ : L →* Aut X} {Q₁ Q₂ : LocallyRingedSpace.{u}}
    [T1Space Q₁] [T1Space Q₂] {p₁ : X ⟶ Q₁} {p₂ : X ⟶ Q₂}
    (h₁ : IsLRSGoodQuotient σ p₁) (h₂ : IsLRSGoodQuotient σ p₂) :
    p₂ ≫ (goodQuotientIso h₁ h₂).inv = p₁ := h₂.comp_descOfT1Space p₁ h₁.2.isInvariantHom

/-- Any two good quotients onto `T1Space` targets are related by a unique compatible isomorphism. -/
theorem existsUnique_goodQuotientIso {σ : L →* Aut X} {Q₁ Q₂ : LocallyRingedSpace.{u}}
    [T1Space Q₁] [T1Space Q₂] {p₁ : X ⟶ Q₁} {p₂ : X ⟶ Q₂}
    (h₁ : IsLRSGoodQuotient σ p₁) (h₂ : IsLRSGoodQuotient σ p₂) :
    ∃! e : Q₁ ≅ Q₂, p₁ ≫ e.hom = p₂ :=
  ⟨goodQuotientIso h₁ h₂, comp_goodQuotientIso_hom h₁ h₂,
    fun _ he ↦ by ext : 1; exact h₁.eq_descOfT1Space h₂.2.isInvariantHom he⟩

end Quotients

/-! ### Restriction of Actions and Geometric Quotients to Open Subsets -/

section OpenRestriction

open _root_.AlgebraicGeometry.LocallyRingedSpace (IsOpenImmersion)

variable {L : Type*} [Group L] {X Q : LocallyRingedSpace.{u}}

private theorem range_comp_ofRestrict_aut_subset (σ : L →* Aut X) (p : X ⟶ Q)
    (hp : IsInvariantHom σ p) (V : Opens Q) (g : L) :
    Set.range (X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding ≫ (σ g).asIso.hom).base ⊆
      Set.range (X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding).base := by
  rintro _ ⟨x, rfl⟩
  have hgx : p.base ((σ g).asIso.hom.base x.1) = p.base x.1 := hp.isInvariantMap_base g x.1
  exact ⟨⟨(σ g).asIso.hom.base x.1, by change p.base _ ∈ V; rw [hgx]; exact x.2⟩, rfl⟩

private noncomputable def restrictAutHom (σ : L →* Aut X) (p : X ⟶ Q)
    (hp : IsInvariantHom σ p) (V : Opens Q) (g : L) :
    X.restrict ((Opens.map p.base).obj V).isOpenEmbedding ⟶
      X.restrict ((Opens.map p.base).obj V).isOpenEmbedding :=
  IsOpenImmersion.lift (X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding)
    (X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding ≫ (σ g).asIso.hom)
    (range_comp_ofRestrict_aut_subset σ p hp V g)

private theorem restrictAutHom_ofRestrict (σ : L →* Aut X) (p : X ⟶ Q)
    (hp : IsInvariantHom σ p) (V : Opens Q) (g : L) :
    restrictAutHom σ p hp V g ≫ X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding =
      X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding ≫ (σ g).asIso.hom :=
  IsOpenImmersion.lift_fac _ _ _

private theorem restrictAutHom_one (σ : L →* Aut X) (p : X ⟶ Q)
    (hp : IsInvariantHom σ p) (V : Opens Q) :
    restrictAutHom σ p hp V 1 = 𝟙 (X.restrict ((Opens.map p.base).obj V).isOpenEmbedding) := by
  rw [← cancel_mono (X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding),
    restrictAutHom_ofRestrict, map_one, Aut.one_asIso, Iso.refl_hom, Category.comp_id,
    Category.id_comp]

private theorem restrictAutHom_mul (σ : L →* Aut X) (p : X ⟶ Q)
    (hp : IsInvariantHom σ p) (V : Opens Q) (g h : L) :
    restrictAutHom σ p hp V (g * h) =
      restrictAutHom σ p hp V h ≫ restrictAutHom σ p hp V g := by
  rw [← cancel_mono (X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding),
    restrictAutHom_ofRestrict, Category.assoc, restrictAutHom_ofRestrict, ← Category.assoc,
    restrictAutHom_ofRestrict, Category.assoc, map_mul, Aut.mul_asIso, Iso.trans_hom]

/-- The restricted group action `L →* Aut (X.restrict (p⁻¹(V)))` on `p⁻¹(V)`. -/
noncomputable def restrictAutToPreimage (σ : L →* Aut X) (p : X ⟶ Q)
    (hp : IsInvariantHom σ p) (V : Opens Q) :
    L →* Aut (X.restrict ((Opens.map p.base).obj V).isOpenEmbedding) where
  toFun g := .of
    { hom := restrictAutHom σ p hp V g
      inv := restrictAutHom σ p hp V g⁻¹
      hom_inv_id := by rw [← restrictAutHom_mul, inv_mul_cancel, restrictAutHom_one]
      inv_hom_id := by rw [← restrictAutHom_mul, mul_inv_cancel, restrictAutHom_one] }
  map_one' := by ext : 2; exact restrictAutHom_one σ p hp V
  map_mul' g h := by ext : 2; exact restrictAutHom_mul σ p hp V g h

/-- Compatibility of `restrictAutToPreimage` with `X.ofRestrict`. -/
@[reassoc (attr := simp)]
theorem restrictAutToPreimage_hom_ofRestrict (σ : L →* Aut X) (p : X ⟶ Q)
    (hp : IsInvariantHom σ p) (V : Opens Q) (g : L) :
    (restrictAutToPreimage σ p hp V g).asIso.hom ≫
        X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding =
      X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding ≫ (σ g).asIso.hom :=
  restrictAutHom_ofRestrict σ p hp V g

/-- On points, `restrictAutToPreimage` acts by `(σ g).asIso.hom.base`. -/
@[simp, grind =]
theorem restrictAutToPreimage_base_apply (σ : L →* Aut X) (p : X ⟶ Q)
    (hp : IsInvariantHom σ p) (V : Opens Q) (g : L) (x : (Opens.map p.base).obj V) :
    ((restrictAutToPreimage σ p hp V g).asIso.hom.base x).1 = (σ g).asIso.hom.base x.1 := by
  have hb := congrArg (fun k ↦ k.base) (restrictAutToPreimage_hom_ofRestrict σ p hp V g)
  exact ConcreteCategory.congr_hom hb x

/-- The restricted morphism `p|_V : X.restrict (p⁻¹(V)) ⟶ Q.restrict V`. -/
noncomputable def restrictToPreimage (p : X ⟶ Q) (V : Opens Q) :
    X.restrict ((Opens.map p.base).obj V).isOpenEmbedding ⟶ Q.restrict V.isOpenEmbedding :=
  IsOpenImmersion.lift (Q.ofRestrict V.isOpenEmbedding)
    (X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding ≫ p)
    (by rintro _ ⟨x, rfl⟩; exact ⟨⟨p.base x.1, x.2⟩, rfl⟩)

/-- Compatibility of `restrictToPreimage` with `ofRestrict`. -/
@[reassoc (attr := simp)]
theorem restrictToPreimage_ofRestrict (p : X ⟶ Q) (V : Opens Q) :
    restrictToPreimage p V ≫ Q.ofRestrict V.isOpenEmbedding =
      X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding ≫ p := IsOpenImmersion.lift_fac _ _ _

/-- On points, `restrictToPreimage p V` sends `x ∈ p⁻¹(V)` to `⟨p.base x.1, x.2⟩`. -/
@[simp, grind =]
theorem restrictToPreimage_base_apply (p : X ⟶ Q) (V : Opens Q)
    (x : (Opens.map p.base).obj V) : ((restrictToPreimage p V).base x).1 = p.base x.1 := by
  have hb := congrArg (fun k ↦ k.base) (restrictToPreimage_ofRestrict p V)
  exact ConcreteCategory.congr_hom hb x

/-- `restrictToPreimage p V` is `L`-invariant for `restrictAutToPreimage σ p hp V`. -/
theorem isInvariantHom_restrictToPreimage (σ : L →* Aut X) (p : X ⟶ Q)
    (hp : IsInvariantHom σ p) (V : Opens Q) :
    IsInvariantHom (restrictAutToPreimage σ p hp V) (restrictToPreimage p V) := fun g ↦ by
  rw [← cancel_mono (Q.ofRestrict V.isOpenEmbedding), Category.assoc,
    restrictToPreimage_ofRestrict, ← Category.assoc, restrictAutToPreimage_hom_ofRestrict,
    Category.assoc, hp g]

private theorem preimage_image_open_eq (p : X ⟶ Q) (V : Opens Q)
    (W : Opens (Q.restrict V.isOpenEmbedding)) :
    ((Opens.map p.base).obj V).isOpenEmbedding.functor.obj
        ((Opens.map (restrictToPreimage p V).base).obj W) =
      (Opens.map p.base).obj (V.isOpenEmbedding.functor.obj W) := by
  ext x
  refine ⟨fun ⟨⟨x', hx'⟩, hxW, hx⟩ ↦ hx ▸ ⟨(restrictToPreimage p V).base ⟨x', hx'⟩, hxW,
      restrictToPreimage_base_apply p V ⟨x', hx'⟩⟩, fun ⟨⟨q, hq⟩, hqW, hpx⟩ ↦ ?_⟩
  have hxV : x ∈ (Opens.map p.base).obj V := by change p.base x ∈ V; rw [← hpx]; exact hq
  refine ⟨⟨x, hxV⟩, ?_, rfl⟩
  have hpt : (restrictToPreimage p V).base ⟨x, hxV⟩ = ⟨q, hq⟩ :=
    Subtype.ext ((restrictToPreimage_base_apply p V ⟨x, hxV⟩).trans hpx.symm)
  change (restrictToPreimage p V).base ⟨x, hxV⟩ ∈ W; rw [hpt]; exact hqW

private theorem openSquare_c_app {X₁ X₂ Y₁ Y₂ : LocallyRingedSpace.{u}}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (jX : X₁ ⟶ X₂) (jY : Y₁ ⟶ Y₂)
    [HX : IsOpenImmersion jX] [HY : IsOpenImmersion jY]
    (hsq : f ≫ jY = jX ≫ g) (W : Opens Y₁)
    (hpre : HX.opensFunctor.obj ((Opens.map f.base).obj W) =
      (Opens.map g.base).obj (HY.opensFunctor.obj W)) :
    f.c.app (op W) ≫ HX.invApp _ ((Opens.map f.base).obj W) ≫
        X₂.presheaf.map (eqToHom hpre.symm).op =
      HY.invApp _ W ≫ g.c.app (op (HY.opensFunctor.obj W)) := by
  let U0 := HY.opensFunctor.obj W
  have hcomm := congr_lrs_c_app hsq U0
  rw [LocallyRingedSpace.comp_c_app, LocallyRingedSpace.comp_c_app] at hcomm
  dsimp only [unop_op] at hcomm
  have hWU : (Opens.map jY.base).obj U0 = W :=
    Opens.ext (Set.preimage_image_eq _ HY.base_open.injective)
  have hW'_eq : (Opens.map f.base).obj ((Opens.map jY.base).obj U0) = (Opens.map f.base).obj W :=
    congrArg (Opens.map f.base).obj hWU
  have hW'_pre :
      (Opens.map jX.base).obj ((Opens.map g.base).obj U0) = (Opens.map f.base).obj W := by
    rw [← hpre]; exact Opens.ext (Set.preimage_image_eq _ HX.base_open.injective)
  have hinvY : HY.invApp _ W ≫ jY.c.app (op U0) = Y₁.presheaf.map (eqToHom hWU).op := by
    convert HY.invApp_app jY W; exacts [rfl, Subsingleton.elim _ _]
  have hnat_f := f.c.naturality (eqToHom hWU).op
  dsimp only [Functor.comp_obj, Functor.op_obj, Functor.comp_map, Functor.op_map,
    TopCat.Presheaf.pushforward_obj_obj, TopCat.Presheaf.pushforward_obj_map,
    Quiver.Hom.unop_op] at hnat_f
  calc f.c.app (op W) ≫ HX.invApp _ ((Opens.map f.base).obj W) ≫
          X₂.presheaf.map (eqToHom hpre.symm).op
      = HY.invApp _ W ≫ (jY.c.app (op U0) ≫ f.c.app (op ((Opens.map jY.base).obj U0))) ≫
          X₁.presheaf.map (eqToHom hW'_eq.symm).op ≫ HX.invApp _ ((Opens.map f.base).obj W) ≫
          X₂.presheaf.map (eqToHom hpre.symm).op := by
        rw [← Category.assoc (HY.invApp _ W), ← Category.assoc (HY.invApp _ W), hinvY, hnat_f]
        simp only [Category.assoc]
        rw [← Category.assoc (X₁.presheaf.map _), ← X₁.presheaf.map_comp]
        have hsub : ((Opens.map f.base).map (eqToHom hWU)).op ≫ (eqToHom hW'_eq.symm).op =
            𝟙 (op ((Opens.map f.base).obj W)) := Subsingleton.elim _ _
        rw [hsub, X₁.presheaf.map_id, Category.id_comp]
    _ = HY.invApp _ W ≫
          ((g.c.app (op U0) ≫ jX.c.app (op ((Opens.map g.base).obj U0))) ≫
            X₁.presheaf.map (eqToHom (congrArg (fun k : X₁ ⟶ Y₂ ↦ (Opens.map k.base).obj U0)
              hsq)).op) ≫
          X₁.presheaf.map (eqToHom hW'_eq.symm).op ≫ HX.invApp _ ((Opens.map f.base).obj W) ≫
          X₂.presheaf.map (eqToHom hpre.symm).op := by rw [hcomm]; rfl
    _ = HY.invApp _ W ≫ g.c.app (op U0) := by
        have hRHS_rw :
            jX.c.app (op ((Opens.map g.base).obj U0)) ≫
              X₁.presheaf.map (eqToHom (congrArg (fun k : X₁ ⟶ Y₂ ↦ (Opens.map k.base).obj U0)
                hsq)).op ≫
              X₁.presheaf.map (eqToHom hW'_eq.symm).op ≫ HX.invApp _ ((Opens.map f.base).obj W) ≫
              X₂.presheaf.map (eqToHom hpre.symm).op =
            jX.c.app (op ((Opens.map g.base).obj U0)) ≫
              X₁.presheaf.map (eqToHom hW'_pre.symm).op ≫ HX.invApp _ ((Opens.map f.base).obj W) ≫
              X₂.presheaf.map (eqToHom hpre.symm).op := by
          congr 1
          have h1 : (Opens.map (f ≫ jY).base).obj U0 = (Opens.map f.base).obj W := hW'_eq
          have h2 : (Opens.map (jX ≫ g).base).obj U0 = (Opens.map f.base).obj W := hW'_pre
          change X₁.presheaf.map _ ≫ X₁.presheaf.map (eqToHom h1.symm).op ≫ _ =
            X₁.presheaf.map (eqToHom h2.symm).op ≫ _
          rw [← Category.assoc, ← X₁.presheaf.map_comp]; congr 2
        simp only [Category.assoc]
        rw [hRHS_rw, ← Category.assoc (X₁.presheaf.map _), HX.inv_naturality jX]
        dsimp only [Functor.op_obj, unop_op]; simp only [Category.assoc]
        rw [← Category.assoc (jX.c.app _), HX.app_invApp jX ((Opens.map g.base).obj U0)]
        have hle : (HX.opensFunctor jX).obj ((Opens.map jX.base).obj ((Opens.map g.base).obj U0)) ≤
            (Opens.map g.base).obj U0 :=
          Set.image_preimage_subset jX.base ((Opens.map g.base).obj U0).1
        have htail : X₂.presheaf.map (homOfLE hle).op ≫
            X₂.presheaf.map ((HX.opensFunctor jX).op.map (eqToHom hW'_pre.symm).op) ≫
            X₂.presheaf.map (eqToHom hpre.symm).op =
            𝟙 (X₂.presheaf.obj (op ((Opens.map g.base).obj U0))) := by
          rw [← X₂.presheaf.map_comp, ← X₂.presheaf.map_comp]
          have hid : (homOfLE hle).op ≫
              ((HX.opensFunctor jX).op.map (eqToHom hW'_pre.symm).op ≫ (eqToHom hpre.symm).op) =
              𝟙 (op ((Opens.map g.base).obj U0)) := Subsingleton.elim _ _
          rw [hid, X₂.presheaf.map_id]
        change HY.invApp _ W ≫ g.c.app (op U0) ≫ (X₂.presheaf.map (homOfLE hle).op ≫
          X₂.presheaf.map ((HX.opensFunctor jX).op.map (eqToHom hW'_pre.symm).op) ≫
          X₂.presheaf.map (eqToHom hpre.symm).op) = _
        rw [htail]; rfl

/-- Restricting an `IsLRSInvariantQuotient` `p : X ⟶ Q` to `p⁻¹(V) ⟶ V` over any open `V : Opens Q`
yields an `IsLRSInvariantQuotient` for `restrictAutToPreimage`. -/
theorem IsLRSInvariantQuotient.restrictOpens {σ : L →* Aut X} {p : X ⟶ Q}
    (hinv : IsLRSInvariantQuotient σ p) (V : Opens Q) :
    IsLRSInvariantQuotient (restrictAutToPreimage σ p hinv.isInvariantHom V)
      (restrictToPreimage p V) := by
  have hp_inv := hinv.isInvariantHom
  refine ⟨isInvariantHom_restrictToPreimage σ p hp_inv V, ?_, fun W ↦ ?_⟩
  · have hq_res := hinv.isQuotientMap.restrictPreimage_isOpen V.isOpen
    have heq_fn : ((restrictToPreimage p V).base : _ → _) = (V : Set Q).restrictPreimage p.base :=
      funext fun x ↦ Subtype.ext (restrictToPreimage_base_apply p V x)
    rwa [heq_fn]
  · let HQ := LocallyRingedSpace.IsOpenImmersion.ofRestrict Q V.isOpenEmbedding
    let HX := LocallyRingedSpace.IsOpenImmersion.ofRestrict X
      ((Opens.map p.base).obj V).isOpenEmbedding
    let U : Opens Q := HQ.opensFunctor.obj W
    let W' := (Opens.map (restrictToPreimage p V).base).obj W
    have hpre_eq : HX.opensFunctor.obj W' = (Opens.map p.base).obj U :=
      preimage_image_open_eq p V W
    let eL : (Q.restrict V.isOpenEmbedding).presheaf.obj (op W) ≅ Q.presheaf.obj (op U) :=
      asIso (HQ.invApp _ W)
    let eR : (X.restrict ((Opens.map p.base).obj V).isOpenEmbedding).presheaf.obj (op W') ≅
        X.presheaf.obj (op ((Opens.map p.base).obj U)) :=
      asIso (HX.invApp _ W') ≪≫ X.presheaf.mapIso (eqToIso hpre_eq.symm).op
    have hcomm : (restrictToPreimage p V).c.app (op W) ≫ eR.hom = eL.hom ≫ p.c.app (op U) :=
      openSquare_c_app (restrictToPreimage p V) p
        (X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding)
        (Q.ofRestrict V.isOpenEmbedding) (restrictToPreimage_ofRestrict p V) W hpre_eq
    refine ⟨fun a b hab ↦ ?_, fun s hs ↦ ?_⟩
    · have h1 : p.c.app (op U) (eL.hom a) = p.c.app (op U) (eL.hom b) := by
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← hcomm]
        simp only [ConcreteCategory.comp_apply, hab]
      simpa only [← ConcreteCategory.comp_apply, eL.hom_inv_id, ConcreteCategory.id_apply] using
        congrArg eL.inv (hinv.injective_c_app U h1)
    · have hsX_inv : eR.hom s ∈ invariantSectionSubring σ p hp_inv U := fun g ↦ by
        let σV := restrictAutToPreimage σ p hp_inv V
        have hinvV := isInvariantHom_restrictToPreimage σ p hp_inv V
        have hpre_aut : HX.opensFunctor.obj ((Opens.map (σV g).asIso.hom.base).obj W') =
            (Opens.map (σ g).asIso.hom.base).obj (HX.opensFunctor.obj W') := by
          rw [map_aut_preimage_eq hinvV g W, hpre_eq, map_aut_preimage_eq hp_inv g U]
        have hsq := openSquare_c_app (σV g).asIso.hom (σ g).asIso.hom
          (X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding)
          (X.ofRestrict ((Opens.map p.base).obj V).isOpenEmbedding)
          (restrictAutToPreimage_hom_ofRestrict σ p hp_inv V g) W' hpre_aut
        have hbr : invariantSectionPullback σV (restrictToPreimage p V) hinvV g W ≫ eR.hom =
            eR.hom ≫ invariantSectionPullback σ p hp_inv g U := by
          rw [invariantSectionPullback_def, invariantSectionPullback_def]
          have hnat_σ := (σ g).asIso.hom.c.naturality (eqToHom hpre_eq.symm).op
          dsimp only [Functor.comp_obj, Functor.op_obj, Functor.comp_map, Functor.op_map,
            TopCat.Presheaf.pushforward_obj_obj, TopCat.Presheaf.pushforward_obj_map,
            Quiver.Hom.unop_op] at hnat_σ
          have hR_eq : (X.restrict ((Opens.map p.base).obj V).isOpenEmbedding).presheaf.map
              (eqToHom (map_aut_preimage_eq hinvV g W).symm).op ≫ eR.hom =
              HX.invApp _ ((Opens.map (σV g).asIso.hom.base).obj W') ≫
                X.presheaf.map (eqToHom hpre_aut.symm).op ≫
                X.presheaf.map ((Opens.map (σ g).asIso.hom.base).map (eqToHom hpre_eq.symm)).op ≫
                X.presheaf.map (eqToHom (map_aut_preimage_eq hp_inv g U).symm).op := by
            dsimp only [eR, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
            rw [← Category.assoc, HX.inv_naturality, Category.assoc, ← X.presheaf.map_comp,
              ← X.presheaf.map_comp, ← X.presheaf.map_comp]; congr 2
          rw [Category.assoc, hR_eq, ← Category.assoc, ← Category.assoc,
            Category.assoc ((σV g).asIso.hom.c.app _), hsq, Category.assoc,
            ← Category.assoc ((σ g).asIso.hom.c.app _), ← hnat_σ]
          dsimp only [eR, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
          simp only [Category.assoc]; rfl
        rw [← ConcreteCategory.comp_apply, ← hbr, ConcreteCategory.comp_apply, hs g]
      obtain ⟨t, ht⟩ := hinv.exists_c_app_eq U hsX_inv
      refine ⟨eL.inv t, ?_⟩
      have h1 : eR.hom ((restrictToPreimage p V).c.app (op W) (eL.inv t)) = eR.hom s := by
        rw [← ConcreteCategory.comp_apply, hcomm, ← ConcreteCategory.comp_apply, ← Category.assoc,
          eL.inv_hom_id, Category.id_comp, ht]
      simpa only [← ConcreteCategory.comp_apply, Category.assoc, eR.hom_inv_id,
        Category.comp_id, ConcreteCategory.id_apply] using congrArg eR.inv h1

/-- Restricting an `IsLRSGeometricQuotient` `p : X ⟶ Q` to `p⁻¹(V) ⟶ V` over any open `V : Opens Q`
yields an `IsLRSGeometricQuotient` for `restrictAutToPreimage`. -/
theorem IsLRSGeometricQuotient.restrictOpens {σ : L →* Aut X} {p : X ⟶ Q}
    (hgeom : IsLRSGeometricQuotient σ p) (V : Opens Q) :
    IsLRSGeometricQuotient (restrictAutToPreimage σ p hgeom.2.isInvariantHom V)
      (restrictToPreimage p V) := by
  have hp_inv := hgeom.2.isInvariantHom
  refine ⟨?_, hgeom.isLRSInvariantQuotient.restrictOpens V⟩
  let _ : MulAction L (X.restrict ((Opens.map p.base).obj V).isOpenEmbedding) :=
    mulActionOfAut (restrictAutToPreimage σ p hp_inv V)
  refine PaperLib.MulAction.isGeometricQuotient_iff.mpr ⟨fun ⟨q, hq⟩ ↦ ?_,
    fun x₁ x₂ ↦ ⟨fun hpx ↦ ?_, fun horb ↦ by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp horb
      exact (isInvariantHom_restrictToPreimage σ p hp_inv V).isInvariantMap_base g x₂⟩⟩
  · obtain ⟨x, rfl⟩ :=
      @PaperLib.MulAction.IsGeometricQuotient.surjective L X Q _ (mulActionOfAut σ) p.base
        hgeom.isGeometricQuotient_base q
    exact ⟨⟨x, hq⟩, Subtype.ext (restrictToPreimage_base_apply p V ⟨x, hq⟩)⟩
  · have hpx' : p.base x₁.1 = p.base x₂.1 :=
      (restrictToPreimage_base_apply p V x₁).symm.trans
        ((congrArg Subtype.val hpx).trans (restrictToPreimage_base_apply p V x₂))
    let _ : MulAction L X := mulActionOfAut σ
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (PaperLib.MulAction.IsGeometricQuotient.eq_iff_mem_orbit
        hgeom.isGeometricQuotient_base |>.mp hpx')
    exact MulAction.mem_orbit_iff.mpr
      ⟨g, Subtype.ext ((restrictAutToPreimage_base_apply σ p hp_inv V g x₂).trans hg)⟩

end OpenRestriction

end LocallyRingedSpace

end AlgebraicGeometry

/-! ### Subspace Image Closedness, Locally Closed Images, and Local-Section Universality -/

namespace MulAction

section SubspaceTopologicalImages

open _root_.MulAction PaperLib.Set PaperLib.Topology

variable {L X Q : Type*} [Group L] [MulAction L X] [TopologicalSpace X] [TopologicalSpace Q]
  {p : X → Q}

/-- Along a topological quotient geometric quotient `p : X → Q`, an `L`-invariant subset `A ⊆ X` has
closed image `p '' A` if and only if `A` is closed in `X`. -/
theorem IsGeometricQuotient.isClosed_image_iff (hp : IsGeometricQuotient L p)
    (hq : _root_.Topology.IsQuotientMap p) {A : Set X} (hA : IsInvariantSet L A) :
    IsClosed (p '' A) ↔ IsClosed A :=
  PaperLib.Topology.IsQuotientMap.isClosed_image_iff_of_isSaturated hq
    (isSaturated_iff_preimage_image_eq.mpr (hp.preimage_image_eq_of_isInvariantSet hA))

/-- Along a topological quotient geometric quotient `p : X → Q`, an `L`-invariant subset `A ⊆ X` has
open image `p '' A` if and only if `A` is open in `X`. -/
theorem IsGeometricQuotient.isOpen_image_iff (hp : IsGeometricQuotient L p)
    (hq : _root_.Topology.IsQuotientMap p) {A : Set X} (hA : IsInvariantSet L A) :
    IsOpen (p '' A) ↔ IsOpen A :=
  PaperLib.Topology.IsQuotientMap.isOpen_image_iff_of_isSaturated hq
    (isSaturated_iff_preimage_image_eq.mpr (hp.preimage_image_eq_of_isInvariantSet hA))

/-- If `p : X → Q` is a continuous open geometric quotient and `A ⊆ X` is `L`-invariant and locally
closed, then `p '' A` is locally closed in `Q`. -/
theorem IsGeometricQuotient.isLocallyClosed_image_of_isOpenMap (hp : IsGeometricQuotient L p)
    (hcont : Continuous p) (hopen : IsOpenMap p) [ContinuousConstSMul L X]
    {A : Set X} (hA : IsInvariantSet L A) (hAlc : IsLocallyClosed A) :
    IsLocallyClosed (p '' A) := by
  have hq : _root_.Topology.IsQuotientMap p := hopen.isQuotientMap hcont hp.surjective
  obtain ⟨U, Z, hUo, hZc, rfl⟩ := hAlc
  let U' : Set X := ⋃ g : L, (fun x ↦ g • x) ⁻¹' U
  have hU'inv : IsInvariantSet L U' := fun g x hx ↦ by
    obtain ⟨h, hxU⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨h * g⁻¹, ?_⟩
    change (h * g⁻¹) • (g • x) ∈ U; rw [mul_smul, inv_smul_smul]; exact hxU
  have hEq : U ∩ Z = U' ∩ closure (U ∩ Z) := by
    refine Set.Subset.antisymm (fun x hx ↦ ⟨Set.mem_iUnion.mpr ⟨1, by simpa using hx.1⟩,
        subset_closure hx⟩) fun x ⟨hxU', hxZ'⟩ ↦ ?_
    obtain ⟨g, hgxU⟩ := Set.mem_iUnion.mp hxU'
    exact (hA.smul_mem_iff g).mp
      ⟨hgxU, closure_minimal Set.inter_subset_right hZc (hA.closure g hxZ')⟩
  have hU'sat : IsSaturated p U' :=
    isSaturated_iff_preimage_image_eq.mpr (hp.preimage_image_eq_of_isInvariantSet hU'inv)
  refine ⟨p '' U', p '' closure (U ∩ Z),
    hopen U' (isOpen_iUnion fun g ↦ hUo.preimage (continuous_const_smul g)),
    (IsGeometricQuotient.isClosed_image_iff hp hq hA.closure).mpr isClosed_closure, ?_⟩
  rw [← hU'sat.image_inter, ← hEq]

/-- If `p : X → Q` is a continuous open geometric quotient and `A ⊆ X` is `L`-invariant, then
`A → p '' A` is a topological quotient map and a geometric quotient for the restricted action. -/
theorem IsGeometricQuotient.isQuotientMap_restrict_image_of_isOpenMap
    (hp : IsGeometricQuotient L p) (hcont : Continuous p) (hopen : IsOpenMap p)
    [ContinuousConstSMul L X] {A : Set X} (hA : IsInvariantSet L A) :
    let pA : hA.toSubMulAction → p '' A := fun x ↦ ⟨p x.1, x.1, x.2, rfl⟩
    _root_.Topology.IsQuotientMap pA ∧ IsGeometricQuotient L pA := by
  intro pA
  have hpA_surj : Function.Surjective pA := fun ⟨_, x, hxA, hqx⟩ ↦ ⟨⟨x, hxA⟩, Subtype.ext hqx⟩
  have hpA_geom : IsGeometricQuotient L pA :=
    isGeometricQuotient_iff.mpr ⟨hpA_surj, fun x₁ x₂ ↦ ⟨fun h ↦ by
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp (hp.eq_iff_mem_orbit.mp (congrArg Subtype.val h))
      exact mem_orbit_iff.mpr ⟨g, Subtype.ext hg⟩, fun horb ↦ by
      obtain ⟨g, rfl⟩ := mem_orbit_iff.mp horb; exact Subtype.ext (hp.isInvariantMap g x₂.1)⟩⟩
  refine ⟨isQuotientMap_iff_isOpen_image_isSaturated.mpr
    ⟨(hcont.comp continuous_subtype_val).subtype_mk fun x ↦ ⟨x.1, x.2, rfl⟩, hpA_surj,
      fun U hUo hUsat ↦ ?_⟩, hpA_geom⟩
  have hUinv : IsInvariantSet L U := fun g x hx ↦
    isSaturated_iff.mp hUsat hx (hpA_geom.isInvariantMap g x)
  obtain ⟨Utilde, hUtilde_o, hUtilde_pre⟩ := isOpen_induced_iff.mp hUo
  let Uhat : Set X := ⋃ g : L, (fun x ↦ g • x) ⁻¹' Utilde
  have hUhat_inter : Uhat ∩ A = (Subtype.val : hA.toSubMulAction → X) '' U := by
    ext x
    refine ⟨fun ⟨hxUhat, hxA⟩ ↦ ?_,
      fun ⟨⟨x, hxA⟩, hxU, hx⟩ ↦ hx ▸ ⟨Set.mem_iUnion.mpr ⟨1, ?_⟩, hxA⟩⟩
    · obtain ⟨g, hgxUtilde⟩ := Set.mem_iUnion.mp hxUhat
      exact ⟨⟨x, hxA⟩, (hUinv.smul_mem_iff g).mp (hUtilde_pre ▸ hgxUtilde), rfl⟩
    · have hxUtilde : x ∈ Utilde := show (⟨x, hxA⟩ : hA.toSubMulAction) ∈
        (Subtype.val : hA.toSubMulAction → X) ⁻¹' Utilde from hUtilde_pre.symm ▸ hxU
      simpa using hxUtilde
  have hAsat : IsSaturated p A :=
    isSaturated_iff_preimage_image_eq.mpr (hp.preimage_image_eq_of_isInvariantSet hA)
  have himg_eq : pA '' U = (Subtype.val : p '' A → Q) ⁻¹' (p '' Uhat) := by
    ext ⟨q, hq⟩
    refine ⟨fun ⟨x, hxU, hqx⟩ ↦ ⟨x.1, (hUhat_inter.symm ▸ ⟨x, hxU, rfl⟩ : x.1 ∈ Uhat ∩ A).1,
      congrArg Subtype.val hqx⟩, fun ⟨x, hxUhat, hqx⟩ ↦ ?_⟩
    obtain ⟨u, huU, hux⟩ := (hUhat_inter ▸ ⟨hxUhat, hAsat.mem_image_iff.mp (hqx ▸ hq)⟩ :
      x ∈ (Subtype.val : hA.toSubMulAction → X) '' U)
    exact ⟨u, huU, Subtype.ext ((congrArg p hux).trans hqx)⟩
  rw [himg_eq]
  exact (hopen Uhat (isOpen_iUnion fun g ↦ hUtilde_o.preimage (continuous_const_smul g))).preimage
    continuous_subtype_val

end SubspaceTopologicalImages

section SubspaceLocalSections

variable {L X Q : Type*} [Group L] [MulAction L X] {p : X → Q}

/-- Any local section `s : V → X` of a geometric quotient `p : X → Q` maps points of `p '' A`
into the `L`-invariant subset `A`. -/
theorem IsGeometricQuotient.mem_of_section_mem_image (hp : IsGeometricQuotient L p)
    {A : Set X} (hA : IsInvariantSet L A) {V : Set Q} {s : V → X}
    (hs : ∀ q : V, p (s q) = q.1) {q : V} (hq : q.1 ∈ p '' A) : s q ∈ A := by
  have hpre : s q ∈ p ⁻¹' (p '' A) := by change p (s q) ∈ p '' A; rw [hs q]; exact hq
  rwa [hp.preimage_image_eq_of_isInvariantSet hA] at hpre

/-- Any map `fbar : p '' A → Z` descending `f : A → Z` along a geometric quotient `p : X → Q`
agrees with `f ∘ s` on every local section `s : V → X`. -/
theorem IsGeometricQuotient.descend_on_section_eq {Z : Type*} (hp : IsGeometricQuotient L p)
    {A : Set X} (hA : IsInvariantSet L A) {f : hA.toSubMulAction → Z} {fbar : p '' A → Z}
    (hfbar : ∀ x : hA.toSubMulAction, fbar ⟨p x.1, x.1, x.2, rfl⟩ = f x)
    {V : Set Q} {s : V → X} (hs : ∀ q : V, p (s q) = q.1) {q : V} (hq : q.1 ∈ p '' A) :
    fbar ⟨q.1, hq⟩ = f ⟨s q, IsGeometricQuotient.mem_of_section_mem_image hp hA hs hq⟩ := by
  have hsqA := IsGeometricQuotient.mem_of_section_mem_image hp hA hs hq
  have hpt : (⟨p (s q), s q, hsqA, rfl⟩ : p '' A) = ⟨q.1, hq⟩ := Subtype.ext (hs q)
  rw [← hpt]; exact hfbar ⟨s q, hsqA⟩

end SubspaceLocalSections

end MulAction

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace LocallyRingedSpace

universe u

section LocalSectionSubspaceQuotient

variable {L : Type*} [Group L] {A B : LocallyRingedSpace.{u}}

/-- The image of `W ∩ Vᵢ` under the open embedding `Vᵢ ↪ B` equals `Vᵢ ⊓ W`. -/
theorem openEmbedding_inter_eq {B : LocallyRingedSpace.{u}} (Vi W : Opens B) :
    (LocallyRingedSpace.IsOpenImmersion.ofRestrict B Vi.isOpenEmbedding).base_open.functor.obj
        ((Opens.map (B.ofRestrict Vi.isOpenEmbedding).base).obj W) = Vi ⊓ W := by
  ext y
  exact ⟨fun ⟨⟨_, hy'⟩, hy'W, h⟩ ↦ h ▸ ⟨hy', hy'W⟩, fun ⟨hyV, hyW⟩ ↦ ⟨⟨y, hyV⟩, hyW, rfl⟩⟩

private theorem injective_c_app_of_localSections {pA : A ⟶ B}
    {ι : Type*} (V : ι → Opens B) (hV_cover : ⨆ i, V i = ⊤)
    (s : ∀ i, B.restrict (V i).isOpenEmbedding ⟶ A)
    (hs : ∀ i, s i ≫ pA = B.ofRestrict (V i).isOpenEmbedding) (W : Opens B) :
    Function.Injective (pA.c.app (op W)) := by
  intro a b hab
  refine TopCat.Presheaf.section_ext B.sheaf W a b fun x hxW ↦ ?_
  obtain ⟨i, hxVi⟩ := Opens.mem_iSup.mp (show x ∈ (⨆ i, V i : Opens B) from hV_cover.symm ▸ ⟨⟩)
  let Hi := LocallyRingedSpace.IsOpenImmersion.ofRestrict B (V i).isOpenEmbedding
  have hcomp_c := congr_lrs_c_app (hs i) W
  rw [LocallyRingedSpace.comp_c_app] at hcomp_c; dsimp only [unop_op] at hcomp_c
  let hpre_eq := congrArg (fun k : B.restrict (V i).isOpenEmbedding ⟶ B ↦ (Opens.map k.base).obj W)
    (hs i)
  let eMap := (B.restrict (V i).isOpenEmbedding).presheaf.mapIso (eqToIso hpre_eq).op
  have ha_eq : (B.ofRestrict (V i).isOpenEmbedding).c.app (op W) a =
      (B.ofRestrict (V i).isOpenEmbedding).c.app (op W) b := by
    have hmap : eMap.hom ((B.ofRestrict (V i).isOpenEmbedding).c.app (op W) a) =
        eMap.hom ((B.ofRestrict (V i).isOpenEmbedding).c.app (op W) b) :=
      (ConcreteCategory.congr_hom hcomp_c a).symm.trans <|
        (congrArg ((s i).c.app (op ((Opens.map pA.base).obj W))) hab).trans
          (ConcreteCategory.congr_hom hcomp_c b)
    simpa only [← ConcreteCategory.comp_apply, Category.assoc, eMap.hom_inv_id,
      Category.comp_id, ConcreteCategory.id_apply] using congrArg eMap.inv hmap
  have hrew :
      (B.ofRestrict (V i).isOpenEmbedding).c.app (op W) ≫
        Hi.invApp _ ((Opens.map (B.ofRestrict (V i).isOpenEmbedding).base).obj W) ≫
          B.presheaf.map (eqToHom (openEmbedding_inter_eq (V i) W).symm).op =
      B.presheaf.map (homOfLE (inf_le_right : V i ⊓ W ≤ W)).op := by
    rw [← Category.assoc, Hi.app_invApp (B.ofRestrict (V i).isOpenEmbedding) W]
    have hle : (Hi.opensFunctor (B.ofRestrict (V i).isOpenEmbedding)).obj
        ((Opens.map (B.ofRestrict (V i).isOpenEmbedding).base).obj W) ≤ W :=
      Set.image_preimage_subset (B.ofRestrict (V i).isOpenEmbedding).base W.1
    change B.presheaf.map (homOfLE hle).op ≫
      B.presheaf.map (eqToHom (openEmbedding_inter_eq (V i) W).symm).op = _
    rw [← B.presheaf.map_comp]; congr 1
  have hres_eq : B.presheaf.map (homOfLE (inf_le_right : V i ⊓ W ≤ W)).op a =
      B.presheaf.map (homOfLE (inf_le_right : V i ⊓ W ≤ W)).op b := by
    rw [← ConcreteCategory.congr_hom hrew a, ← ConcreteCategory.congr_hom hrew b]
    simp only [ConcreteCategory.comp_apply, ha_eq]
  change B.presheaf.germ W x hxW a = B.presheaf.germ W x hxW b
  rw [← B.presheaf.germ_res_apply (homOfLE (inf_le_right : V i ⊓ W ≤ W)) x ⟨hxVi, hxW⟩ a,
    ← B.presheaf.germ_res_apply (homOfLE (inf_le_right : V i ⊓ W ≤ W)) x ⟨hxVi, hxW⟩ b, hres_eq]

/-- **Local-section criterion for geometric quotients of locally ringed spaces.** Let `pA : A ⟶ B`
be an `L`-invariant morphism whose underlying map is a geometric quotient and topological quotient
map. If an open cover `{Vᵢ}` of `B` admits local sections `sᵢ : B.restrict Vᵢ ⟶ A` such that every
`L`-invariant section `φ ∈ 𝒪_A(pA⁻¹(W))^L` is recovered on `pA⁻¹(Vᵢ ⊓ W)` by pulling back `sᵢ^*(φ)`
along `pA`, then `pA` is an `IsLRSGeometricQuotient` (hence an `IsLRSCategoricalQuotient`). -/
theorem isLRSGeometricQuotient_of_localSections (σA : L →* Aut A) {pA : A ⟶ B}
    (hpA_inv : IsInvariantHom σA pA)
    (hpA_geom : @PaperLib.MulAction.IsGeometricQuotient L A B _ (mulActionOfAut σA) pA.base)
    (hpA_quot : Topology.IsQuotientMap pA.base)
    {ι : Type*} (V : ι → Opens B) (hV_cover : ⨆ i, V i = ⊤)
    (s : ∀ i, B.restrict (V i).isOpenEmbedding ⟶ A)
    (hs : ∀ i, s i ≫ pA = B.ofRestrict (V i).isOpenEmbedding)
    (hsec_retract : ∀ (W : Opens B) (φ : A.presheaf.obj (op ((Opens.map pA.base).obj W))),
      φ ∈ invariantSectionSubring σA pA hpA_inv W →
      ∀ i,
        let Hi := LocallyRingedSpace.IsOpenImmersion.ofRestrict B (V i).isOpenEmbedding
        let Wi : Opens (B.restrict (V i).isOpenEmbedding) :=
          (Opens.map (B.ofRestrict (V i).isOpenEmbedding).base).obj W
        let hle : (Opens.map (s i).base).obj ((Opens.map pA.base).obj W) = Wi := by
          ext ⟨b, hb⟩
          have hb' : pA.base ((s i).base ⟨b, hb⟩) = b :=
            ConcreteCategory.congr_hom (congrArg (fun k ↦ k.base) (hs i)) ⟨b, hb⟩
          change pA.base ((s i).base ⟨b, hb⟩) ∈ W ↔ b ∈ W; rw [hb']
        let ψi : B.presheaf.obj (op (V i ⊓ W)) :=
          B.presheaf.map (eqToHom (openEmbedding_inter_eq (V i) W).symm).op
            (Hi.invApp _ Wi
              ((B.restrict (V i).isOpenEmbedding).presheaf.map (eqToHom hle.symm).op
                ((s i).c.app (op ((Opens.map pA.base).obj W)) φ)))
        pA.c.app (op (V i ⊓ W)) ψi =
          A.presheaf.map ((Opens.map pA.base).map (homOfLE inf_le_right)).op φ) :
    IsLRSGeometricQuotient σA pA := by
  refine ⟨hpA_geom, hpA_inv, hpA_quot, fun W ↦
    ⟨injective_c_app_of_localSections V hV_cover s hs W, fun φ hφ ↦ ?_⟩⟩
  let U : ι → Opens B := fun i ↦ V i ⊓ W
  have hW_le_sup : W ≤ ⨆ i, U i := fun x hxW ↦ by
    obtain ⟨i, hxVi⟩ := Opens.mem_iSup.mp (show x ∈ (⨆ i, V i : Opens B) from hV_cover.symm ▸ ⟨⟩)
    exact Opens.mem_iSup.mpr ⟨i, hxVi, hxW⟩
  let ψ : ∀ i, B.presheaf.obj (op (U i)) := fun i ↦
    let Hi := LocallyRingedSpace.IsOpenImmersion.ofRestrict B (V i).isOpenEmbedding
    let Wi := (Opens.map (B.ofRestrict (V i).isOpenEmbedding).base).obj W
    let hle : (Opens.map (s i).base).obj ((Opens.map pA.base).obj W) = Wi := by
      ext ⟨b, hb⟩
      have hb' : pA.base ((s i).base ⟨b, hb⟩) = b :=
        ConcreteCategory.congr_hom (congrArg (fun k ↦ k.base) (hs i)) ⟨b, hb⟩
      change pA.base ((s i).base ⟨b, hb⟩) ∈ W ↔ b ∈ W; rw [hb']
    B.presheaf.map (eqToHom (openEmbedding_inter_eq (V i) W).symm).op
      (Hi.invApp _ Wi ((B.restrict (V i).isOpenEmbedding).presheaf.map (eqToHom hle.symm).op
        ((s i).c.app (op ((Opens.map pA.base).obj W)) φ)))
  have hψ_pull : ∀ i, pA.c.app (op (U i)) (ψ i) =
      A.presheaf.map ((Opens.map pA.base).map (homOfLE (inf_le_right : U i ≤ W))).op φ :=
    fun i ↦ hsec_retract W φ hφ i
  have hcompat : TopCat.Presheaf.IsCompatible B.presheaf U ψ := fun i j ↦ by
    apply injective_c_app_of_localSections V hV_cover s hs (U i ⊓ U j)
    have hi := ConcreteCategory.congr_hom
      (pA.c.naturality (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op) (ψ i)
    have hj := ConcreteCategory.congr_hom
      (pA.c.naturality (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op) (ψ j)
    change pA.c.app (op (U i ⊓ U j)) (B.presheaf.map ((U i).infLELeft (U j)).op (ψ i)) = _ at hi
    change pA.c.app (op (U i ⊓ U j)) (B.presheaf.map ((U i).infLERight (U j)).op (ψ j)) = _ at hj
    rw [hi, hj]
    change A.presheaf.map _ (pA.c.app (op (U i)) (ψ i)) =
      A.presheaf.map _ (pA.c.app (op (U j)) (ψ j))
    rw [hψ_pull i, hψ_pull j, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← A.presheaf.map_comp, ← A.presheaf.map_comp]; rfl
  obtain ⟨tW, htW, _⟩ :=
    B.sheaf.existsUnique_gluing' U W (fun _ ↦ homOfLE inf_le_right) hW_le_sup ψ hcompat
  refine ⟨tW, TopCat.Presheaf.section_ext A.sheaf ((Opens.map pA.base).obj W) _ φ fun a haW ↦ ?_⟩
  obtain ⟨i, hpaUi⟩ := Opens.mem_iSup.mp (hW_le_sup haW)
  have hci := ConcreteCategory.congr_hom (pA.c.naturality (homOfLE (inf_le_right : U i ≤ W)).op) tW
  change pA.c.app (op (U i)) (B.presheaf.map (homOfLE (inf_le_right : U i ≤ W)).op tW) =
    A.presheaf.map ((Opens.map pA.base).map (homOfLE (inf_le_right : U i ≤ W))).op
      (pA.c.app (op W) tW) at hci
  have hres_tW : B.presheaf.map (homOfLE (inf_le_right : U i ≤ W)).op tW = ψ i := htW i
  change A.presheaf.germ ((Opens.map pA.base).obj W) a haW (pA.c.app (op W) tW) =
    A.presheaf.germ ((Opens.map pA.base).obj W) a haW φ
  rw [← A.presheaf.germ_res_apply ((Opens.map pA.base).map (homOfLE inf_le_right)) a hpaUi _,
    ← A.presheaf.germ_res_apply ((Opens.map pA.base).map (homOfLE inf_le_right)) a hpaUi φ,
    ← hci, hres_tW, hψ_pull i]

end LocalSectionSubspaceQuotient

/-! ### Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

private theorem nontrivial_intUnits : Nontrivial ℤˣ := ⟨1, -1, by decide⟩

private instance instIsPrimeSpanTwoInt : (Ideal.span {(2 : ℤ)}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)

private theorem nontrivial_specInt :
    Nontrivial (Spec.locallyRingedSpaceObj (CommRingCat.of ℤ)) := by
  refine ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, ⟨Ideal.span {(2 : ℤ)}, instIsPrimeSpanTwoInt⟩, fun h ↦ ?_⟩⟩
  have h' : (Ideal.span {(2 : ℤ)} : Ideal ℤ) = ⊥ := congrArg PrimeSpectrum.asIdeal h.symm
  have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := h' ▸ Ideal.subset_span rfl
  rw [Ideal.mem_bot] at h2; omega

private def minimalPrimeFst : PrimeSpectrum (ℤ × ℤ) :=
  PrimeSpectrum.comap (RingHom.fst ℤ ℤ) ⟨⊥, Ideal.isPrime_bot⟩

private def minimalPrimeSnd : PrimeSpectrum (ℤ × ℤ) :=
  PrimeSpectrum.comap (RingHom.snd ℤ ℤ) ⟨⊥, Ideal.isPrime_bot⟩

private theorem minimalPrimeFst_ne_snd : minimalPrimeFst ≠ minimalPrimeSnd := fun h ↦ by
  have hmem : ((0 : ℤ), (1 : ℤ)) ∈ minimalPrimeSnd.asIdeal := h ▸ Ideal.zero_mem (⊥ : Ideal ℤ)
  exact one_ne_zero (Ideal.mem_bot.mp (show (1 : ℤ) ∈ (⊥ : Ideal ℤ) from hmem))

private theorem nontrivial_specIntProdInt :
    Nontrivial (Spec.locallyRingedSpaceObj (CommRingCat.of (ℤ × ℤ))) :=
  ⟨⟨minimalPrimeFst, minimalPrimeSnd, minimalPrimeFst_ne_snd⟩⟩

private noncomputable def prodSwapAut :
    ℤˣ →* Aut (Spec.locallyRingedSpaceObj (CommRingCat.of (ℤ × ℤ))) where
  toFun u :=
    if u = 1 then 1
    else .of (Spec.toLocallyRingedSpace.mapIso (RingEquiv.prodComm.toCommRingCatIso.op))
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp
    · simp
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      have hmul : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := by decide
      simp only [hmul, ↓reduceIte, hne]; ext : 2
      simp only [Aut.one_asIso, Iso.refl_hom, Aut.mul_asIso]
      change 𝟙 (Spec.toLocallyRingedSpace.obj (op (CommRingCat.of (ℤ × ℤ)))) =
        Spec.toLocallyRingedSpace.map RingEquiv.prodComm.toCommRingCatIso.hom.op ≫
          Spec.toLocallyRingedSpace.map RingEquiv.prodComm.toCommRingCatIso.hom.op
      rw [← Functor.map_comp]
      have hcomp : RingEquiv.prodComm.toCommRingCatIso.hom.op ≫
          RingEquiv.prodComm.toCommRingCatIso.hom.op = 𝟙 (op (CommRingCat.of (ℤ × ℤ))) := by
        apply Quiver.Hom.unop_inj; ext ⟨a, b⟩ <;> rfl
      rw [hcomp, CategoryTheory.Functor.map_id]

private noncomputable def specProdToSpecInt :
    Spec.locallyRingedSpaceObj (CommRingCat.of (ℤ × ℤ)) ⟶
      Spec.locallyRingedSpaceObj (CommRingCat.of ℤ) :=
  Spec.locallyRingedSpaceMap (CommRingCat.ofHom (RingHom.prod (RingHom.id ℤ) (RingHom.id ℤ)))

private theorem specProdToSpecInt_eq_on_minimal :
    specProdToSpecInt.base minimalPrimeFst = specProdToSpecInt.base minimalPrimeSnd := by
  apply PrimeSpectrum.ext; ext n; rfl

/-- Positive non-vacuity witness for `IsInvariantHom`: `𝟙 (Spec ℤ)` under trivial `ℤˣ`-action. -/
theorem exists_nontrivial_isInvariantHom :
    ∃ (L : Type) (_ : Group L) (X Y : LocallyRingedSpace.{0}) (σ : L →* Aut X) (f : X ⟶ Y),
      Nontrivial L ∧ Nontrivial X ∧ Nontrivial Y ∧ IsInvariantHom σ f :=
  ⟨ℤˣ, inferInstance, _, _, (1 : ℤˣ →* Aut (Spec.locallyRingedSpaceObj (CommRingCat.of ℤ))), 𝟙 _,
    nontrivial_intUnits, nontrivial_specInt, nontrivial_specInt, fun _ ↦ by simp⟩

/-- Negative witness for `IsInvariantHom`: `𝟙 (Spec (ℤ × ℤ))` is not invariant under swap. -/
theorem exists_nontrivial_not_isInvariantHom :
    ∃ (L : Type) (_ : Group L) (X Y : LocallyRingedSpace.{0}) (σ : L →* Aut X) (f : X ⟶ Y),
      Nontrivial L ∧ Nontrivial X ∧ Nontrivial Y ∧ ¬ IsInvariantHom σ f := by
  let X0 : LocallyRingedSpace.{0} := Spec.locallyRingedSpaceObj (CommRingCat.of (ℤ × ℤ))
  refine ⟨ℤˣ, inferInstance, X0, X0, prodSwapAut, 𝟙 X0,
    nontrivial_intUnits, nontrivial_specIntProdInt, nontrivial_specIntProdInt, fun hinv ↦ ?_⟩
  have hbase : (prodSwapAut (-1)).asIso.hom.base minimalPrimeFst = minimalPrimeFst :=
    ConcreteCategory.congr_hom (congrArg (fun k : X0 ⟶ X0 ↦ k.base)
      (by simpa only [Category.comp_id] using hinv (-1))) minimalPrimeFst
  change PrimeSpectrum.comap RingEquiv.prodComm.toRingHom minimalPrimeFst = minimalPrimeFst at hbase
  have hswap : PrimeSpectrum.comap RingEquiv.prodComm.toRingHom minimalPrimeFst = minimalPrimeSnd :=
    by apply PrimeSpectrum.ext; ext ⟨a, b⟩; rfl
  exact minimalPrimeFst_ne_snd (hswap.symm.trans hbase).symm

/-- Under the trivial `L`-action `1 : L →* Aut X`, `𝟙 X` is an `IsLRSGeometricQuotient`. -/
theorem isLRSGeometricQuotient_id_of_trivial {L : Type*} [Group L] (X : LocallyRingedSpace.{u}) :
    IsLRSGeometricQuotient (1 : L →* Aut X) (𝟙 X) := by
  refine ⟨?_, fun _ ↦ by simp, Topology.IsQuotientMap.id,
    fun _ ↦ ⟨Function.injective_id, fun s _ ↦ ⟨s, rfl⟩⟩⟩
  let _ : MulAction L X := mulActionOfAut (1 : L →* Aut X)
  refine PaperLib.MulAction.isGeometricQuotient_iff.mpr ⟨Function.surjective_id, fun x₁ x₂ ↦
    ⟨fun h ↦ by have hx : x₁ = x₂ := h; rw [hx]; exact MulAction.mem_orbit_self x₂,
     fun horb ↦ by obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp horb; rfl⟩⟩

/-- Positive non-vacuity witness for `IsLRSGeometricQuotient`. -/
theorem exists_nontrivial_isLRSGeometricQuotient :
    ∃ (L : Type) (_ : Group L) (X Q : LocallyRingedSpace.{0}) (σ : L →* Aut X) (p : X ⟶ Q),
      Nontrivial L ∧ Nontrivial X ∧ Nontrivial Q ∧ IsLRSGeometricQuotient σ p :=
  ⟨ℤˣ, inferInstance, _, _, (1 : ℤˣ →* Aut (Spec.locallyRingedSpaceObj (CommRingCat.of ℤ))), 𝟙 _,
    nontrivial_intUnits, nontrivial_specInt, nontrivial_specInt,
    isLRSGeometricQuotient_id_of_trivial _⟩

/-- Positive non-vacuity witness for `IsLRSCategoricalQuotient`. -/
theorem exists_nontrivial_isLRSCategoricalQuotient :
    ∃ (L : Type) (_ : Group L) (X Q : LocallyRingedSpace.{0}) (σ : L →* Aut X) (p : X ⟶ Q),
      Nontrivial L ∧ Nontrivial X ∧ Nontrivial Q ∧ IsLRSCategoricalQuotient σ p :=
  ⟨ℤˣ, inferInstance, _, _, (1 : ℤˣ →* Aut (Spec.locallyRingedSpaceObj (CommRingCat.of ℤ))), 𝟙 _,
    nontrivial_intUnits, nontrivial_specInt, nontrivial_specInt,
    (isLRSGeometricQuotient_id_of_trivial _).isLRSCategoricalQuotient⟩

/-- Negative witness for `IsLRSGeometricQuotient`: diagonal `Spec (ℤ × ℤ) ⟶ Spec ℤ` under trivial
`ℤˣ`-action is invariant but not a geometric quotient. -/
theorem exists_nontrivial_not_isLRSGeometricQuotient :
    ∃ (L : Type) (_ : Group L) (X Q : LocallyRingedSpace.{0}) (σ : L →* Aut X) (p : X ⟶ Q),
      Nontrivial L ∧ Nontrivial X ∧ Nontrivial Q ∧
        IsInvariantHom σ p ∧ ¬ IsLRSGeometricQuotient σ p := by
  let X0 : LocallyRingedSpace.{0} := Spec.locallyRingedSpaceObj (CommRingCat.of (ℤ × ℤ))
  refine ⟨ℤˣ, inferInstance, X0, Spec.locallyRingedSpaceObj (CommRingCat.of ℤ),
    1, specProdToSpecInt, nontrivial_intUnits, nontrivial_specIntProdInt, nontrivial_specInt,
    fun _ ↦ by simp, fun hgeom ↦ ?_⟩
  let _ : MulAction ℤˣ X0 := mulActionOfAut (1 : ℤˣ →* Aut X0)
  obtain ⟨_, hg⟩ := MulAction.mem_orbit_iff.mp
    (PaperLib.MulAction.IsGeometricQuotient.eq_iff_mem_orbit
      hgeom.isGeometricQuotient_base |>.mp specProdToSpecInt_eq_on_minimal)
  exact minimalPrimeFst_ne_snd hg.symm

/-- Negative witness for `IsLRSCategoricalQuotient`: diagonal `Spec (ℤ × ℤ) ⟶ Spec ℤ` under
trivial `ℤˣ`-action is invariant but not a categorical quotient. -/
theorem exists_nontrivial_not_isLRSCategoricalQuotient :
    ∃ (L : Type) (_ : Group L) (X Q : LocallyRingedSpace.{0}) (σ : L →* Aut X) (p : X ⟶ Q),
      Nontrivial L ∧ Nontrivial X ∧ Nontrivial Q ∧
        IsInvariantHom σ p ∧ ¬ IsLRSCategoricalQuotient σ p := by
  let X0 : LocallyRingedSpace.{0} := Spec.locallyRingedSpaceObj (CommRingCat.of (ℤ × ℤ))
  refine ⟨ℤˣ, inferInstance, X0, Spec.locallyRingedSpaceObj (CommRingCat.of ℤ),
    1, specProdToSpecInt, nontrivial_intUnits, nontrivial_specIntProdInt, nontrivial_specInt,
    fun _ ↦ by simp, fun hcat ↦ ?_⟩
  obtain ⟨g, hg, _⟩ := hcat.existsUnique_comp_eq (f := 𝟙 X0) (fun _ ↦ by simp)
  have hgb := congrArg (fun k : X0 ⟶ X0 ↦ k.base) hg
  have hg1 : g.base (specProdToSpecInt.base minimalPrimeFst) = minimalPrimeFst :=
    ConcreteCategory.congr_hom hgb minimalPrimeFst
  have hg2 : g.base (specProdToSpecInt.base minimalPrimeSnd) = minimalPrimeSnd :=
    ConcreteCategory.congr_hom hgb minimalPrimeSnd
  exact minimalPrimeFst_ne_snd (by rw [← hg1, specProdToSpecInt_eq_on_minimal, hg2])

end Witnesses

end LocallyRingedSpace

end AlgebraicGeometry

end PaperLib

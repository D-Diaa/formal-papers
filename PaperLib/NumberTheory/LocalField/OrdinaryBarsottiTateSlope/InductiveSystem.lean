module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Rank
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Cokernel
import TauCeti.AlgebraicGeometry.GroupScheme.Degree
import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Affine
import TauCeti.AlgebraicGeometry.GroupScheme.KilledByRank
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Barsotti-Tate (p-Divisible) Groups as Inductive Systems

This module establishes the foundational theory of Barsotti-Tate (`p`-divisible) groups of
arbitrary height `h` over a commutative ring `R`, built directly on the canonical category
`TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)` of finite locally free
commutative group schemes over `Spec R`.

## Main definitions

- `PaperLib.BarsottiTate.FiniteGroupScheme R`: canonical abbreviation for
  `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)`.
- `PaperLib.BarsottiTate.zeroHom`, `addHom`, `negHom`, `nsmulHom`, `mulBy`: additive operations
  and multiplication-by-`n` endomorphisms on finite locally free commutative group schemes.
- `PaperLib.BarsottiTate.IsShortExact i π`: short exact sequence `0 → K →[i] G →[π] Q → 0`.
- `PaperLib.BarsottiTate.BarsottiTateGroup R p h`: Barsotti-Tate (`p`-divisible) group
  `G = (G_n)_{n ≥ 0}` of height `h` over `R` with base change `baseChange` and binary product
  `prod`.
- `PaperLib.BarsottiTate.BarsottiTateHom G H`, `BarsottiTateIso G H`, `BarsottiTateHom.IsIsogeny`:
  morphisms (with canonical `ℤ_[p]`-module structure), isomorphisms, and isogenies.

## Main results

- `PaperLib.BarsottiTate.IsShortExact.finrank_eq_mul`, `IsShortExact.baseChange`,
  `IsShortExact.prod`: multiplicative order formula, base change, and product preservation.
- `PaperLib.BarsottiTate.BarsottiTateHom.comm_proj`: automatic projection compatibility.
- `PaperLib.BarsottiTate.BarsottiTateHom.IsIsogeny.height_eq`: height invariance under isogeny.

## References

- J. Tate (1967), *p-divisible groups*, in Proc. Conf. Local Fields (Driebergen, 1966),
  Springer, 158-183.
- M. Demazure (1972), *Lectures on p-Divisible Groups*, Lecture Notes in Math. 302, Springer.
- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, Ch. I-II.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
open TauCeti.AlgebraicGeometry

universe u v w

public section

namespace PaperLib.BarsottiTate

/-- The canonical category of finite locally free commutative group schemes over `Spec R`. -/
abbrev FiniteGroupScheme (R : Type u) [CommRing R] : Type _ :=
  FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)

section FiniteGroupSchemeAPI

/-- Canonical full and faithful forgetful functor from `FiniteGroupScheme R` to
`Grp (Over (Spec R))`. -/
noncomputable abbrev forgetToGrp (R : Type u) [CommRing R] :
    FiniteGroupScheme R ⥤ Grp (Over (Spec (CommRingCat.of R))) :=
  (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι ⋙
    (affineGroupSchemeProperty (CommRingCat.of R)).ι

/-- The trivial group scheme `Spec R` bundled as an object of `FiniteGroupScheme R`. -/
@[expose] noncomputable def trivialObj (R : Type u) [CommRing R] : FiniteGroupScheme R :=
  ⟨⟨Grp.trivial (Over (Spec (CommRingCat.of R))),
      (affineGroupSchemeProperty_iff _).mpr
        (inferInstanceAs (IsAffine (Spec (CommRingCat.of R))))⟩,
    (finiteLocallyFreeCommAffineGroupSchemeProperty_iff _ _).mpr
      ⟨inferInstanceAs (IsFinite (𝟙 (Spec (CommRingCat.of R)))),
       inferInstanceAs (Flat (𝟙 (Spec (CommRingCat.of R)))),
       inferInstanceAs (LocallyOfFinitePresentation (𝟙 (Spec (CommRingCat.of R)))),
       inferInstanceAs (IsCommMonObj (𝟙_ (Over (Spec (CommRingCat.of R)))))⟩⟩

theorem isZero_trivialObj (R : Type u) [CommRing R] : IsZero (trivialObj R) := by
  have hff : (forgetToGrp R).FullyFaithful := .ofFullyFaithful _
  refine ⟨fun Y ↦ ⟨⟨hff.preimage 0⟩,
      fun g ↦ hff.map_injective ((Grp.isZero_trivial _).eq_of_src _ _)⟩,
    fun Y ↦ ⟨⟨hff.preimage 0⟩,
      fun g ↦ hff.map_injective ((Grp.isZero_trivial _).eq_of_tgt _ _)⟩⟩

/-- Canonical full and faithful functor embedding `FiniteGroupScheme R` into
`CommGrp (Over (Spec R))`. -/
@[expose] noncomputable def toCommGrp (R : Type u) [CommRing R] :
    FiniteGroupScheme R ⥤ CommGrp (Over (Spec (CommRingCat.of R))) where
  obj G := CommGrp.mk G.obj.obj.X
  map {G H} f := CommGrp.homMk ((forgetToGrp R).map f).hom.hom
  map_id G := by ext : 1; simp [CommGrp.homMk_hom_hom_hom]
  map_comp f g := by ext : 1; simp [CommGrp.homMk_hom_hom_hom]

/-- `toCommGrp R` is fully faithful. -/
noncomputable def fullyFaithfulToCommGrp (R : Type u) [CommRing R] :
    (toCommGrp R).FullyFaithful where
  preimage {G H} f := ObjectProperty.homMk (ObjectProperty.homMk f.hom)
  map_preimage {G H} f := by ext : 1; simp [toCommGrp, CommGrp.homMk_hom_hom_hom]
  preimage_map {G H} f := by
    apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
    ext : 1; simp [toCommGrp, CommGrp.homMk_hom_hom_hom]

variable {R : Type u} [CommRing R]

@[simp] theorem toCommGrp_map_hom_hom_hom {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    ((toCommGrp R).map f).hom.hom.hom = ((forgetToGrp R).map f).hom.hom := by
  simp [toCommGrp, CommGrp.homMk_hom_hom_hom]

theorem toCommGrp_map_injective {G H : FiniteGroupScheme R} :
    Function.Injective ((toCommGrp R).map (X := G) (Y := H)) :=
  fun _ _ h ↦ (fullyFaithfulToCommGrp R).map_injective h

/-- Zero morphism `G ⟶ H` in `FiniteGroupScheme R`. -/
noncomputable def zeroHom (G H : FiniteGroupScheme R) : G ⟶ H :=
  (fullyFaithfulToCommGrp R).preimage 0

/-- Pointwise sum of two morphisms of finite locally free commutative group schemes. -/
noncomputable def addHom {G H : FiniteGroupScheme R} (f g : G ⟶ H) : G ⟶ H :=
  (fullyFaithfulToCommGrp R).preimage ((toCommGrp R).map f + (toCommGrp R).map g)

/-- Negation of a morphism of finite locally free commutative group schemes. -/
noncomputable def negHom {G H : FiniteGroupScheme R} (f : G ⟶ H) : G ⟶ H :=
  (fullyFaithfulToCommGrp R).preimage (-(toCommGrp R).map f)

/-- Natural-number scalar multiple of a morphism of finite locally free commutative
group schemes. -/
noncomputable def nsmulHom {G H : FiniteGroupScheme R} (n : ℕ) (f : G ⟶ H) : G ⟶ H :=
  (fullyFaithfulToCommGrp R).preimage (n • (toCommGrp R).map f)

/-- Multiplication-by-`n` endomorphism `[n]_G : G ⟶ G`. -/
noncomputable def mulBy (G : FiniteGroupScheme R) (n : ℕ) : G ⟶ G := nsmulHom n (𝟙 G)

@[simp] theorem toCommGrp_map_zeroHom (G H : FiniteGroupScheme R) :
    (toCommGrp R).map (zeroHom G H) = 0 := (fullyFaithfulToCommGrp R).map_preimage 0
theorem forgetToGrp_map_zeroHom (G H : FiniteGroupScheme R) :
    (forgetToGrp R).map (zeroHom G H) = 0 := by
  ext : 1; rw [← toCommGrp_map_hom_hom_hom, toCommGrp_map_zeroHom, CommGrp.zero_hom_hom_hom]; rfl
@[simp] theorem zeroHom_comp {G H K : FiniteGroupScheme R} (g : H ⟶ K) :
    zeroHom G H ≫ g = zeroHom G K := toCommGrp_map_injective (by simp)
@[simp] theorem comp_zeroHom {G H K : FiniteGroupScheme R} (f : G ⟶ H) :
    f ≫ zeroHom H K = zeroHom G K := toCommGrp_map_injective (by simp)
@[simp] theorem toCommGrp_map_addHom {G H : FiniteGroupScheme R} (f g : G ⟶ H) :
    (toCommGrp R).map (addHom f g) = (toCommGrp R).map f + (toCommGrp R).map g :=
  (fullyFaithfulToCommGrp R).map_preimage _
@[simp] theorem toCommGrp_map_negHom {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    (toCommGrp R).map (negHom f) = -(toCommGrp R).map f :=
  (fullyFaithfulToCommGrp R).map_preimage _
@[simp] theorem toCommGrp_map_nsmulHom {G H : FiniteGroupScheme R} (n : ℕ) (f : G ⟶ H) :
    (toCommGrp R).map (nsmulHom n f) = n • (toCommGrp R).map f :=
  (fullyFaithfulToCommGrp R).map_preimage _
@[simp] theorem toCommGrp_map_mulBy (G : FiniteGroupScheme R) (n : ℕ) :
    (toCommGrp R).map (mulBy G n) = n • 𝟙 ((toCommGrp R).obj G) := by simp [mulBy]

@[simp] theorem addHom_zeroHom {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    addHom f (zeroHom G H) = f := toCommGrp_map_injective (by simp)
@[simp] theorem zeroHom_addHom {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    addHom (zeroHom G H) f = f := toCommGrp_map_injective (by simp)
theorem addHom_assoc {G H : FiniteGroupScheme R} (f g h : G ⟶ H) :
    addHom (addHom f g) h = addHom f (addHom g h) := toCommGrp_map_injective (by simp [add_assoc])
theorem addHom_comm {G H : FiniteGroupScheme R} (f g : G ⟶ H) : addHom f g = addHom g f :=
  toCommGrp_map_injective (by simp [add_comm])
@[simp] theorem negHom_addHom {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    addHom (negHom f) f = zeroHom G H := toCommGrp_map_injective (by simp)
theorem comp_addHom {G H K : FiniteGroupScheme R} (f : G ⟶ H) (g₁ g₂ : H ⟶ K) :
    f ≫ addHom g₁ g₂ = addHom (f ≫ g₁) (f ≫ g₂) :=
  toCommGrp_map_injective (by simp [Preadditive.comp_add])
theorem addHom_comp {G H K : FiniteGroupScheme R} (f₁ f₂ : G ⟶ H) (g : H ⟶ K) :
    addHom f₁ f₂ ≫ g = addHom (f₁ ≫ g) (f₂ ≫ g) :=
  toCommGrp_map_injective (by simp [Preadditive.add_comp])

@[simp] theorem nsmulHom_zero {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    nsmulHom 0 f = zeroHom G H := toCommGrp_map_injective (by simp)
@[simp] theorem nsmulHom_one {G H : FiniteGroupScheme R} (f : G ⟶ H) : nsmulHom 1 f = f :=
  toCommGrp_map_injective (by simp)
theorem nsmulHom_succ {G H : FiniteGroupScheme R} (n : ℕ) (f : G ⟶ H) :
    nsmulHom (n + 1) f = addHom (nsmulHom n f) f := toCommGrp_map_injective (by simp [add_nsmul])
theorem nsmulHom_add {G H : FiniteGroupScheme R} (m n : ℕ) (f : G ⟶ H) :
    nsmulHom (m + n) f = addHom (nsmulHom m f) (nsmulHom n f) :=
  toCommGrp_map_injective (by simp [add_nsmul])
theorem nsmulHom_mul {G H : FiniteGroupScheme R} (m n : ℕ) (f : G ⟶ H) :
    nsmulHom (m * n) f = nsmulHom m (nsmulHom n f) := toCommGrp_map_injective <| by
  simp only [toCommGrp_map_nsmulHom]; rw [mul_comm, mul_nsmul]
theorem nsmulHom_addHom {G H : FiniteGroupScheme R} (n : ℕ) (f g : G ⟶ H) :
    nsmulHom n (addHom f g) = addHom (nsmulHom n f) (nsmulHom n g) :=
  toCommGrp_map_injective (by simp)
theorem comp_nsmulHom {G H K : FiniteGroupScheme R} (f : G ⟶ H) (n : ℕ) (g : H ⟶ K) :
    f ≫ nsmulHom n g = nsmulHom n (f ≫ g) := toCommGrp_map_injective (by simp)
theorem nsmulHom_comp {G H K : FiniteGroupScheme R} (n : ℕ) (f : G ⟶ H) (g : H ⟶ K) :
    nsmulHom n f ≫ g = nsmulHom n (f ≫ g) := toCommGrp_map_injective (by simp)

@[simp] theorem mulBy_zero (G : FiniteGroupScheme R) : mulBy G 0 = zeroHom G G :=
  nsmulHom_zero (𝟙 G)
@[simp] theorem mulBy_one (G : FiniteGroupScheme R) : mulBy G 1 = 𝟙 G := nsmulHom_one (𝟙 G)
theorem mulBy_mul (G : FiniteGroupScheme R) (m n : ℕ) :
    mulBy G (m * n) = mulBy G m ≫ mulBy G n := by
  rw [mulBy, mulBy, mulBy, comp_nsmulHom, Category.comp_id, ← nsmulHom_mul, mul_comm]
theorem mulBy_naturality {G H : FiniteGroupScheme R} (f : G ⟶ H) (n : ℕ) :
    f ≫ mulBy H n = mulBy G n ≫ f := by
  rw [mulBy, mulBy, comp_nsmulHom, nsmulHom_comp, Category.comp_id, Category.id_comp]
theorem nsmulHom_eq_comp_mulBy {G H : FiniteGroupScheme R} (n : ℕ) (f : G ⟶ H) :
    nsmulHom n f = f ≫ mulBy H n := by rw [mulBy, comp_nsmulHom, Category.comp_id]
theorem nsmulHom_eq_mulBy_comp {G H : FiniteGroupScheme R} (n : ℕ) (f : G ⟶ H) :
    nsmulHom n f = mulBy G n ≫ f := by rw [mulBy, nsmulHom_comp, Category.id_comp]

/-- Deligne's killed-by-rank theorem on `FiniteGroupScheme R`: if `G` has constant order `n`
everywhere on `Spec R`, then `[n]_G = 0`. -/
theorem mulBy_eq_zero_of_finrank (G : FiniteGroupScheme R) {n : ℕ}
    (hn : ∀ s : Spec (CommRingCat.of R), G.obj.obj.X.hom.finrank s = n) :
    mulBy G n = zeroHom G G := by
  apply toCommGrp_map_injective; ext : 1
  rw [toCommGrp_map_mulBy, toCommGrp_map_zeroHom, CommGrp.nsmul_hom_hom_hom,
    CommGrp.zero_hom_hom_hom]
  let G' := (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj G
  exact FiniteFlatCommGroupScheme.pow_eq_one_of_finrank G' hn (𝟙 G'.toOver)

/-- If `mulBy G n = zeroHom G G`, then `nsmulHom m f` depends only on `m mod n`. -/
theorem nsmulHom_eq_of_modEq {G H : FiniteGroupScheme R} {n m₁ m₂ : ℕ}
    (hG : mulBy G n = zeroHom G G) (hm : m₁ ≡ m₂ [MOD n]) (f : G ⟶ H) :
    nsmulHom m₁ f = nsmulHom m₂ f := by
  have hker : nsmulHom n f = zeroHom G H := by rw [nsmulHom_eq_mulBy_comp, hG, zeroHom_comp]
  have hmul : ∀ k : ℕ, nsmulHom (k * n) f = zeroHom G H := fun k ↦ by
    rw [nsmulHom_mul, hker, nsmulHom_eq_comp_mulBy, zeroHom_comp]
  have hmod : ∀ m : ℕ, nsmulHom m f = nsmulHom (m % n) f := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m n, mul_comm]
    rw [nsmulHom_add, hmul (m / n), zeroHom_addHom]
  rw [hmod m₁, hmod m₂, hm]

theorem nsmulHom_eq_of_zmod_eq {G H : FiniteGroupScheme R} {n : ℕ}
    (hG : mulBy G n = zeroHom G G) {a b : ℕ} (hab : (a : ZMod n) = (b : ZMod n)) (f : G ⟶ H) :
    nsmulHom a f = nsmulHom b f :=
  nsmulHom_eq_of_modEq hG ((ZMod.natCast_eq_natCast_iff a b n).mp hab) f

/-- A finite locally free commutative group scheme of rank `1` everywhere is a zero object. -/
theorem isZero_of_finrank_eq_one (G : FiniteGroupScheme R)
    (h1 : ∀ s : Spec (CommRingCat.of R), G.obj.obj.X.hom.finrank s = 1) : IsZero G := by
  have hid : 𝟙 G = zeroHom G G := by rw [← mulBy_one G]; exact mulBy_eq_zero_of_finrank G h1
  refine ⟨fun Y ↦ ⟨{ default := zeroHom G Y, uniq := fun f ↦ ?_ }⟩,
    fun Y ↦ ⟨{ default := zeroHom Y G, uniq := fun f ↦ ?_ }⟩⟩
  · rw [← Category.id_comp f, hid, zeroHom_comp]
  · rw [← Category.comp_id f, hid, comp_zeroHom]

theorem isFinite_forgetToGrp_map {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    IsFinite ((forgetToGrp R).map f).hom.hom.left := by
  have hcomp : ((forgetToGrp R).map f).hom.hom.left ≫ H.obj.obj.X.hom = G.obj.obj.X.hom :=
    Over.w ((forgetToGrp R).map f).hom.hom
  have : IsFinite (((forgetToGrp R).map f).hom.hom.left ≫ H.obj.obj.X.hom) := by
    rw [hcomp]; infer_instance
  exact IsFinite.of_comp ((forgetToGrp R).map f).hom.hom.left H.obj.obj.X.hom

theorem locallyOfFinitePresentation_forgetToGrp_map {G H : FiniteGroupScheme R} (f : G ⟶ H) :
    LocallyOfFinitePresentation ((forgetToGrp R).map f).hom.hom.left := by
  have hcomp : ((forgetToGrp R).map f).hom.hom.left ≫ H.obj.obj.X.hom = G.obj.obj.X.hom :=
    Over.w ((forgetToGrp R).map f).hom.hom
  have : LocallyOfFinitePresentation (((forgetToGrp R).map f).hom.hom.left ≫ H.obj.obj.X.hom) := by
    rw [hcomp]; infer_instance
  exact locallyOfFinitePresentation_of_comp ((forgetToGrp R).map f).hom.hom.left H.obj.obj.X.hom

private lemma isIso_forgetToGrp_left {G H : FiniteGroupScheme R} (f : G ⟶ H) [IsIso f] :
    IsIso ((forgetToGrp R).map f).hom.hom.left :=
  Functor.map_isIso (forgetToGrp R ⋙ Grp.forget _ ⋙ Over.forget _) f

/-- For a flat morphism `f : G ⟶ H` in `FiniteGroupScheme R`, its scheme-theoretic kernel
`kernel ((forgetToGrp R).map f)` bundled as an object of `FiniteGroupScheme R`. -/
@[expose] noncomputable def kerObj {G H : FiniteGroupScheme R} (f : G ⟶ H)
    [Flat ((forgetToGrp R).map f).hom.hom.left] : FiniteGroupScheme R :=
  let f' := (forgetToGrp R).map f
  have : IsFinite f'.hom.hom.left := isFinite_forgetToGrp_map f
  have : LocallyOfFinitePresentation f'.hom.hom.left :=
    locallyOfFinitePresentation_forgetToGrp_map f
  have : IsCommMonObj ((forgetToGrp R).obj G).X := inferInstanceAs (IsCommMonObj G.obj.obj.X)
  have hfin : IsFinite (kernel f').X.hom := inferInstance
  have haff : IsAffine (kernel f').X.left := isAffine_of_isAffineHom (kernel f').X.hom
  have hcomm : IsCommMonObj (kernel f').X := GroupScheme.isCommMonObj_kernel f'
  ⟨⟨kernel f', (affineGroupSchemeProperty_iff _).mpr haff⟩,
    (finiteLocallyFreeCommAffineGroupSchemeProperty_iff _ _).mpr
      ⟨hfin, inferInstance, inferInstance, hcomm⟩⟩

/-- The canonical kernel inclusion `kerObj f ⟶ G` in `FiniteGroupScheme R`. -/
@[expose] noncomputable def kerι {G H : FiniteGroupScheme R} (f : G ⟶ H)
    [Flat ((forgetToGrp R).map f).hom.hom.left] : kerObj f ⟶ G :=
  ObjectProperty.homMk (ObjectProperty.homMk (kernel.ι ((forgetToGrp R).map f)))
theorem forgetToGrp_kerι {G H : FiniteGroupScheme R} (f : G ⟶ H)
    [Flat ((forgetToGrp R).map f).hom.hom.left] :
    (forgetToGrp R).map (kerι f) = kernel.ι ((forgetToGrp R).map f) := rfl
theorem kerι_comp {G H : FiniteGroupScheme R} (f : G ⟶ H)
    [Flat ((forgetToGrp R).map f).hom.hom.left] :
    kerι f ≫ f = zeroHom (kerObj f) H := by
  have hff : (forgetToGrp R).FullyFaithful := .ofFullyFaithful _
  apply hff.map_injective
  rw [Functor.map_comp, forgetToGrp_kerι, forgetToGrp_map_zeroHom]
  exact kernel.condition ((forgetToGrp R).map f)

end FiniteGroupSchemeAPI

section ShortExact

variable {R : Type u} [CommRing R]

/-- A genuine short exact sequence `0 → K →[i] G →[π] Q → 0` of finite locally free commutative
group schemes over `Spec R`: `i` is a closed immersion, `π` is flat and surjective (faithfully
flat), `i ≫ π = 0`, and `i` satisfies the universal property of the kernel of `π`. -/
structure IsShortExact {K G Q : FiniteGroupScheme R} (i : K ⟶ G) (π : G ⟶ Q) : Prop where
  comp_eq_zero : i ≫ π = zeroHom K Q
  isClosedImmersion_left : IsClosedImmersion ((forgetToGrp R).map i).hom.hom.left
  flat_right : Flat ((forgetToGrp R).map π).hom.hom.left
  surjective_right : Surjective ((forgetToGrp R).map π).hom.hom.left
  isKernel : ∀ {W : FiniteGroupScheme R} (u : W ⟶ G),
    u ≫ π = zeroHom W Q → ∃! l : W ⟶ K, l ≫ i = u

namespace IsShortExact

variable {K G Q : FiniteGroupScheme R} {i : K ⟶ G} {π : G ⟶ Q}

theorem mono_left (h : IsShortExact i π) : Mono i := by
  refine ⟨fun {W} u v huv ↦ ?_⟩
  have hu : (u ≫ i) ≫ π = zeroHom W Q := by rw [Category.assoc, h.comp_eq_zero, comp_zeroHom]
  obtain ⟨_, _, hluniq⟩ := h.isKernel (u ≫ i) hu
  exact (hluniq u rfl).trans (hluniq v huv.symm).symm

/-- `K` is canonically isomorphic to `kerObj π`, with `e.hom ≫ kerι π = i`. -/
theorem exists_iso_kerObj (h : IsShortExact i π) :
    have : Flat ((forgetToGrp R).map π).hom.hom.left := h.flat_right
    ∃ e : K ≅ kerObj π, e.hom ≫ kerι π = i := by
  have : Flat ((forgetToGrp R).map π).hom.hom.left := h.flat_right
  have hff : (forgetToGrp R).FullyFaithful := .ofFullyFaithful _
  have hi_grp : (forgetToGrp R).map i ≫ (forgetToGrp R).map π = 0 := by
    rw [← Functor.map_comp, h.comp_eq_zero, forgetToGrp_map_zeroHom]
  let toKer : K ⟶ kerObj π :=
    ObjectProperty.homMk (ObjectProperty.homMk
      (kernel.lift ((forgetToGrp R).map π) ((forgetToGrp R).map i) hi_grp))
  have htoKer : toKer ≫ kerι π = i :=
    hff.map_injective (kernel.lift_ι ((forgetToGrp R).map π) ((forgetToGrp R).map i) hi_grp)
  obtain ⟨fromKer, hfromKer, _⟩ := h.isKernel (kerι π) (kerι_comp π)
  have : Mono i := h.mono_left
  have : Mono (kerι π) := by
    apply (forgetToGrp R).mono_of_mono_map
    rw [forgetToGrp_kerι]; exact equalizer.ι_mono
  refine ⟨⟨toKer, fromKer, ?_, ?_⟩, htoKer⟩
  · apply (cancel_mono i).mp; rw [Category.assoc, hfromKer, htoKer, Category.id_comp]
  · apply (cancel_mono (kerι π)).mp; rw [Category.assoc, htoKer, hfromKer, Category.id_comp]

private noncomputable def isColimitKernelCofork_right (h : IsShortExact i π) :
    IsColimit (CokernelCofork.ofπ ((forgetToGrp R).map π)
      (kernel.condition ((forgetToGrp R).map π))) :=
  have : Flat ((forgetToGrp R).map π).hom.hom.left := h.flat_right
  have : Surjective ((forgetToGrp R).map π).hom.hom.left := h.surjective_right
  have : IsFinite ((forgetToGrp R).map π).hom.hom.left := isFinite_forgetToGrp_map π
  have : LocallyOfFinitePresentation ((forgetToGrp R).map π).hom.hom.left :=
    locallyOfFinitePresentation_forgetToGrp_map π
  GroupScheme.isColimitKernelCofork ((forgetToGrp R).map π)

theorem epi_right (h : IsShortExact i π) : Epi π :=
  Functor.epi_of_epi_map (forgetToGrp R) (Cofork.IsColimit.epi h.isColimitKernelCofork_right)

/-- Universal cokernel property of `π` in a short exact sequence `0 → K →[i] G →[π] Q → 0`. -/
theorem isCokernel (h : IsShortExact i π) {W : FiniteGroupScheme R} (u : G ⟶ W)
    (hu : i ≫ u = zeroHom K W) : ∃! l : Q ⟶ W, π ≫ l = u := by
  have : Flat ((forgetToGrp R).map π).hom.hom.left := h.flat_right
  have : Epi π := h.epi_right
  have hff : (forgetToGrp R).FullyFaithful := .ofFullyFaithful _
  obtain ⟨e, he⟩ := h.exists_iso_kerObj
  have hu' : kernel.ι ((forgetToGrp R).map π) ≫ (forgetToGrp R).map u = 0 := by
    have h1 : (forgetToGrp R).map e.hom ≫ (forgetToGrp R).map (kerι π) ≫
        (forgetToGrp R).map u = (forgetToGrp R).map e.hom ≫ 0 := by
      rw [← Category.assoc, ← Functor.map_comp, he, ← Functor.map_comp, hu,
        forgetToGrp_map_zeroHom, comp_zero]
    exact (cancel_epi ((forgetToGrp R).map e.hom)).mp h1
  let desc := CokernelCofork.IsColimit.desc' h.isColimitKernelCofork_right ((forgetToGrp R).map u)
    hu'
  have hdesc : π ≫ hff.preimage desc.1 = u := by
    apply hff.map_injective; rw [Functor.map_comp, hff.map_preimage]; exact desc.2
  exact ⟨hff.preimage desc.1, hdesc, fun l hl ↦ (cancel_epi π).mp (hl.trans hdesc.symm)⟩

/-- **Multiplicative rank formula.** For any short exact sequence `0 → K → G → Q → 0`,
`rk_x(G) = rk_x(K) * rk_x(Q)`. -/
theorem finrank_eq_mul (h : IsShortExact i π) (x : Spec (CommRingCat.of R)) :
    G.obj.obj.X.hom.finrank x = K.obj.obj.X.hom.finrank x * Q.obj.obj.X.hom.finrank x := by
  have : Flat ((forgetToGrp R).map π).hom.hom.left := h.flat_right
  have : IsFinite ((forgetToGrp R).map π).hom.hom.left := isFinite_forgetToGrp_map π
  have : LocallyOfFinitePresentation ((forgetToGrp R).map π).hom.hom.left :=
    locallyOfFinitePresentation_forgetToGrp_map π
  have hcomp : ((forgetToGrp R).map π).hom.hom.left ≫ Q.obj.obj.X.hom = G.obj.obj.X.hom :=
    Over.w ((forgetToGrp R).map π).hom.hom
  obtain ⟨e, _⟩ := h.exists_iso_kerObj
  have hK : (kernel ((forgetToGrp R).map π)).X.hom.finrank x = K.obj.obj.X.hom.finrank x := by
    have he : ((forgetToGrp R).map e.hom).hom.hom.left ≫ (kernel ((forgetToGrp R).map π)).X.hom =
        K.obj.obj.X.hom := Over.w ((forgetToGrp R).map e.hom).hom.hom
    have hIso : IsIso ((forgetToGrp R).map e.hom).hom.hom.left := isIso_forgetToGrp_left e.hom
    have hFl : Flat (kernel ((forgetToGrp R).map π)).X.hom :=
      inferInstanceAs (Flat (kerObj π).obj.obj.X.hom)
    have hFi : IsFinite (kernel ((forgetToGrp R).map π)).X.hom :=
      inferInstanceAs (IsFinite (kerObj π).obj.obj.X.hom)
    rw [← he]
    exact (congrFun (@Scheme.Hom.finrank_comp_left_of_isIso _ _ _
      ((forgetToGrp R).map e.hom).hom.hom.left (kernel ((forgetToGrp R).map π)).X.hom
      hIso hFl hFi) x).symm
  let f' := (forgetToGrp R).map π
  have hdeg : GroupScheme.degree f' x = K.obj.obj.X.hom.finrank x := by
    rw [GroupScheme.degree_apply, hK]
  have : Surjective f'.hom.hom.left := h.surjective_right
  have hfib : ∀ y : Q.obj.obj.X.left, Q.obj.obj.X.hom y = x →
      f'.hom.hom.left.finrank y = GroupScheme.degree f' x := fun y hy ↦ by
    rw [GroupScheme.finrank_hom_hom_left f' y]
    exact congrArg (GroupScheme.degree f') hy
  calc
    G.obj.obj.X.hom.finrank x = (f'.hom.hom.left ≫ Q.obj.obj.X.hom).finrank x := by rw [hcomp]
    _ = GroupScheme.degree f' x * Q.obj.obj.X.hom.finrank x :=
      Scheme.Hom.finrank_comp_of_fiber f'.hom.hom.left Q.obj.obj.X.hom hfib
    _ = K.obj.obj.X.hom.finrank x * Q.obj.obj.X.hom.finrank x := by rw [hdeg]

/-- Stability of short exact sequences under isomorphisms of the three terms. -/
theorem of_iso {K' G' Q' : FiniteGroupScheme R} {i' : K' ⟶ G'} {π' : G' ⟶ Q'}
    (h : IsShortExact i π) (eK : K ≅ K') (eG : G ≅ G') (eQ : Q ≅ Q')
    (hi : eK.hom ≫ i' = i ≫ eG.hom) (hπ : eG.hom ≫ π' = π ≫ eQ.hom) :
    IsShortExact i' π' := by
  have hcomp : i' ≫ π' = zeroHom K' Q' := by
    rw [← cancel_epi eK.hom, ← Category.assoc, hi, Category.assoc, hπ, ← Category.assoc,
      h.comp_eq_zero, zeroHom_comp, comp_zeroHom]
  have hi' : i' = (eK.inv ≫ i) ≫ eG.hom := by
    rw [Category.assoc, ← hi, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hπ' : π' = (eG.inv ≫ π) ≫ eQ.hom := by
    rw [Category.assoc, ← hπ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have : IsClosedImmersion ((forgetToGrp R).map i).hom.hom.left := h.isClosedImmersion_left
  have : Flat ((forgetToGrp R).map π).hom.hom.left := h.flat_right
  have : Surjective ((forgetToGrp R).map π).hom.hom.left := h.surjective_right
  have : IsIso ((forgetToGrp R).map eK.inv).hom.hom.left := isIso_forgetToGrp_left eK.inv
  have : IsIso ((forgetToGrp R).map eG.hom).hom.hom.left := isIso_forgetToGrp_left eG.hom
  have : IsIso ((forgetToGrp R).map eG.inv).hom.hom.left := isIso_forgetToGrp_left eG.inv
  have : IsIso ((forgetToGrp R).map eQ.hom).hom.hom.left := isIso_forgetToGrp_left eQ.hom
  refine ⟨hcomp, ?_, ?_, ?_, ?_⟩
  · rw [hi', Functor.map_comp, Functor.map_comp]
    change IsClosedImmersion
      ((((forgetToGrp R).map eK.inv).hom.hom.left ≫ ((forgetToGrp R).map i).hom.hom.left) ≫
        ((forgetToGrp R).map eG.hom).hom.hom.left)
    infer_instance
  · rw [hπ', Functor.map_comp, Functor.map_comp]
    change Flat
      ((((forgetToGrp R).map eG.inv).hom.hom.left ≫ ((forgetToGrp R).map π).hom.hom.left) ≫
        ((forgetToGrp R).map eQ.hom).hom.hom.left)
    infer_instance
  · rw [hπ', Functor.map_comp, Functor.map_comp]
    change Surjective
      ((((forgetToGrp R).map eG.inv).hom.hom.left ≫ ((forgetToGrp R).map π).hom.hom.left) ≫
        ((forgetToGrp R).map eQ.hom).hom.hom.left)
    infer_instance
  · intro W u hu
    have : Mono i := h.mono_left
    have : Mono i' := by rw [hi']; infer_instance
    have hu' : (u ≫ eG.inv) ≫ π = zeroHom W Q := (cancel_mono eQ.hom).mp <| by
      rw [Category.assoc, ← hπ, ← Category.assoc, Category.assoc u eG.inv eG.hom,
        Iso.inv_hom_id, Category.comp_id, hu, zeroHom_comp]
    obtain ⟨l, hl, _⟩ := h.isKernel (u ≫ eG.inv) hu'
    have hlift : (l ≫ eK.hom) ≫ i' = u := by
      rw [Category.assoc, hi, ← Category.assoc, hl, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    exact ⟨l ≫ eK.hom, hlift, fun l' hl' ↦ (cancel_mono i').mp (hl'.trans hlift.symm)⟩

end IsShortExact

end ShortExact

/-- Trivial short exact sequence `0 → 0 → 0 → 0 → 0`. -/
theorem IsShortExact.trivial (R : Type u) [CommRing R] :
    IsShortExact (zeroHom (trivialObj R) (trivialObj R))
      (zeroHom (trivialObj R) (trivialObj R)) := by
  have hzero : zeroHom (trivialObj R) (trivialObj R) = 𝟙 (trivialObj R) :=
    (isZero_trivialObj R).eq_of_src _ _
  have hid : ((forgetToGrp R).map (zeroHom (trivialObj R) (trivialObj R))).hom.hom.left =
      𝟙 (Spec (CommRingCat.of R)) := by rw [hzero, (forgetToGrp R).map_id]; rfl
  refine ⟨by simp, ?_, ?_, ?_, fun {W} _ _ ↦
    ⟨zeroHom W (trivialObj R), (isZero_trivialObj R).eq_of_tgt _ _,
      fun _ _ ↦ (isZero_trivialObj R).eq_of_tgt _ _⟩⟩
  · rw [hid]; exact inferInstanceAs (IsClosedImmersion (𝟙 (Spec (CommRingCat.of R))))
  · rw [hid]; exact inferInstanceAs (Flat (𝟙 (Spec (CommRingCat.of R))))
  · rw [hid]; exact inferInstanceAs (Surjective (𝟙 (Spec (CommRingCat.of R))))

section BaseChange

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S]

/-- Functorial base change `FiniteGroupScheme R ⥤ FiniteGroupScheme S` along `φ : R →+* S`. -/
noncomputable def baseChangeFiniteGroupScheme (φ : R →+* S) :
    FiniteGroupScheme R ⥤ FiniteGroupScheme S :=
  FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R) ⋙
    FiniteFlatCommGroupScheme.baseChangeFunctor (Spec.map (CommRingCat.ofHom φ)) ⋙
    FiniteFlatCommGroupScheme.toAffine (CommRingCat.of S)

/-- Natural isomorphism identifying `baseChangeFiniteGroupScheme φ ⋙ forgetToGrp S` with
`forgetToGrp R ⋙ (Over.pullback (Spec φ)).mapGrp`. -/
noncomputable def baseChangeForgetToGrpIso (φ : R →+* S) :
    baseChangeFiniteGroupScheme φ ⋙ forgetToGrp S ≅
      forgetToGrp R ⋙ (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp :=
  (Functor.isoWhiskerLeft (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R) ⋙
      FiniteFlatCommGroupScheme.baseChangeFunctor (Spec.map (CommRingCat.ofHom φ)))
    (FiniteFlatCommGroupScheme.toAffineCompιIso (CommRingCat.of S))) ≪≫
    (Functor.isoWhiskerLeft (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R))
      (FiniteFlatCommGroupScheme.baseChangeFunctorCompToGrpIso
        (Spec.map (CommRingCat.ofHom φ)))) ≪≫
    (Functor.isoWhiskerRight (FiniteFlatCommGroupScheme.fromAffineCompToGrpIso (CommRingCat.of R))
      (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp)

/-- Base change preserves fiberwise rank (`finrank`). -/
theorem baseChangeFiniteGroupScheme_finrank (φ : R →+* S) (G : FiniteGroupScheme R)
    (y : Spec (CommRingCat.of S)) :
    ((baseChangeFiniteGroupScheme φ).obj G).obj.obj.X.hom.finrank y =
      G.obj.obj.X.hom.finrank (Spec.map (CommRingCat.ofHom φ) y) := by
  have he : ((baseChangeForgetToGrpIso φ).app G).hom.hom.hom.left ≫
      pullback.snd G.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ)) =
      ((baseChangeFiniteGroupScheme φ).obj G).obj.obj.X.hom :=
    Over.w ((baseChangeForgetToGrpIso φ).app G).hom.hom.hom
  have hIso : IsIso ((baseChangeForgetToGrpIso φ).app G).hom.hom.hom.left :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) ((baseChangeForgetToGrpIso φ).app G).hom
  have hFl : Flat (pullback.snd G.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ))) := inferInstance
  have hFi : IsFinite (pullback.snd G.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ))) :=
    inferInstance
  rw [← he, congrFun (@Scheme.Hom.finrank_comp_left_of_isIso _ _ _
    ((baseChangeForgetToGrpIso φ).app G).hom.hom.hom.left
    (pullback.snd G.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ))) hIso hFl hFi) y]
  exact Scheme.Hom.finrank_pullback_snd G.obj.obj.X.hom (Spec.map (CommRingCat.ofHom φ)) y

/-- Base change preserves zero morphisms. -/
theorem baseChangeFiniteGroupScheme_map_zeroHom (φ : R →+* S) (G H : FiniteGroupScheme R) :
    (baseChangeFiniteGroupScheme φ).map (zeroHom G H) =
      zeroHom ((baseChangeFiniteGroupScheme φ).obj G) ((baseChangeFiniteGroupScheme φ).obj H) := by
  have hff : (forgetToGrp S).FullyFaithful := .ofFullyFaithful _
  apply hff.map_injective; rw [forgetToGrp_map_zeroHom]
  let α := baseChangeForgetToGrpIso φ
  have hnat := α.hom.naturality (zeroHom G H)
  change (forgetToGrp S).map ((baseChangeFiniteGroupScheme φ).map (zeroHom G H)) ≫ α.hom.app H =
    α.hom.app G ≫ (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.map
      ((forgetToGrp R).map (zeroHom G H)) at hnat
  rw [forgetToGrp_map_zeroHom, Functor.map_zero, comp_zero] at hnat
  exact (cancel_mono (α.hom.app H)).mp (by simpa using hnat)

open scoped Obj MonObj in
theorem baseChangeFiniteGroupScheme_map_addHom (φ : R →+* S) {G H : FiniteGroupScheme R}
    (f g : G ⟶ H) :
    (baseChangeFiniteGroupScheme φ).map (addHom f g) =
      addHom ((baseChangeFiniteGroupScheme φ).map f) ((baseChangeFiniteGroupScheme φ).map g) := by
  let s := Spec.map (CommRingCat.ofHom φ)
  let α := baseChangeForgetToGrpIso φ
  let αG : ((forgetToGrp S).obj ((baseChangeFiniteGroupScheme φ).obj G)).X ⟶
      (Over.pullback s).obj ((forgetToGrp R).obj G).X := (α.hom.app G).hom.hom
  let αH : ((forgetToGrp S).obj ((baseChangeFiniteGroupScheme φ).obj H)).X ⟶
      (Over.pullback s).obj ((forgetToGrp R).obj H).X := (α.hom.app H).hom.hom
  apply toCommGrp_map_injective; ext : 1
  rw [toCommGrp_map_addHom, CommGrp.add_hom_hom_hom, toCommGrp_map_hom_hom_hom,
    toCommGrp_map_hom_hom_hom, toCommGrp_map_hom_hom_hom]
  have hmono : Mono αH := Functor.map_mono (Grp.forget _) (α.hom.app H)
  apply (cancel_mono αH).mp
  have hnat : ∀ u : G ⟶ H,
      ((forgetToGrp S).map ((baseChangeFiniteGroupScheme φ).map u)).hom.hom ≫ αH =
      αG ≫ (Over.pullback s).map ((forgetToGrp R).map u).hom.hom := fun u ↦
    congrArg (fun k ↦ k.hom.hom) (α.hom.naturality u)
  have h1 := congrArg (Over.pullback s).homMonoidHom
    (CommGrp.add_hom_hom_hom ((toCommGrp R).map f) ((toCommGrp R).map g))
  rw [map_mul, ← toCommGrp_map_addHom, toCommGrp_map_hom_hom_hom, toCommGrp_map_hom_hom_hom,
    toCommGrp_map_hom_hom_hom] at h1
  change (Over.pullback s).map ((forgetToGrp R).map (addHom f g)).hom.hom =
      (Over.pullback s).map ((forgetToGrp R).map f).hom.hom *
        (Over.pullback s).map ((forgetToGrp R).map g).hom.hom at h1
  have hMon : IsMonHom αH := (α.hom.app H).hom.isMonHom_hom
  rw [hnat (addHom f g), h1, MonObj.comp_mul, ← hnat f, ← hnat g]
  exact (@MonObj.mul_comp _ _ _ _ _ _ _ _ _ _ αH hMon).symm

theorem baseChangeFiniteGroupScheme_map_nsmulHom (φ : R →+* S) {G H : FiniteGroupScheme R}
    (n : ℕ) (f : G ⟶ H) :
    (baseChangeFiniteGroupScheme φ).map (nsmulHom n f) =
      nsmulHom n ((baseChangeFiniteGroupScheme φ).map f) := by
  induction n with
  | zero => simp [baseChangeFiniteGroupScheme_map_zeroHom]
  | succ n ih =>
    rw [nsmulHom_succ, nsmulHom_succ, baseChangeFiniteGroupScheme_map_addHom, ih]

theorem baseChangeFiniteGroupScheme_map_mulBy (φ : R →+* S) (G : FiniteGroupScheme R) (n : ℕ) :
    (baseChangeFiniteGroupScheme φ).map (mulBy G n) =
      mulBy ((baseChangeFiniteGroupScheme φ).obj G) n := by
  rw [mulBy, mulBy, baseChangeFiniteGroupScheme_map_nsmulHom,
    (baseChangeFiniteGroupScheme φ).map_id]

private lemma morphismProperty_pullback_map_left (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {X Y Z W : Scheme.{u}} {g : X ⟶ W} {h : Y ⟶ W} {s : Z ⟶ W}
    (f : X ⟶ Y) (hfW : f ≫ h = g) (hf : P f) :
    P (pullback.map g s h s f (𝟙 Z) (𝟙 W) (by simpa using hfW.symm) (by simp)) := by
  have htop : IsPullback (pullback.fst g s)
      (pullback.map g s h s f (𝟙 Z) (𝟙 W) (by simpa using hfW.symm) (by simp))
      f (pullback.fst h s) :=
    IsPullback.of_bot
      (by simpa [hfW, pullback.lift_snd] using IsPullback.of_hasPullback g s)
      (by simp) (IsPullback.of_hasPullback h s)
  exact MorphismProperty.of_isPullback htop hf

private lemma baseChange_morphismProperty (φ : R →+* S) (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] [P.IsStableUnderBaseChange] {G H : FiniteGroupScheme R} (f : G ⟶ H)
    (hf : P ((forgetToGrp R).map f).hom.hom.left) :
    P ((forgetToGrp S).map ((baseChangeFiniteGroupScheme φ).map f)).hom.hom.left := by
  let s := Spec.map (CommRingCat.ofHom φ)
  let fL := ((forgetToGrp R).map f).hom.hom.left
  have hfW : fL ≫ H.obj.obj.X.hom = G.obj.obj.X.hom := Over.w ((forgetToGrp R).map f).hom.hom
  have hpull_eq : ((Over.pullback s).mapGrp.map ((forgetToGrp R).map f)).hom.hom.left =
      pullback.map G.obj.obj.X.hom s H.obj.obj.X.hom s fL (𝟙 _) (𝟙 _)
        (by simpa using hfW.symm) (by simp) := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact (pullback.lift_snd _ _ _).trans
        ((Category.comp_id _).symm.trans (pullback.lift_snd _ _ _).symm)
  have hpull : P (((Over.pullback s).mapGrp.map ((forgetToGrp R).map f)).hom.hom.left) := by
    rw [hpull_eq]; exact morphismProperty_pullback_map_left P fL hfW hf
  have hnat : ((forgetToGrp S).map ((baseChangeFiniteGroupScheme φ).map f)).hom.hom.left ≫
      ((baseChangeForgetToGrpIso φ).hom.app H).hom.hom.left =
      ((baseChangeForgetToGrpIso φ).hom.app G).hom.hom.left ≫
      ((Over.pullback s).mapGrp.map ((forgetToGrp R).map f)).hom.hom.left :=
    congrArg (fun k ↦ k.hom.hom.left) ((baseChangeForgetToGrpIso φ).hom.naturality f)
  have : IsIso ((baseChangeForgetToGrpIso φ).hom.app G).hom.hom.left :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) ((baseChangeForgetToGrpIso φ).hom.app G)
  have : IsIso ((baseChangeForgetToGrpIso φ).hom.app H).hom.hom.left :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) ((baseChangeForgetToGrpIso φ).hom.app H)
  have h1 : P (((forgetToGrp S).map ((baseChangeFiniteGroupScheme φ).map f)).hom.hom.left ≫
      ((baseChangeForgetToGrpIso φ).hom.app H).hom.hom.left) := by
    rw [hnat]; exact (P.cancel_left_of_respectsIso _ _).mpr hpull
  exact (P.cancel_right_of_respectsIso _
    ((baseChangeForgetToGrpIso φ).hom.app H).hom.hom.left).mp h1

/-- Base change preserves short exact sequences of finite locally free commutative group schemes. -/
theorem IsShortExact.baseChange (φ : R →+* S) {K G Q : FiniteGroupScheme R}
    {i : K ⟶ G} {π : G ⟶ Q} (h : IsShortExact i π) :
    IsShortExact ((baseChangeFiniteGroupScheme φ).map i)
      ((baseChangeFiniteGroupScheme φ).map π) := by
  let s := Spec.map (CommRingCat.ofHom φ)
  let α := baseChangeForgetToGrpIso φ
  have hcomp : (baseChangeFiniteGroupScheme φ).map i ≫
      (baseChangeFiniteGroupScheme φ).map π =
      zeroHom ((baseChangeFiniteGroupScheme φ).obj K) ((baseChangeFiniteGroupScheme φ).obj Q) := by
    rw [← Functor.map_comp, h.comp_eq_zero, baseChangeFiniteGroupScheme_map_zeroHom]
  refine ⟨hcomp,
    baseChange_morphismProperty φ (@IsClosedImmersion) i h.isClosedImmersion_left,
    baseChange_morphismProperty φ (@Flat) π h.flat_right,
    baseChange_morphismProperty φ (@Surjective) π h.surjective_right, ?_⟩
  have : Flat ((forgetToGrp R).map π).hom.hom.left := h.flat_right
  obtain ⟨eK, heK⟩ := h.exists_iso_kerObj
  let f' := (forgetToGrp R).map π
  let pf' := (Over.pullback s).mapGrp.map f'
  let hkb := GroupScheme.kernelBaseChangeIso s f'
  have hkb_ι : hkb.hom ≫ kernel.ι pf' = (Over.pullback s).mapGrp.map (kernel.ι f') :=
    GroupScheme.kernelBaseChangeIso_hom_comp_ι s f'
  let eK' : (forgetToGrp R).obj K ≅ kernel f' := (forgetToGrp R).mapIso eK
  let iso_ker : (forgetToGrp S).obj ((baseChangeFiniteGroupScheme φ).obj K) ≅ kernel pf' :=
    α.app K ≪≫ (Over.pullback s).mapGrp.mapIso eK' ≪≫ hkb
  have hiso_ι : iso_ker.hom ≫ kernel.ι pf' =
      (forgetToGrp S).map ((baseChangeFiniteGroupScheme φ).map i) ≫ α.hom.app G := by
    calc
      iso_ker.hom ≫ kernel.ι pf'
          = α.hom.app K ≫ (Over.pullback s).mapGrp.map eK'.hom ≫ (hkb.hom ≫ kernel.ι pf') := by
            simp only [iso_ker, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]; rfl
      _ = α.hom.app K ≫ (Over.pullback s).mapGrp.map (eK'.hom ≫ kernel.ι f') := by
            rw [hkb_ι, ← Functor.map_comp]
      _ = α.hom.app K ≫ (Over.pullback s).mapGrp.map ((forgetToGrp R).map i) := by
            have h1 : eK'.hom ≫ kernel.ι f' = (forgetToGrp R).map i := by
              change (forgetToGrp R).map eK.hom ≫ (forgetToGrp R).map (kerι π) = _
              rw [← Functor.map_comp, heK]
            rw [h1]
      _ = (forgetToGrp S).map ((baseChangeFiniteGroupScheme φ).map i) ≫ α.hom.app G :=
            (α.hom.naturality i).symm
  have hff : (forgetToGrp S).FullyFaithful := .ofFullyFaithful _
  have : Mono (kernel.ι pf') := equalizer.ι_mono
  have : Mono ((baseChangeFiniteGroupScheme φ).map i) := by
    apply (forgetToGrp S).mono_of_mono_map
    have : Mono ((forgetToGrp S).map ((baseChangeFiniteGroupScheme φ).map i) ≫ α.hom.app G) := by
      rw [← hiso_ι]; infer_instance
    exact mono_of_mono _ (α.hom.app G)
  intro W u hu
  have hu' : ((forgetToGrp S).map u ≫ α.hom.app G) ≫ pf' = 0 := by
    have hnatπ : (forgetToGrp S).map ((baseChangeFiniteGroupScheme φ).map π) ≫ α.hom.app Q =
        α.hom.app G ≫ pf' := α.hom.naturality π
    rw [Category.assoc, ← hnatπ, ← Category.assoc, ← Functor.map_comp, hu,
      forgetToGrp_map_zeroHom, zero_comp]
  let kl := kernel.lift pf' ((forgetToGrp S).map u ≫ α.hom.app G) hu'
  have hlift : hff.preimage (kl ≫ iso_ker.inv) ≫ (baseChangeFiniteGroupScheme φ).map i = u := by
    apply hff.map_injective
    apply (cancel_mono (α.hom.app G)).mp
    rw [Functor.map_comp, hff.map_preimage, Category.assoc, ← hiso_ι, Category.assoc,
      ← Category.assoc iso_ker.inv, Iso.inv_hom_id, Category.id_comp, kernel.lift_ι]
  exact ⟨hff.preimage (kl ≫ iso_ker.inv), hlift,
    fun l' hl' ↦ (cancel_mono ((baseChangeFiniteGroupScheme φ).map i)).mp (hl'.trans hlift.symm)⟩

end BaseChange

section BinaryProduct

variable {R : Type u} [CommRing R]

/-- Binary product `G ×_{Spec R} H` of finite locally free commutative group schemes over
`Spec R`. -/
@[expose] noncomputable def prodFiniteGroupScheme (G H : FiniteGroupScheme R) :
    FiniteGroupScheme R :=
  let P : Grp (Over (Spec (CommRingCat.of R))) := G.obj.obj ⊗ H.obj.obj
  have hfin : IsFinite P.X.hom := by
    change IsFinite (pullback.fst G.obj.obj.X.hom H.obj.obj.X.hom ≫ G.obj.obj.X.hom)
    infer_instance
  have hflat : Flat P.X.hom := by
    change Flat (pullback.fst G.obj.obj.X.hom H.obj.obj.X.hom ≫ G.obj.obj.X.hom)
    infer_instance
  have hlfp : LocallyOfFinitePresentation P.X.hom := by
    change LocallyOfFinitePresentation
      (pullback.fst G.obj.obj.X.hom H.obj.obj.X.hom ≫ G.obj.obj.X.hom)
    infer_instance
  have haff : IsAffine P.X.left := isAffine_of_isAffineHom P.X.hom
  have : IsCommMonObj G.obj.obj.X :=
    ((finiteLocallyFreeCommAffineGroupSchemeProperty_iff _ _).mp G.property).2.2.2
  have : IsCommMonObj H.obj.obj.X :=
    ((finiteLocallyFreeCommAffineGroupSchemeProperty_iff _ _).mp H.property).2.2.2
  have hcomm : IsCommMonObj P.X := ⟨by
    apply CartesianMonoidalCategory.hom_ext
    · have h1 : MonObj.mul ≫ SemiCartesianMonoidalCategory.fst G.obj.obj.X H.obj.obj.X =
          (SemiCartesianMonoidalCategory.fst G.obj.obj.X H.obj.obj.X ⊗ₘ
            SemiCartesianMonoidalCategory.fst G.obj.obj.X H.obj.obj.X) ≫ MonObj.mul :=
        (CartesianMonoidalCategory.fst G.obj.obj H.obj.obj).hom.isMonHom_hom.mul_hom
      rw [Category.assoc, h1, ← Category.assoc, ← BraidedCategory.braiding_naturality,
        Category.assoc, IsCommMonObj.mul_comm, ← h1]
    · have h2 : MonObj.mul ≫ SemiCartesianMonoidalCategory.snd G.obj.obj.X H.obj.obj.X =
          (SemiCartesianMonoidalCategory.snd G.obj.obj.X H.obj.obj.X ⊗ₘ
            SemiCartesianMonoidalCategory.snd G.obj.obj.X H.obj.obj.X) ≫ MonObj.mul :=
        (CartesianMonoidalCategory.snd G.obj.obj H.obj.obj).hom.isMonHom_hom.mul_hom
      rw [Category.assoc, h2, ← Category.assoc, ← BraidedCategory.braiding_naturality,
        Category.assoc, IsCommMonObj.mul_comm, ← h2]⟩
  ⟨⟨P, (affineGroupSchemeProperty_iff _).mpr haff⟩,
    (finiteLocallyFreeCommAffineGroupSchemeProperty_iff _ _).mpr ⟨hfin, hflat, hlfp, hcomm⟩⟩

/-- First projection `G × H ⟶ G`. -/
@[expose] noncomputable def prodFst (G H : FiniteGroupScheme R) : prodFiniteGroupScheme G H ⟶ G :=
  ObjectProperty.homMk (ObjectProperty.homMk (CartesianMonoidalCategory.fst G.obj.obj H.obj.obj))
/-- Second projection `G × H ⟶ H`. -/
@[expose] noncomputable def prodSnd (G H : FiniteGroupScheme R) : prodFiniteGroupScheme G H ⟶ H :=
  ObjectProperty.homMk (ObjectProperty.homMk (CartesianMonoidalCategory.snd G.obj.obj H.obj.obj))
/-- Universal lift `W ⟶ G × H` of morphisms `f : W ⟶ G` and `g : W ⟶ H`. -/
@[expose] noncomputable def prodLift {W G H : FiniteGroupScheme R} (f : W ⟶ G) (g : W ⟶ H) :
    W ⟶ prodFiniteGroupScheme G H :=
  ObjectProperty.homMk (ObjectProperty.homMk
    (CartesianMonoidalCategory.lift ((forgetToGrp R).map f) ((forgetToGrp R).map g)))
/-- Functorial product morphism `f × g : G₁ × H₁ ⟶ G₂ × H₂`. -/
noncomputable def prodMap {G₁ G₂ H₁ H₂ : FiniteGroupScheme R} (f : G₁ ⟶ G₂) (g : H₁ ⟶ H₂) :
    prodFiniteGroupScheme G₁ H₁ ⟶ prodFiniteGroupScheme G₂ H₂ :=
  prodLift (prodFst G₁ H₁ ≫ f) (prodSnd G₁ H₁ ≫ g)

@[simp] theorem prodLift_fst {W G H : FiniteGroupScheme R} (f : W ⟶ G) (g : W ⟶ H) :
    prodLift f g ≫ prodFst G H = f :=
  (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
    (CartesianMonoidalCategory.lift_fst ((forgetToGrp R).map f) ((forgetToGrp R).map g))
@[simp] theorem prodLift_snd {W G H : FiniteGroupScheme R} (f : W ⟶ G) (g : W ⟶ H) :
    prodLift f g ≫ prodSnd G H = g :=
  (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
    (CartesianMonoidalCategory.lift_snd ((forgetToGrp R).map f) ((forgetToGrp R).map g))
theorem prod_hom_ext {W G H : FiniteGroupScheme R} {u v : W ⟶ prodFiniteGroupScheme G H}
    (hfst : u ≫ prodFst G H = v ≫ prodFst G H) (hsnd : u ≫ prodSnd G H = v ≫ prodSnd G H) :
    u = v := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  apply CartesianMonoidalCategory.hom_ext
  · exact congrArg (forgetToGrp R).map hfst
  · exact congrArg (forgetToGrp R).map hsnd
@[simp] theorem prodMap_fst {G₁ G₂ H₁ H₂ : FiniteGroupScheme R} (f : G₁ ⟶ G₂) (g : H₁ ⟶ H₂) :
    prodMap f g ≫ prodFst G₂ H₂ = prodFst G₁ H₁ ≫ f := prodLift_fst _ _
@[simp] theorem prodMap_snd {G₁ G₂ H₁ H₂ : FiniteGroupScheme R} (f : G₁ ⟶ G₂) (g : H₁ ⟶ H₂) :
    prodMap f g ≫ prodSnd G₂ H₂ = prodSnd G₁ H₁ ≫ g := prodLift_snd _ _
@[simp] theorem prodMap_id (G H : FiniteGroupScheme R) :
    prodMap (𝟙 G) (𝟙 H) = 𝟙 (prodFiniteGroupScheme G H) := by apply prod_hom_ext <;> simp
theorem prodMap_comp {G₁ G₂ G₃ H₁ H₂ H₃ : FiniteGroupScheme R}
    (f₁ : G₁ ⟶ G₂) (f₂ : G₂ ⟶ G₃) (g₁ : H₁ ⟶ H₂) (g₂ : H₂ ⟶ H₃) :
    prodMap f₁ g₁ ≫ prodMap f₂ g₂ = prodMap (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  apply prod_hom_ext
  · rw [Category.assoc, prodMap_fst, ← Category.assoc, prodMap_fst, Category.assoc, prodMap_fst]
  · rw [Category.assoc, prodMap_snd, ← Category.assoc, prodMap_snd, Category.assoc, prodMap_snd]
theorem prodMap_mulBy (G H : FiniteGroupScheme R) (n : ℕ) :
    prodMap (mulBy G n) (mulBy H n) = mulBy (prodFiniteGroupScheme G H) n := by
  apply prod_hom_ext
  · rw [prodMap_fst, mulBy_naturality]
  · rw [prodMap_snd, mulBy_naturality]
private lemma prodMap_eqToHom {G₁ G₂ H₁ H₂ : FiniteGroupScheme R} (hG : G₁ = G₂) (hH : H₁ = H₂) :
    prodMap (eqToHom hG) (eqToHom hH) = eqToHom (by cases hG; cases hH; rfl) := by
  cases hG; cases hH; simp

/-- Multiplicative order formula for binary products: `rk_x(G × H) = rk_x(G) * rk_x(H)`. -/
theorem prodFiniteGroupScheme_finrank (G H : FiniteGroupScheme R)
    (x : Spec (CommRingCat.of R)) :
    (prodFiniteGroupScheme G H).obj.obj.X.hom.finrank x =
      G.obj.obj.X.hom.finrank x * H.obj.obj.X.hom.finrank x := by
  change (pullback.fst G.obj.obj.X.hom H.obj.obj.X.hom ≫ G.obj.obj.X.hom).finrank x = _
  rw [Scheme.Hom.finrank_comp_of_fiber (n := H.obj.obj.X.hom.finrank x)
    (pullback.fst G.obj.obj.X.hom H.obj.obj.X.hom) G.obj.obj.X.hom]
  · rw [mul_comm]
  · intro y hy; rw [Scheme.Hom.finrank_pullback_fst, hy]

private lemma prodMap_morphismProperty (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] {A₁ B₁ A₂ B₂ : FiniteGroupScheme R} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂)
    (hf : P ((forgetToGrp R).map f).hom.hom.left)
    (hg : P ((forgetToGrp R).map g).hom.hom.left) :
    P ((forgetToGrp R).map (prodMap f g)).hom.hom.left := by
  let fL := ((forgetToGrp R).map f).hom.hom.left
  let gL := ((forgetToGrp R).map g).hom.hom.left
  have hfW : fL ≫ B₁.obj.obj.X.hom = A₁.obj.obj.X.hom := Over.w ((forgetToGrp R).map f).hom.hom
  have hgW : gL ≫ B₂.obj.obj.X.hom = A₂.obj.obj.X.hom := Over.w ((forgetToGrp R).map g).hom.hom
  let m₁ := pullback.map A₁.obj.obj.X.hom A₂.obj.obj.X.hom B₁.obj.obj.X.hom A₂.obj.obj.X.hom
    fL (𝟙 _) (𝟙 _) (by simpa using hfW.symm) (by simp)
  let m₂ := pullback.map B₁.obj.obj.X.hom A₂.obj.obj.X.hom B₁.obj.obj.X.hom B₂.obj.obj.X.hom
    (𝟙 _) gL (𝟙 _) (by simp) (by simpa using hgW.symm)
  have hfac : ((forgetToGrp R).map (prodMap f g)).hom.hom.left = m₁ ≫ m₂ := by
    apply pullback.hom_ext
    · have h1 : ((forgetToGrp R).map (prodMap f g)).hom.hom.left ≫
          pullback.fst B₁.obj.obj.X.hom B₂.obj.obj.X.hom =
          pullback.fst A₁.obj.obj.X.hom A₂.obj.obj.X.hom ≫ fL :=
        congrArg (fun k ↦ ((forgetToGrp R).map k).hom.hom.left) (prodMap_fst f g)
      have h1' : (m₁ ≫ m₂) ≫ pullback.fst B₁.obj.obj.X.hom B₂.obj.obj.X.hom =
          pullback.fst A₁.obj.obj.X.hom A₂.obj.obj.X.hom ≫ fL := by
        simp [m₁, m₂, pullback.map]
      exact h1.trans h1'.symm
    · have h2 : ((forgetToGrp R).map (prodMap f g)).hom.hom.left ≫
          pullback.snd B₁.obj.obj.X.hom B₂.obj.obj.X.hom =
          pullback.snd A₁.obj.obj.X.hom A₂.obj.obj.X.hom ≫ gL :=
        congrArg (fun k ↦ ((forgetToGrp R).map k).hom.hom.left) (prodMap_snd f g)
      have h2' : (m₁ ≫ m₂) ≫ pullback.snd B₁.obj.obj.X.hom B₂.obj.obj.X.hom =
          pullback.snd A₁.obj.obj.X.hom A₂.obj.obj.X.hom ≫ gL := by
        simp [m₁, m₂, pullback.map]
      exact h2.trans h2'.symm
  rw [hfac]
  have hp1 : P m₁ := morphismProperty_pullback_map_left P fL hfW hf
  have hpb2 : IsPullback (pullback.snd B₁.obj.obj.X.hom A₂.obj.obj.X.hom) m₂ gL
      (pullback.snd B₁.obj.obj.X.hom B₂.obj.obj.X.hom) :=
    IsPullback.of_bot
      (by simpa [hgW, m₂] using (IsPullback.of_hasPullback B₁.obj.obj.X.hom A₂.obj.obj.X.hom).flip)
      (by simp [m₂]) (IsPullback.of_hasPullback B₁.obj.obj.X.hom B₂.obj.obj.X.hom).flip
  exact P.comp_mem _ _ hp1 (MorphismProperty.of_isPullback hpb2 hg)

/-- Product of two short exact sequences is a short exact sequence. -/
theorem IsShortExact.prod {K₁ G₁ Q₁ K₂ G₂ Q₂ : FiniteGroupScheme R}
    {i₁ : K₁ ⟶ G₁} {π₁ : G₁ ⟶ Q₁} {i₂ : K₂ ⟶ G₂} {π₂ : G₂ ⟶ Q₂}
    (h₁ : IsShortExact i₁ π₁) (h₂ : IsShortExact i₂ π₂) :
    IsShortExact (prodMap i₁ i₂) (prodMap π₁ π₂) := by
  have hcomp : prodMap i₁ i₂ ≫ prodMap π₁ π₂ =
      zeroHom (prodFiniteGroupScheme K₁ K₂) (prodFiniteGroupScheme Q₁ Q₂) := by
    apply prod_hom_ext
    · rw [Category.assoc, prodMap_fst, ← Category.assoc, prodMap_fst, Category.assoc,
        h₁.comp_eq_zero, comp_zeroHom, zeroHom_comp]
    · rw [Category.assoc, prodMap_snd, ← Category.assoc, prodMap_snd, Category.assoc,
        h₂.comp_eq_zero, comp_zeroHom, zeroHom_comp]
  refine ⟨hcomp,
    prodMap_morphismProperty (@IsClosedImmersion) i₁ i₂ h₁.isClosedImmersion_left
      h₂.isClosedImmersion_left,
    prodMap_morphismProperty (@Flat) π₁ π₂ h₁.flat_right h₂.flat_right,
    prodMap_morphismProperty (@Surjective) π₁ π₂ h₁.surjective_right h₂.surjective_right, ?_⟩
  have : Mono i₁ := h₁.mono_left
  have : Mono i₂ := h₂.mono_left
  have : Mono (prodMap i₁ i₂) := ⟨fun {W} u v huv ↦ by
    apply prod_hom_ext
    · apply (cancel_mono i₁).mp
      simpa [Category.assoc] using congrArg (· ≫ prodFst G₁ G₂) huv
    · apply (cancel_mono i₂).mp
      simpa [Category.assoc] using congrArg (· ≫ prodSnd G₁ G₂) huv⟩
  intro W u hu
  have hu₁ : (u ≫ prodFst G₁ G₂) ≫ π₁ = zeroHom W Q₁ := by
    rw [Category.assoc, ← prodMap_fst, ← Category.assoc, hu, zeroHom_comp]
  have hu₂ : (u ≫ prodSnd G₁ G₂) ≫ π₂ = zeroHom W Q₂ := by
    rw [Category.assoc, ← prodMap_snd, ← Category.assoc, hu, zeroHom_comp]
  obtain ⟨l₁, hl₁, _⟩ := h₁.isKernel (u ≫ prodFst G₁ G₂) hu₁
  obtain ⟨l₂, hl₂, _⟩ := h₂.isKernel (u ≫ prodSnd G₁ G₂) hu₂
  have hlift : prodLift l₁ l₂ ≫ prodMap i₁ i₂ = u := by
    apply prod_hom_ext
    · rw [Category.assoc, prodMap_fst, ← Category.assoc, prodLift_fst, hl₁]
    · rw [Category.assoc, prodMap_snd, ← Category.assoc, prodLift_snd, hl₂]
  exact ⟨prodLift l₁ l₂, hlift,
    fun l' hl' ↦ (cancel_mono (prodMap i₁ i₂)).mp (hl'.trans hlift.symm)⟩

end BinaryProduct

section InductiveSystem

/-- Iterated transition morphism `G_n ⟶ G_{n + m}`. -/
@[expose] noncomputable def inclAdd {R : Type u} [CommRing R] {level : ℕ → FiniteGroupScheme R}
    (incl : ∀ n, level n ⟶ level (n + 1)) (n : ℕ) : ∀ m, level n ⟶ level (n + m)
  | 0 => 𝟙 (level n)
  | m + 1 => inclAdd incl n m ≫ incl (n + m)

@[simp] theorem inclAdd_zero {R : Type u} [CommRing R] {level : ℕ → FiniteGroupScheme R}
    (incl : ∀ n, level n ⟶ level (n + 1)) (n : ℕ) : inclAdd incl n 0 = 𝟙 (level n) := rfl
@[simp] theorem inclAdd_succ {R : Type u} [CommRing R] {level : ℕ → FiniteGroupScheme R}
    (incl : ∀ n, level n ⟶ level (n + 1)) (n m : ℕ) :
    inclAdd incl n (m + 1) = inclAdd incl n m ≫ incl (n + m) := rfl
theorem inclAdd_one {R : Type u} [CommRing R] {level : ℕ → FiniteGroupScheme R}
    (incl : ∀ n, level n ⟶ level (n + 1)) (n : ℕ) : inclAdd incl n 1 = incl n := by simp [inclAdd]

/-- A **Barsotti-Tate (`p`-divisible) group** of height `h` over a commutative ring `R`. -/
structure BarsottiTateGroup (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] (h : ℕ) where
  /-- The `p^n`-torsion level `G_n = G[p^n]`. -/
  level : ℕ → FiniteGroupScheme R
  /-- The canonical transition inclusion `G_n ↪ G_{n + 1}`. -/
  incl : ∀ n : ℕ, level n ⟶ level (n + 1)
  /-- The canonical multiplication-by-`p^n` quotient projection `G_{n + m} ↠ G_m`. -/
  proj : ∀ n m : ℕ, level (n + m) ⟶ level m
  order_eq : ∀ (n : ℕ) (x : Spec (CommRingCat.of R)),
    (level n).obj.obj.X.hom.finrank x = p ^ (n * h)
  proj_comp_inclAdd : ∀ (n m : ℕ),
    proj n m ≫ inclAdd incl m n ≫ eqToHom (congrArg level (Nat.add_comm m n)) =
      mulBy (level (n + m)) (p ^ n)
  exact_seq : ∀ (n m : ℕ), IsShortExact (inclAdd incl n m) (proj n m)

namespace BarsottiTateGroup

/-- The trivial Barsotti-Tate group of height `0` over `R`. -/
noncomputable def trivial (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] :
    BarsottiTateGroup R p 0 where
  level _ := trivialObj R
  incl _ := zeroHom (trivialObj R) (trivialObj R)
  proj _ _ := zeroHom (trivialObj R) (trivialObj R)
  order_eq n x := by
    simp only [mul_zero, pow_zero]
    exact congrFun (Scheme.Hom.finrank_eq_one_of_isIso (𝟙 (Spec (CommRingCat.of R)))) x
  proj_comp_inclAdd _ _ := (isZero_trivialObj R).eq_of_src _ _
  exact_seq n m := by
    have hincl : PaperLib.BarsottiTate.inclAdd
        (fun _ : ℕ ↦ zeroHom (trivialObj R) (trivialObj R)) n m =
        zeroHom (trivialObj R) (trivialObj R) := (isZero_trivialObj R).eq_of_src _ _
    rw [hincl]; exact IsShortExact.trivial R

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] {h : ℕ}

/-- Iterated transition inclusion `G_n ↪ G_{n + m}`. -/
noncomputable abbrev inclAdd (G : BarsottiTateGroup R p h) (n m : ℕ) :
    G.level n ⟶ G.level (n + m) := PaperLib.BarsottiTate.inclAdd G.incl n m
theorem mono_inclAdd (G : BarsottiTateGroup R p h) (n m : ℕ) : Mono (G.inclAdd n m) :=
  (G.exact_seq n m).mono_left
theorem mono_incl (G : BarsottiTateGroup R p h) (n : ℕ) : Mono (G.incl n) := by
  simpa [PaperLib.BarsottiTate.inclAdd_one] using G.mono_inclAdd n 1
theorem epi_proj (G : BarsottiTateGroup R p h) (n m : ℕ) : Epi (G.proj n m) :=
  (G.exact_seq n m).epi_right
theorem isZero_level_zero (G : BarsottiTateGroup R p h) : IsZero (G.level 0) :=
  isZero_of_finrank_eq_one (G.level 0) fun x ↦ by simpa using G.order_eq 0 x
@[simp] theorem inclAdd_comp_proj (G : BarsottiTateGroup R p h) (n m : ℕ) :
    G.inclAdd n m ≫ G.proj n m = zeroHom (G.level n) (G.level m) := (G.exact_seq n m).comp_eq_zero

/-- Level `n` of a Barsotti-Tate group is killed by multiplication by `p^n`. -/
theorem mulBy_pow_level_eq_zero (G : BarsottiTateGroup R p h) (n : ℕ) :
    mulBy (G.level n) (p ^ n) = zeroHom (G.level n) (G.level n) := by
  have : Mono (G.incl n) := G.mono_incl n
  apply (cancel_mono (G.incl n)).mp
  rw [zeroHom_comp, ← mulBy_naturality, ← PaperLib.BarsottiTate.inclAdd_one G.incl n,
    ← G.proj_comp_inclAdd n 1, ← Category.assoc, ← Category.assoc, G.inclAdd_comp_proj,
    zeroHom_comp, zeroHom_comp]

theorem inclAdd_comp_mulBy (G : BarsottiTateGroup R p h) (n m : ℕ) :
    G.inclAdd n m ≫ mulBy (G.level (n + m)) (p ^ n) = zeroHom (G.level n) (G.level (n + m)) := by
  rw [mulBy_naturality, G.mulBy_pow_level_eq_zero n, zeroHom_comp]

/-- Exact identification `G_n ≅ G_{n+m}[p^n]`: `inclAdd n m` is the universal kernel of
`[p^n]` on `G_{n+m}`. -/
theorem inclAdd_isKernel_mulBy (G : BarsottiTateGroup R p h) (n m : ℕ)
    {W : FiniteGroupScheme R} (u : W ⟶ G.level (n + m))
    (hu : u ≫ mulBy (G.level (n + m)) (p ^ n) = zeroHom W (G.level (n + m))) :
    ∃! l : W ⟶ G.level n, l ≫ G.inclAdd n m = u := by
  have : Mono (G.inclAdd m n) := G.mono_inclAdd m n
  have hu' : u ≫ G.proj n m = zeroHom W (G.level m) := by
    apply (cancel_mono (G.inclAdd m n ≫ eqToHom (congrArg G.level (Nat.add_comm m n)))).mp
    rw [Category.assoc, G.proj_comp_inclAdd, zeroHom_comp, hu]
  exact (G.exact_seq n m).isKernel u hu'

theorem proj_unique (G : BarsottiTateGroup R p h) (n m : ℕ)
    (q : G.level (n + m) ⟶ G.level m)
    (hq : q ≫ G.inclAdd m n ≫ eqToHom (congrArg G.level (Nat.add_comm m n)) =
      mulBy (G.level (n + m)) (p ^ n)) : q = G.proj n m := by
  have : Mono (G.inclAdd m n) := G.mono_inclAdd m n
  apply (cancel_mono (G.inclAdd m n ≫ eqToHom (congrArg G.level (Nat.add_comm m n)))).mp
  rw [hq, G.proj_comp_inclAdd]

@[simp] theorem proj_zero_left (G : BarsottiTateGroup R p h) (m : ℕ) :
    G.proj 0 m = eqToHom (congrArg G.level (Nat.zero_add m)) := by
  apply (G.proj_unique 0 m _ ?_).symm; simp [mulBy_one]

private lemma map_eqToHom_level {S : Type u} [CommRing S] (F : FiniteGroupScheme R ⥤
    FiniteGroupScheme S) (G : BarsottiTateGroup R p h) {a b : ℕ} (hab : a = b) :
    F.map (eqToHom (congrArg G.level hab)) =
      eqToHom (congrArg (fun k ↦ F.obj (G.level k)) hab) := by cases hab; simp

private lemma inclAdd_map_functor {S : Type u} [CommRing S] (F : FiniteGroupScheme R ⥤
    FiniteGroupScheme S) (G : BarsottiTateGroup R p h) (a b : ℕ) :
    PaperLib.BarsottiTate.inclAdd (fun k ↦ F.map (G.incl k)) a b = F.map (G.inclAdd a b) := by
  induction b with | zero => simp | succ b ih => simp [ih, Functor.map_comp]

private lemma inclAdd_prodMap {h₁ h₂ : ℕ} (G : BarsottiTateGroup R p h₁)
    (H : BarsottiTateGroup R p h₂) (a b : ℕ) :
    PaperLib.BarsottiTate.inclAdd (fun k ↦ prodMap (G.incl k) (H.incl k)) a b =
      prodMap (G.inclAdd a b) (H.inclAdd a b) := by
  induction b with | zero => simp | succ b ih => simp [ih, prodMap_comp]

/-- Base change `G.baseChange φ` of a Barsotti-Tate group along `φ : R →+* S`. -/
@[expose] noncomputable def baseChange {S : Type u} [CommRing S] (G : BarsottiTateGroup R p h)
    (φ : R →+* S) : BarsottiTateGroup S p h where
  level n := (baseChangeFiniteGroupScheme φ).obj (G.level n)
  incl n := (baseChangeFiniteGroupScheme φ).map (G.incl n)
  proj n m := (baseChangeFiniteGroupScheme φ).map (G.proj n m)
  order_eq n y := by rw [baseChangeFiniteGroupScheme_finrank, G.order_eq]
  proj_comp_inclAdd n m := by
    rw [inclAdd_map_functor,
      ← map_eqToHom_level (baseChangeFiniteGroupScheme φ) G (Nat.add_comm m n),
      ← Functor.map_comp, ← Functor.map_comp, G.proj_comp_inclAdd n m,
      baseChangeFiniteGroupScheme_map_mulBy]
  exact_seq n m := by rw [inclAdd_map_functor]; exact (G.exact_seq n m).baseChange φ

/-- Binary product `G × H` of Barsotti-Tate groups of heights `h₁` and `h₂`. -/
@[expose] noncomputable def prod {h₁ h₂ : ℕ} (G : BarsottiTateGroup R p h₁)
    (H : BarsottiTateGroup R p h₂) : BarsottiTateGroup R p (h₁ + h₂) where
  level n := prodFiniteGroupScheme (G.level n) (H.level n)
  incl n := prodMap (G.incl n) (H.incl n)
  proj n m := prodMap (G.proj n m) (H.proj n m)
  order_eq n x := by
    rw [prodFiniteGroupScheme_finrank, G.order_eq, H.order_eq, ← pow_add, mul_add]
  proj_comp_inclAdd n m := by
    have heq : eqToHom (congrArg (fun k ↦ prodFiniteGroupScheme (G.level k) (H.level k))
        (Nat.add_comm m n)) =
        prodMap (eqToHom (congrArg G.level (Nat.add_comm m n)))
          (eqToHom (congrArg H.level (Nat.add_comm m n))) := by rw [prodMap_eqToHom]
    rw [inclAdd_prodMap, heq, prodMap_comp, prodMap_comp, G.proj_comp_inclAdd n m,
      H.proj_comp_inclAdd n m, prodMap_mulBy]
  exact_seq n m := by rw [inclAdd_prodMap]; exact (G.exact_seq n m).prod (H.exact_seq n m)

end BarsottiTateGroup

/-- A morphism `f : G ⟶ H` of Barsotti-Tate groups over `R`. -/
structure BarsottiTateHom {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] {h₁ h₂ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) where
  /-- Level-`n` morphism `G_n ⟶ H_n`. -/
  app : ∀ n : ℕ, G.level n ⟶ H.level n
  comm_incl : ∀ n : ℕ, app n ≫ H.incl n = G.incl n ≫ app (n + 1)

namespace BarsottiTateHom

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] {h₁ h₂ h₃ : ℕ}
variable {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
  {K : BarsottiTateGroup R p h₃}

@[ext] theorem ext {f g : BarsottiTateHom G H} (h : ∀ n, f.app n = g.app n) : f = g := by
  cases f; cases g; congr; exact funext h

theorem comm_inclAdd (f : BarsottiTateHom G H) (n m : ℕ) :
    f.app n ≫ H.inclAdd n m = G.inclAdd n m ≫ f.app (n + m) := by
  induction m with
  | zero => simp [BarsottiTateGroup.inclAdd]
  | succ m ih =>
    change f.app n ≫ (H.inclAdd n m ≫ H.incl (n + m)) =
      (G.inclAdd n m ≫ G.incl (n + m)) ≫ f.app (n + m + 1)
    rw [← Category.assoc, ih, Category.assoc, f.comm_incl, ← Category.assoc]

private lemma comm_eqToHom (f : BarsottiTateHom G H) {a b : ℕ} (hab : a = b) :
    f.app a ≫ eqToHom (congrArg H.level hab) = eqToHom (congrArg G.level hab) ≫ f.app b := by
  cases hab; simp

/-- Every morphism of Barsotti-Tate groups commutes with `proj n m : G_{n+m} ⟶ G_m`. -/
theorem comm_proj (f : BarsottiTateHom G H) (n m : ℕ) :
    f.app (n + m) ≫ H.proj n m = G.proj n m ≫ f.app m := by
  have : Mono (H.inclAdd m n) := H.mono_inclAdd m n
  apply (cancel_mono (H.inclAdd m n ≫ eqToHom (congrArg H.level (Nat.add_comm m n)))).mp
  calc (f.app (n + m) ≫ H.proj n m) ≫
        H.inclAdd m n ≫ eqToHom (congrArg H.level (Nat.add_comm m n))
      = f.app (n + m) ≫ mulBy (H.level (n + m)) (p ^ n) := by
          rw [Category.assoc, H.proj_comp_inclAdd]
    _ = mulBy (G.level (n + m)) (p ^ n) ≫ f.app (n + m) := mulBy_naturality _ _
    _ = G.proj n m ≫ G.inclAdd m n ≫ eqToHom (congrArg G.level (Nat.add_comm m n)) ≫
          f.app (n + m) := by rw [← G.proj_comp_inclAdd, Category.assoc, Category.assoc]
    _ = G.proj n m ≫ (G.inclAdd m n ≫ f.app (m + n)) ≫
          eqToHom (congrArg H.level (Nat.add_comm m n)) := by
          rw [← f.comm_eqToHom (Nat.add_comm m n), ← Category.assoc (G.inclAdd m n)]
    _ = (G.proj n m ≫ f.app m) ≫ H.inclAdd m n ≫
          eqToHom (congrArg H.level (Nat.add_comm m n)) := by
          rw [← f.comm_inclAdd m n, Category.assoc, Category.assoc]

/-- Identity morphism `G ⟶ G` of Barsotti-Tate groups. -/
@[expose] noncomputable def id (G : BarsottiTateGroup R p h₁) : BarsottiTateHom G G where
  app n := 𝟙 (G.level n)
  comm_incl n := by simp

@[simp] theorem id_app (G : BarsottiTateGroup R p h₁) (n : ℕ) : (id G).app n = 𝟙 (G.level n) := rfl

/-- Composition `f ≫ g : G ⟶ K` of Barsotti-Tate morphisms. -/
@[expose] noncomputable def comp (f : BarsottiTateHom G H) (g : BarsottiTateHom H K) :
    BarsottiTateHom G K where
  app n := f.app n ≫ g.app n
  comm_incl n := by rw [Category.assoc, g.comm_incl, ← Category.assoc, f.comm_incl, Category.assoc]

@[simp] theorem comp_app (f : BarsottiTateHom G H) (g : BarsottiTateHom H K) (n : ℕ) :
    (f.comp g).app n = f.app n ≫ g.app n := rfl
@[simp] theorem id_comp (f : BarsottiTateHom G H) : (id G).comp f = f := ext fun n ↦ by simp
@[simp] theorem comp_id (f : BarsottiTateHom G H) : f.comp (id H) = f := ext fun n ↦ by simp
theorem comp_assoc {h₄ : ℕ} {L : BarsottiTateGroup R p h₄}
    (f : BarsottiTateHom G H) (g : BarsottiTateHom H K) (l : BarsottiTateHom K L) :
    (f.comp g).comp l = f.comp (g.comp l) := ext fun n ↦ by simp [Category.assoc]

/-- Canonical `AddCommGroup` structure on `BarsottiTateHom G H`. -/
noncomputable instance instAddCommGroup : AddCommGroup (BarsottiTateHom G H) :=
  let z : BarsottiTateHom G H := ⟨fun n ↦ zeroHom (G.level n) (H.level n), fun _ ↦ by simp⟩
  let addF : BarsottiTateHom G H → BarsottiTateHom G H → BarsottiTateHom G H := fun f g ↦
    ⟨fun n ↦ addHom (f.app n) (g.app n),
      fun n ↦ by rw [addHom_comp, comp_addHom, f.comm_incl, g.comm_incl]⟩
  let negF : BarsottiTateHom G H → BarsottiTateHom G H := fun f ↦
    ⟨fun n ↦ negHom (f.app n), fun n ↦ by
      apply toCommGrp_map_injective
      have hc := congrArg (toCommGrp R).map (f.comm_incl n)
      simp only [Functor.map_comp] at hc ⊢
      rw [toCommGrp_map_negHom, toCommGrp_map_negHom, Preadditive.neg_comp,
        Preadditive.comp_neg, hc]⟩
  let nsF : ℕ → BarsottiTateHom G H → BarsottiTateHom G H := fun k f ↦
    ⟨fun n ↦ nsmulHom k (f.app n), fun n ↦ by rw [nsmulHom_comp, comp_nsmulHom, f.comm_incl]⟩
  let : Zero (BarsottiTateHom G H) := ⟨z⟩
  let : Add (BarsottiTateHom G H) := ⟨addF⟩
  let : Neg (BarsottiTateHom G H) := ⟨negF⟩
  { zero := z, add := addF, neg := negF, nsmul := nsF, zsmul := zsmulRec nsF
    zsmul_zero' := fun f ↦ ext fun n ↦ nsmulHom_zero (f.app n)
    zsmul_succ' := fun k f ↦ ext fun n ↦ nsmulHom_succ k (f.app n)
    zsmul_neg' := fun _ _ ↦ rfl
    add_assoc := fun f g h ↦ ext fun n ↦ addHom_assoc (f.app n) (g.app n) (h.app n)
    zero_add := fun f ↦ ext fun n ↦ zeroHom_addHom (f.app n)
    add_zero := fun f ↦ ext fun n ↦ addHom_zeroHom (f.app n)
    nsmul_zero := fun f ↦ ext fun n ↦ nsmulHom_zero (f.app n)
    nsmul_succ := fun k f ↦ ext fun n ↦ nsmulHom_succ k (f.app n)
    neg_add_cancel := fun f ↦ ext fun n ↦ negHom_addHom (f.app n)
    add_comm := fun f g ↦ ext fun n ↦ addHom_comm (f.app n) (g.app n) }

@[simp] theorem zero_app (n : ℕ) :
    (0 : BarsottiTateHom G H).app n = zeroHom (G.level n) (H.level n) := rfl
@[simp] theorem add_app (f g : BarsottiTateHom G H) (n : ℕ) :
    (f + g).app n = addHom (f.app n) (g.app n) := rfl
@[simp] theorem nsmul_app (k : ℕ) (f : BarsottiTateHom G H) (n : ℕ) :
    (k • f).app n = nsmulHom k (f.app n) := rfl
theorem comp_add (f : BarsottiTateHom G H) (g₁ g₂ : BarsottiTateHom H K) :
    f.comp (g₁ + g₂) = f.comp g₁ + f.comp g₂ := ext fun _ ↦ comp_addHom _ _ _
theorem add_comp (f₁ f₂ : BarsottiTateHom G H) (g : BarsottiTateHom H K) :
    (f₁ + f₂).comp g = f₁.comp g + f₂.comp g := ext fun _ ↦ addHom_comp _ _ _
@[simp] theorem zero_comp (g : BarsottiTateHom H K) : (0 : BarsottiTateHom G H).comp g = 0 :=
  ext fun n ↦ by simp
@[simp] theorem comp_zero (f : BarsottiTateHom G H) : f.comp (0 : BarsottiTateHom H K) = 0 :=
  ext fun n ↦ by simp

/-- Canonical `ℤ_[p]`-module structure on `BarsottiTateHom G H`. -/
noncomputable instance instModulePadicInt : Module ℤ_[p] (BarsottiTateHom G H) where
  smul a f :=
    { app := fun n ↦ nsmulHom (PadicInt.toZModPow n a).val (f.app n)
      comm_incl := fun n ↦ by
        rw [nsmulHom_comp, comp_nsmulHom, f.comm_incl]
        have hcast : (((PadicInt.toZModPow n a).val : ℕ) : ZMod (p ^ n)) =
            (((PadicInt.toZModPow (n + 1) a).val : ℕ) : ZMod (p ^ n)) := by
          have hcompat : ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
              (PadicInt.toZModPow (n + 1) a) = PadicInt.toZModPow n a :=
            RingHom.congr_fun
              (PadicInt.zmod_cast_comp_toZModPow (p := p) n (n + 1) (Nat.le_succ n)) a
          rw [ZMod.natCast_zmod_val, ← hcompat]
          conv_lhs => rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (n + 1) a)]
          rw [map_natCast]
        exact nsmulHom_eq_of_zmod_eq (G.mulBy_pow_level_eq_zero n) hcast
          (G.incl n ≫ f.app (n + 1)) }
  one_smul f := ext fun n ↦ by
    change nsmulHom (PadicInt.toZModPow n (1 : ℤ_[p])).val (f.app n) = f.app n
    have h1 : (((PadicInt.toZModPow n (1 : ℤ_[p])).val : ℕ) : ZMod (p ^ n)) =
        ((1 : ℕ) : ZMod (p ^ n)) := by simp
    rw [nsmulHom_eq_of_zmod_eq (G.mulBy_pow_level_eq_zero n) h1, nsmulHom_one]
  mul_smul a b f := ext fun n ↦ by
    change nsmulHom (PadicInt.toZModPow n (a * b)).val (f.app n) =
      nsmulHom (PadicInt.toZModPow n a).val (nsmulHom (PadicInt.toZModPow n b).val (f.app n))
    rw [← nsmulHom_mul]
    have hm : (((PadicInt.toZModPow n (a * b)).val : ℕ) : ZMod (p ^ n)) =
        (((PadicInt.toZModPow n a).val * (PadicInt.toZModPow n b).val : ℕ) : ZMod (p ^ n)) := by
      simp [map_mul]
    exact nsmulHom_eq_of_zmod_eq (G.mulBy_pow_level_eq_zero n) hm (f.app n)
  smul_zero a := ext fun n ↦ by
    change nsmulHom (PadicInt.toZModPow n a).val (zeroHom (G.level n) (H.level n)) =
      zeroHom (G.level n) (H.level n)
    rw [nsmulHom_eq_comp_mulBy, zeroHom_comp]
  smul_add a f g := ext fun n ↦ nsmulHom_addHom _ _ _
  add_smul a b f := ext fun n ↦ by
    change nsmulHom (PadicInt.toZModPow n (a + b)).val (f.app n) =
      addHom (nsmulHom (PadicInt.toZModPow n a).val (f.app n))
        (nsmulHom (PadicInt.toZModPow n b).val (f.app n))
    rw [← nsmulHom_add]
    have ha : (((PadicInt.toZModPow n (a + b)).val : ℕ) : ZMod (p ^ n)) =
        (((PadicInt.toZModPow n a).val + (PadicInt.toZModPow n b).val : ℕ) : ZMod (p ^ n)) := by
      simp [map_add]
    exact nsmulHom_eq_of_zmod_eq (G.mulBy_pow_level_eq_zero n) ha (f.app n)
  zero_smul f := ext fun n ↦ by
    change nsmulHom (PadicInt.toZModPow n (0 : ℤ_[p])).val (f.app n) =
      zeroHom (G.level n) (H.level n)
    simp

@[simp] theorem padicInt_smul_app (a : ℤ_[p]) (f : BarsottiTateHom G H) (n : ℕ) :
    (a • f).app n = nsmulHom (PadicInt.toZModPow n a).val (f.app n) := rfl

theorem natCast_padicInt_smul (k : ℕ) (f : BarsottiTateHom G H) :
    ((k : ℤ_[p]) • f) = k • f := ext fun n ↦ by
  rw [padicInt_smul_app, nsmul_app]
  have hk : (((PadicInt.toZModPow n (k : ℤ_[p])).val : ℕ) : ZMod (p ^ n)) =
      (k : ZMod (p ^ n)) := by simp
  exact nsmulHom_eq_of_zmod_eq (G.mulBy_pow_level_eq_zero n) hk (f.app n)

theorem comp_padicInt_smul (f : BarsottiTateHom G H) (a : ℤ_[p]) (g : BarsottiTateHom H K) :
    f.comp (a • g) = a • (f.comp g) := ext fun n ↦ by simp [comp_nsmulHom]

theorem padicInt_smul_comp (a : ℤ_[p]) (f : BarsottiTateHom G H) (g : BarsottiTateHom H K) :
    (a • f).comp g = a • (f.comp g) := ext fun n ↦ by simp [nsmulHom_comp]

/-- Base change of a morphism of Barsotti-Tate groups along `φ : R →+* S`. -/
@[expose] noncomputable def baseChange {S : Type u} [CommRing S] (f : BarsottiTateHom G H)
    (φ : R →+* S) : BarsottiTateHom (G.baseChange φ) (H.baseChange φ) where
  app n := (baseChangeFiniteGroupScheme φ).map (f.app n)
  comm_incl n := by
    change (baseChangeFiniteGroupScheme φ).map (f.app n) ≫
        (baseChangeFiniteGroupScheme φ).map (H.incl n) =
      (baseChangeFiniteGroupScheme φ).map (G.incl n) ≫
        (baseChangeFiniteGroupScheme φ).map (f.app (n + 1))
    rw [← (baseChangeFiniteGroupScheme φ).map_comp, ← (baseChangeFiniteGroupScheme φ).map_comp,
      f.comm_incl]

@[simp] theorem baseChange_app {S : Type u} [CommRing S] (f : BarsottiTateHom G H)
    (φ : R →+* S) (n : ℕ) :
    (f.baseChange φ).app n = (baseChangeFiniteGroupScheme φ).map (f.app n) := rfl

theorem baseChange_comp {S : Type u} [CommRing S] (f : BarsottiTateHom G H)
    (g : BarsottiTateHom H K) (φ : R →+* S) :
    (f.comp g).baseChange φ = (f.baseChange φ).comp (g.baseChange φ) :=
  ext fun n ↦ (baseChangeFiniteGroupScheme φ).map_comp (f.app n) (g.app n)

/-- Base change induces a `ℤ_[p]`-linear map on `BarsottiTateHom`. -/
noncomputable def baseChangeLinearMap {S : Type u} [CommRing S] (φ : R →+* S) :
    BarsottiTateHom G H →ₗ[ℤ_[p]] BarsottiTateHom (G.baseChange φ) (H.baseChange φ) where
  toFun f := f.baseChange φ
  map_add' f g := ext fun n ↦ baseChangeFiniteGroupScheme_map_addHom φ (f.app n) (g.app n)
  map_smul' _ f := ext fun n ↦ baseChangeFiniteGroupScheme_map_nsmulHom φ _ (f.app n)

/-- First projection `G × H ⟶ G` of Barsotti-Tate groups. -/
noncomputable def prodFst (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) :
    BarsottiTateHom (G.prod H) G where
  app n := PaperLib.BarsottiTate.prodFst (G.level n) (H.level n)
  comm_incl n := (prodMap_fst (G.incl n) (H.incl n)).symm
/-- Second projection `G × H ⟶ H` of Barsotti-Tate groups. -/
noncomputable def prodSnd (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) :
    BarsottiTateHom (G.prod H) H where
  app n := PaperLib.BarsottiTate.prodSnd (G.level n) (H.level n)
  comm_incl n := (prodMap_snd (G.incl n) (H.incl n)).symm
/-- Universal lift `W ⟶ G × H` of Barsotti-Tate morphisms. -/
noncomputable def prodLiftHom {W : BarsottiTateGroup R p h₃}
    (f : BarsottiTateHom W G) (g : BarsottiTateHom W H) :
    BarsottiTateHom W (G.prod H) where
  app n := prodLift (f.app n) (g.app n)
  comm_incl n := by
    apply prod_hom_ext
    · change (prodLift (f.app n) (g.app n) ≫ prodMap (G.incl n) (H.incl n)) ≫
          PaperLib.BarsottiTate.prodFst _ _ =
        (W.incl n ≫ prodLift (f.app (n + 1)) (g.app (n + 1))) ≫ PaperLib.BarsottiTate.prodFst _ _
      rw [Category.assoc, prodMap_fst, ← Category.assoc, prodLift_fst, Category.assoc,
        prodLift_fst, f.comm_incl]
    · change (prodLift (f.app n) (g.app n) ≫ prodMap (G.incl n) (H.incl n)) ≫
          PaperLib.BarsottiTate.prodSnd _ _ =
        (W.incl n ≫ prodLift (f.app (n + 1)) (g.app (n + 1))) ≫ PaperLib.BarsottiTate.prodSnd _ _
      rw [Category.assoc, prodMap_snd, ← Category.assoc, prodLift_snd, Category.assoc,
        prodLift_snd, g.comm_incl]
/-- Left inclusion `G ⟶ G × H` of Barsotti-Tate groups. -/
noncomputable def prodInl (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) :
    BarsottiTateHom G (G.prod H) := prodLiftHom (id G) 0
/-- Right inclusion `H ⟶ G × H` of Barsotti-Tate groups. -/
noncomputable def prodInr (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) :
    BarsottiTateHom H (G.prod H) := prodLiftHom 0 (id H)

/-- A morphism `f : G ⟶ H` of Barsotti-Tate groups is an **isogeny** if there exist `k : ℕ` and
`g : H ⟶ G` with `f ≫ g = [p^k]_G` and `g ≫ f = [p^k]_H`. -/
def IsIsogeny (f : BarsottiTateHom G H) : Prop :=
  ∃ (k : ℕ) (g : BarsottiTateHom H G),
    f.comp g = ((p ^ k : ℕ) : ℤ_[p]) • id G ∧
    g.comp f = ((p ^ k : ℕ) : ℤ_[p]) • id H

theorem isIsogeny_id (G : BarsottiTateGroup R p h₁) : (id G).IsIsogeny :=
  ⟨0, id G, by simp, by simp⟩
theorem isIsogeny_mulBy_pow (G : BarsottiTateGroup R p h₁) (k : ℕ) :
    (((p ^ k : ℕ) : ℤ_[p]) • id G).IsIsogeny :=
  ⟨k, id G, by simp, by simp [comp_padicInt_smul]⟩
theorem IsIsogeny.comp {f : BarsottiTateHom G H} {g : BarsottiTateHom H K}
    (hf : f.IsIsogeny) (hg : g.IsIsogeny) : (f.comp g).IsIsogeny := by
  rcases hf with ⟨k₁, f', hff', hf'f⟩; rcases hg with ⟨k₂, g', hgg', hg'g⟩
  refine ⟨k₁ + k₂, g'.comp f', ?_, ?_⟩
  · rw [comp_assoc, ← comp_assoc g g' f', hgg', padicInt_smul_comp, id_comp, comp_padicInt_smul,
      hff', smul_smul, pow_add, Nat.cast_mul, mul_comm]
  · rw [comp_assoc, ← comp_assoc f' f g, hf'f, padicInt_smul_comp, id_comp, comp_padicInt_smul,
      hg'g, smul_smul, pow_add, Nat.cast_mul]

theorem IsIsogeny.baseChange {S : Type u} [CommRing S] {f : BarsottiTateHom G H}
    (hf : f.IsIsogeny) (φ : R →+* S) : (f.baseChange φ).IsIsogeny := by
  rcases hf with ⟨k, g, hfg, hgf⟩
  refine ⟨k, g.baseChange φ, ?_, ?_⟩
  · rw [← baseChange_comp, hfg]
    have hid : (id G).baseChange φ = id (G.baseChange φ) :=
      ext fun n ↦ (baseChangeFiniteGroupScheme φ).map_id (G.level n)
    rw [← hid]
    exact (baseChangeLinearMap (G := G) (H := G) φ).map_smul ((p ^ k : ℕ) : ℤ_[p]) (id G)
  · rw [← baseChange_comp, hgf]
    have hid : (id H).baseChange φ = id (H.baseChange φ) :=
      ext fun n ↦ (baseChangeFiniteGroupScheme φ).map_id (H.level n)
    rw [← hid]
    exact (baseChangeLinearMap (G := H) (H := H) φ).map_smul ((p ^ k : ℕ) : ℤ_[p]) (id H)

end BarsottiTateHom

/-- An isomorphism of Barsotti-Tate groups over `R`. -/
structure BarsottiTateIso {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] {h₁ h₂ : ℕ}
    (G : BarsottiTateGroup R p h₁) (H : BarsottiTateGroup R p h₂) where
  /-- Forward morphism `G ⟶ H`. -/
  hom : BarsottiTateHom G H
  /-- Inverse morphism `H ⟶ G`. -/
  inv : BarsottiTateHom H G
  hom_inv_id : hom.comp inv = BarsottiTateHom.id G
  inv_hom_id : inv.comp hom = BarsottiTateHom.id H

namespace BarsottiTateIso

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] {h₁ h₂ h₃ : ℕ}
variable {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
  {K : BarsottiTateGroup R p h₃}

/-- Identity isomorphism `G ≅ G`. -/
noncomputable def refl (G : BarsottiTateGroup R p h₁) : BarsottiTateIso G G :=
  ⟨BarsottiTateHom.id G, BarsottiTateHom.id G, BarsottiTateHom.id_comp _,
    BarsottiTateHom.id_comp _⟩
/-- Inverse isomorphism `H ≅ G`. -/
noncomputable def symm (e : BarsottiTateIso G H) : BarsottiTateIso H G :=
  ⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩
/-- Composition `G ≅ K` of Barsotti-Tate isomorphisms. -/
noncomputable def trans (e₁ : BarsottiTateIso G H) (e₂ : BarsottiTateIso H K) :
    BarsottiTateIso G K where
  hom := e₁.hom.comp e₂.hom
  inv := e₂.inv.comp e₁.inv
  hom_inv_id := by
    rw [BarsottiTateHom.comp_assoc, ← BarsottiTateHom.comp_assoc e₂.hom, e₂.hom_inv_id,
      BarsottiTateHom.id_comp, e₁.hom_inv_id]
  inv_hom_id := by
    rw [BarsottiTateHom.comp_assoc, ← BarsottiTateHom.comp_assoc e₁.inv, e₁.inv_hom_id,
      BarsottiTateHom.id_comp, e₂.inv_hom_id]
theorem isIsogeny_hom (e : BarsottiTateIso G H) : e.hom.IsIsogeny :=
  ⟨0, e.inv, by simpa using e.hom_inv_id, by simpa using e.inv_hom_id⟩
/-- Level-`n` isomorphism `G_n ≅ H_n` induced by `e : G ≅ H`. -/
noncomputable def levelIso (e : BarsottiTateIso G H) (n : ℕ) : G.level n ≅ H.level n where
  hom := e.hom.app n; inv := e.inv.app n
  hom_inv_id := congrArg (fun f ↦ f.app n) e.hom_inv_id
  inv_hom_id := congrArg (fun f ↦ f.app n) e.inv_hom_id

/-- Isomorphic Barsotti-Tate groups over a nontrivial ring have equal height. -/
theorem height_eq [Nontrivial R] (e : BarsottiTateIso G H) : h₁ = h₂ := by
  obtain ⟨x⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr ‹Nontrivial R›
  have hord : (G.level 1).obj.obj.X.hom.finrank x = (H.level 1).obj.obj.X.hom.finrank x := by
    let iso := e.levelIso 1
    have hcomp : ((forgetToGrp R).map iso.hom).hom.hom.left ≫ (H.level 1).obj.obj.X.hom =
        (G.level 1).obj.obj.X.hom := Over.w ((forgetToGrp R).map iso.hom).hom.hom
    have hIso : IsIso ((forgetToGrp R).map iso.hom).hom.hom.left := isIso_forgetToGrp_left iso.hom
    rw [← hcomp]
    exact congrFun (@Scheme.Hom.finrank_comp_left_of_isIso _ _ _
      ((forgetToGrp R).map iso.hom).hom.hom.left (H.level 1).obj.obj.X.hom hIso inferInstance
      inferInstance) x
  rw [G.order_eq 1 x, H.order_eq 1 x, one_mul, one_mul] at hord
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hord

end BarsottiTateIso

section IsogenyHeight

private lemma specMap_morphismProperty_of_finiteGroupScheme {K : Type u} [Field K]
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso] {G H : FiniteGroupScheme K} (f : G ⟶ H)
    (hf : P ((forgetToGrp K).map f).hom.hom.left) :
    P (Spec.map (CommRingCat.ofHom (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          K).rightOp.inverse.map f.op)).toAlgHom.toRingHom)) := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat K
  let α := open
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
    functorCompιIso K
  let u := (E.functor.map (E.inverse.map f)).hom.hom.hom.hom.left
  let cG := (E.counitIso.hom.app G).hom.hom.hom.hom.left
  let cH := (E.counitIso.hom.app H).hom.hom.hom.hom.left
  let aG := (α.hom.app (E.inverse.obj G)).hom.hom.left
  let aH := (α.hom.app (E.inverse.obj H)).hom.hom.left
  let sF := Spec.map (CommRingCat.ofHom (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
    (E.rightOp.inverse.map f.op)).toAlgHom.toRingHom)
  have hEq : u ≫ cH = cG ≫ ((forgetToGrp K).map f).hom.hom.left :=
    congrArg (fun m ↦ m.hom.hom.hom.hom.left) (E.counitIso.hom.naturality f)
  have hEq2 : u ≫ aH = aG ≫ sF :=
    congrArg (fun m ↦ m.hom.hom.left) (α.hom.naturality (E.inverse.map f))
  have hG : IsIso cG := isIso_forgetToGrp_left (E.counitIso.hom.app G)
  have hH : IsIso cH := isIso_forgetToGrp_left (E.counitIso.hom.app H)
  have haG : IsIso aG := Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (α.hom.app _)
  have haH : IsIso aH := Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (α.hom.app _)
  have h1 : P u := (@MorphismProperty.cancel_right_of_respectsIso _ _ P _ _ _ _ u cH hH).mp
    (by rw [hEq]; exact (@MorphismProperty.cancel_left_of_respectsIso _ _ P _ _ _ _ cG _ hG).mpr hf)
  exact (@MorphismProperty.cancel_left_of_respectsIso _ _ P _ _ _ _ aG sF haG).mp <| by
    rw [← hEq2]; exact (@MorphismProperty.cancel_right_of_respectsIso _ _ P _ _ _ _ u aH haH).mpr h1

private lemma finrank_le_of_mulBy_factor {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]
    {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂}
    {f : BarsottiTateHom G H} {g : BarsottiTateHom H G} {k : ℕ}
    (hfg : f.comp g = ((p ^ k : ℕ) : ℤ_[p]) • BarsottiTateHom.id G)
    (K : Type u) [Field K] (φ : R →+* K) (n : ℕ) : p ^ (n * h₁) ≤ p ^ ((k + n) * h₂) := by
  let G' := G.baseChange φ; let H' := H.baseChange φ; let f' := f.baseChange φ
  let g' := g.baseChange φ; let xK : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat K
  let AG_kn := coordinateHopfAlgebra K (G'.level (k + n))
  let AG_n := coordinateHopfAlgebra K (G'.level n)
  let AH_kn := coordinateHopfAlgebra K (H'.level (k + n))
  have hdim_G_n : Module.finrank K AG_n = p ^ (n * h₁) := by
    have h1 := finrank_eq_rankAtStalk_coordinateHopfAlgebra K (G'.level n) xK
    rw [G'.order_eq n xK, Module.rankAtStalk_eq_finrank_of_free] at h1; exact h1.symm
  have hdim_H_kn : Module.finrank K AH_kn = p ^ ((k + n) * h₂) := by
    have h1 := finrank_eq_rankAtStalk_coordinateHopfAlgebra K (H'.level (k + n)) xK
    rw [H'.order_eq (k + n) xK, Module.rankAtStalk_eq_finrank_of_free] at h1; exact h1.symm
  have hfg_app : f'.app (k + n) ≫ g'.app (k + n) = mulBy (G'.level (k + n)) (p ^ k) := by
    have h0 := congrArg (fun u : BarsottiTateHom G G ↦ u.app (k + n)) hfg
    rw [BarsottiTateHom.comp_app, BarsottiTateHom.natCast_padicInt_smul,
      BarsottiTateHom.nsmul_app, BarsottiTateHom.id_app] at h0
    have h1 := congrArg (baseChangeFiniteGroupScheme φ).map h0
    rwa [(baseChangeFiniteGroupScheme φ).map_comp, baseChangeFiniteGroupScheme_map_nsmulHom,
      (baseChangeFiniteGroupScheme φ).map_id] at h1
  let incl' := G'.inclAdd n k ≫ eqToHom (congrArg G'.level (Nat.add_comm n k))
  let toLin {X Y : FiniteGroupScheme K} (m : X ⟶ Y) :
      coordinateHopfAlgebra K Y →ₗ[K] coordinateHopfAlgebra K X :=
    (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (E.rightOp.inverse.map m.op)).toLinearMap
  let p_map : AG_n →ₗ[K] AG_kn := toLin (G'.proj k n); let i_map : AG_kn →ₗ[K] AG_n := toLin incl'
  let f_map : AH_kn →ₗ[K] AG_kn := toLin (f'.app (k + n))
  let g_map : AG_kn →ₗ[K] AH_kn := toLin (g'.app (k + n))
  have hcomp_lin : f_map.comp g_map = p_map.comp i_map := by
    have hcat := congrArg (fun m ↦ E.rightOp.inverse.map m.op)
      (hfg_app.trans (G'.proj_comp_inclAdd k n).symm)
    rw [op_comp, Functor.map_comp, op_comp, Functor.map_comp] at hcat
    have hbialg := congrArg FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom hcat
    rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp,
      FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp] at hbialg
    ext a; exact congrArg (fun h : AG_kn →ₐc[K] AG_kn ↦ h a) hbialg
  have hp_inj : Function.Injective p_map := ((flat_and_surjective_SpecMap_iff _).mp
    ⟨specMap_morphismProperty_of_finiteGroupScheme (@Flat) (G'.proj k n)
      (G'.exact_seq k n).flat_right,
     specMap_morphismProperty_of_finiteGroupScheme (@Surjective) (G'.proj k n)
       (G'.exact_seq k n).surjective_right⟩).injective
  have hi_surj : Function.Surjective i_map := by
    have : IsClosedImmersion ((forgetToGrp K).map (G'.inclAdd n k)).hom.hom.left :=
      (G'.exact_seq n k).isClosedImmersion_left
    have : IsIso ((forgetToGrp K).map
        (eqToHom (congrArg G'.level (Nat.add_comm n k)))).hom.hom.left :=
      isIso_forgetToGrp_left _
    have hci : IsClosedImmersion ((forgetToGrp K).map incl').hom.hom.left := by
      change IsClosedImmersion (((forgetToGrp K).map (G'.inclAdd n k)).hom.hom.left ≫
        ((forgetToGrp K).map (eqToHom (congrArg G'.level (Nat.add_comm n k)))).hom.hom.left)
      infer_instance
    exact (IsClosedImmersion.hasAffineProperty.SpecMap_iff_of_affineAnd
      RingHom.surjective_respectsIso _).mp
      (specMap_morphismProperty_of_finiteGroupScheme (@IsClosedImmersion) incl' hci)
  have h1 : Module.finrank K AG_n = Module.finrank K (LinearMap.range (p_map.comp i_map)) := by
    rw [LinearMap.range_comp_of_range_eq_top p_map (LinearMap.range_eq_top.mpr hi_surj),
      (LinearEquiv.ofInjective p_map hp_inj).finrank_eq]
  have h2 : Module.finrank K (LinearMap.range (f_map.comp g_map)) ≤ Module.finrank K AH_kn :=
    (Submodule.finrank_mono (LinearMap.range_comp_le_range g_map f_map)).trans
      (LinearMap.finrank_range_le f_map)
  rw [← hdim_G_n, ← hdim_H_kn, h1, ← hcomp_lin]; exact h2

/-- **Height invariance under isogeny.** Isogenous Barsotti-Tate groups over a nontrivial
commutative ring have equal height. -/
theorem BarsottiTateHom.IsIsogeny.height_eq {R : Type u} [CommRing R] [Nontrivial R]
    {p : ℕ} [Fact p.Prime] {h₁ h₂ : ℕ} {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} {f : BarsottiTateHom G H} (hf : f.IsIsogeny) : h₁ = h₂ := by
  rcases hf with ⟨k, g, hfg, hgf⟩
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R; have : 𝔪.IsMaximal := h𝔪
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪; let φ : R →+* R ⧸ 𝔪 := Ideal.Quotient.mk 𝔪
  have hle : ∀ {a b : ℕ} {A : BarsottiTateGroup R p a} {B : BarsottiTateGroup R p b}
      {u : BarsottiTateHom A B} {v : BarsottiTateHom B A},
      u.comp v = ((p ^ k : ℕ) : ℤ_[p]) • BarsottiTateHom.id A → a ≤ b := fun {a b A B u v} huv ↦ by
    by_contra hlt; push Not at hlt
    have hexp : (k * b + 1) * a ≤ (k + (k * b + 1)) * b :=
      (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
        (finrank_le_of_mulBy_factor huv (R ⧸ 𝔪) φ (k * b + 1))
    nlinarith [Nat.mul_le_mul_left (k * b) (Nat.succ_le_of_lt hlt)]
  exact le_antisymm (hle hfg) (hle hgf)

end IsogenyHeight
end InductiveSystem
end PaperLib.BarsottiTate

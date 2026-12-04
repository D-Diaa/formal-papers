module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Basic
public import PaperLib.AlgebraicGeometry.Toric.InvariantDivisor

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Klyachko Filtrations, Operations, Jump Flags, and Smooth Compatibility

This module develops the linear-algebraic and combinatorial theory of Klyachko filtrations on a
finite fan `Φ` of toric cones for an integral lattice `i : N →+ V`:

1. **Category of Klyachko filtrations**: `KlyachkoFiltration.{u} Φ` packages a finite-dimensional
   `ℂ`-vector space together with full (antitone, exhaustive, separated) `ℤ`-filtrations indexed
   by `Φ.Ray`. Morphisms preserve filtrations, yielding a preadditive category with zero object,
   binary biproducts, and finite biproducts, together with `isoMk`, `isoToLinearEquiv`, and
   `isIso_iff`.
2. **Operations**: `zero`, `directSum`, `tensorProduct`, `dual`, rank-one `lineBundle D`, divisor
   shifts `shift E D` with explicit canonical isomorphism `tensorLineBundleIso E D`, and the
   canonical tangent filtration `tangent Φ` on `ℂ ⊗[ℤ] N`.
3. **Cone weight subspaces, bigraded quotients, first Chern divisor, and jump flags**:
   `coneSubspace`, `coneStrictSubspace`, `coneBigradedQuotient`, `firstChernDivisor` (additive on
   `directSum`, shift formula, and `firstChernDivisor (lineBundle D) = D`), and canonical jump
   data `dimJumpSet`, `jumpIndex`, `jumpSubspace` with interval reconstruction and converse
   uniqueness.
4. **Compatibility conditions and sharpness**: `IsCharacterSplitOnCone`, `IsCoordSplitOnCone`,
   `SatisfiesKlyachkoCompat`, and `IsGloballySplit`; equivalence of coordinate-subspace and
   character-splitting compatibility on regular cones together with the bigraded quotient
   dimension sum identity; and the sharpness counterexample on the singular cone
   `σ₂ = cone{(2, -1), (0, 1)}`.

## Main declarations

- `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.Hom`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.isoMk`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.isIso_iff`: preadditive category of Klyachko
  filtrations.
- `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.zero`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.directSum`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.tensorProduct`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.dual`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.lineBundle`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.shift`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.tensorLineBundleIso`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.tangent`: operations and standard
  filtrations.
- `PaperLib.AlgebraicGeometry.Toric.coneRayPerpSubgroup`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.coneSubspace`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.coneStrictSubspace`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.coneBigradedQuotient`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.firstChernDivisor`: cone subspaces, bigraded
  quotients, and first Chern Weil divisor.
- `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.dimJumpSet`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.jumpIndex`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.jumpSubspace`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.filt_eq_jumpSubspace`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.jump_unique_of_flag`: canonical jump flags
  and uniqueness.
- `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.IsCharacterSplitOnCone`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.IsCoordSplitOnCone`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.SatisfiesKlyachkoCompat`,
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration.IsGloballySplit`,
  `isCoordSplitOnCone_iff_isCharacterSplitOnCone_of_isRegular` and
  `sum_finrank_coneBigradedQuotient_eq_finrank` in
  `PaperLib.AlgebraicGeometry.Toric.KlyachkoFiltration`: compatibility, regular-cone equivalence,
  and bigraded quotient dimension sum.
- `divisorSingularLineBundle_satisfiesKlyachkoCompat_and_not_characterSplit` in
  `PaperLib.AlgebraicGeometry.Toric`: singular cone `σ₂` sharpness counterexample.

## References

- A. A. Klyachko, *Equivariant bundles on toral varieties*, Math. USSR Izv. 35(2), 1990, 337–375.
- S. Payne, *Moduli of toric vector bundles*, Compositio Math. 144(5), 2008, 1199–1213.
- D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, AMS Graduate Studies in
  Mathematics 124, 2011.
-/

public section

namespace PaperLib.AlgebraicGeometry.Toric

open CategoryTheory CategoryTheory.Limits TauCeti.Toric
open scoped TensorProduct

universe u

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The orthogonal character subgroup `σ⊥ ∩ M` of characters vanishing on every primitive ray
generator of a fan cone `σ`. -/
noncomputable def coneRayPerpSubgroup (Φ : Fan i) (σ : Φ.cones) : AddSubgroup (N →+ ℤ) where
  carrier := {m : N →+ ℤ | ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m (Φ.rayGenerator ρ) = 0}
  zero_mem' _ _ := rfl
  add_mem' hm₁ hm₂ ρ hρ := by simp [hm₁ ρ hρ, hm₂ ρ hρ]
  neg_mem' hm ρ hρ := by simp [hm ρ hρ]

@[grind =]
theorem mem_coneRayPerpSubgroup_iff (Φ : Fan i) (σ : Φ.cones) (m : N →+ ℤ) :
    m ∈ coneRayPerpSubgroup Φ σ ↔ ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m (Φ.rayGenerator ρ) = 0 :=
  Iff.rfl

/-- A Klyachko filtration on a finite fan `Φ`: a finite-dimensional `ℂ`-vector space equipped with
full (decreasing, exhaustive, separated) `ℤ`-filtrations indexed by the rays of `Φ`. -/
structure KlyachkoFiltration (Φ : Fan i) where
  /-- The underlying `ℂ`-vector space. -/
  carrier : Type u
  /-- Additive group structure on the underlying vector space. -/
  [addCommGroup : AddCommGroup carrier]
  /-- `ℂ`-module structure on the underlying vector space. -/
  [module : Module ℂ carrier]
  /-- Finite-dimensionality over `ℂ`. -/
  [finiteDimensional : FiniteDimensional ℂ carrier]
  /-- The decreasing `ℤ`-filtration attached to each ray of `Φ`. -/
  filt : Φ.Ray → ℤ → Submodule ℂ carrier
  /-- Each ray filtration is antitone in the `ℤ`-index. -/
  antitone_filt : ∀ ρ, Antitone (filt ρ)
  /-- Each ray filtration stabilizes at `⊤` for sufficiently small indices. -/
  exhaustive : ∀ ρ, ∃ a : ℤ, ∀ j ≤ a, filt ρ j = ⊤
  /-- Each ray filtration stabilizes at `⊥` for sufficiently large indices. -/
  separated : ∀ ρ, ∃ b : ℤ, ∀ j > b, filt ρ j = ⊥

attribute [instance] KlyachkoFiltration.addCommGroup KlyachkoFiltration.module
  KlyachkoFiltration.finiteDimensional

namespace KlyachkoFiltration

variable {Φ : Fan i}

/-! ### Category Structure and Isomorphisms -/

/-- Morphisms of Klyachko filtrations are `ℂ`-linear maps preserving all ray filtrations. -/
@[ext]
structure Hom (E F : KlyachkoFiltration.{u} Φ) where
  /-- The underlying `ℂ`-linear map. -/
  toLinearMap : E.carrier →ₗ[ℂ] F.carrier
  /-- Preservation of every ray filtration step. -/
  map_filt_le : ∀ ρ j, (E.filt ρ j).map toLinearMap ≤ F.filt ρ j

/-- Function coercion from a morphism of Klyachko filtrations to its underlying map. -/
instance {E F : KlyachkoFiltration.{u} Φ} :
    CoeFun (Hom E F) (fun _ ↦ E.carrier → F.carrier) where
  coe f := f.toLinearMap

/-- Applying a morphism to an element of `E.filt ρ j` lands in `F.filt ρ j`. -/
theorem Hom.map_mem {E F : KlyachkoFiltration.{u} Φ} (f : Hom E F) {ρ : Φ.Ray} {j : ℤ}
    {v : E.carrier} (hv : v ∈ E.filt ρ j) : f.toLinearMap v ∈ F.filt ρ j :=
  f.map_filt_le ρ j ⟨v, hv, rfl⟩

/-- The identity morphism of a Klyachko filtration. -/
@[expose] def Hom.id (E : KlyachkoFiltration.{u} Φ) : Hom E E where
  toLinearMap := LinearMap.id
  map_filt_le _ _ := by simp

/-- Composition of morphisms of Klyachko filtrations. -/
@[expose] def Hom.comp {E F G : KlyachkoFiltration.{u} Φ} (g : Hom F G) (f : Hom E F) :
    Hom E G where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_filt_le ρ j := by
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.map_filt_le ρ j)).trans (g.map_filt_le ρ j)

/-- Category structure on Klyachko filtrations over a finite fan `Φ`. -/
instance instCategory : Category.{u} (KlyachkoFiltration.{u} Φ) where
  Hom E F := Hom E F
  id E := Hom.id E
  comp f g := Hom.comp g f
  id_comp _ := by ext x; rfl
  comp_id _ := by ext x; rfl
  assoc _ _ _ := by ext x; rfl

@[simp, grind =]
theorem id_toLinearMap (E : KlyachkoFiltration.{u} Φ) :
    (𝟙 E : E ⟶ E).toLinearMap = LinearMap.id := (rfl)

@[simp, grind =]
theorem comp_toLinearMap {E F G : KlyachkoFiltration.{u} Φ} (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap := (rfl)

@[ext]
theorem hom_ext {E F : KlyachkoFiltration.{u} Φ} {f g : E ⟶ F}
    (h : f.toLinearMap = g.toLinearMap) : f = g := Hom.ext h

/-- Additive group structure on morphisms of Klyachko filtrations. -/
instance instAddCommGroupHom (E F : KlyachkoFiltration.{u} Φ) :
    AddCommGroup (E ⟶ F) where
  zero := ⟨0, fun _ _ ↦ by simp⟩
  add f g := ⟨f.toLinearMap + g.toLinearMap, fun _ _ _ ⟨_, hv, h⟩ ↦
    h ▸ add_mem (f.map_mem hv) (g.map_mem hv)⟩
  neg f := ⟨-f.toLinearMap, fun _ _ _ ⟨_, hv, h⟩ ↦ h ▸ neg_mem (f.map_mem hv)⟩
  sub f g := ⟨f.toLinearMap - g.toLinearMap, fun _ _ _ ⟨_, hv, h⟩ ↦
    h ▸ sub_mem (f.map_mem hv) (g.map_mem hv)⟩
  nsmul n f := ⟨n • f.toLinearMap, fun _ _ _ ⟨_, hv, h⟩ ↦ h ▸ nsmul_mem (f.map_mem hv) n⟩
  zsmul z f := ⟨z • f.toLinearMap, fun _ _ _ ⟨_, hv, h⟩ ↦ h ▸ zsmul_mem (f.map_mem hv) z⟩
  add_assoc _ _ _ := hom_ext (add_assoc _ _ _)
  zero_add _ := hom_ext (zero_add _)
  add_zero _ := hom_ext (add_zero _)
  add_comm _ _ := hom_ext (add_comm _ _)
  neg_add_cancel _ := hom_ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := hom_ext (sub_eq_add_neg _ _)
  nsmul_zero _ := hom_ext (zero_smul ℕ _)
  nsmul_succ _ _ := hom_ext (succ_nsmul _ _)
  zsmul_zero' _ := hom_ext (zero_smul ℤ _)
  zsmul_succ' n f := hom_ext (by
    change (Int.ofNat n.succ) • f.toLinearMap = (Int.ofNat n) • f.toLinearMap + f.toLinearMap
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' n f := hom_ext (by
    change (Int.negSucc n) • f.toLinearMap = -((↑(n + 1) : ℤ) • f.toLinearMap)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_add, Nat.cast_one])

@[simp, grind =]
theorem zero_toLinearMap {E F : KlyachkoFiltration.{u} Φ} :
    (0 : E ⟶ F).toLinearMap = 0 := (rfl)

@[simp, grind =]
theorem add_toLinearMap {E F : KlyachkoFiltration.{u} Φ} (f g : E ⟶ F) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := (rfl)

@[simp, grind =]
theorem neg_toLinearMap {E F : KlyachkoFiltration.{u} Φ} (f : E ⟶ F) :
    (-f).toLinearMap = -f.toLinearMap := (rfl)

@[simp, grind =]
theorem sub_toLinearMap {E F : KlyachkoFiltration.{u} Φ} (f g : E ⟶ F) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := (rfl)

/-- Preadditive category structure on Klyachko filtrations over `Φ`. -/
instance instPreadditive : Preadditive (KlyachkoFiltration.{u} Φ) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ _ _ _ := hom_ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (LinearMap.add_comp _ _ _)

/-- Construct an isomorphism of Klyachko filtrations from a `ℂ`-linear equivalence matching all ray
filtrations. -/
def isoMk {E F : KlyachkoFiltration.{u} Φ} (e : E.carrier ≃ₗ[ℂ] F.carrier)
    (he : ∀ ρ j, (E.filt ρ j).map (e : E.carrier →ₗ[ℂ] F.carrier) = F.filt ρ j) : E ≅ F where
  hom := ⟨e, fun ρ j ↦ (he ρ j).le⟩
  inv := ⟨e.symm, fun ρ j ↦ by
    rw [← he ρ j, ← Submodule.map_comp]
    have hcomp : (e.symm : F.carrier →ₗ[ℂ] E.carrier).comp (e : E.carrier →ₗ[ℂ] F.carrier) =
        LinearMap.id := by ext x; simp
    rw [hcomp, Submodule.map_id]⟩
  hom_inv_id := hom_ext (by ext x; simp)
  inv_hom_id := hom_ext (by ext x; simp)

@[simp, grind =]
theorem isoMk_hom_toLinearMap {E F : KlyachkoFiltration.{u} Φ} (e : E.carrier ≃ₗ[ℂ] F.carrier)
    (he : ∀ ρ j, (E.filt ρ j).map (e : E.carrier →ₗ[ℂ] F.carrier) = F.filt ρ j) :
    (isoMk e he).hom.toLinearMap = (e : E.carrier →ₗ[ℂ] F.carrier) := (rfl)

@[simp, grind =]
theorem isoMk_inv_toLinearMap {E F : KlyachkoFiltration.{u} Φ} (e : E.carrier ≃ₗ[ℂ] F.carrier)
    (he : ∀ ρ j, (E.filt ρ j).map (e : E.carrier →ₗ[ℂ] F.carrier) = F.filt ρ j) :
    (isoMk e he).inv.toLinearMap = (e.symm : F.carrier →ₗ[ℂ] E.carrier) := (rfl)

/-- A morphism of Klyachko filtrations is an isomorphism iff its underlying linear map is bijective
and maps every ray filtration step onto the target filtration step. -/
@[grind =]
theorem isIso_iff {E F : KlyachkoFiltration.{u} Φ} (f : E ⟶ F) :
    IsIso f ↔ Function.Bijective f.toLinearMap ∧
      ∀ ρ j, (E.filt ρ j).map f.toLinearMap = F.filt ρ j := by
  constructor
  · intro hf
    have hleft : (inv f).toLinearMap.comp f.toLinearMap = LinearMap.id := by
      have h := congrArg Hom.toLinearMap (IsIso.hom_inv_id f)
      simpa only [comp_toLinearMap, id_toLinearMap] using h
    have hright : f.toLinearMap.comp (inv f).toLinearMap = LinearMap.id := by
      have h := congrArg Hom.toLinearMap (IsIso.inv_hom_id f)
      simpa only [comp_toLinearMap, id_toLinearMap] using h
    refine ⟨⟨Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hleft x),
      Function.RightInverse.surjective (fun y ↦ DFunLike.congr_fun hright y)⟩, fun ρ j ↦ ?_⟩
    apply le_antisymm (f.map_filt_le ρ j)
    have h := Submodule.map_mono ((inv f).map_filt_le ρ j) (f := f.toLinearMap)
    rwa [← Submodule.map_comp, hright, Submodule.map_id] at h
  · rintro ⟨hbij, hfilt⟩
    let e : E.carrier ≃ₗ[ℂ] F.carrier := LinearEquiv.ofBijective f.toLinearMap hbij
    have heq : f = (isoMk e hfilt).hom := hom_ext rfl
    rw [heq]; infer_instance

/-- Underlying `ℂ`-linear equivalence induced by an isomorphism of Klyachko filtrations. -/
def isoToLinearEquiv {E F : KlyachkoFiltration.{u} Φ} (e : E ≅ F) :
    E.carrier ≃ₗ[ℂ] F.carrier :=
  LinearEquiv.ofLinearMap e.hom.toLinearMap e.inv.toLinearMap
    (by
      have h := congrArg Hom.toLinearMap e.inv_hom_id
      simpa only [comp_toLinearMap, id_toLinearMap] using h)
    (by
      have h := congrArg Hom.toLinearMap e.hom_inv_id
      simpa only [comp_toLinearMap, id_toLinearMap] using h)

@[simp, grind =]
theorem isoToLinearEquiv_apply {E F : KlyachkoFiltration.{u} Φ} (e : E ≅ F) (v : E.carrier) :
    isoToLinearEquiv e v = e.hom.toLinearMap v := (rfl)

@[simp, grind =]
theorem isoToLinearEquiv_symm_apply {E F : KlyachkoFiltration.{u} Φ} (e : E ≅ F) (w : F.carrier) :
    (isoToLinearEquiv e).symm w = e.inv.toLinearMap w := (rfl)

/-- An isomorphism of Klyachko filtrations maps every ray filtration step onto the target step. -/
theorem iso_map_filt {E F : KlyachkoFiltration.{u} Φ} (e : E ≅ F) (ρ : Φ.Ray) (j : ℤ) :
    (E.filt ρ j).map e.hom.toLinearMap = F.filt ρ j :=
  ((isIso_iff e.hom).1 inferInstance).2 ρ j

/-! ### Operations and Standard Filtrations -/

/-- The zero Klyachko filtration on `PUnit`. -/
@[expose] def zero (Φ : Fan i) : KlyachkoFiltration.{u} Φ where
  carrier := PUnit
  filt _ _ := ⊥
  antitone_filt _ _ _ _ := le_rfl
  exhaustive _ := ⟨0, fun _ _ ↦ Subsingleton.elim _ _⟩
  separated _ := ⟨0, fun _ _ ↦ rfl⟩

/-- The zero Klyachko filtration is a categorical zero object. -/
theorem isZero_zero (Φ : Fan i) : IsZero (zero.{u} Φ) :=
  ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ hom_ext (LinearMap.ext fun (x : PUnit) ↦ by
    cases x; exact map_zero f.toLinearMap)⟩⟩,
   fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ hom_ext (LinearMap.ext fun _ ↦ rfl)⟩⟩⟩

/-- `KlyachkoFiltration Φ` has a zero object. -/
instance instHasZeroObject : HasZeroObject (KlyachkoFiltration.{u} Φ) :=
  (isZero_zero Φ).hasZeroObject

/-- The direct sum `E ⊕ F` of two Klyachko filtrations on `E.carrier × F.carrier`. -/
@[expose] def directSum (E F : KlyachkoFiltration.{u} Φ) : KlyachkoFiltration.{u} Φ where
  carrier := E.carrier × F.carrier
  filt ρ j := (E.filt ρ j).prod (F.filt ρ j)
  antitone_filt ρ _ _ h := Submodule.prod_mono (E.antitone_filt ρ h) (F.antitone_filt ρ h)
  exhaustive ρ := by
    obtain ⟨a₁, ha₁⟩ := E.exhaustive ρ
    obtain ⟨a₂, ha₂⟩ := F.exhaustive ρ
    exact ⟨min a₁ a₂, fun j hj ↦ by
      rw [ha₁ j (le_trans hj (min_le_left _ _)), ha₂ j (le_trans hj (min_le_right _ _)),
        Submodule.prod_top]⟩
  separated ρ := by
    obtain ⟨b₁, hb₁⟩ := E.separated ρ
    obtain ⟨b₂, hb₂⟩ := F.separated ρ
    exact ⟨max b₁ b₂, fun j hj ↦ by
      rw [hb₁ j (lt_of_le_of_lt (le_max_left _ _) hj), hb₂ j (lt_of_le_of_lt (le_max_right _ _) hj),
        Submodule.prod_bot]⟩

@[simp, grind =]
theorem directSum_carrier (E F : KlyachkoFiltration.{u} Φ) :
    (E.directSum F).carrier = (E.carrier × F.carrier) := (rfl)

@[simp, grind =]
theorem directSum_filt (E F : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) (j : ℤ) :
    (E.directSum F).filt ρ j = (E.filt ρ j).prod (F.filt ρ j) := (rfl)

/-- Binary bicone witnessing `E.directSum F` as a binary biproduct in `KlyachkoFiltration Φ`. -/
def directSumBinaryBicone (E F : KlyachkoFiltration.{u} Φ) : BinaryBicone E F where
  pt := E.directSum F
  fst := ⟨LinearMap.fst ℂ E.carrier F.carrier, fun _ _ _ ⟨⟨_, _⟩, ⟨hv, _⟩, h⟩ ↦ h ▸ hv⟩
  snd := ⟨LinearMap.snd ℂ E.carrier F.carrier, fun _ _ _ ⟨⟨_, _⟩, ⟨_, hw⟩, h⟩ ↦ h ▸ hw⟩
  inl := ⟨LinearMap.inl ℂ E.carrier F.carrier, fun _ _ _ ⟨_, hv, h⟩ ↦ h ▸ ⟨hv, zero_mem _⟩⟩
  inr := ⟨LinearMap.inr ℂ E.carrier F.carrier, fun _ _ _ ⟨_, hw, h⟩ ↦ h ▸ ⟨zero_mem _, hw⟩⟩
  inl_fst := hom_ext (by ext x; rfl)
  inl_snd := hom_ext (by ext x; rfl)
  inr_fst := hom_ext (by ext x; rfl)
  inr_snd := hom_ext (by ext x; rfl)

/-- `KlyachkoFiltration Φ` has binary biproducts. -/
instance instHasBinaryBiproducts : HasBinaryBiproducts (KlyachkoFiltration.{u} Φ) where
  has_binary_biproduct E F :=
    hasBinaryBiproduct_of_total (directSumBinaryBicone E F)
      (hom_ext (LinearMap.ext fun ⟨v, w⟩ ↦ by
        change (v, (0 : F.carrier)) + ((0 : E.carrier), w) = (v, w)
        ext <;> simp))

/-- `KlyachkoFiltration Φ` has all finite biproducts. -/
instance instHasFiniteBiproducts : HasFiniteBiproducts (KlyachkoFiltration.{u} Φ) := by
  have _ : HasFiniteProducts (KlyachkoFiltration.{u} Φ) :=
    hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- The tensor product `E ⊗ F` of two Klyachko filtrations on `E.carrier ⊗[ℂ] F.carrier`. -/
@[expose] noncomputable def tensorProduct (E F : KlyachkoFiltration.{u} Φ) :
    KlyachkoFiltration.{u} Φ where
  carrier := E.carrier ⊗[ℂ] F.carrier
  filt ρ j := ⨆ (p : ℤ) (q : ℤ) (_ : p + q = j),
    Submodule.map₂ (TensorProduct.mk ℂ E.carrier F.carrier) (E.filt ρ p) (F.filt ρ q)
  antitone_filt ρ j₁ j₂ hle := by
    refine iSup_le fun p ↦ iSup_le fun q ↦ iSup_le fun hpq ↦ ?_
    have hpq' : p + (q + (j₁ - j₂)) = j₁ := by omega
    refine le_trans ?_ (le_iSup_of_le p (le_iSup_of_le (q + (j₁ - j₂)) (le_iSup_of_le hpq' le_rfl)))
    exact Submodule.map₂_le_map₂ le_rfl (F.antitone_filt ρ (by omega))
  exhaustive ρ := by
    obtain ⟨a₁, ha₁⟩ := E.exhaustive ρ
    obtain ⟨a₂, ha₂⟩ := F.exhaustive ρ
    refine ⟨a₁ + a₂, fun j hj ↦ eq_top_iff.2 ?_⟩
    have hsum : a₁ + (j - a₁) = j := by omega
    have h1 : Submodule.map₂ (TensorProduct.mk ℂ E.carrier F.carrier)
        (E.filt ρ a₁) (F.filt ρ (j - a₁)) = ⊤ := by
      rw [ha₁ a₁ le_rfl, ha₂ (j - a₁) (by omega), TensorProduct.map₂_mk_top_top_eq_top]
    rw [← h1]
    exact le_iSup_of_le a₁ (le_iSup_of_le (j - a₁) (le_iSup_of_le hsum le_rfl))
  separated ρ := by
    obtain ⟨b₁, hb₁⟩ := E.separated ρ
    obtain ⟨b₂, hb₂⟩ := F.separated ρ
    refine ⟨b₁ + b₂, fun j hj ↦ eq_bot_iff.2 (iSup_le fun p ↦ iSup_le fun q ↦ iSup_le fun hpq ↦ ?_)⟩
    by_cases hp : p > b₁
    · rw [hb₁ p hp, Submodule.map₂_bot_left]
    · rw [hb₂ q (by omega), Submodule.map₂_bot_right]

/-- Definitional unfolding of `(E.tensorProduct F).filt ρ j`. -/
theorem tensorProduct_filt_def (E F : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) (j : ℤ) :
    (E.tensorProduct F).filt ρ j = ⨆ (p : ℤ) (q : ℤ) (_ : p + q = j),
      Submodule.map₂ (TensorProduct.mk ℂ E.carrier F.carrier) (E.filt ρ p) (F.filt ρ q) := (rfl)

/-- A pure tensor `v ⊗ₜ w` with `v ∈ E.filt ρ p` and `w ∈ F.filt ρ q` lies in
`(E.tensorProduct F).filt ρ (p + q)`. -/
theorem tmul_mem_tensorProduct_filt {E F : KlyachkoFiltration.{u} Φ} {ρ : Φ.Ray} {p q : ℤ}
    {v : E.carrier} {w : F.carrier} (hv : v ∈ E.filt ρ p) (hw : w ∈ F.filt ρ q) :
    v ⊗ₜ[ℂ] w ∈ (E.tensorProduct F).filt ρ (p + q) := by
  rw [tensorProduct_filt_def]
  exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem q
    (Submodule.mem_iSup_of_mem rfl (Submodule.apply_mem_map₂ _ hv hw)))

/-- The dual Klyachko filtration `E∨` on `Module.Dual ℂ E.carrier` with
`(E∨)^ρ(j) = (E^ρ(1 - j))⊥`. -/
@[expose] def dual (E : KlyachkoFiltration.{u} Φ) : KlyachkoFiltration.{u} Φ where
  carrier := Module.Dual ℂ E.carrier
  filt ρ j := (E.filt ρ (1 - j)).dualAnnihilator
  antitone_filt ρ _ _ hle := Submodule.dualAnnihilator_anti (E.antitone_filt ρ (by omega))
  exhaustive ρ := by
    obtain ⟨b, hb⟩ := E.separated ρ
    exact ⟨-b, fun j hj ↦ by rw [hb (1 - j) (by omega), Submodule.dualAnnihilator_bot]⟩
  separated ρ := by
    obtain ⟨a, ha⟩ := E.exhaustive ρ
    exact ⟨-a, fun j hj ↦ by rw [ha (1 - j) (by omega), Submodule.dualAnnihilator_top]⟩

@[simp, grind =]
theorem dual_filt (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) (j : ℤ) :
    E.dual.filt ρ j = (E.filt ρ (1 - j)).dualAnnihilator := (rfl)

@[grind =]
theorem mem_dual_filt_iff (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) (j : ℤ)
    (φ : Module.Dual ℂ E.carrier) :
    φ ∈ E.dual.filt ρ j ↔ ∀ v ∈ E.filt ρ (1 - j), φ v = 0 :=
  Submodule.mem_dualAnnihilator φ

/-- Rank-one Klyachko filtration `L_D` attached to a torus-invariant Weil divisor
`D : Φ.Ray →₀ ℤ`, carried on `ULift.{u} ℂ`. -/
@[expose] def lineBundle (D : Φ.Ray →₀ ℤ) : KlyachkoFiltration.{u} Φ where
  carrier := ULift.{u} ℂ
  filt ρ j := if j ≤ D ρ then ⊤ else ⊥
  antitone_filt ρ j₁ j₂ hle := by
    dsimp only
    by_cases h₂ : j₂ ≤ D ρ
    · rw [ite_eq_left h₂, ite_eq_left (le_trans hle h₂)]
    · rw [ite_eq_right h₂]; exact bot_le
  exhaustive ρ := ⟨D ρ, fun _ hj ↦ ite_eq_left hj⟩
  separated ρ := ⟨D ρ, fun _ hj ↦ ite_eq_right (not_le.mpr hj)⟩

@[simp, grind =]
theorem lineBundle_filt (D : Φ.Ray →₀ ℤ) (ρ : Φ.Ray) (j : ℤ) :
    (lineBundle.{u} D).filt ρ j = if j ≤ D ρ then ⊤ else ⊥ := (rfl)

@[simp]
theorem finrank_lineBundle (D : Φ.Ray →₀ ℤ) :
    Module.finrank ℂ (lineBundle.{u} D).carrier = 1 := by
  change Module.finrank ℂ (ULift.{u} ℂ) = 1
  have h := (ULift.moduleEquiv (R := ℂ) (M := ℂ)).finrank_eq
  simpa only [Module.finrank_self] using h

/-- Divisor shift `E(D)` of a Klyachko filtration `E` by `D : Φ.Ray →₀ ℤ`, keeping `E.carrier`
and shifting ray filtrations by `E(D)^ρ(j) = E^ρ(j - D ρ)`. -/
@[expose] def shift (E : KlyachkoFiltration.{u} Φ) (D : Φ.Ray →₀ ℤ) :
    KlyachkoFiltration.{u} Φ where
  carrier := E.carrier
  filt ρ j := E.filt ρ (j - D ρ)
  antitone_filt ρ _ _ hle := E.antitone_filt ρ (by omega)
  exhaustive ρ := by
    obtain ⟨a, ha⟩ := E.exhaustive ρ
    exact ⟨a + D ρ, fun j hj ↦ ha (j - D ρ) (by omega)⟩
  separated ρ := by
    obtain ⟨b, hb⟩ := E.separated ρ
    exact ⟨b + D ρ, fun j hj ↦ hb (j - D ρ) (by omega)⟩

@[simp, grind =]
theorem shift_carrier (E : KlyachkoFiltration.{u} Φ) (D : Φ.Ray →₀ ℤ) :
    (E.shift D).carrier = E.carrier := (rfl)

@[simp, grind =]
theorem shift_filt (E : KlyachkoFiltration.{u} Φ) (D : Φ.Ray →₀ ℤ) (ρ : Φ.Ray) (j : ℤ) :
    (E.shift D).filt ρ j = E.filt ρ (j - D ρ) := (rfl)

/-- Canonical isomorphism `E ⊗ L_D ≅ E(D)` identifying tensoring by a line-bundle filtration with
shifting every ray filtration by `D`. -/
noncomputable def tensorLineBundleIso (E : KlyachkoFiltration.{u} Φ) (D : Φ.Ray →₀ ℤ) :
    E.tensorProduct (lineBundle.{u} D) ≅ E.shift D :=
  let e : E.carrier ⊗[ℂ] ULift.{u} ℂ ≃ₗ[ℂ] E.carrier :=
    (TensorProduct.congr (LinearEquiv.refl ℂ E.carrier)
      (ULift.moduleEquiv (R := ℂ) (M := ℂ))).trans (TensorProduct.rid ℂ E.carrier)
  have he_tmul : ∀ (v : E.carrier) (c : ULift.{u} ℂ), e (v ⊗ₜ[ℂ] c) = c.down • v := by
    intro v c
    change (TensorProduct.rid ℂ E.carrier)
      ((TensorProduct.congr (LinearEquiv.refl ℂ E.carrier)
        (ULift.moduleEquiv (R := ℂ) (M := ℂ))) (v ⊗ₜ[ℂ] c)) = c.down • v
    simp
  isoMk (E := E.tensorProduct (lineBundle.{u} D)) (F := E.shift D) e fun ρ j ↦ by
    change (⨆ (p : ℤ) (q : ℤ) (_ : p + q = j),
        Submodule.map₂ (TensorProduct.mk ℂ E.carrier (ULift.{u} ℂ))
          (E.filt ρ p) (if q ≤ D ρ then ⊤ else ⊥)).map
        (e : E.carrier ⊗[ℂ] ULift.{u} ℂ →ₗ[ℂ] E.carrier) =
      E.filt ρ (j - D ρ)
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun p ↦ iSup_le fun q ↦ iSup_le fun hpq ↦ ?_
      by_cases hq : q ≤ D ρ
      · rw [ite_eq_left hq]
        refine Submodule.map₂_le.2 fun v hv w _ ↦ ?_
        change e (v ⊗ₜ[ℂ] w) ∈ E.filt ρ (j - D ρ)
        rw [he_tmul]; exact Submodule.smul_mem _ _ (E.antitone_filt ρ (by omega) hv)
      · rw [ite_eq_right hq, Submodule.map₂_bot_right]; exact bot_le
    · intro v hv
      refine ⟨v ⊗ₜ[ℂ] ULift.up (1 : ℂ), ?_, by change e _ = v; rw [he_tmul, one_smul]⟩
      have hsum : (j - D ρ) + D ρ = j := by omega
      exact Submodule.mem_iSup_of_mem (j - D ρ) (Submodule.mem_iSup_of_mem (D ρ)
        (Submodule.mem_iSup_of_mem hsum
          (Submodule.apply_mem_map₂ _ hv (by rw [ite_eq_left le_rfl]; trivial))))

@[simp, grind =]
theorem tensorLineBundleIso_hom_tmul (E : KlyachkoFiltration.{u} Φ) (D : Φ.Ray →₀ ℤ)
    (v : E.carrier) (c : ULift.{u} ℂ) :
    (E.tensorLineBundleIso D).hom.toLinearMap (v ⊗ₜ[ℂ] c) = c.down • v := by
  change (TensorProduct.rid ℂ E.carrier)
    ((TensorProduct.congr (LinearEquiv.refl ℂ E.carrier)
      (ULift.moduleEquiv (R := ℂ) (M := ℂ))) (v ⊗ₜ[ℂ] c)) = c.down • v
  simp

@[simp, grind =]
theorem tensorLineBundleIso_inv_apply (E : KlyachkoFiltration.{u} Φ) (D : Φ.Ray →₀ ℤ)
    (v : E.carrier) :
    (E.tensorLineBundleIso D).inv.toLinearMap v = v ⊗ₜ[ℂ] ULift.up (1 : ℂ) := by
  change ((TensorProduct.congr (LinearEquiv.refl ℂ E.carrier)
    (ULift.moduleEquiv (R := ℂ) (M := ℂ))).trans (TensorProduct.rid ℂ E.carrier)).symm v =
    v ⊗ₜ[ℂ] ULift.up (1 : ℂ)
  simp

/-- The canonical tangent Klyachko filtration `T_Φ` on `ℂ ⊗[ℤ] N` with `T^ρ(j) = ⊤` for `j ≤ 0`,
`ℂ · (1 ⊗ u_ρ)` for `j = 1`, and `⊥` for `j > 1`. -/
@[expose] noncomputable def tangent (Φ : Fan i) : KlyachkoFiltration Φ where
  carrier := ℂ ⊗[ℤ] N
  finiteDimensional := by have _ := Φ.lattice.finite; infer_instance
  filt ρ j :=
    if j ≤ 0 then ⊤
    else if j = 1 then Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℤ] Φ.rayGenerator ρ}
    else ⊥
  antitone_filt ρ j₁ j₂ hle := by
    dsimp only
    by_cases h₂ : j₂ ≤ 0
    · rw [ite_eq_left h₂, ite_eq_left (le_trans hle h₂)]
    · rw [ite_eq_right h₂]
      by_cases h₂1 : j₂ = 1
      · rw [ite_eq_left h₂1]
        by_cases h₁ : j₁ ≤ 0
        · rw [ite_eq_left h₁]; exact le_top
        · rw [ite_eq_right h₁, ite_eq_left (by omega)]
      · rw [ite_eq_right h₂1]; exact bot_le
  exhaustive _ := ⟨0, fun _ hj ↦ ite_eq_left hj⟩
  separated _ := ⟨1, fun _ hj ↦ by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩

@[simp]
theorem tangent_filt_of_le_zero (Φ : Fan i) (ρ : Φ.Ray) {j : ℤ} (hj : j ≤ 0) :
    (tangent Φ).filt ρ j = ⊤ := ite_eq_left hj

@[simp]
theorem tangent_filt_one (Φ : Fan i) (ρ : Φ.Ray) :
    (tangent Φ).filt ρ 1 = Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℤ] Φ.rayGenerator ρ} := by
  change (if (1 : ℤ) ≤ 0 then (⊤ : Submodule ℂ (ℂ ⊗[ℤ] N))
    else if (1 : ℤ) = 1 then Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℤ] Φ.rayGenerator ρ} else ⊥) = _
  rw [ite_eq_right (by omega), ite_eq_left rfl]

@[simp]
theorem tangent_filt_of_one_lt (Φ : Fan i) (ρ : Φ.Ray) {j : ℤ} (hj : 1 < j) :
    (tangent Φ).filt ρ j = ⊥ := by
  change (if j ≤ 0 then (⊤ : Submodule ℂ (ℂ ⊗[ℤ] N))
    else if j = 1 then Submodule.span ℂ {(1 : ℂ) ⊗ₜ[ℤ] Φ.rayGenerator ρ} else ⊥) = ⊥
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

@[simp]
theorem finrank_tangent (Φ : Fan i) :
    Module.finrank ℂ (tangent Φ).carrier = Module.finrank ℤ N := by
  have _ := Φ.lattice.free
  have _ := Φ.lattice.finite
  exact Module.finrank_baseChange (R := ℂ) (S := ℤ) (M' := N)

/-! ### Cone Weight Subspaces, Bigraded Quotients, and First Chern Divisor -/

/-- Helper: for nested submodules `q ≤ p` of a finite-dimensional space,
`finrank (p / q.comap p.subtype) = finrank p - finrank q`. -/
private lemma finrank_quotient_comap_subtype {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] {p q : Submodule ℂ M} (hqp : q ≤ p) :
    Module.finrank ℂ (p ⧸ q.comap p.subtype) = Module.finrank ℂ p - Module.finrank ℂ q := by
  have hq := (q.comap p.subtype).finrank_quotient_add_finrank
  have hmap : (q.comap p.subtype).map p.subtype = q := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hqp]
  have hf : Module.finrank ℂ (q.comap p.subtype) = Module.finrank ℂ q := by
    rw [← Submodule.finrank_map_subtype_eq, hmap]
  omega

/-- The cone weight subspace `E^σ_m = ⋂_{ρ ≤ σ} E^ρ(m(u_ρ))` attached to a cone `σ` of `Φ` and a
character `m : N →+ ℤ`. -/
noncomputable def coneSubspace (E : KlyachkoFiltration.{u} Φ) (σ : Φ.cones) (m : N →+ ℤ) :
    Submodule ℂ E.carrier :=
  ⨅ (ρ : Φ.Ray) (_ : ρ.toCone ≤ σ), E.filt ρ (m (Φ.rayGenerator ρ))

/-- Definitional unfolding of `E.coneSubspace σ m`. -/
theorem coneSubspace_def (E : KlyachkoFiltration.{u} Φ) (σ : Φ.cones) (m : N →+ ℤ) :
    E.coneSubspace σ m =
      ⨅ (ρ : Φ.Ray) (_ : ρ.toCone ≤ σ), E.filt ρ (m (Φ.rayGenerator ρ)) := (rfl)

@[grind =]
theorem mem_coneSubspace_iff (E : KlyachkoFiltration.{u} Φ) (σ : Φ.cones) (m : N →+ ℤ)
    (v : E.carrier) :
    v ∈ E.coneSubspace σ m ↔
      ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → v ∈ E.filt ρ (m (Φ.rayGenerator ρ)) := by
  simp [coneSubspace_def]

/-- Enlarging a cone shrinks the cone weight subspace. -/
theorem coneSubspace_anti_cone (E : KlyachkoFiltration.{u} Φ) {σ τ : Φ.cones} (h : τ ≤ σ)
    (m : N →+ ℤ) : E.coneSubspace σ m ≤ E.coneSubspace τ m := fun v hv ↦
  (E.mem_coneSubspace_iff τ m v).2 fun ρ hρ ↦
    (E.mem_coneSubspace_iff σ m v).1 hv ρ (hρ.trans h)

/-- If `m' - m ∈ dualSemigroup Φ.lattice σ`, then `E^σ_{m'} ≤ E^σ_m`. -/
theorem coneSubspace_anti_dualSemigroup (E : KlyachkoFiltration.{u} Φ) (σ : Φ.cones)
    {m m' : N →+ ℤ} (hm : m' - m ∈ dualSemigroup Φ.lattice σ.1) :
    E.coneSubspace σ m' ≤ E.coneSubspace σ m := fun v hv ↦ by
  rw [mem_coneSubspace_iff] at hv ⊢
  have hnonneg := (Fan.mem_dualSemigroup_iff_rayGenerator Φ σ (m' - m)).1 hm
  intro ρ hρ
  have h0 := hnonneg ρ hρ
  simp only [AddMonoidHom.sub_apply] at h0
  exact E.antitone_filt ρ (by omega) (hv ρ hρ)

/-- Characters differing by an element of `coneRayPerpSubgroup Φ σ` yield the same cone weight
subspace. -/
theorem coneSubspace_eq_of_sub_mem_coneRayPerp (E : KlyachkoFiltration.{u} Φ) (σ : Φ.cones)
    {m m' : N →+ ℤ} (hm : m' - m ∈ coneRayPerpSubgroup Φ σ) :
    E.coneSubspace σ m' = E.coneSubspace σ m := by
  ext v
  simp only [mem_coneSubspace_iff]
  refine forall₂_congr fun ρ hρ ↦ ?_
  have h0 : m' (Φ.rayGenerator ρ) - m (Φ.rayGenerator ρ) = 0 := hm ρ hρ
  rw [sub_eq_zero.1 h0]

/-- The strict cone weight subspace inside `E^σ_m`, spanned by the subspaces where at least one
ray filtration index strictly increases. -/
noncomputable def coneStrictSubspace (E : KlyachkoFiltration.{u} Φ) (σ : Φ.cones) (m : N →+ ℤ) :
    Submodule ℂ E.carrier :=
  ⨆ (ρ₀ : Φ.Ray) (_ : ρ₀.toCone ≤ σ),
    (E.coneSubspace σ m) ⊓ E.filt ρ₀ (m (Φ.rayGenerator ρ₀) + 1)

/-- Definitional unfolding of `E.coneStrictSubspace σ m`. -/
theorem coneStrictSubspace_def (E : KlyachkoFiltration.{u} Φ) (σ : Φ.cones) (m : N →+ ℤ) :
    E.coneStrictSubspace σ m =
      ⨆ (ρ₀ : Φ.Ray) (_ : ρ₀.toCone ≤ σ),
        (E.coneSubspace σ m) ⊓ E.filt ρ₀ (m (Φ.rayGenerator ρ₀) + 1) := (rfl)

/-- `E.coneStrictSubspace σ m` is always contained in `E.coneSubspace σ m`. -/
theorem coneStrictSubspace_le (E : KlyachkoFiltration.{u} Φ) (σ : Φ.cones) (m : N →+ ℤ) :
    E.coneStrictSubspace σ m ≤ E.coneSubspace σ m :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ inf_le_left

/-- Characters differing by an element of `coneRayPerpSubgroup Φ σ` yield the same strict cone
weight subspace. -/
theorem coneStrictSubspace_eq_of_sub_mem_coneRayPerp (E : KlyachkoFiltration.{u} Φ)
    (σ : Φ.cones) {m m' : N →+ ℤ} (hm : m' - m ∈ coneRayPerpSubgroup Φ σ) :
    E.coneStrictSubspace σ m' = E.coneStrictSubspace σ m := by
  rw [coneStrictSubspace_def, coneStrictSubspace_def,
    E.coneSubspace_eq_of_sub_mem_coneRayPerp σ hm]
  refine iSup_congr fun ρ ↦ iSup_congr fun hρ ↦ ?_
  have h0 : m' (Φ.rayGenerator ρ) - m (Φ.rayGenerator ρ) = 0 := hm ρ hρ
  rw [sub_eq_zero.1 h0]

/-- The bigraded quotient `E^{[σ]}_m = E^σ_m / E^{σ,>}_m` at a cone `σ` and character `m`. -/
abbrev coneBigradedQuotient (E : KlyachkoFiltration.{u} Φ) (σ : Φ.cones) (m : N →+ ℤ) :
    Type u :=
  E.coneSubspace σ m ⧸ (E.coneStrictSubspace σ m).comap (E.coneSubspace σ m).subtype

/-- The dimension of `E.coneBigradedQuotient σ m` depends only on the class of `m` modulo
`coneRayPerpSubgroup Φ σ`. -/
theorem finrank_coneBigradedQuotient_eq_of_sub_mem_coneRayPerp
    (E : KlyachkoFiltration.{u} Φ) (σ : Φ.cones) {m m' : N →+ ℤ}
    (hm : m' - m ∈ coneRayPerpSubgroup Φ σ) :
    Module.finrank ℂ (E.coneBigradedQuotient σ m') =
      Module.finrank ℂ (E.coneBigradedQuotient σ m) := by
  rw [finrank_quotient_comap_subtype (E.coneStrictSubspace_le σ m'),
    finrank_quotient_comap_subtype (E.coneStrictSubspace_le σ m),
    E.coneSubspace_eq_of_sub_mem_coneRayPerp σ hm,
    E.coneStrictSubspace_eq_of_sub_mem_coneRayPerp σ hm]

/-- The step-jump dimension `dim(E^ρ(j) / E^ρ(j + 1))` equals
`dim E^ρ(j) - dim E^ρ(j + 1)`. -/
theorem finrank_filt_quotient (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) (j : ℤ) :
    Module.finrank ℂ (E.filt ρ j ⧸ (E.filt ρ (j + 1)).comap (E.filt ρ j).subtype) =
      Module.finrank ℂ (E.filt ρ j) - Module.finrank ℂ (E.filt ρ (j + 1)) :=
  finrank_quotient_comap_subtype (E.antitone_filt ρ (by omega))

/-- The coefficient of `c_1(E)` at a ray `ρ`:
`∑ᶠ j : ℤ, j * (dim E^ρ(j) - dim E^ρ(j + 1))`. -/
noncomputable def firstChernCoeff (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) : ℤ :=
  ∑ᶠ j : ℤ, j * (Module.finrank ℂ (E.filt ρ j) - Module.finrank ℂ (E.filt ρ (j + 1)) : ℤ)

/-- Definitional unfolding of `E.firstChernCoeff ρ`. -/
theorem firstChernCoeff_def (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) :
    E.firstChernCoeff ρ =
      ∑ᶠ j : ℤ, j * (Module.finrank ℂ (E.filt ρ j) - Module.finrank ℂ (E.filt ρ (j + 1)) : ℤ) :=
  (rfl)

/-- Computing `E.firstChernCoeff ρ` as a finite sum over any interval `[a, b]` containing all
dimension jumps. -/
theorem firstChernCoeff_eq_sum_Icc (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) {a b : ℤ}
    (ha : ∀ j ≤ a, E.filt ρ j = ⊤) (hb : ∀ j > b, E.filt ρ j = ⊥) :
    E.firstChernCoeff ρ =
      ∑ j ∈ Finset.Icc a b,
        j * ((Module.finrank ℂ (E.filt ρ j) : ℤ) - Module.finrank ℂ (E.filt ρ (j + 1))) := by
  rw [firstChernCoeff_def, finsum_eq_sum_of_support_subset _ (s := Finset.Icc a b)]
  intro j hj
  simp only [Finset.coe_Icc, Set.mem_Icc]
  by_contra hmem; simp only [not_and_or, not_le] at hmem
  rw [Function.mem_support] at hj
  rcases hmem with hlt | hgt
  · rw [ha j (by omega), ha (j + 1) (by omega), sub_self, mul_zero] at hj; exact hj rfl
  · rw [hb j hgt, hb (j + 1) (by omega), sub_self, mul_zero] at hj; exact hj rfl

/-- The sum of all jump dimensions along a ray equals `Module.finrank ℂ E.carrier`. -/
theorem sum_finrank_step_eq_finrank (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) {a b : ℤ}
    (hab : a ≤ b + 1) (ha : ∀ j ≤ a, E.filt ρ j = ⊤) (hb : ∀ j > b, E.filt ρ j = ⊥) :
    ∑ j ∈ Finset.Icc a b,
      ((Module.finrank ℂ (E.filt ρ j) : ℤ) - Module.finrank ℂ (E.filt ρ (j + 1))) =
      Module.finrank ℂ E.carrier := by
  have htel : ∀ k : ℕ,
      ∑ n ∈ Finset.range k,
        ((Module.finrank ℂ (E.filt ρ (a + n)) : ℤ) -
          Module.finrank ℂ (E.filt ρ (a + (n + 1)))) =
      (Module.finrank ℂ (E.filt ρ a) : ℤ) - Module.finrank ℂ (E.filt ρ (a + k)) := by
    intro k; induction k with
    | zero => rw [Finset.sum_range_zero, Nat.cast_zero, add_zero, sub_self]
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hbij : ∑ j ∈ Finset.Icc a b,
      ((Module.finrank ℂ (E.filt ρ j) : ℤ) - Module.finrank ℂ (E.filt ρ (j + 1))) =
      ∑ n ∈ Finset.range (b + 1 - a).toNat,
        ((Module.finrank ℂ (E.filt ρ (a + n)) : ℤ) -
          Module.finrank ℂ (E.filt ρ (a + (n + 1)))) := by
    refine Finset.sum_bij (fun j _ ↦ (j - a).toNat)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun n hn ↦ by
        simp only [Finset.mem_range] at hn
        exact ⟨a + n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj
        have h1 : a + ((j - a).toNat : ℤ) = j := by omega
        have h2 : a + (((j - a).toNat : ℤ) + 1) = j + 1 := by omega
        rw [h1, h2])
  have hcard : a + ((b + 1 - a).toNat : ℤ) = b + 1 := by omega
  rw [hbij, htel, hcard, ha a le_rfl, hb (b + 1) (by omega), finrank_top, finrank_bot]
  simp

/-- The first Chern Weil divisor `c_1(E) ∈ Φ.Ray →₀ ℤ` of a Klyachko filtration `E`. -/
noncomputable def firstChernDivisor (E : KlyachkoFiltration.{u} Φ) : Φ.Ray →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm E.firstChernCoeff

/-- Definitional unfolding of `E.firstChernDivisor`. -/
theorem firstChernDivisor_def (E : KlyachkoFiltration.{u} Φ) :
    E.firstChernDivisor = Finsupp.equivFunOnFinite.symm E.firstChernCoeff := (rfl)

@[simp, grind =]
theorem firstChernDivisor_apply (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) :
    E.firstChernDivisor ρ = E.firstChernCoeff ρ := by
  simp [firstChernDivisor_def]

private lemma finrank_submodule_prod {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [FiniteDimensional ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂] [FiniteDimensional ℂ M₂]
    (p : Submodule ℂ M₁) (q : Submodule ℂ M₂) :
    Module.finrank ℂ (p.prod q) = Module.finrank ℂ p + Module.finrank ℂ q := by
  let e : (p × q) ≃ₗ[ℂ] p.prod q :=
    { toFun := fun x ↦ ⟨(x.1.1, x.2.1), ⟨x.1.2, x.2.2⟩⟩
      invFun := fun y ↦ (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [← e.finrank_eq, Module.finrank_prod]

/-- The first Chern divisor is additive on direct sums: `c_1(E ⊕ F) = c_1(E) + c_1(F)`. -/
@[simp]
theorem firstChernDivisor_directSum (E F : KlyachkoFiltration.{u} Φ) :
    (E.directSum F).firstChernDivisor = E.firstChernDivisor + F.firstChernDivisor := by
  ext ρ
  simp only [Finsupp.coe_add, Pi.add_apply, firstChernDivisor_apply]
  obtain ⟨a₁, ha₁⟩ := E.exhaustive ρ; obtain ⟨a₂, ha₂⟩ := F.exhaustive ρ
  obtain ⟨b₁, hb₁⟩ := E.separated ρ; obtain ⟨b₂, hb₂⟩ := F.separated ρ
  have haE : ∀ j ≤ min a₁ a₂, E.filt ρ j = ⊤ :=
    fun j hj ↦ ha₁ j (le_trans hj (min_le_left _ _))
  have haF : ∀ j ≤ min a₁ a₂, F.filt ρ j = ⊤ :=
    fun j hj ↦ ha₂ j (le_trans hj (min_le_right _ _))
  have hbE : ∀ j > max b₁ b₂, E.filt ρ j = ⊥ :=
    fun j hj ↦ hb₁ j (lt_of_le_of_lt (le_max_left _ _) hj)
  have hbF : ∀ j > max b₁ b₂, F.filt ρ j = ⊥ :=
    fun j hj ↦ hb₂ j (lt_of_le_of_lt (le_max_right _ _) hj)
  rw [E.firstChernCoeff_eq_sum_Icc ρ haE hbE, F.firstChernCoeff_eq_sum_Icc ρ haF hbF,
    (E.directSum F).firstChernCoeff_eq_sum_Icc ρ
      (fun j hj ↦ by
        change (E.filt ρ j).prod (F.filt ρ j) = ⊤
        rw [haE j hj, haF j hj, Submodule.prod_top])
      (fun j hj ↦ by
        change (E.filt ρ j).prod (F.filt ρ j) = ⊥
        rw [hbE j hj, hbF j hj, Submodule.prod_bot]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : Module.finrank ℂ ((E.directSum F).filt ρ j) =
      Module.finrank ℂ (E.filt ρ j) + Module.finrank ℂ (F.filt ρ j) :=
    finrank_submodule_prod (E.filt ρ j) (F.filt ρ j)
  have h2 : Module.finrank ℂ ((E.directSum F).filt ρ (j + 1)) =
      Module.finrank ℂ (E.filt ρ (j + 1)) + Module.finrank ℂ (F.filt ρ (j + 1)) :=
    finrank_submodule_prod (E.filt ρ (j + 1)) (F.filt ρ (j + 1))
  rw [h1, h2]; push_cast; ring

/-- The first Chern divisor of a shifted Klyachko filtration satisfies
`c_1(E(D)) = c_1(E) + rk(E) • D`. -/
@[simp]
theorem firstChernDivisor_shift (E : KlyachkoFiltration.{u} Φ) (D : Φ.Ray →₀ ℤ) :
    (E.shift D).firstChernDivisor =
      E.firstChernDivisor + (Module.finrank ℂ E.carrier : ℤ) • D := by
  ext ρ
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    firstChernDivisor_apply]
  obtain ⟨a₀, ha₀⟩ := E.exhaustive ρ; obtain ⟨b₀, hb₀⟩ := E.separated ρ
  set a := min a₀ b₀; set b := max a₀ b₀
  have ha : ∀ j ≤ a, E.filt ρ j = ⊤ := fun j hj ↦ ha₀ j (le_trans hj (min_le_left _ _))
  have hb : ∀ j > b, E.filt ρ j = ⊥ := fun j hj ↦ hb₀ j (lt_of_le_of_lt (le_max_right _ _) hj)
  have haS : ∀ j ≤ a + D ρ, (E.shift D).filt ρ j = ⊤ := fun j hj ↦ ha (j - D ρ) (by omega)
  have hbS : ∀ j > b + D ρ, (E.shift D).filt ρ j = ⊥ := fun j hj ↦ hb (j - D ρ) (by omega)
  rw [(E.shift D).firstChernCoeff_eq_sum_Icc ρ haS hbS, E.firstChernCoeff_eq_sum_Icc ρ ha hb]
  have hbij : ∑ j ∈ Finset.Icc (a + D ρ) (b + D ρ),
      j * ((Module.finrank ℂ ((E.shift D).filt ρ j) : ℤ) -
        Module.finrank ℂ ((E.shift D).filt ρ (j + 1))) =
      ∑ k ∈ Finset.Icc a b,
        (k + D ρ) * ((Module.finrank ℂ (E.filt ρ k) : ℤ) -
          Module.finrank ℂ (E.filt ρ (k + 1))) :=
    Finset.sum_bij (fun j _ ↦ j - D ρ)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        exact ⟨k + D ρ, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩)
      (fun j _ ↦ by
        have h1 : j - D ρ + D ρ = j := by omega
        have h2 : j + 1 - D ρ = j - D ρ + 1 := by omega
        change j * ((Module.finrank ℂ (E.filt ρ (j - D ρ)) : ℤ) -
          Module.finrank ℂ (E.filt ρ (j + 1 - D ρ))) =
          (j - D ρ + D ρ) * ((Module.finrank ℂ (E.filt ρ (j - D ρ)) : ℤ) -
            Module.finrank ℂ (E.filt ρ (j - D ρ + 1)))
        rw [h1, h2])
  rw [hbij]
  have hexp : ∑ k ∈ Finset.Icc a b,
      (k + D ρ) * ((Module.finrank ℂ (E.filt ρ k) : ℤ) -
        Module.finrank ℂ (E.filt ρ (k + 1))) =
      (∑ k ∈ Finset.Icc a b,
        k * ((Module.finrank ℂ (E.filt ρ k) : ℤ) - Module.finrank ℂ (E.filt ρ (k + 1)))) +
      D ρ * ∑ k ∈ Finset.Icc a b,
        ((Module.finrank ℂ (E.filt ρ k) : ℤ) - Module.finrank ℂ (E.filt ρ (k + 1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, E.sum_finrank_step_eq_finrank ρ (by omega) ha hb, mul_comm]

/-- The first Chern divisor of the rank-one filtration `lineBundle D` is `D`. -/
@[simp]
theorem firstChernDivisor_lineBundle (D : Φ.Ray →₀ ℤ) :
    (lineBundle.{u} D).firstChernDivisor = D := by
  ext ρ
  rw [firstChernDivisor_apply,
    (lineBundle.{u} D).firstChernCoeff_eq_sum_Icc ρ (a := D ρ) (b := D ρ)
      (fun _ hj ↦ ite_eq_left hj) (fun _ hj ↦ ite_eq_right (not_le.mpr hj)),
    Finset.Icc_self, Finset.sum_singleton]
  have h1 : (lineBundle.{u} D).filt ρ (D ρ) = ⊤ := ite_eq_left le_rfl
  have h2 : (lineBundle.{u} D).filt ρ (D ρ + 1) = ⊥ := ite_eq_right (by omega)
  rw [h1, h2, finrank_top, finrank_bot, finrank_lineBundle]
  simp

/-- Isomorphic Klyachko filtrations have the same first Chern divisor. -/
theorem firstChernDivisor_eq_of_iso {E F : KlyachkoFiltration.{u} Φ} (e : E ≅ F) :
    E.firstChernDivisor = F.firstChernDivisor := by
  ext ρ
  simp only [firstChernDivisor_apply, firstChernCoeff_def]
  refine finsum_congr fun j ↦ ?_
  have hf : ∀ k : ℤ, Module.finrank ℂ (E.filt ρ k) = Module.finrank ℂ (F.filt ρ k) := fun k ↦ by
    have hmap := iso_map_filt e ρ k
    let φ : E.filt ρ k ≃ₗ[ℂ] F.filt ρ k :=
      LinearEquiv.ofBijective
        ((e.hom.toLinearMap.domRestrict (E.filt ρ k)).codRestrict (F.filt ρ k)
          (fun x ↦ hmap ▸ ⟨x.1, x.2, rfl⟩))
        ⟨fun _ _ hxy ↦ Subtype.ext ((isoToLinearEquiv e).injective (congrArg Subtype.val hxy)),
         fun ⟨y, hy⟩ ↦ by
           rw [← hmap] at hy
           rcases hy with ⟨x, hx, rfl⟩
           exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩⟩
    exact φ.finrank_eq
  rw [hf j, hf (j + 1)]

/-! ### Canonical Jump Flags and Shifting Indices -/

/-- The set of dimensions `η(E; ρ) = { dim E^ρ(j) | j ∈ ℤ }` attained by the ray filtration of `E`
at `ρ`, packaged as a `Finset ℕ`. -/
noncomputable def dimJumpSet (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) : Finset ℕ := by
  classical
  exact (Finset.range (Module.finrank ℂ E.carrier + 1)).filter
    fun d ↦ ∃ j : ℤ, Module.finrank ℂ (E.filt ρ j) = d

@[grind =]
theorem mem_dimJumpSet_iff (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) (d : ℕ) :
    d ∈ E.dimJumpSet ρ ↔ ∃ j : ℤ, Module.finrank ℂ (E.filt ρ j) = d := by
  classical
  simp only [dimJumpSet, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨j, rfl⟩
  exact Nat.lt_succ_of_le (Submodule.finrank_le (E.filt ρ j))

theorem zero_mem_dimJumpSet (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) :
    0 ∈ E.dimJumpSet ρ := by
  obtain ⟨b, hb⟩ := E.separated ρ
  exact (E.mem_dimJumpSet_iff ρ 0).2 ⟨b + 1, by rw [hb (b + 1) (by omega), finrank_bot]⟩

theorem finrank_mem_dimJumpSet (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) :
    Module.finrank ℂ E.carrier ∈ E.dimJumpSet ρ := by
  obtain ⟨a, ha⟩ := E.exhaustive ρ
  exact (E.mem_dimJumpSet_iff ρ _).2 ⟨a, by rw [ha a le_rfl, finrank_top]⟩

/-- For `d > 0`, `{ j : ℤ | d ≤ dim E^ρ(j) }` is bounded above. -/
theorem bddAbove_setOf_le_finrank (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) {d : ℕ}
    (hd : 0 < d) : BddAbove {j : ℤ | d ≤ Module.finrank ℂ (E.filt ρ j)} := by
  obtain ⟨b, hb⟩ := E.separated ρ
  refine ⟨b, fun j hj ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hj
  by_contra hgt
  rw [hb j (not_le.mp hgt), finrank_bot] at hj; omega

/-- For `d ≤ dim E`, `{ j : ℤ | d ≤ dim E^ρ(j) }` is nonempty. -/
theorem nonempty_setOf_le_finrank (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) {d : ℕ}
    (hd : d ≤ Module.finrank ℂ E.carrier) :
    {j : ℤ | d ≤ Module.finrank ℂ (E.filt ρ j)}.Nonempty := by
  obtain ⟨a, ha⟩ := E.exhaustive ρ
  exact ⟨a, by simp only [Set.mem_ofPred_eq]; rwa [ha a le_rfl, finrank_top]⟩

/-- The jumping (shifting) index `a_ρ^d = max { j ∈ ℤ | dim E^ρ(j) ≥ d }`, meaningful for
`0 < d ≤ Module.finrank ℂ E.carrier`. -/
noncomputable def jumpIndex (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) (d : ℕ) : ℤ :=
  sSup {j : ℤ | d ≤ Module.finrank ℂ (E.filt ρ j)}

/-- Definitional unfolding of `E.jumpIndex ρ d`. -/
theorem jumpIndex_def (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) (d : ℕ) :
    E.jumpIndex ρ d = sSup {j : ℤ | d ≤ Module.finrank ℂ (E.filt ρ j)} := (rfl)

/-- For `0 < d ≤ dim E`, `E.jumpIndex ρ d` is the greatest integer `j` with `d ≤ dim E^ρ(j)`. -/
theorem isGreatest_jumpIndex (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) {d : ℕ}
    (hd0 : 0 < d) (hd : d ≤ Module.finrank ℂ E.carrier) :
    IsGreatest {j : ℤ | d ≤ Module.finrank ℂ (E.filt ρ j)} (E.jumpIndex ρ d) :=
  ⟨Int.csSup_mem (E.nonempty_setOf_le_finrank ρ hd) (E.bddAbove_setOf_le_finrank ρ hd0),
   fun _ hj ↦ le_csSup (E.bddAbove_setOf_le_finrank ρ hd0) hj⟩

/-- Equivalence characterizing `j ≤ E.jumpIndex ρ d` for `0 < d ≤ dim E`. -/
theorem le_jumpIndex_iff (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) {d : ℕ}
    (hd0 : 0 < d) (hd : d ≤ Module.finrank ℂ E.carrier) (j : ℤ) :
    j ≤ E.jumpIndex ρ d ↔ d ≤ Module.finrank ℂ (E.filt ρ j) := by
  have hg := E.isGreatest_jumpIndex ρ hd0 hd
  exact ⟨fun hle ↦ le_trans hg.1 (Submodule.finrank_mono (E.antitone_filt ρ hle)),
    fun hdim ↦ hg.2 hdim⟩

/-- The canonical jump subspace `W_ρ^d = E^ρ(a_ρ^d)` attached to `d` along `ρ`. -/
noncomputable def jumpSubspace (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) (d : ℕ) :
    Submodule ℂ E.carrier :=
  E.filt ρ (E.jumpIndex ρ d)

/-- Definitional unfolding of `E.jumpSubspace ρ d`. -/
theorem jumpSubspace_def (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) (d : ℕ) :
    E.jumpSubspace ρ d = E.filt ρ (E.jumpIndex ρ d) := (rfl)

/-- For any nonzero `d ∈ E.dimJumpSet ρ`, the jump subspace `W_ρ^d` has exact dimension `d`. -/
theorem finrank_jumpSubspace (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) {d : ℕ}
    (hd : d ∈ E.dimJumpSet ρ) (hd0 : 0 < d) :
    Module.finrank ℂ (E.jumpSubspace ρ d) = d := by
  obtain ⟨j₀, hj₀⟩ := (E.mem_dimJumpSet_iff ρ d).1 hd
  have hg := E.isGreatest_jumpIndex ρ hd0 (hj₀ ▸ Submodule.finrank_le _)
  have hj₀le : j₀ ≤ E.jumpIndex ρ d := hg.2 (show d ≤ Module.finrank ℂ (E.filt ρ j₀) by omega)
  have hle1 : Module.finrank ℂ (E.jumpSubspace ρ d) ≤ d := by
    calc Module.finrank ℂ (E.jumpSubspace ρ d)
        ≤ Module.finrank ℂ (E.filt ρ j₀) := Submodule.finrank_mono (E.antitone_filt ρ hj₀le)
      _ = d := hj₀
  have hle2 : d ≤ Module.finrank ℂ (E.jumpSubspace ρ d) := hg.1
  omega

/-- Strictly increasing nonzero dimensions in `E.dimJumpSet ρ` have strictly decreasing jumping
indices (`a_ρ^{d₁} > a_ρ^{d₂}`). -/
theorem jumpIndex_strictAnti (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) {d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ E.dimJumpSet ρ) (hd₂ : d₂ ∈ E.dimJumpSet ρ) (hd₁0 : 0 < d₁) (hlt : d₁ < d₂) :
    E.jumpIndex ρ d₂ < E.jumpIndex ρ d₁ := by
  have hd₁le : d₁ ≤ Module.finrank ℂ E.carrier := by
    obtain ⟨_, rfl⟩ := (E.mem_dimJumpSet_iff ρ d₁).1 hd₁; exact Submodule.finrank_le _
  have hd₂le : d₂ ≤ Module.finrank ℂ E.carrier := by
    obtain ⟨_, rfl⟩ := (E.mem_dimJumpSet_iff ρ d₂).1 hd₂; exact Submodule.finrank_le _
  have hg₂ := E.isGreatest_jumpIndex ρ (by omega) hd₂le
  have hle : E.jumpIndex ρ d₂ ≤ E.jumpIndex ρ d₁ :=
    (E.le_jumpIndex_iff ρ hd₁0 hd₁le _).2 (le_trans hlt.le hg₂.1)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h1 := E.finrank_jumpSubspace ρ hd₁ hd₁0
  have h2 := E.finrank_jumpSubspace ρ hd₂ (by omega)
  rw [jumpSubspace_def, heq, ← jumpSubspace_def] at h2
  omega

/-- Strictly increasing nonzero dimensions in `E.dimJumpSet ρ` yield strictly increasing jump
subspaces (`W_ρ^{d₁} < W_ρ^{d₂}`). -/
theorem jumpSubspace_strictMono (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) {d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ E.dimJumpSet ρ) (hd₂ : d₂ ∈ E.dimJumpSet ρ) (hd₁0 : 0 < d₁) (hlt : d₁ < d₂) :
    E.jumpSubspace ρ d₁ < E.jumpSubspace ρ d₂ := by
  have hle := E.antitone_filt ρ (E.jumpIndex_strictAnti ρ hd₁ hd₂ hd₁0 hlt).le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h1 := E.finrank_jumpSubspace ρ hd₁ hd₁0
  have h2 := E.finrank_jumpSubspace ρ hd₂ (by omega)
  rw [heq] at h1; omega

/-- Interval reconstruction: if `d₁ < d₂` are consecutive nonzero jump dimensions, then
`E.filt ρ j = E.jumpSubspace ρ d₁` for all `a_ρ^{d₂} < j ≤ a_ρ^{d₁}`. -/
theorem filt_eq_jumpSubspace (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) {d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ E.dimJumpSet ρ) (hd₂ : d₂ ∈ E.dimJumpSet ρ) (hd₁0 : 0 < d₁) (hlt : d₁ < d₂)
    (hcons : ∀ d ∈ E.dimJumpSet ρ, d₁ < d → d₂ ≤ d)
    {j : ℤ} (hlo : E.jumpIndex ρ d₂ < j) (hhi : j ≤ E.jumpIndex ρ d₁) :
    E.filt ρ j = E.jumpSubspace ρ d₁ := by
  have hd₂le : d₂ ≤ Module.finrank ℂ E.carrier := by
    obtain ⟨_, rfl⟩ := (E.mem_dimJumpSet_iff ρ d₂).1 hd₂; exact Submodule.finrank_le _
  have hsub : E.jumpSubspace ρ d₁ ≤ E.filt ρ j := E.antitone_filt ρ hhi
  have hdim_lt : Module.finrank ℂ (E.filt ρ j) < d₂ := by
    by_contra hge
    have := (E.le_jumpIndex_iff ρ (by omega) hd₂le j).2 (not_lt.mp hge); omega
  have hdim_ge : d₁ ≤ Module.finrank ℂ (E.filt ρ j) :=
    E.finrank_jumpSubspace ρ hd₁ hd₁0 ▸ Submodule.finrank_mono hsub
  have hdim_eq : Module.finrank ℂ (E.filt ρ j) = d₁ := by
    by_contra hne
    have hge := hcons _ ((E.mem_dimJumpSet_iff ρ _).2 ⟨j, rfl⟩)
      (lt_of_le_of_ne hdim_ge (Ne.symm hne))
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hsub
    (by rw [hdim_eq, E.finrank_jumpSubspace ρ hd₁ hd₁0])).symm

/-- Below or at `a_ρ^{dim E}` (when `dim E > 0`), `E.filt ρ j = ⊤`. -/
theorem filt_eq_top_of_le_minJumpIndex (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray)
    (hpos : 0 < Module.finrank ℂ E.carrier) {j : ℤ}
    (hj : j ≤ E.jumpIndex ρ (Module.finrank ℂ E.carrier)) : E.filt ρ j = ⊤ :=
  Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) ((E.le_jumpIndex_iff ρ hpos le_rfl j).1 hj))

/-- Strictly above `a_ρ^{d₁}` for the minimal positive jump dimension `d₁`, `E.filt ρ j = ⊥`. -/
theorem filt_eq_bot_of_gt_maxJumpIndex (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) {d₁ : ℕ}
    (hd₁ : d₁ ∈ E.dimJumpSet ρ) (hd₁0 : 0 < d₁)
    (hmin : ∀ d ∈ E.dimJumpSet ρ, 0 < d → d₁ ≤ d)
    {j : ℤ} (hj : E.jumpIndex ρ d₁ < j) : E.filt ρ j = ⊥ := by
  have hd₁le : d₁ ≤ Module.finrank ℂ E.carrier := by
    obtain ⟨_, rfl⟩ := (E.mem_dimJumpSet_iff ρ d₁).1 hd₁; exact Submodule.finrank_le _
  have hlt : Module.finrank ℂ (E.filt ρ j) < d₁ := by
    by_contra hge
    have := (E.le_jumpIndex_iff ρ hd₁0 hd₁le j).2 (not_lt.mp hge); omega
  refine Submodule.finrank_eq_zero.1 ?_
  by_contra hne
  have := hmin _ ((E.mem_dimJumpSet_iff ρ _).2 ⟨j, rfl⟩) (Nat.pos_of_ne_zero hne)
  omega

/-- Converse uniqueness: if a ray filtration `E.filt ρ` is defined from a strictly increasing flag
`0 < W 0 < ... < W (s - 1)` and strictly decreasing thresholds `a 0 > ... > a (s - 1)`, then its
nonzero jump dimensions, jumping indices, and jump subspaces are uniquely recovered as
`dim (W t)`, `a t`, and `W t`. -/
theorem jump_unique_of_flag (E : KlyachkoFiltration.{u} Φ) (ρ : Φ.Ray) {s : ℕ}
    (W : Fin s → Submodule ℂ E.carrier) (a : Fin s → ℤ)
    (hW_mono : StrictMono W) (hW_bot : ∀ t, ⊥ < W t) (ha_anti : StrictAnti a)
    (hfilt : ∀ j : ℤ, (∀ t : Fin s, a t < j) → E.filt ρ j = ⊥)
    (hfilt_step : ∀ (t : Fin s) (j : ℤ),
      j ≤ a t → (∀ t' : Fin s, t < t' → a t' < j) → E.filt ρ j = W t) :
    (∀ t : Fin s, Module.finrank ℂ (W t) ∈ E.dimJumpSet ρ ∧
      0 < Module.finrank ℂ (W t) ∧
      E.jumpIndex ρ (Module.finrank ℂ (W t)) = a t ∧
      E.jumpSubspace ρ (Module.finrank ℂ (W t)) = W t) ∧
    (∀ d ∈ E.dimJumpSet ρ, 0 < d → ∃ t : Fin s, d = Module.finrank ℂ (W t)) := by
  have hdim_pos : ∀ t : Fin s, 0 < Module.finrank ℂ (W t) := fun t ↦
    Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 (ne_of_gt (hW_bot t)))
  have hdim_strict : StrictMono (fun t : Fin s ↦ Module.finrank ℂ (W t)) := fun _ _ h ↦
    Submodule.finrank_lt_finrank_of_lt (hW_mono h)
  have hEqAt : ∀ t : Fin s, E.filt ρ (a t) = W t := fun t ↦
    hfilt_step t (a t) le_rfl fun _ ht' ↦ ha_anti ht'
  have hstep : ∀ j : ℤ,
      E.filt ρ j = ⊥ ∨ ∃ t₀ : Fin s, j ≤ a t₀ ∧ E.filt ρ j = W t₀ := fun j ↦ by
    by_cases hall : ∀ t : Fin s, a t < j
    · exact Or.inl (hfilt j hall)
    · push Not at hall
      let S : Finset (Fin s) := Finset.univ.filter (fun t ↦ j ≤ a t)
      have hSne : S.Nonempty := by
        obtain ⟨t, ht⟩ := hall
        exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ t, ht⟩⟩
      let t₀ := S.max' hSne
      have ht₀ : j ≤ a t₀ := (Finset.mem_filter.1 (S.max'_mem hSne)).2
      have hgt : ∀ t' : Fin s, t₀ < t' → a t' < j := fun t' ht' ↦ by
        by_contra hle
        have hmem : t' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ t', not_lt.mp hle⟩
        exact not_le.mpr ht' (S.le_max' t' hmem)
      exact Or.inr ⟨t₀, ht₀, hfilt_step t₀ j ht₀ hgt⟩
  constructor
  · intro t
    have hmem : Module.finrank ℂ (W t) ∈ E.dimJumpSet ρ :=
      (E.mem_dimJumpSet_iff ρ _).2 ⟨a t, by rw [hEqAt t]⟩
    have hpos := hdim_pos t
    have hleE : Module.finrank ℂ (W t) ≤ Module.finrank ℂ E.carrier := Submodule.finrank_le _
    have hidx : E.jumpIndex ρ (Module.finrank ℂ (W t)) = a t := by
      apply le_antisymm
      · refine csSup_le (E.nonempty_setOf_le_finrank ρ hleE) fun j hj ↦ ?_
        simp only [Set.mem_ofPred_eq] at hj
        by_contra hgt
        have hlt : a t < j := not_le.mp hgt
        rcases hstep j with hbot | ⟨t₀, ht₀, hfj⟩
        · rw [hbot, finrank_bot] at hj; omega
        · have ht₀_lt : t₀ < t := by
            by_contra hge; have := ha_anti.antitone (not_lt.mp hge); omega
          have hdim_lt : Module.finrank ℂ (W t₀) < Module.finrank ℂ (W t) := hdim_strict ht₀_lt
          rw [hfj] at hj; omega
      · exact (E.le_jumpIndex_iff ρ hpos hleE (a t)).2 (by rw [hEqAt t])
    exact ⟨hmem, hpos, hidx, by rw [jumpSubspace_def, hidx, hEqAt t]⟩
  · intro d hd hd0
    obtain ⟨j, rfl⟩ := (E.mem_dimJumpSet_iff ρ d).1 hd
    rcases hstep j with hbot | ⟨t₀, _, hfj⟩
    · rw [hbot, finrank_bot] at hd0; omega
    · exact ⟨t₀, by rw [hfj]⟩

/-! ### Compatibility Conditions and Regular Equivalence -/

/-- A Klyachko filtration `E` is *character-split on a cone `σ`* if there exist a `ℂ`-basis `b` of
`E.carrier` and characters `m_k : N →+ ℤ` such that for every ray `ρ ≤ σ` and every `j : ℤ`,
`E.filt ρ j = span_ℂ { b k | j ≤ m k (u_ρ) }`. -/
def IsCharacterSplitOnCone (E : KlyachkoFiltration.{u} Φ) (σ : Φ.cones) : Prop :=
  ∃ (b : Module.Basis (Fin (Module.finrank ℂ E.carrier)) ℂ E.carrier)
    (m : Fin (Module.finrank ℂ E.carrier) → (N →+ ℤ)),
    ∀ (ρ : Φ.Ray), ρ.toCone ≤ σ → ∀ j : ℤ,
      E.filt ρ j = Submodule.span ℂ
        (b '' {k : Fin (Module.finrank ℂ E.carrier) | j ≤ m k (Φ.rayGenerator ρ)})

@[grind =]
theorem isCharacterSplitOnCone_iff (E : KlyachkoFiltration.{u} Φ) (σ : Φ.cones) :
    E.IsCharacterSplitOnCone σ ↔
      ∃ (b : Module.Basis (Fin (Module.finrank ℂ E.carrier)) ℂ E.carrier)
        (m : Fin (Module.finrank ℂ E.carrier) → (N →+ ℤ)),
        ∀ (ρ : Φ.Ray), ρ.toCone ≤ σ → ∀ j : ℤ,
          E.filt ρ j = Submodule.span ℂ
            (b '' {k : Fin (Module.finrank ℂ E.carrier) | j ≤ m k (Φ.rayGenerator ρ)}) := Iff.rfl

/-- A Klyachko filtration `E` satisfies the *coordinate-subspace condition on a cone `σ`* if there
exists a `ℂ`-basis `b` of `E.carrier` such that every ray filtration step `E.filt ρ j` (`ρ ≤ σ`)
is spanned by a subset of `b`. -/
def IsCoordSplitOnCone (E : KlyachkoFiltration.{u} Φ) (σ : Φ.cones) : Prop :=
  ∃ (b : Module.Basis (Fin (Module.finrank ℂ E.carrier)) ℂ E.carrier),
    ∀ (ρ : Φ.Ray), ρ.toCone ≤ σ → ∀ j : ℤ,
      ∃ S : Set (Fin (Module.finrank ℂ E.carrier)),
        E.filt ρ j = Submodule.span ℂ (b '' S)

@[grind =]
theorem isCoordSplitOnCone_iff (E : KlyachkoFiltration.{u} Φ) (σ : Φ.cones) :
    E.IsCoordSplitOnCone σ ↔
      ∃ (b : Module.Basis (Fin (Module.finrank ℂ E.carrier)) ℂ E.carrier),
        ∀ (ρ : Φ.Ray), ρ.toCone ≤ σ → ∀ j : ℤ,
          ∃ S : Set (Fin (Module.finrank ℂ E.carrier)),
            E.filt ρ j = Submodule.span ℂ (b '' S) := Iff.rfl

/-- Klyachko's global compatibility condition (C): `E` satisfies the coordinate-subspace condition
on every cone `σ` of `Φ`. -/
def SatisfiesKlyachkoCompat (E : KlyachkoFiltration.{u} Φ) : Prop :=
  ∀ σ : Φ.cones, E.IsCoordSplitOnCone σ

@[grind =]
theorem satisfiesKlyachkoCompat_iff (E : KlyachkoFiltration.{u} Φ) :
    E.SatisfiesKlyachkoCompat ↔ ∀ σ : Φ.cones, E.IsCoordSplitOnCone σ := Iff.rfl

/-- A Klyachko filtration `E` is *globally split* if a single `ℂ`-basis of `E.carrier`
simultaneously diagonalizes every ray filtration step across the entire fan `Φ`. -/
def IsGloballySplit (E : KlyachkoFiltration.{u} Φ) : Prop :=
  ∃ (b : Module.Basis (Fin (Module.finrank ℂ E.carrier)) ℂ E.carrier),
    ∀ (ρ : Φ.Ray) (j : ℤ),
      ∃ S : Set (Fin (Module.finrank ℂ E.carrier)),
        E.filt ρ j = Submodule.span ℂ (b '' S)

@[grind =]
theorem isGloballySplit_iff (E : KlyachkoFiltration.{u} Φ) :
    E.IsGloballySplit ↔
      ∃ (b : Module.Basis (Fin (Module.finrank ℂ E.carrier)) ℂ E.carrier),
        ∀ (ρ : Φ.Ray) (j : ℤ),
          ∃ S : Set (Fin (Module.finrank ℂ E.carrier)),
            E.filt ρ j = Submodule.span ℂ (b '' S) := Iff.rfl

/-- A globally split Klyachko filtration satisfies Klyachko's compatibility condition on every
cone. -/
theorem IsGloballySplit.satisfiesKlyachkoCompat {E : KlyachkoFiltration.{u} Φ}
    (h : E.IsGloballySplit) : E.SatisfiesKlyachkoCompat := by
  obtain ⟨b, hb⟩ := h
  exact fun _ ↦ ⟨b, fun ρ _ j ↦ hb ρ j⟩

/-- Character-splitting on a cone `σ` always implies the coordinate-subspace condition on `σ`. -/
theorem IsCharacterSplitOnCone.isCoordSplitOnCone {E : KlyachkoFiltration.{u} Φ} {σ : Φ.cones}
    (h : E.IsCharacterSplitOnCone σ) : E.IsCoordSplitOnCone σ := by
  obtain ⟨b, m, hbm⟩ := h
  exact ⟨b, fun ρ hρ j ↦ ⟨{k | j ≤ m k (Φ.rayGenerator ρ)}, hbm ρ hρ j⟩⟩

/-- Every rank-one line-bundle filtration is globally split. -/
theorem isGloballySplit_lineBundle (D : Φ.Ray →₀ ℤ) :
    (lineBundle.{u} D).IsGloballySplit := by
  let b := Module.finBasis ℂ (lineBundle.{u} D).carrier
  refine ⟨b, fun ρ j ↦ ?_⟩
  rw [lineBundle_filt]
  split_ifs
  · exact ⟨Set.univ, by rw [Set.image_univ, b.span_eq]⟩
  · exact ⟨∅, by simp⟩

/-- Every rank-one line-bundle filtration satisfies Klyachko's compatibility condition (C). -/
theorem satisfiesKlyachkoCompat_lineBundle (D : Φ.Ray →₀ ℤ) :
    (lineBundle.{u} D).SatisfiesKlyachkoCompat :=
  (isGloballySplit_lineBundle D).satisfiesKlyachkoCompat

private lemma basis_mem_span_image_iff {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (S : Set ι) (k : ι) :
    b k ∈ Submodule.span ℂ (b '' S) ↔ k ∈ S :=
  ⟨fun hk ↦ (b.mem_span_image.1 hk) (by simp : k ∈ (b.repr (b k)).support),
   fun hk ↦ Submodule.subset_span ⟨k, hk, rfl⟩⟩

/-- On a regular cone `σ`, the coordinate-subspace condition is equivalent to character-splitting
on `σ`. -/
theorem isCoordSplitOnCone_iff_isCharacterSplitOnCone_of_isRegular
    (E : KlyachkoFiltration.{u} Φ) {σ : Φ.cones} (hreg : IsRegularCone i σ.1) :
    E.IsCoordSplitOnCone σ ↔ E.IsCharacterSplitOnCone σ := by
  refine ⟨fun hcoord ↦ ?_, IsCharacterSplitOnCone.isCoordSplitOnCone⟩
  obtain ⟨b, hb⟩ := hcoord
  obtain ⟨l, B, hB⟩ := hreg.exists_basis_sum
  have hBgen : ∀ r : ToricRay σ.1,
      B (Sum.inl r) = Φ.rayGenerator (Fan.Ray.ofToricRay Φ σ r) := by
    intro r
    rw [Φ.rayGenerator_ofToricRay σ r]
    exact (hB r).eq_primitiveGenerator Φ.lattice (Φ.isToricCone σ.2)
  have hmax : ∀ (k : Fin (Module.finrank ℂ E.carrier)) (ρ : Φ.Ray),
      ∃ c : ℤ, ∀ j : ℤ, b k ∈ E.filt ρ j ↔ j ≤ c := by
    intro k ρ
    have hne : {j : ℤ | b k ∈ E.filt ρ j}.Nonempty := by
      obtain ⟨a, ha⟩ := E.exhaustive ρ
      exact ⟨a, by simp only [Set.mem_ofPred_eq]; rw [ha a le_rfl]; trivial⟩
    have hbdd : BddAbove {j : ℤ | b k ∈ E.filt ρ j} := by
      obtain ⟨b₀, hb₀⟩ := E.separated ρ
      refine ⟨b₀, fun j hj ↦ ?_⟩
      simp only [Set.mem_ofPred_eq] at hj
      by_contra hgt
      rw [hb₀ j (not_le.mp hgt), Submodule.mem_bot] at hj
      exact b.ne_zero k hj
    let c := sSup {j : ℤ | b k ∈ E.filt ρ j}
    have hc_mem : b k ∈ E.filt ρ c := Int.csSup_mem hne hbdd
    exact ⟨c, fun j ↦ ⟨fun hj ↦ le_csSup hbdd hj, fun hle ↦ E.antitone_filt ρ hle hc_mem⟩⟩
  choose c hc using hmax
  let m : Fin (Module.finrank ℂ E.carrier) → (N →+ ℤ) := fun k ↦
    (B.constr ℤ (Sum.elim (fun r : ToricRay σ.1 ↦ c k (Fan.Ray.ofToricRay Φ σ r))
      (fun _ : Fin l ↦ (0 : ℤ)))).toAddMonoidHom
  refine ⟨b, m, fun ρ hρ j ↦ ?_⟩
  obtain ⟨S, hS⟩ := hb ρ hρ j
  rw [hS]; congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun k ↦ and_congr_left fun _ ↦ ?_
  have hmk : m k (Φ.rayGenerator ρ) = c k ρ := by
    let r : ToricRay σ.1 := ρ.toToricRay Φ σ hρ
    have hr_eq : Fan.Ray.ofToricRay Φ σ r = ρ := by
      apply Subtype.ext; apply Subtype.ext
      rw [Fan.Ray.toCone_ofToricRay, Fan.Ray.toPointedCone_toToricRay]
    have hgen : Φ.rayGenerator ρ = B (Sum.inl r) := by rw [hBgen r, hr_eq]
    rw [hgen]; simp [m, hr_eq]
  rw [hmk, ← hc k ρ, hS, basis_mem_span_image_iff]

private lemma coneSubspace_eq_span_of_characterSplit (E : KlyachkoFiltration.{u} Φ) {σ : Φ.cones}
    {b : Module.Basis (Fin (Module.finrank ℂ E.carrier)) ℂ E.carrier}
    {m' : Fin (Module.finrank ℂ E.carrier) → (N →+ ℤ)}
    (hbm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → ∀ j : ℤ,
      E.filt ρ j = Submodule.span ℂ (b '' {k | j ≤ m' k (Φ.rayGenerator ρ)}))
    (m : N →+ ℤ) :
    E.coneSubspace σ m = Submodule.span ℂ
      (b '' {k | ∀ ρ : Φ.Ray, ρ.toCone ≤ σ →
        m (Φ.rayGenerator ρ) ≤ m' k (Φ.rayGenerator ρ)}) := by
  ext v
  rw [mem_coneSubspace_iff, b.mem_span_image]
  exact ⟨fun hv k hk ρ hρ ↦ (b.mem_span_image.1 (hbm ρ hρ _ ▸ hv ρ hρ)) hk,
    fun hv ρ hρ ↦ by rw [hbm ρ hρ, b.mem_span_image]; exact fun k hk ↦ hv hk ρ hρ⟩

private lemma coneStrictSubspace_eq_span_of_characterSplit (E : KlyachkoFiltration.{u} Φ)
    {σ : Φ.cones}
    {b : Module.Basis (Fin (Module.finrank ℂ E.carrier)) ℂ E.carrier}
    {m' : Fin (Module.finrank ℂ E.carrier) → (N →+ ℤ)}
    (hbm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → ∀ j : ℤ,
      E.filt ρ j = Submodule.span ℂ (b '' {k | j ≤ m' k (Φ.rayGenerator ρ)}))
    (m : N →+ ℤ) :
    E.coneStrictSubspace σ m = Submodule.span ℂ
      (b '' {k | (∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m (Φ.rayGenerator ρ) ≤ m' k (Φ.rayGenerator ρ)) ∧
        ∃ ρ₀ : Φ.Ray, ρ₀.toCone ≤ σ ∧ m (Φ.rayGenerator ρ₀) < m' k (Φ.rayGenerator ρ₀)}) := by
  apply le_antisymm
  · rw [coneStrictSubspace_def]
    refine iSup_le fun ρ₀ ↦ iSup_le fun hρ₀ ↦ fun v ⟨hv1, hv2⟩ ↦ ?_
    have hv1' : v ∈ E.coneSubspace σ m := hv1
    have hv2' : v ∈ E.filt ρ₀ (m (Φ.rayGenerator ρ₀) + 1) := hv2
    rw [coneSubspace_eq_span_of_characterSplit E hbm m, b.mem_span_image] at hv1'
    rw [hbm ρ₀ hρ₀, b.mem_span_image] at hv2'
    rw [b.mem_span_image]
    intro k hk
    have hk2 : m (Φ.rayGenerator ρ₀) + 1 ≤ m' k (Φ.rayGenerator ρ₀) := hv2' hk
    exact ⟨hv1' hk, ρ₀, hρ₀, by omega⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, ⟨hle, ρ₀, hρ₀, hlt⟩, rfl⟩
    rw [coneStrictSubspace_def]
    refine Submodule.mem_iSup_of_mem ρ₀ (Submodule.mem_iSup_of_mem hρ₀ ⟨?_, ?_⟩)
    · change b k ∈ E.coneSubspace σ m
      rw [coneSubspace_eq_span_of_characterSplit E hbm m, basis_mem_span_image_iff]; exact hle
    · change b k ∈ E.filt ρ₀ (m (Φ.rayGenerator ρ₀) + 1)
      rw [hbm ρ₀ hρ₀, basis_mem_span_image_iff]
      change m (Φ.rayGenerator ρ₀) + 1 ≤ m' k (Φ.rayGenerator ρ₀)
      omega

private lemma finrank_span_image_finset {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis (Fin n) ℂ M) (A : Finset (Fin n)) :
    Module.finrank ℂ (Submodule.span ℂ (b '' (A : Set (Fin n)))) = A.card := by
  have himg : b '' (A : Set (Fin n)) = Set.range (b ∘ (Subtype.val : A → Fin n)) := by
    ext x; simp
  rw [himg, finrank_span_eq_card (b.linearIndependent.comp Subtype.val Subtype.val_injective),
    Fintype.card_coe]

/-- On a regular cone `σ` where `E` satisfies Klyachko's coordinate-subspace condition, the sum of
the dimensions of the bigraded quotients `E^{[σ]}_m` over character classes
`[m] ∈ (N →+ ℤ) ⧸ coneRayPerpSubgroup Φ σ` equals `Module.finrank ℂ E.carrier`. -/
theorem sum_finrank_coneBigradedQuotient_eq_finrank (E : KlyachkoFiltration.{u} Φ)
    {σ : Φ.cones} (hreg : IsRegularCone i σ.1) (hcoord : E.IsCoordSplitOnCone σ) :
    ∑ᶠ c : (N →+ ℤ) ⧸ coneRayPerpSubgroup Φ σ,
      Quotient.liftOn c (fun m ↦ Module.finrank ℂ (E.coneBigradedQuotient σ m))
        (fun _ _ h ↦ E.finrank_coneBigradedQuotient_eq_of_sub_mem_coneRayPerp σ
          ((QuotientAddGroup.leftRel_apply.1 h) |> fun h' ↦ by
            simpa [sub_eq_add_neg, add_comm] using neg_mem h')) =
      Module.finrank ℂ E.carrier := by
  classical
  obtain ⟨b, m', hbm⟩ :=
    (E.isCoordSplitOnCone_iff_isCharacterSplitOnCone_of_isRegular hreg).1 hcoord
  let q : (N →+ ℤ) →+ (N →+ ℤ) ⧸ coneRayPerpSubgroup Φ σ :=
    QuotientAddGroup.mk' (coneRayPerpSubgroup Φ σ)
  have hperp_iff : ∀ m₁ m₂ : N →+ ℤ,
      q m₁ = q m₂ ↔ ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m₁ (Φ.rayGenerator ρ) = m₂ (Φ.rayGenerator ρ) := by
    intro m₁ m₂
    rw [← sub_eq_zero, ← map_sub]
    change QuotientAddGroup.mk (m₁ - m₂) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, mem_coneRayPerpSubgroup_iff]
    exact forall₂_congr fun ρ _ ↦ sub_eq_zero
  let f : (N →+ ℤ) ⧸ coneRayPerpSubgroup Φ σ → ℕ := fun c ↦
    Quotient.liftOn c (fun m ↦ Module.finrank ℂ (E.coneBigradedQuotient σ m))
      (fun _ _ h ↦ E.finrank_coneBigradedQuotient_eq_of_sub_mem_coneRayPerp σ
        ((QuotientAddGroup.leftRel_apply.1 h) |> fun h' ↦ by
          simpa [sub_eq_add_neg, add_comm] using neg_mem h'))
  have hf_eq : ∀ m : N →+ ℤ,
      f (q m) = (Finset.univ.filter fun k ↦ q (m' k) = q m).card := by
    intro m
    change Module.finrank ℂ (E.coneBigradedQuotient σ m) = _
    let A : Finset (Fin (Module.finrank ℂ E.carrier)) := Finset.univ.filter fun k ↦
      ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m (Φ.rayGenerator ρ) ≤ m' k (Φ.rayGenerator ρ)
    let B : Finset (Fin (Module.finrank ℂ E.carrier)) := Finset.univ.filter fun k ↦
      (∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m (Φ.rayGenerator ρ) ≤ m' k (Φ.rayGenerator ρ)) ∧
        ∃ ρ₀ : Φ.Ray, ρ₀.toCone ≤ σ ∧ m (Φ.rayGenerator ρ₀) < m' k (Φ.rayGenerator ρ₀)
    have hBA : B ⊆ A := fun k hk ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ k, (Finset.mem_filter.1 hk).2.1⟩
    have hA_eq : E.coneSubspace σ m = Submodule.span ℂ (b '' (A : Set _)) := by
      rw [coneSubspace_eq_span_of_characterSplit E hbm m]; congr 1; ext v; simp [A]
    have hB_eq : E.coneStrictSubspace σ m = Submodule.span ℂ (b '' (B : Set _)) := by
      rw [coneStrictSubspace_eq_span_of_characterSplit E hbm m]; congr 1; ext v; simp [B]
    rw [finrank_quotient_comap_subtype (E.coneStrictSubspace_le σ m), hA_eq, hB_eq,
      finrank_span_image_finset b A, finrank_span_image_finset b B,
      ← Finset.card_sdiff_of_subset hBA]
    congr 1; ext k
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hperp_iff, A, B]
    refine ⟨fun ⟨hle, hnot⟩ ρ hρ ↦ ?_, fun heq ↦ ⟨fun ρ hρ ↦ (heq ρ hρ).ge, ?_⟩⟩
    · have hle' := hle ρ hρ
      have hnotlt : ¬ m (Φ.rayGenerator ρ) < m' k (Φ.rayGenerator ρ) := fun hlt ↦
        hnot ⟨hle, ρ, hρ, hlt⟩
      omega
    · rintro ⟨_, ρ₀, hρ₀, hlt⟩; have := heq ρ₀ hρ₀; omega
  let S : Finset ((N →+ ℤ) ⧸ coneRayPerpSubgroup Φ σ) := Finset.univ.image (fun k ↦ q (m' k))
  have hsupp : Function.support f ⊆ (S : Set _) := by
    intro c hc
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk'_surjective (coneRayPerpSubgroup Φ σ) c
    rw [Function.mem_support, hf_eq m, Finset.card_ne_zero] at hc
    obtain ⟨k, hk⟩ := hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩)
  change ∑ᶠ c, f c = Module.finrank ℂ E.carrier
  rw [finsum_eq_sum_of_support_subset f hsupp]
  have hsum : ∑ c ∈ S, f c = ∑ c ∈ S, (Finset.univ.filter fun k ↦ q (m' k) = c).card :=
    Finset.sum_congr rfl fun c _ ↦ by
      obtain ⟨m, rfl⟩ := QuotientAddGroup.mk'_surjective (coneRayPerpSubgroup Φ σ) c; exact hf_eq m
  rw [hsum, ← Finset.card_biUnion]
  · have hunion : S.biUnion (fun c ↦ Finset.univ.filter (fun k ↦ q (m' k) = c)) = Finset.univ := by
      ext k; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨q (m' k), Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩, rfl⟩
    rw [hunion, Finset.card_fin]
  · intro c₁ _ c₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro k hk₁ hk₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    exact hne (hk₁.symm.trans hk₂)

end KlyachkoFiltration

/-- Sharpness on the singular cone `σ₂ = cone{(2, -1), (0, 1)}`: the rank-one Klyachko filtration
of the prime ray divisor `D_{ρ₁}` satisfies Klyachko's coordinate-subspace condition (C) on all of
`divisorSingularFan`, yet is NOT character-split on the maximal singular cone `σ₂`. -/
theorem divisorSingularLineBundle_satisfiesKlyachkoCompat_and_not_characterSplit :
    let L : KlyachkoFiltration.{0} divisorSingularFan :=
      KlyachkoFiltration.lineBundle divisorSingularPrimeDivisor
    L.SatisfiesKlyachkoCompat ∧ ¬ L.IsCharacterSplitOnCone divisorSingularTopCone := by
  intro L
  refine ⟨KlyachkoFiltration.satisfiesKlyachkoCompat_lineBundle divisorSingularPrimeDivisor, ?_⟩
  rintro ⟨b, m, hbm⟩
  have hfin : Module.finrank ℂ L.carrier = 1 :=
    KlyachkoFiltration.finrank_lineBundle divisorSingularPrimeDivisor
  let k₀ : Fin (Module.finrank ℂ L.carrier) := ⟨0, by omega⟩
  have hval : ∀ (ρ : divisorSingularFan.Ray), ρ.toCone ≤ divisorSingularTopCone →
      m k₀ (divisorSingularFan.rayGenerator ρ) = divisorSingularPrimeDivisor ρ := by
    intro ρ hρ
    have hmem : ∀ j : ℤ,
        j ≤ m k₀ (divisorSingularFan.rayGenerator ρ) ↔ j ≤ divisorSingularPrimeDivisor ρ := by
      intro j
      have hfilt := hbm ρ hρ j; rw [KlyachkoFiltration.lineBundle_filt] at hfilt
      refine ⟨fun hle ↦ by
        by_contra hnot; rw [ite_eq_right hnot] at hfilt
        have hbk : b k₀ ∈ Submodule.span ℂ
            (b '' {k | j ≤ m k (divisorSingularFan.rayGenerator ρ)}) :=
          Submodule.subset_span ⟨k₀, hle, rfl⟩
        rw [← hfilt, Submodule.mem_bot] at hbk; exact b.ne_zero k₀ hbk, fun hle ↦ by
        rw [ite_eq_left hle] at hfilt
        have hbk : b k₀ ∈ (⊤ : Submodule ℂ L.carrier) := trivial
        rw [hfilt, b.mem_span_image] at hbk
        exact hbk (by simp : k₀ ∈ (b.repr (b k₀)).support)⟩
    have h1 := (hmem (divisorSingularPrimeDivisor ρ)).2 le_rfl
    have h2 := (hmem (m k₀ (divisorSingularFan.rayGenerator ρ))).1 le_rfl
    omega
  have hfst := hval divisorSingularFstRay divisorSingularFstRay_le_topCone
  have hsnd := hval divisorSingularSndRay divisorSingularSndRay_le_topCone
  rw [rayGenerator_divisorSingularFstRay, divisorSingularPrimeDivisor_def,
    Fan.primeDivisor_apply_self] at hfst
  rw [rayGenerator_divisorSingularSndRay, divisorSingularPrimeDivisor_def,
    divisorSingularFan.primeDivisor_apply_of_ne divisorSingularFstRay_ne_sndRay.symm] at hsnd
  let e₀ : Fin 2 → ℤ := fun j ↦ if j = 0 then 1 else 0
  have hsum : divisorSingularVec 0 + divisorSingularVec 1 = 2 • e₀ := by
    ext j; fin_cases j <;> simp [e₀]
  have hadd : m k₀ (divisorSingularVec 0 + divisorSingularVec 1) = 1 := by
    rw [map_add, hfst, hsnd, add_zero]
  rw [hsum, map_nsmul, nsmul_eq_mul] at hadd
  omega

end PaperLib.AlgebraicGeometry.Toric

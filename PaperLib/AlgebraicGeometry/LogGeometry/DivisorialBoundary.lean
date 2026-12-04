module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.LogGeometry.LogScheme
public import Mathlib.Algebra.Category.MonCat.FilteredColimits
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Divisorial Logarithmic Boundaries, Characteristic Stalks, and the Compactified Projective Box

For a Kato logarithmic structure `L : X.LogStructure` on a scheme `X`, this module constructs the
stalk monoid `L.monoidStalk x` and characteristic stalk monoid `L.characteristicStalk x`, defines
the pointwise stalk boundary `L.stalkBoundary` and open-subsheaf boundary `L.sheafBoundary`, proves
uniqueness of logarithmic morphisms under injectivity of `L.hom`, constructs the canonical strict
interior lift `LogScheme.divisorialInteriorLift j : trivial U ⟶ divisorial j` along open
immersions, proves integrality of divisorial logarithmic schemes over integral bases, and computes
the exact stalk and sheaf boundaries `{∞}` of the compactified projective line
`LogScheme.boxInterval K = (ℙ¹_K, {∞})`.

## Main declarations
- `AlgebraicGeometry.Scheme.LogStructure.HasInjectiveHom`,
  `AlgebraicGeometry.Scheme.LogStructure.IsTrivialOn`,
  `AlgebraicGeometry.Scheme.LogStructure.sheafTrivialLocus`,
  `AlgebraicGeometry.Scheme.LogStructure.sheafBoundary`,
  `AlgebraicGeometry.Scheme.LogStructure.monoidStalk`,
  `AlgebraicGeometry.Scheme.LogStructure.characteristicStalk`,
  `AlgebraicGeometry.Scheme.LogStructure.stalkBoundary`.
- `AlgebraicGeometry.LogScheme.Hom.ext_of_hasInjectiveHom`,
  `AlgebraicGeometry.LogScheme.boundary`, `AlgebraicGeometry.LogScheme.sheafBoundary`,
  `AlgebraicGeometry.LogScheme.sheafInteriorOpens`,
  `AlgebraicGeometry.LogScheme.sheafInteriorScheme`,
  `AlgebraicGeometry.LogScheme.sheafInteriorImmersion`,
  `AlgebraicGeometry.LogScheme.divisorialInteriorLift`,
  `AlgebraicGeometry.LogScheme.isStrict_divisorialInteriorLift`,
  `AlgebraicGeometry.LogScheme.isIntegral_divisorial`.
- `AlgebraicGeometry.LogScheme.ofIdealComplement`,
  `AlgebraicGeometry.LogScheme.boxInterval`,
  `AlgebraicGeometry.LogScheme.projectiveHyperplanePair`,
  `AlgebraicGeometry.LogScheme.boundary_boxInterval`,
  `AlgebraicGeometry.LogScheme.sheafBoundary_boxInterval`,
  `AlgebraicGeometry.LogScheme.not_isIso_boxInterval_toTrivial`,
  `AlgebraicGeometry.LogScheme.not_isIso_boxInterval_affineLift`.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Polynomial
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

namespace Scheme.LogStructure

variable {X : Scheme.{u}}

/-- A Kato logarithmic structure `L` has *injective structure morphism* if `α_U : ℳ_X(U) → 𝒪_X(U)`
is injective on every open subset `U ⊆ X`. -/
def HasInjectiveHom (L : X.LogStructure) : Prop :=
  ∀ U : X.Opensᵒᵖ, Function.Injective (L.hom.app U).hom

/-- Definitional unfolding of `Scheme.LogStructure.HasInjectiveHom`. -/
theorem hasInjectiveHom_def (L : X.LogStructure) :
    L.HasInjectiveHom = ∀ U : X.Opensᵒᵖ, Function.Injective (L.hom.app U).hom := by rfl

@[simp, grind =] theorem hasInjectiveHom_iff (L : X.LogStructure) :
    L.HasInjectiveHom ↔ ∀ U : X.Opensᵒᵖ, Function.Injective (L.hom.app U).hom := by rfl

/-- The trivial logarithmic structure on any scheme has injective structure morphism. -/
theorem hasInjectiveHom_trivial (X : Scheme.{u}) : (trivial X).HasInjectiveHom :=
  fun _ _ _ h ↦ Units.ext h

/-- Every compactifying logarithmic structure `compactifying j` has injective structure morphism. -/
theorem hasInjectiveHom_compactifying {U : Scheme.{u}} (j : U ⟶ X) :
    (compactifying j).HasInjectiveHom :=
  fun _ _ _ h ↦ Subtype.ext h

/-- Over any field `K` and positive rank `0 < r`, `hollowSpec K r` does not have injective
structure morphism. -/
theorem not_hasInjectiveHom_hollowSpec (K : Type u) [Field K] {r : ℕ} (hr : 0 < r) :
    ¬ (hollowSpec K r).HasInjectiveHom := by
  intro hinj
  let g₁ : ↥(op (⊤ : (Spec (.of K)).Opens)).unop → HollowLogMonoid K r :=
    fun _ ↦ HollowLogMonoid.stdGen ⟨0, hr⟩
  let g₂ : ↥(op (⊤ : (Spec (.of K)).Opens)).unop → HollowLogMonoid K r :=
    fun _ ↦ HollowLogMonoid.stdGen ⟨0, hr⟩ * HollowLogMonoid.stdGen ⟨0, hr⟩
  let a₁ : Γ(Spec (.of K), ⊤) := ((hollowSpec K r).hom.app (op ⊤)).hom g₁
  let a₂ : Γ(Spec (.of K), ⊤) := ((hollowSpec K r).hom.app (op ⊤)).hom g₂
  have h1 : a₁ = 0 := by
    change hollowSpecAppHom K r (op ⊤) g₁ = 0
    have hmem : ((default : PrimeSpectrum K) : Spec (.of K)) ∈ (⊤ : (Spec (.of K)).Opens) :=
      Opens.mem_top _
    have hd : hollowSpecAppHom K r (op ⊤) g₁ =
        ((Spec (.of K)).presheaf.map (homOfLE le_top).op).hom
          ((Scheme.ΓSpecIso (.of K)).inv.hom
            (HollowLogMonoid.hollowLogHom K r (HollowLogMonoid.stdGen ⟨0, hr⟩))) := by
      classical exact dite_eq_left hmem
    rw [hd, HollowLogMonoid.hollowLogHom_stdGen, map_zero, map_zero]
  have h2 : a₂ = 0 := by
    have hm : a₂ = a₁ * a₁ := map_mul ((hollowSpec K r).hom.app (op ⊤)).hom g₁ g₁
    rw [hm, h1, mul_zero]
  have heq := hinj (op ⊤) (h1.trans h2.symm)
  have hpt := congrFun heq ⟨(default : PrimeSpectrum K), Opens.mem_top _⟩
  have hexp := congrArg (fun x : HollowLogMonoid K r ↦ x.exp ⟨0, hr⟩) hpt
  simp [g₁, g₂] at hexp

/-- A Kato logarithmic structure `L` is *sheaf-trivial on `V`* if on every open subset `W ≤ V`,
every logarithmic section maps to a unit of `𝒪_X(W)`. -/
def IsTrivialOn (L : X.LogStructure) (V : X.Opens) : Prop :=
  ∀ ⦃W : X.Opens⦄, W ≤ V → ∀ s : L.monoidSheaf.obj.obj (op W), IsUnit ((L.hom.app (op W)).hom s)

/-- Definitional unfolding of `Scheme.LogStructure.IsTrivialOn`. -/
theorem isTrivialOn_def (L : X.LogStructure) (V : X.Opens) :
    L.IsTrivialOn V = ∀ ⦃W : X.Opens⦄, W ≤ V →
      ∀ s : L.monoidSheaf.obj.obj (op W), IsUnit ((L.hom.app (op W)).hom s) := by rfl

@[simp, grind =] theorem isTrivialOn_iff (L : X.LogStructure) (V : X.Opens) :
    L.IsTrivialOn V ↔ ∀ ⦃W : X.Opens⦄, W ≤ V →
      ∀ s : L.monoidSheaf.obj.obj (op W), IsUnit ((L.hom.app (op W)).hom s) := by rfl

/-- Monotonicity of `IsTrivialOn` under inclusion of opens. -/
theorem IsTrivialOn.mono {L : X.LogStructure} {V₁ V₂ : X.Opens} (h : L.IsTrivialOn V₂)
    (hle : V₁ ≤ V₂) : L.IsTrivialOn V₁ :=
  fun _ hW ↦ h (hW.trans hle)

/-- `Scheme.LogStructure.trivial X` is sheaf-trivial on every open `V`. -/
theorem isTrivialOn_trivial (X : Scheme.{u}) (V : X.Opens) : (trivial X).IsTrivialOn V :=
  fun _ _ (s : (X.structureMonoidPresheaf.obj _)ˣ) ↦ s.isUnit

/-- Along an open immersion `j : U ⟶ X`, `compactifying j` is sheaf-trivial on `j.opensRange`. -/
theorem isTrivialOn_opensRange_compactifying {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    (compactifying j).IsTrivialOn j.opensRange := by
  intro W hW s
  have hiso : IsIso (j.app W) := j.isIso_app W hW
  let e := asIso (j.app W)
  have hback := s.2.map e.inv.hom.toMonoidHom
  have hid : e.inv.hom (e.hom.hom s.1) = s.1 := by
    change (e.hom ≫ e.inv).hom s.1 = s.1
    rw [e.hom_inv_id]; rfl
  change IsUnit (e.inv.hom (e.hom.hom s.1)) at hback
  rwa [hid] at hback

/-- Open locus of points admitting an open neighborhood `V` with `L.IsTrivialOn V`. -/
def sheafTrivialLocus (L : X.LogStructure) : Set X :=
  {x | ∃ V : X.Opens, x ∈ V ∧ L.IsTrivialOn V}

@[simp, grind =] theorem mem_sheafTrivialLocus_iff (L : X.LogStructure) (x : X) :
    x ∈ L.sheafTrivialLocus ↔ ∃ V : X.Opens, x ∈ V ∧ L.IsTrivialOn V := by rfl

/-- `sheafTrivialLocus L` is open in `X`. -/
theorem isOpen_sheafTrivialLocus (L : X.LogStructure) : IsOpen L.sheafTrivialLocus :=
  isOpen_iff_forall_mem_open.mpr fun _ ⟨V, hxV, hV⟩ ↦
    ⟨V, fun _ hyV ↦ ⟨V, hyV, hV⟩, V.isOpen, hxV⟩

/-- The *sheaf boundary* `(L.sheafTrivialLocus)ᶜ` of a logarithmic structure `L`. -/
def sheafBoundary (L : X.LogStructure) : Set X := L.sheafTrivialLocusᶜ

/-- Definitional unfolding of `Scheme.LogStructure.sheafBoundary`. -/
theorem sheafBoundary_def (L : X.LogStructure) : L.sheafBoundary = L.sheafTrivialLocusᶜ := by rfl

@[simp, grind =] theorem mem_sheafBoundary_iff (L : X.LogStructure) (x : X) :
    x ∈ L.sheafBoundary ↔ ∀ V : X.Opens, x ∈ V → ¬ L.IsTrivialOn V := by
  simp [sheafBoundary]

/-- `L.sheafBoundary` is closed in `X` for every Kato logarithmic structure `L`. -/
theorem isClosed_sheafBoundary (L : X.LogStructure) : IsClosed L.sheafBoundary :=
  L.isOpen_sheafTrivialLocus.isClosed_compl

@[simp] theorem sheafBoundary_trivial (X : Scheme.{u}) :
    (trivial X).sheafBoundary = (∅ : Set X) :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hx ⟨⊤, Opens.mem_top x, isTrivialOn_trivial X ⊤⟩

/-- Stalk commutative monoid `ℳ_{X, x}` of `L` at `x : X`. -/
noncomputable abbrev monoidStalk (L : X.LogStructure) (x : X) : CommMonCat.{u} :=
  CommMonCat.FilteredColimits.colimit.{u, u} ((OpenNhds.inclusion x).op ⋙ L.monoidSheaf.obj)

private noncomputable def monoidGerm (L : X.LogStructure) (W : X.Opens) (x : X) (hx : x ∈ W) :
    L.monoidSheaf.obj.obj (op W) ⟶ L.monoidStalk x :=
  (CommMonCat.FilteredColimits.colimitCocone.{u, u}
    ((OpenNhds.inclusion x).op ⋙ L.monoidSheaf.obj)).ι.app (op ⟨W, hx⟩)

private theorem monoidGerm_res_apply (L : X.LogStructure) {U V : X.Opens} (i : U ⟶ V) (x : X)
    (hx : x ∈ U) (s : L.monoidSheaf.obj.obj (op V)) :
    (monoidGerm L U x hx).hom (L.monoidSheaf.obj.map i.op s) =
      (monoidGerm L V x (i.le hx)).hom s := by
  let f : (op ⟨V, i.le hx⟩ : (OpenNhds x)ᵒᵖ) ⟶ op ⟨U, hx⟩ := (i : (⟨U, hx⟩ : OpenNhds x) ⟶ _).op
  exact ConcreteCategory.congr_hom ((CommMonCat.FilteredColimits.colimitCocone.{u, u}
    ((OpenNhds.inclusion x).op ⋙ L.monoidSheaf.obj)).ι.naturality f) s

private theorem exists_monoidGerm_eq (L : X.LogStructure) (x : X) (m : L.monoidStalk x) :
    ∃ (W : X.Opens) (hx : x ∈ W) (s : L.monoidSheaf.obj.obj (op W)),
      (monoidGerm L W x hx).hom s = m := by
  obtain ⟨j, s, hs⟩ := MonCat.FilteredColimits.M.mk_surjective
    (F := ((OpenNhds.inclusion x).op ⋙ L.monoidSheaf.obj) ⋙ forget₂ CommMonCat MonCat) m
  exact ⟨j.unop.1, j.unop.2, s, hs⟩

private noncomputable def stalkHom (L : X.LogStructure) (x : X) :
    L.monoidStalk x ⟶ (forget₂ CommRingCat CommMonCat).obj (X.presheaf.stalk x) :=
  (CommMonCat.FilteredColimits.colimitCoconeIsColimit.{u, u}
    ((OpenNhds.inclusion x).op ⋙ L.monoidSheaf.obj)).desc
    { pt := (forget₂ CommRingCat CommMonCat).obj (X.presheaf.stalk x)
      ι :=
        { app := fun j ↦ L.hom.app (op j.unop.1) ≫
            (forget₂ CommRingCat CommMonCat).map (X.presheaf.germ j.unop.1 x j.unop.2)
          naturality := fun j k f ↦ by
            rcases j with ⟨⟨Uj, hxj⟩⟩
            rcases k with ⟨⟨Uk, hxk⟩⟩
            let i : Uk ⟶ Uj := homOfLE f.unop.le
            ext s
            change X.presheaf.germ Uk x hxk
                ((L.hom.app (op Uk)).hom ((L.monoidSheaf.obj.map i.op).hom s)) =
              X.presheaf.germ Uj x hxj ((L.hom.app (op Uj)).hom s)
            have hnat := ConcreteCategory.congr_hom (L.hom.naturality i.op) s
            change (L.hom.app (op Uk)).hom ((L.monoidSheaf.obj.map i.op).hom s) =
              (X.presheaf.map i.op).hom ((L.hom.app (op Uj)).hom s) at hnat
            rw [hnat]
            exact X.presheaf.germ_res_apply i x hxk ((L.hom.app (op Uj)).hom s) } }

private theorem stalkHom_monoidGerm_apply (L : X.LogStructure) (W : X.Opens) (x : X) (hx : x ∈ W)
    (s : L.monoidSheaf.obj.obj (op W)) :
    (stalkHom L x).hom ((monoidGerm L W x hx).hom s) =
      X.presheaf.germ W x hx ((L.hom.app (op W)).hom s) :=
  ConcreteCategory.congr_hom ((CommMonCat.FilteredColimits.colimitCoconeIsColimit.{u, u}
    ((OpenNhds.inclusion x).op ⋙ L.monoidSheaf.obj)).fac _ (op ⟨W, hx⟩)) s

/-- Sharp characteristic stalk monoid `M̅_{X, x} = ℳ_{X, x} / ℳ_{X, x}ˣ` of `L` at `x : X`. -/
noncomputable abbrev characteristicStalk (L : X.LogStructure) (x : X) : Type u :=
  AddCommMonoid.CharacteristicMonoid (Additive (L.monoidStalk x))

/-- The *pointwise stalk boundary* `∂X = {x ∈ X | Nontrivial (M̅_{X, x})}` of `L`. -/
def stalkBoundary (L : X.LogStructure) : Set X :=
  {x : X | Nontrivial (L.characteristicStalk x)}

/-- Definitional unfolding of `Scheme.LogStructure.stalkBoundary`. -/
theorem stalkBoundary_def (L : X.LogStructure) :
    L.stalkBoundary = {x : X | Nontrivial (L.characteristicStalk x)} := by rfl

@[simp, grind =] theorem mem_stalkBoundary_iff_nontrivial (L : X.LogStructure) (x : X) :
    x ∈ L.stalkBoundary ↔ Nontrivial (L.characteristicStalk x) := by rfl

private theorem isUnit_monoidStalk_germ_iff (L : X.LogStructure) (x : X) (W : X.Opens)
    (hx : x ∈ W) (s : L.monoidSheaf.obj.obj (op W)) :
    IsUnit ((monoidGerm L W x hx).hom s) ↔
      IsUnit (X.presheaf.germ W x hx ((L.hom.app (op W)).hom s)) := by
  constructor
  · intro hu
    rw [← stalkHom_monoidGerm_apply L W x hx s]
    exact hu.map (stalkHom L x).hom
  · rintro ⟨u, hu⟩
    let a : Γ(X, W) := (L.hom.app (op W)).hom s
    obtain ⟨V, hxV, b, hb⟩ := X.presheaf.exists_germ_eq u.inv
    have hxWV : x ∈ (W ⊓ V : X.Opens) := ⟨hx, hxV⟩
    have hmul : X.presheaf.germ (W ⊓ V) x hxWV
        ((X.presheaf.map (Opens.infLELeft W V).op).hom a *
          (X.presheaf.map (Opens.infLERight W V).op).hom b) =
        X.presheaf.germ (W ⊓ V) x hxWV 1 := by
      rw [map_mul, map_one, X.presheaf.germ_res_apply (Opens.infLELeft W V) x hxWV a,
        X.presheaf.germ_res_apply (Opens.infLERight W V) x hxWV b]
      change X.presheaf.germ W x hx a * X.presheaf.germ V x hxV b = 1
      rw [← hu, hb, u.val_inv]
    obtain ⟨U, hxU, hUW, hUV, heq⟩ := X.presheaf.germ_eq x hxWV hxWV _ _ hmul
    cases Subsingleton.elim hUV hUW
    have hUW' : U ≤ W := hUW.le.trans inf_le_left
    have hUV' : U ≤ V := hUW.le.trans inf_le_right
    have heq' : (X.presheaf.map (homOfLE hUW').op).hom a *
        (X.presheaf.map (homOfLE hUV').op).hom b = 1 := by
      have h1 : (Opens.infLELeft W V).op ≫ hUW.op = (homOfLE hUW').op := rfl
      have h2 : (Opens.infLERight W V).op ≫ hUW.op = (homOfLE hUV').op := rfl
      change (X.presheaf.map hUW.op).hom
          ((X.presheaf.map (Opens.infLELeft W V).op).hom a *
            (X.presheaf.map (Opens.infLERight W V).op).hom b) =
        (X.presheaf.map hUW.op).hom 1 at heq
      rw [map_mul, map_one, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
        ← X.presheaf.map_comp, ← X.presheaf.map_comp, h1, h2] at heq
      exact heq
    have haU : IsUnit ((X.presheaf.map (homOfLE hUW').op).hom a) :=
      IsUnit.of_mul_eq_one _ heq'
    have hnat := ConcreteCategory.congr_hom (L.hom.naturality (homOfLE hUW').op) s
    change (L.hom.app (op U)).hom (L.monoidSheaf.obj.map (homOfLE hUW').op s) =
      (X.presheaf.map (homOfLE hUW').op).hom a at hnat
    rw [← hnat] at haU
    have hsU : IsUnit (L.monoidSheaf.obj.map (homOfLE hUW').op s) :=
      (L.isUnit_iff (op U) _).mp haU
    rw [← monoidGerm_res_apply L (homOfLE hUW') x hxU s]
    exact hsU.map (monoidGerm L U x hxU).hom

/-- Germ criterion for the stalk boundary `∂X`: `x ∈ L.stalkBoundary` if and only if some local
section of `ℳ_X` around `x` maps to a non-unit in the local ring `𝒪_{X, x}`. -/
theorem mem_stalkBoundary_iff (L : X.LogStructure) (x : X) :
    x ∈ L.stalkBoundary ↔ ∃ (W : X.Opens) (hx : x ∈ W) (s : L.monoidSheaf.obj.obj (op W)),
      ¬ IsUnit (X.presheaf.germ W x hx ((L.hom.app (op W)).hom s)) := by
  rw [mem_stalkBoundary_iff_nontrivial]
  constructor
  · intro ⟨q₁, q₂, hne⟩
    have hne0 : q₁ ≠ 0 ∨ q₂ ≠ 0 := by
      by_contra! h
      exact hne (h.1.trans h.2.symm)
    have hex : ∃ q : L.characteristicStalk x, q ≠ 0 := hne0.elim (⟨q₁, ·⟩) (⟨q₂, ·⟩)
    obtain ⟨q, hq⟩ := hex
    obtain ⟨m, rfl⟩ := AddCommMonoid.toCharacteristic_surjective q
    obtain ⟨W, hx, s, hs⟩ := exists_monoidGerm_eq L x (Additive.toMul m)
    refine ⟨W, hx, s, fun hu ↦ hq ?_⟩
    have hmu : IsUnit (Additive.toMul m) :=
      hs ▸ (isUnit_monoidStalk_germ_iff L x W hx s).mpr hu
    obtain ⟨v, hv⟩ := hmu
    let va : AddUnits (Additive (L.monoidStalk x)) :=
      ⟨Additive.ofMul v.val, Additive.ofMul v.inv,
        congrArg Additive.ofMul v.val_inv, congrArg Additive.ofMul v.inv_val⟩
    have hm : m = (va : Additive (L.monoidStalk x)) := by
      change m = Additive.ofMul v.val
      rw [hv]; rfl
    rw [hm]
    exact AddCommMonoid.toCharacteristic_addUnit va
  · rintro ⟨W, hx, s, hnu⟩
    refine ⟨AddCommMonoid.toCharacteristic _
      (Additive.ofMul ((monoidGerm L W x hx).hom s)), 0, fun h0 ↦ hnu ?_⟩
    have h1 : AddCommMonoid.toCharacteristic _
        (Additive.ofMul ((monoidGerm L W x hx).hom s)) =
        AddCommMonoid.toCharacteristic _ 0 := by simpa using h0
    rw [AddCommMonoid.toCharacteristic_eq_iff] at h1
    obtain ⟨u, hu⟩ := h1
    have hmul1 : (monoidGerm L W x hx).hom s * u.val.toMul = 1 := by
      simpa using congrArg Additive.toMul hu
    exact (isUnit_monoidStalk_germ_iff L x W hx s).mp (IsUnit.of_mul_eq_one _ hmul1)

/-- Every point of `L.stalkBoundary` belongs to `L.sheafBoundary`. -/
theorem stalkBoundary_subset_sheafBoundary (L : X.LogStructure) :
    L.stalkBoundary ⊆ L.sheafBoundary := by
  rintro x hx ⟨V, hxV, htriv⟩
  rw [mem_stalkBoundary_iff] at hx
  obtain ⟨W, hxW, s, hnu⟩ := hx
  have hsWV : IsUnit ((L.hom.app (op (W ⊓ V))).hom
      (L.monoidSheaf.obj.map (Opens.infLELeft W V).op s)) :=
    htriv inf_le_right _
  have hnat := ConcreteCategory.congr_hom (L.hom.naturality (Opens.infLELeft W V).op) s
  change (L.hom.app (op (W ⊓ V))).hom (L.monoidSheaf.obj.map (Opens.infLELeft W V).op s) =
    (X.presheaf.map (Opens.infLELeft W V).op).hom ((L.hom.app (op W)).hom s) at hnat
  rw [hnat] at hsWV
  have hgerm : X.presheaf.germ (W ⊓ V) x ⟨hxW, hxV⟩
      ((X.presheaf.map (Opens.infLELeft W V).op).hom ((L.hom.app (op W)).hom s)) =
      X.presheaf.germ W x hxW ((L.hom.app (op W)).hom s) :=
    X.presheaf.germ_res_apply (Opens.infLELeft W V) x ⟨hxW, hxV⟩ _
  exact hnu (hgerm ▸ hsWV.map (X.presheaf.germ (W ⊓ V) x ⟨hxW, hxV⟩).hom.toMonoidHom)

@[simp] theorem stalkBoundary_trivial (X : Scheme.{u}) :
    (trivial X).stalkBoundary = (∅ : Set X) :=
  Set.eq_empty_of_subset (stalkBoundary_subset_sheafBoundary (trivial X)) (sheafBoundary_trivial X)

end Scheme.LogStructure

namespace LogScheme

/-- Uniqueness of morphisms `f g : S ⟶ T` over the same scheme morphism when `S.logStructure`
has injective structure homomorphisms. -/
theorem Hom.ext_of_hasInjectiveHom {S T : LogScheme.{u}} (hS : S.logStructure.HasInjectiveHom)
    {f g : S ⟶ T} (hb : f.baseHom = g.baseHom) : f = g := by
  rcases f with ⟨fb, fl, fc⟩
  rcases g with ⟨gb, gl, gc⟩
  dsimp at hb
  subst hb
  refine Hom.ext' rfl fun U ↦ CommMonCat.hom_ext (MonoidHom.ext fun s ↦ hS _ ?_)
  have hf := ConcreteCategory.congr_hom (NatTrans.congr_app fc U) s
  have hg := ConcreteCategory.congr_hom (NatTrans.congr_app gc U) s
  have hid : S.monoidPresheaf.map (eqToHom rfl).op (fl.app U s) = fl.app U s := by
    rw [eqToHom_refl, op_id]
    exact ConcreteCategory.congr_hom (S.monoidPresheaf.map_id _) _
  change (S.logStructure.hom.app _).hom
      (S.monoidPresheaf.map (eqToHom rfl).op (fl.app U s)) =
    (S.logStructure.hom.app _).hom (gl.app U s)
  rw [hid]
  exact hf.trans hg.symm

/-- The *boundary* `∂S` of a logarithmic scheme `S`, consisting of all points `x ∈ S.base` where
the characteristic monoid stalk `M̅_{S, x}` is nontrivial. -/
def boundary (S : LogScheme.{u}) : Set S.base := S.logStructure.stalkBoundary

/-- Definitional unfolding of `LogScheme.boundary`. -/
theorem boundary_def (S : LogScheme.{u}) : S.boundary = S.logStructure.stalkBoundary := by rfl

@[simp, grind =] theorem mem_boundary_iff (S : LogScheme.{u}) (x : S.base) :
    x ∈ S.boundary ↔ x ∈ S.logStructure.stalkBoundary := by rfl

/-- Closed *sheaf boundary* of `S`, complementary to the open locus where `S.logStructure` is
sheaf-trivial. -/
def sheafBoundary (S : LogScheme.{u}) : Set S.base := S.logStructure.sheafBoundary

/-- Definitional unfolding of `LogScheme.sheafBoundary`. -/
theorem sheafBoundary_def (S : LogScheme.{u}) :
    S.sheafBoundary = S.logStructure.sheafBoundary := by rfl

theorem isClosed_sheafBoundary (S : LogScheme.{u}) : IsClosed S.sheafBoundary :=
  S.logStructure.isClosed_sheafBoundary

theorem boundary_subset_sheafBoundary (S : LogScheme.{u}) : S.boundary ⊆ S.sheafBoundary :=
  S.logStructure.stalkBoundary_subset_sheafBoundary

@[simp] theorem boundary_trivial (X : Scheme.{u}) : (trivial X).boundary = ∅ :=
  Scheme.LogStructure.stalkBoundary_trivial X

@[simp] theorem sheafBoundary_trivial (X : Scheme.{u}) : (trivial X).sheafBoundary = ∅ :=
  Scheme.LogStructure.sheafBoundary_trivial X

/-- Open subset `S - ∂_{sh} S` of `S.base` where `S.logStructure` is sheaf-trivial. -/
def sheafInteriorOpens (S : LogScheme.{u}) : S.base.Opens :=
  ⟨S.logStructure.sheafTrivialLocus, S.logStructure.isOpen_sheafTrivialLocus⟩

/-- Open subscheme of `S.base` where `S.logStructure` is sheaf-trivial. -/
noncomputable def sheafInteriorScheme (S : LogScheme.{u}) : Scheme.{u} :=
  (S.sheafInteriorOpens : Scheme.{u})

/-- Canonical open immersion `S.sheafInteriorScheme ⟶ S.base`. -/
noncomputable def sheafInteriorImmersion (S : LogScheme.{u}) : S.sheafInteriorScheme ⟶ S.base :=
  S.sheafInteriorOpens.ι

instance instIsOpenImmersionSheafInteriorImmersion (S : LogScheme.{u}) :
    IsOpenImmersion S.sheafInteriorImmersion :=
  inferInstanceAs (IsOpenImmersion S.sheafInteriorOpens.ι)

/-- Over any field `K` and `0 < r`, the boundary of `hollowSpec K r` is `Set.univ`. -/
theorem boundary_hollowSpec (K : Type u) [Field K] {r : ℕ} (hr : 0 < r) :
    (hollowSpec K r).boundary = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  rw [mem_boundary_iff, Scheme.LogStructure.mem_stalkBoundary_iff]
  let s : (hollowSpec K r).monoidPresheaf.obj (op ⊤) := fun _ ↦ HollowLogMonoid.stdGen ⟨0, hr⟩
  refine ⟨⊤, Opens.mem_top x, s, ?_⟩
  let a : Γ(Spec (.of K), ⊤) := ((hollowSpec K r).logStructure.hom.app (op ⊤)).hom s
  have hs0 : a = 0 := by
    change Scheme.LogStructure.hollowSpecAppHom K r (op ⊤) s = 0
    have hmem : ((default : PrimeSpectrum K) : Spec (.of K)) ∈ (⊤ : (Spec (.of K)).Opens) :=
      Opens.mem_top _
    have hd : Scheme.LogStructure.hollowSpecAppHom K r (op ⊤) s =
        ((Spec (.of K)).presheaf.map (homOfLE le_top).op).hom
          ((Scheme.ΓSpecIso (.of K)).inv.hom
            (HollowLogMonoid.hollowLogHom K r (HollowLogMonoid.stdGen ⟨0, hr⟩))) := by
      classical exact dite_eq_left hmem
    rw [hd, HollowLogMonoid.hollowLogHom_stdGen, map_zero, map_zero]
  change ¬ IsUnit ((Spec (.of K)).presheaf.germ ⊤ x (Opens.mem_top x) a)
  rw [hs0, map_zero]
  have : Nontrivial ((Spec (.of K)).presheaf.stalk x) := inferInstance
  exact not_isUnit_zero

/-- Canonical morphism `trivial U ⟶ divisorial j` lifting any scheme morphism `j : U ⟶ X`. -/
noncomputable def divisorialInteriorLift {U X : Scheme.{u}} (j : U ⟶ X) :
    trivial U ⟶ divisorial j where
  baseHom := j
  logMap :=
    { app := fun V ↦ CommMonCat.ofHom
        { toFun := fun (s : ((j.c.app V).hom).canonicalLogSubmonoid) ↦ s.2.unit
          map_one' := Units.ext (((1 : ((j.c.app V).hom).canonicalLogSubmonoid).2.unit_spec).trans
            (map_one (j.c.app V).hom))
          map_mul' := fun a b ↦ Units.ext ((((a * b).2.unit_spec).trans
            (map_mul (j.c.app V).hom a.1 b.1)).trans
            ((congrArg₂ (· * ·) a.2.unit_spec.symm b.2.unit_spec.symm).trans
              (Units.val_mul a.2.unit b.2.unit).symm)) }
      naturality := fun V _ f ↦ CommMonCat.hom_ext (MonoidHom.ext fun
        (s : ((j.c.app V).hom).canonicalLogSubmonoid) ↦ Units.ext (
          ((((Scheme.LogStructure.compactifyingPresheaf j).map f s).2.unit_spec).trans
            (ConcreteCategory.congr_hom (j.c.naturality f) s.1)).trans
            (congrArg (U.presheaf.map ((Opens.map j.base).map f.unop).op).hom
              s.2.unit_spec).symm)) }
  comm := NatTrans.ext (funext fun V ↦ CommMonCat.hom_ext (MonoidHom.ext fun
    (s : ((j.c.app V).hom).canonicalLogSubmonoid) ↦ s.2.unit_spec))

@[simp] theorem divisorialInteriorLift_baseHom {U X : Scheme.{u}} (j : U ⟶ X) :
    (divisorialInteriorLift j).baseHom = j := by rfl

/-- Composing `divisorialInteriorLift j` with `toTrivial (divisorial j)` recovers
`trivialFunctor.map j : trivial U ⟶ trivial X`. -/
@[simp] theorem divisorialInteriorLift_comp_toTrivial {U X : Scheme.{u}} (j : U ⟶ X) :
    divisorialInteriorLift j ≫ toTrivial (divisorial j) = trivialFunctor.map j :=
  Hom.ext_of_hasInjectiveHom (Scheme.LogStructure.hasInjectiveHom_trivial U)
    (Category.comp_id j)

/-- For any scheme morphism `j : U ⟶ X`, `divisorialInteriorLift j : trivial U ⟶ divisorial j`
is a strict morphism of logarithmic schemes. -/
theorem isStrict_divisorialInteriorLift {U X : Scheme.{u}} (j : U ⟶ X) :
    (divisorialInteriorLift j).IsStrict := by
  intro N ψ hψ
  let h : (trivial U).monoidPresheaf ⟶ N.monoidSheaf.obj := (toTrivial ⟨U, N⟩).logMap
  refine ⟨h, ⟨NatTrans.ext (funext fun W ↦ CommMonCat.hom_ext (MonoidHom.ext fun
      (v : (U.structureMonoidPresheaf.obj W)ˣ) ↦ N.map_unitsEquiv_symm W v)),
    NatTrans.ext (funext fun V ↦ CommMonCat.hom_ext (MonoidHom.ext fun
      (s : ((j.c.app V).hom).canonicalLogSubmonoid) ↦ ?_))⟩,
    fun h' ⟨hh'α, _⟩ ↦ NatTrans.ext (funext fun W ↦ CommMonCat.hom_ext (MonoidHom.ext fun
      (v : (U.structureMonoidPresheaf.obj W)ˣ) ↦ ?_))⟩
  · let V' := op ((Opens.map j.base).obj V.unop)
    have hlhs : (h.app V').hom s.2.unit =
        ((N.unitsEquiv V').symm s.2.unit : N.monoidSheaf.obj.obj V') :=
      N.eq_unitsEquiv_symm_of_hom_eq V'
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (toTrivial ⟨U, N⟩).comm V')
          s.2.unit).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (Scheme.structureMonoidMap_id U) V')
            s.2.unit.1))
    have hrhs : (ψ.app V).hom s = ((N.unitsEquiv V').symm s.2.unit : N.monoidSheaf.obj.obj V') :=
      N.eq_unitsEquiv_symm_of_hom_eq V'
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hψ V) s).trans s.2.unit_spec.symm)
    exact hlhs.trans hrhs.symm
  · have hrhs : (h.app W).hom v = ((N.unitsEquiv W).symm v : N.monoidSheaf.obj.obj W) :=
      N.eq_unitsEquiv_symm_of_hom_eq W
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (toTrivial ⟨U, N⟩).comm W) v).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (Scheme.structureMonoidMap_id U) W) v.1))
    exact (N.eq_unitsEquiv_symm_of_hom_eq W
      (ConcreteCategory.congr_hom (NatTrans.congr_app hh'α W) v)).trans hrhs.symm

/-- Along an open immersion `j : U ⟶ X`, `(divisorial j).sheafBoundary ⊆ (Set.range j)ᶜ`. -/
theorem sheafBoundary_divisorial_subset_compl_range {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] : (divisorial j).sheafBoundary ⊆ (Set.range j)ᶜ := by
  rintro x hx ⟨u, rfl⟩
  exact hx ⟨j.opensRange, ⟨u, rfl⟩, Scheme.LogStructure.isTrivialOn_opensRange_compactifying j⟩

/-- Along an open immersion `j : U ⟶ X`, `(divisorial j).boundary ⊆ (Set.range j)ᶜ`. -/
theorem boundary_divisorial_subset_compl_range {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] : (divisorial j).boundary ⊆ (Set.range j)ᶜ :=
  (boundary_subset_sheafBoundary (divisorial j)).trans
    (sheafBoundary_divisorial_subset_compl_range j)

/-- If `X` is an integral scheme and `j : U ⟶ X` is an open immersion from a nonempty scheme `U`,
then `LogScheme.divisorial j` is an integral logarithmic scheme. -/
theorem isIntegral_divisorial {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    [_root_.AlgebraicGeometry.IsIntegral X] [Nonempty U] : (divisorial j).IsIntegral := by
  rintro ⟨W⟩
  refine { mul_left_cancel := fun a b c hab ↦ Subtype.ext ?_,
           mul_right_cancel := fun a b c hab ↦ Subtype.ext ?_ }
  · by_cases hW : Nonempty W
    · have hdom : IsDomain Γ(X, W) := @AlgebraicGeometry.IsIntegral.component_integral X _ W hW
      have hU : Nonempty ((Opens.map j.base).obj W) := by
        have hne : (Set.univ ∩ (W.1 ∩ j.opensRange.1)).Nonempty :=
          (PreirreducibleSpace.isPreirreducible_univ (X := X)) W.1 j.opensRange.1 W.isOpen
            j.opensRange.isOpen ⟨hW.some.1, Set.mem_univ _, hW.some.2⟩
            ⟨j (Classical.arbitrary U), Set.mem_univ _, Classical.arbitrary U, rfl⟩
        obtain ⟨x, _, hxW, u, rfl⟩ := hne
        exact ⟨⟨u, hxW⟩⟩
      have hnt : Nontrivial Γ(U, (Opens.map j.base).obj W) :=
        Scheme.component_nontrivial U ((Opens.map j.base).obj W)
      let aX : Γ(X, W) := a.1
      let bX : Γ(X, W) := b.1
      let cX : Γ(X, W) := c.1
      have ha0 : aX ≠ 0 := by
        intro h0
        have hu : IsUnit ((j.app W).hom aX) := a.2
        rw [h0, map_zero] at hu
        exact not_isUnit_zero hu
      have habX : aX * bX = aX * cX := congrArg Subtype.val hab
      change bX = cX
      exact mul_left_cancel₀ ha0 habX
    · have hbot : W = ⊥ :=
        Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hW ⟨⟨x, hx⟩⟩)
      have hsub : Subsingleton Γ(X, W) :=
        CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hbot)
      exact @Subsingleton.elim Γ(X, W) hsub b.1 c.1
  · by_cases hW : Nonempty W
    · have hdom : IsDomain Γ(X, W) := @AlgebraicGeometry.IsIntegral.component_integral X _ W hW
      have hU : Nonempty ((Opens.map j.base).obj W) := by
        have hne : (Set.univ ∩ (W.1 ∩ j.opensRange.1)).Nonempty :=
          (PreirreducibleSpace.isPreirreducible_univ (X := X)) W.1 j.opensRange.1 W.isOpen
            j.opensRange.isOpen ⟨hW.some.1, Set.mem_univ _, hW.some.2⟩
            ⟨j (Classical.arbitrary U), Set.mem_univ _, Classical.arbitrary U, rfl⟩
        obtain ⟨x, _, hxW, u, rfl⟩ := hne
        exact ⟨⟨u, hxW⟩⟩
      have hnt : Nontrivial Γ(U, (Opens.map j.base).obj W) :=
        Scheme.component_nontrivial U ((Opens.map j.base).obj W)
      let aX : Γ(X, W) := a.1
      let bX : Γ(X, W) := b.1
      let cX : Γ(X, W) := c.1
      have ha0 : aX ≠ 0 := by
        intro h0
        have hu : IsUnit ((j.app W).hom aX) := a.2
        rw [h0, map_zero] at hu
        exact not_isUnit_zero hu
      have habX : bX * aX = cX * aX := congrArg Subtype.val hab
      change bX = cX
      exact mul_right_cancel₀ ha0 habX
    · have hbot : W = ⊥ :=
        Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hW ⟨⟨x, hx⟩⟩)
      have hsub : Subsingleton Γ(X, W) :=
        CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hbot)
      exact @Subsingleton.elim Γ(X, W) hsub b.1 c.1

/-- Divisorial logarithmic scheme `(X, D)` associated with the open complement `X \ supp(D)` of
an ideal sheaf `D : X.IdealSheafData`. -/
noncomputable abbrev ofIdealComplement {X : Scheme.{u}} (D : X.IdealSheafData) : LogScheme.{u} :=
  ⟨X, Scheme.LogStructure.compactifying
    (Scheme.Opens.ι (X := X) ⟨D.supportSetᶜ, D.isClosed_supportSet.isOpen_compl⟩)⟩

/-- Definitional unfolding of `LogScheme.ofIdealComplement`. -/
theorem ofIdealComplement_def {X : Scheme.{u}} (D : X.IdealSheafData) :
    ofIdealComplement D =
      divisorial (Scheme.Opens.ι (X := X) ⟨D.supportSetᶜ, D.isClosed_supportSet.isOpen_compl⟩) := by
  rfl

@[simp] theorem ofIdealComplement_base {X : Scheme.{u}} (D : X.IdealSheafData) :
    (ofIdealComplement D).base = X := by rfl

/-- The *compactified projective line* `□̅_R = (ℙ¹_R, {∞})` equipped with the compactifying
logarithmic structure of the standard affine chart `𝔸¹_R = Spec(R[X]) ↪ ℙ¹_R`. -/
noncomputable abbrev boxInterval (R : Type u) [CommRing R] : LogScheme.{u} :=
  ⟨projectiveLine R, Scheme.LogStructure.compactifying (projectiveLine.polynomialChartι R 0)⟩

/-- Definitional unfolding of `LogScheme.boxInterval`. -/
theorem boxInterval_def (R : Type u) [CommRing R] :
    boxInterval R = divisorial (projectiveLine.polynomialChartι R 0) := by rfl

@[simp] theorem boxInterval_base (R : Type u) [CommRing R] :
    (boxInterval R).base = projectiveLine R := by rfl

/-- Canonical strict open immersion `(𝔸¹_R, ∅) ⟶ □̅_R` from the trivial affine line into the
compactified projective box. -/
noncomputable def boxIntervalAffineLift (R : Type u) [CommRing R] :
    trivial (Spec (.of R[X])) ⟶ boxInterval R :=
  divisorialInteriorLift (projectiveLine.polynomialChartι R 0)

@[simp] theorem boxIntervalAffineLift_baseHom (R : Type u) [CommRing R] :
    (boxIntervalAffineLift R).baseHom = projectiveLine.polynomialChartι R 0 := by rfl

theorem isStrict_boxIntervalAffineLift (R : Type u) [CommRing R] :
    (boxIntervalAffineLift R).IsStrict :=
  isStrict_divisorialInteriorLift (projectiveLine.polynomialChartι R 0)

@[simp] theorem boxIntervalAffineLift_comp_toTrivial (R : Type u) [CommRing R] :
    boxIntervalAffineLift R ≫ toTrivial (boxInterval R) =
      trivialFunctor.map (projectiveLine.polynomialChartι R 0) :=
  divisorialInteriorLift_comp_toTrivial (projectiveLine.polynomialChartι R 0)

/-- Compactifying logarithmic pair `(ℙⁿ_R, ℙⁿ⁻¹_R)` equipped with the compactifying logarithmic
structure of the standard affine chart `D₊(xₙ) ↪ ℙⁿ_R` complementary to `{xₙ = 0}`. -/
noncomputable abbrev projectiveHyperplanePair (R : Type u) [CommRing R] (n : ℕ) : LogScheme.{u} :=
  ⟨projectiveSpace R n, Scheme.LogStructure.compactifying (projectiveSpaceChartι R n (Fin.last n))⟩

/-- Definitional unfolding of `LogScheme.projectiveHyperplanePair`. -/
theorem projectiveHyperplanePair_def (R : Type u) [CommRing R] (n : ℕ) :
    projectiveHyperplanePair R n = divisorial (projectiveSpaceChartι R n (Fin.last n)) := by rfl

@[simp] theorem projectiveHyperplanePair_base (R : Type u) [CommRing R] (n : ℕ) :
    (projectiveHyperplanePair R n).base = projectiveSpace R n := by rfl

/-- Over any integral domain `R`, `boxInterval R` is an integral logarithmic scheme. -/
theorem isIntegral_boxInterval (R : Type u) [CommRing R] [IsDomain R] :
    (boxInterval R).IsIntegral :=
  isIntegral_divisorial (projectiveLine.polynomialChartι R 0)

/-- Over any field `K`, the point at infinity `[0 : 1]` belongs to `(boxInterval K).boundary`. -/
theorem infinity_mem_boundary_boxInterval (K : Type u) [Field K] :
    projectiveLine.infinity K ∈ (boxInterval K).boundary := by
  rw [mem_boundary_iff, Scheme.LogStructure.mem_stalkBoundary_iff]
  let f₀ := projectiveLine.polynomialChartι K 0
  let f₁ := projectiveLine.polynomialChartι K 1
  let ev0 : Spec (.of K) ⟶ Spec (.of K[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))
  let q₀ : Spec (.of K[X]) := ev0 default
  have hinf : f₁ q₀ = projectiveLine.infinity K := by
    have hmem : projectiveLine.infinity K ∈ Set.range (projectiveLine.infinitySection K) := by
      rw [projectiveLine.range_infinitySection, projectiveLine.compl_range_polynomialChartι]
      rfl
    obtain ⟨pt, hpt⟩ := hmem
    rw [Subsingleton.elim pt default, projectiveLine.infinitySection_def, Scheme.Hom.comp_apply]
      at hpt
    exact hpt
  let W : (projectiveLine K).Opens := f₁.opensRange
  have hxW : projectiveLine.infinity K ∈ W := ⟨q₀, hinf⟩
  have heqW : f₁ ⁻¹ᵁ W = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun y ↦ ⟨y, rfl⟩)
  have hisoW : IsIso (f₁.app W) := f₁.isIso_app W le_rfl
  let eW : Γ(projectiveLine K, W) ≃+* K[X] :=
    ((asIso (f₁.app W) ≪≫
      (Spec (.of K[X])).presheaf.mapIso (eqToIso heqW.symm).op ≪≫
      Scheme.ΓSpecIso (.of K[X]))).commRingCatIsoToRingEquiv
  let a : Γ(projectiveLine K, W) := eW.symm Polynomial.X
  have ha_top : (f₁.app W).hom a =
      ((Spec (.of K[X])).presheaf.map (eqToHom heqW).op).hom
        ((Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X) := by
    dsimp [a, eW]
    change ((asIso (f₁.app W)).inv ≫ (asIso (f₁.app W)).hom).hom _ = _
    rw [(asIso (f₁.app W)).inv_hom_id]
    rfl
  have ha_inv : IsUnit ((f₀.c.app (op W)).hom a) := by
    let U₀ : (projectiveLine K).Opens := f₀.opensRange
    have hU₀ : f₀ ⁻¹ᵁ W = f₀ ⁻¹ᵁ (W ⊓ U₀) := by
      ext y; simp [U₀]
    have hle₀ : W ⊓ U₀ ≤ f₀.opensRange := inf_le_right
    have hle₁ : W ⊓ U₀ ≤ f₁.opensRange := inf_le_left
    let sX : Γ(Spec (.of K[X]), ⊤) := (Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X
    let boX : (Spec (.of K[X])).Opens := (Spec (.of K[X])).basicOpen sX
    have hpre₁ : f₁ ⁻¹ᵁ (W ⊓ U₀) = boX := by
      have hbo : boX = PrimeSpectrum.basicOpen (R := ↥(CommRingCat.of K[X])) Polynomial.X :=
        AlgebraicGeometry.basicOpen_eq_of_affine (R := .of K[X]) Polynomial.X
      rw [hbo]
      ext q
      change (f₁ q ∈ W ∧ f₁ q ∈ Set.range f₀) ↔
        q ∈ PrimeSpectrum.basicOpen (R := ↥(CommRingCat.of K[X])) Polynomial.X
      have hW : f₁ q ∈ W := ⟨q, rfl⟩
      have h0 : (1 : Fin 2).rev = 0 := rfl
      rw [and_iff_right hW]
      dsimp only [f₁, f₀]
      rw [← h0, projectiveLine.polynomialChartι_mem_range_iff]
      exact (PrimeSpectrum.mem_basicOpen (R := ↥(CommRingCat.of K[X])) Polynomial.X q).symm
    have ha_f₁ : (f₁.c.app (op (W ⊓ U₀))).hom
        (((projectiveLine K).presheaf.map (Opens.infLELeft W U₀).op).hom a) =
        ((Spec (.of K[X])).presheaf.map (homOfLE le_top).op).hom sX := by
      have hnat := ConcreteCategory.congr_hom (f₁.c.naturality (Opens.infLELeft W U₀).op) a
      change (f₁.c.app (op (W ⊓ U₀))).hom
          (((projectiveLine K).presheaf.map (Opens.infLELeft W U₀).op).hom a) =
        ((Spec (.of K[X])).presheaf.map ((Opens.map f₁.base).map (Opens.infLELeft W U₀)).op).hom
          ((f₁.app W).hom a) at hnat
      rw [hnat, ha_top, ← CommRingCat.comp_apply, ← (Spec (.of K[X])).presheaf.map_comp]
      exact congrArg (fun k ↦ ((Spec (.of K[X])).presheaf.map k).hom _) (Subsingleton.elim _ _)
    have hX_unit_bo : IsUnit (((Spec (.of K[X])).presheaf.map
        (homOfLE (Scheme.basicOpen_le (Spec (.of K[X])) sX)).op).hom sX) :=
      (Spec (.of K[X])).toRingedSpace.isUnit_res_basicOpen sX
    have hX_unit_f₁ : IsUnit ((f₁.c.app (op (W ⊓ U₀))).hom
        (((projectiveLine K).presheaf.map (Opens.infLELeft W U₀).op).hom a)) := by
      rw [ha_f₁]
      have hsub : (homOfLE (le_top : f₁ ⁻¹ᵁ (W ⊓ U₀) ≤ ⊤)).op =
          (homOfLE (Scheme.basicOpen_le (Spec (.of K[X])) sX)).op ≫
            (eqToHom hpre₁).op := Subsingleton.elim _ _
      rw [hsub, (Spec (.of K[X])).presheaf.map_comp, CommRingCat.comp_apply]
      exact hX_unit_bo.map _
    have hiso₁ : IsIso (f₁.app (W ⊓ U₀)) := f₁.isIso_app (W ⊓ U₀) hle₁
    let ef₁ := asIso (f₁.app (W ⊓ U₀))
    have ha_inter : IsUnit (((projectiveLine K).presheaf.map (Opens.infLELeft W U₀).op).hom a) := by
      have hb := hX_unit_f₁.map ef₁.inv.hom.toMonoidHom
      have hid : ef₁.inv.hom (ef₁.hom.hom
          (((projectiveLine K).presheaf.map (Opens.infLELeft W U₀).op).hom a)) =
          ((projectiveLine K).presheaf.map (Opens.infLELeft W U₀).op).hom a := by
        change (ef₁.hom ≫ ef₁.inv).hom _ = _
        rw [ef₁.hom_inv_id]; rfl
      change IsUnit (ef₁.inv.hom (ef₁.hom.hom _)) at hb
      rwa [hid] at hb
    have hnat₀ := ConcreteCategory.congr_hom (f₀.c.naturality (Opens.infLELeft W U₀).op) a
    change (f₀.c.app (op (W ⊓ U₀))).hom
        (((projectiveLine K).presheaf.map (Opens.infLELeft W U₀).op).hom a) =
      ((Spec (.of K[X])).presheaf.map ((Opens.map f₀.base).map (Opens.infLELeft W U₀)).op).hom
        ((f₀.c.app (op W)).hom a) at hnat₀
    have hu_inter : IsUnit (((Spec (.of K[X])).presheaf.map
        ((Opens.map f₀.base).map (Opens.infLELeft W U₀)).op).hom ((f₀.c.app (op W)).hom a)) := by
      rw [← hnat₀]
      exact ha_inter.map (f₀.c.app (op (W ⊓ U₀))).hom.toMonoidHom
    let jIso : (op (f₀ ⁻¹ᵁ W) : (Spec (.of K[X])).Opensᵒᵖ) ≅ op (f₀ ⁻¹ᵁ (W ⊓ U₀)) :=
      (eqToIso hU₀.symm).op
    let ei := (Spec (.of K[X])).presheaf.mapIso jIso
    have heq_m : ((Opens.map f₀.base).map (Opens.infLELeft W U₀)).op = jIso.hom :=
      Subsingleton.elim _ _
    rw [heq_m] at hu_inter
    have hback := hu_inter.map ei.inv.hom.toMonoidHom
    have hid₀ : ei.inv.hom (ei.hom.hom ((f₀.c.app (op W)).hom a)) = (f₀.c.app (op W)).hom a := by
      change (ei.hom ≫ ei.inv).hom _ = _
      rw [ei.hom_inv_id]; rfl
    change IsUnit (ei.inv.hom (ei.hom.hom ((f₀.c.app (op W)).hom a))) at hback
    rwa [hid₀] at hback
  refine ⟨W, hxW, ⟨a, ha_inv⟩, fun hu ↦ ?_⟩
  let hxfq : f₁ q₀ ∈ W := ⟨q₀, rfl⟩
  have hgen : ∀ (p : projectiveLine K) (_ : f₁ q₀ = p) (hxp : p ∈ W),
      IsUnit ((projectiveLine K).presheaf.germ W p hxp a) →
      IsUnit ((projectiveLine K).presheaf.germ W (f₁ q₀) hxfq a) := by
    rintro _ rfl _ h; exact h
  have hu_fq : IsUnit ((projectiveLine K).presheaf.germ W (f₁ q₀) hxfq a) :=
    hgen (projectiveLine.infinity K) hinf hxW hu
  have hu' : IsUnit ((f₁.stalkMap q₀).hom
      ((projectiveLine K).presheaf.germ W (f₁ q₀) hxfq a)) :=
    hu_fq.map (f₁.stalkMap q₀).hom.toMonoidHom
  rw [Scheme.Hom.germ_stalkMap_apply f₁ W q₀ hxfq a] at hu'
  let hxq₀ : q₀ ∈ f₁ ⁻¹ᵁ W := hxfq
  change IsUnit ((Spec (.of K[X])).presheaf.germ (f₁ ⁻¹ᵁ W) q₀ hxq₀ ((f₁.app W).hom a)) at hu'
  rw [ha_top, (Spec (.of K[X])).presheaf.germ_res_apply (eqToHom heqW) q₀ hxq₀] at hu'
  have hu_k : IsUnit ((ev0.stalkMap default).hom
      ((Spec (.of K[X])).presheaf.germ ⊤ (ev0 default) (Opens.mem_top _)
        ((Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X))) :=
    hu'.map (ev0.stalkMap default).hom.toMonoidHom
  rw [Scheme.Hom.germ_stalkMap_apply ev0 ⊤ default (Opens.mem_top _)] at hu_k
  have hev_X : (ev0.appTop).hom ((Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X) = 0 := by
    apply (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective
    rw [map_zero]
    change ((ev0.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom)
        ((Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X) = 0
    have h2 : ((Scheme.ΓSpecIso (.of K[X])).inv ≫ ev0.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
        Polynomial.X = Polynomial.evalRingHom (0 : K) Polynomial.X := by
      simp [ev0]
    simpa using h2
  change IsUnit ((Spec (.of K)).presheaf.germ ⊤ default (Opens.mem_top _)
      ((ev0.appTop).hom ((Scheme.ΓSpecIso (.of K[X])).inv.hom Polynomial.X))) at hu_k
  rw [hev_X, map_zero] at hu_k
  have : Nontrivial ((Spec (.of K)).presheaf.stalk default) := inferInstance
  exact not_isUnit_zero hu_k

/-- Over any field `K`, the stalk boundary `∂(□̅_K)` of the compactified projective line is
`{projectiveLine.infinity K}`. -/
@[simp] theorem boundary_boxInterval (K : Type u) [Field K] :
    (boxInterval K).boundary = {projectiveLine.infinity K} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (infinity_mem_boundary_boxInterval K))
  exact (boundary_divisorial_subset_compl_range (projectiveLine.polynomialChartι K 0)).trans
    (projectiveLine.compl_range_polynomialChartι K).le

/-- Over any field `K`, the sheaf boundary of `□̅_K` equals `{projectiveLine.infinity K}`. -/
@[simp] theorem sheafBoundary_boxInterval (K : Type u) [Field K] :
    (boxInterval K).sheafBoundary = {projectiveLine.infinity K} := by
  refine Set.Subset.antisymm ?_
    ((Set.singleton_subset_iff.mpr (infinity_mem_boundary_boxInterval K)).trans
      (boundary_subset_sheafBoundary (boxInterval K)))
  exact (sheafBoundary_divisorial_subset_compl_range (projectiveLine.polynomialChartι K 0)).trans
    (projectiveLine.compl_range_polynomialChartι K).le

/-- Over any field `K`, `(boxInterval K).boundary` is closed and nonempty. -/
theorem isClosed_boundary_boxInterval (K : Type u) [Field K] :
    IsClosed (boxInterval K).boundary := by
  rw [boundary_boxInterval K, ← sheafBoundary_boxInterval K]
  exact isClosed_sheafBoundary (boxInterval K)

theorem nonempty_boundary_boxInterval (K : Type u) [Field K] :
    (boxInterval K).boundary.Nonempty := by
  rw [boundary_boxInterval]
  exact Set.singleton_nonempty _

/-- Over any field `K`, the forgetful morphism `toTrivial (boxInterval K) : □̅_K ⟶ (ℙ¹_K, ∅)` is
not strict. -/
theorem not_isStrict_boxInterval_toTrivial (K : Type u) [Field K] :
    ¬ (toTrivial (boxInterval K)).IsStrict := by
  intro hstrict
  let T := trivial (projectiveLine K)
  obtain ⟨h, ⟨hhα, _⟩, _⟩ := hstrict T.logStructure (𝟙 T.monoidPresheaf)
    (NatTrans.ext (funext fun U ↦ CommMonCat.hom_ext (MonoidHom.ext fun
      (s : ((projectiveLine K).structureMonoidPresheaf.obj U)ˣ) ↦
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (Scheme.structureMonoidMap_id (projectiveLine K)) U) s.1).symm)))
  have htriv : (boxInterval K).logStructure.IsTrivialOn ⊤ := by
    intro W _ s
    have hunit : IsUnit (((boxInterval K).logStructure.hom.app (op W)).hom s) := by
      rw [← ConcreteCategory.congr_hom (NatTrans.congr_app hhα (op W)) s]
      exact ((h.app (op W) s : ((projectiveLine K).structureMonoidPresheaf.obj (op W))ˣ)).isUnit
    exact hunit
  have hmem : projectiveLine.infinity K ∈ (boxInterval K).sheafBoundary := by
    rw [sheafBoundary_boxInterval]; rfl
  exact hmem ⟨⊤, Opens.mem_top _, htriv⟩

/-- Over any field `K`, `toTrivial (boxInterval K) : □̅_K ⟶ (ℙ¹_K, ∅)` is not an isomorphism. -/
theorem not_isIso_boxInterval_toTrivial (K : Type u) [Field K] :
    ¬ IsIso (toTrivial (boxInterval K)) :=
  fun _ ↦ not_isStrict_boxInterval_toTrivial K (Hom.IsStrict.of_isIso _)

/-- Over any field `K`, `boxIntervalAffineLift K : (𝔸¹_K, ∅) ⟶ □̅_K` is not an isomorphism. -/
theorem not_isIso_boxInterval_affineLift (K : Type u) [Field K] :
    ¬ IsIso (boxIntervalAffineLift K) := by
  intro hiso
  have hb : IsIso (projectiveLine.polynomialChartι K 0) := by
    rw [← boxIntervalAffineLift_baseHom K]
    exact inferInstanceAs (IsIso (forget.map (boxIntervalAffineLift K)))
  let e : Spec (.of K[X]) ≅ projectiveLine K := asIso (projectiveLine.polynomialChartι K 0)
  have hsurj : projectiveLine.infinity K ∈ Set.range (projectiveLine.polynomialChartι K 0) :=
    ⟨e.inv (projectiveLine.infinity K),
      congrFun (congrArg (fun k : projectiveLine K ⟶ projectiveLine K ↦ ⇑k.base) e.inv_hom_id)
        (projectiveLine.infinity K)⟩
  exact projectiveLine.infinity_notMem_range_polynomialChartι K hsurj

end LogScheme

end AlgebraicGeometry

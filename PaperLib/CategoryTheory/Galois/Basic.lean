module

public import Mathlib.CategoryTheory.Galois.Examples
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.OpenSubgroup

import Mathlib.CategoryTheory.Galois.Full
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.CategoryTheory.Galois.FiberFunctorIso
import TauCeti.CategoryTheory.Galois.Transport

/-!
# Foundational API for Galois Categories, Intrinsic Degree, and Split-Trivial Objects

This module develops foundational categorical, arithmetic, and group-theoretic infrastructure for
Grothendieck pre-Galois and Galois categories (`CategoryTheory.PreGaloisCategory`,
`CategoryTheory.GaloisCategory`), building directly on Mathlib's Galois-category library and
`TauCeti.CategoryTheory.Galois.{Connected,FiberFunctorIso,Transport}`:

1. **Fiber reflection dictionary, balancedness, strict initiality, and `(G3)` factorizations**:
   epimorphism reflection, set-theoretic fiber criteria for `Mono`/`Epi`/`IsIso`, natural-iso
   transport `FiberFunctor.of_iso`, `Balanced C`, strict initiality, `StrongEpiCategory C`, and
   `HasStrongEpiMonoFactorisations C` (recovering Lenstra's full axiom `(G3)`).
2. **Topological fundamental group, open stabilizers, intrinsic degree, and split-triviality**:
   `toAutContinuousMulEquiv : G ≃ₜ* Aut F`, open point stabilizers `openStabilizer : OpenSubgroup G`
   with conjugation, fiber-independent `GaloisCategory.degree`, and `IsSplitTrivial`.
3. **Degree arithmetic, fiber equicardinality, divisibility, and stabilizer index**:
   `card_fiber_eq_degree`, terminal/initial characterizations, finite (co)product formulas,
   equicardinality of morphism fibers between connected objects, degree divisibility,
   degree-equality isomorphism criteria, and stabilizer index `index_openStabilizer_eq_degree`.
4. **Automorphism order, `IsGalois` transport, split-trivial characterization, and $S_3$
   witnesses**:
   `card_aut_dvd_degree`, `isGalois_iff_card_aut_eq_degree`, isomorphism and equivalence transport
   (`Functor.isGalois_obj_iff`), trivial-action characterization of split-trivial objects, and
   `[Nontrivial]` witnesses in `Action FintypeCat (Equiv.Perm (Fin 3))`.

## Main declarations

- `FiberFunctor.mono_iff_injective`, `FiberFunctor.epi_iff_surjective`,
  `FiberFunctor.isIso_iff_bijective`, `FiberFunctor.of_iso`
- `GaloisCategory.instBalanced`, `GaloisCategory.isIso_of_isInitial`,
  `GaloisCategory.strongEpi_of_epi`, `GaloisCategory.instHasStrongEpiMonoFactorisations`
- `PreGaloisCategory.toAutContinuousMulEquiv`, `PreGaloisCategory.openStabilizer`,
  `GaloisCategory.degree`, `PreGaloisCategory.IsSplitTrivial`
- `GaloisCategory.card_fiber_eq_degree`, `GaloisCategory.card_fiber_preimage_mul_degree`,
  `GaloisCategory.degree_dvd_of_hom`, `GaloisCategory.isIso_iff_degree_eq_of_isConnected`,
  `PreGaloisCategory.index_openStabilizer_eq_degree`
- `PreGaloisCategory.card_aut_dvd_degree`, `PreGaloisCategory.isGalois_iff_card_aut_eq_degree`,
  `Functor.isGalois_obj_iff`, `PreGaloisCategory.isSplitTrivial_iff_forall_smul_eq`,
  `PreGaloisCategory.isSplitTrivial_iff_isTerminal`, `GaloisCategory.stdPermThreeAction`,
  `GaloisCategory.card_aut_stdPermThreeAction`,
  `GaloisCategory.regPermThreeAction`, `GaloisCategory.trivTwoPermThreeAction`
-/

@[expose] public section

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory

open Limits CategoryTheory.Functor PreGaloisCategory

/-! ### 1. Fiber Reflection Dictionary, Balancedness, Strict Initiality, and Factorizations -/

namespace PreGaloisCategory.FiberFunctor
section PreGalois

variable {C : Type u₁} [Category.{u₂} C] [PreGaloisCategory C]

/-- A fiber functor is faithful, hence reflects epimorphisms. -/
instance instReflectsEpimorphisms (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] :
    F.ReflectsEpimorphisms := Functor.reflectsEpimorphisms_of_faithful F

/-- A morphism is monic iff its induced map on fibers is injective. -/
@[grind =_]
theorem mono_iff_injective (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] {X Y : C} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective (F.map f) :=
  ⟨fun _ ↦ ConcreteCategory.injective_of_mono_of_preservesPullback (F.map f),
   fun hf ↦ F.mono_of_mono_map (ConcreteCategory.mono_of_injective (F.map f) hf)⟩

/-- A morphism's fiber map is injective iff the morphism is monic. -/
@[simp, grind =]
theorem injective_map_iff_mono (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] {X Y : C} (f : X ⟶ Y) :
    Function.Injective (F.map f) ↔ Mono f :=
  (mono_iff_injective F f).symm

/-- A morphism is epic iff its induced map on fibers is surjective. -/
@[grind =_]
theorem epi_iff_surjective (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] {X Y : C} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective (F.map f) :=
  ⟨fun _ ↦ surjective_on_fiber_of_epi F f,
   fun hf ↦ F.epi_of_epi_map (ConcreteCategory.epi_of_surjective (F.map f) hf)⟩

/-- A morphism's fiber map is surjective iff the morphism is epic. -/
@[simp, grind =]
theorem surjective_map_iff_epi (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] {X Y : C} (f : X ⟶ Y) :
    Function.Surjective (F.map f) ↔ Epi f :=
  (epi_iff_surjective F f).symm

/-- A morphism is an isomorphism iff its induced map on fibers is bijective. -/
@[grind =_]
theorem isIso_iff_bijective (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] {X Y : C} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective (F.map f) := by
  rw [← isIso_iff_of_reflects_iso f F, ConcreteCategory.isIso_iff_bijective]

/-- A morphism's fiber map is bijective iff the morphism is an isomorphism. -/
@[simp, grind =]
theorem bijective_map_iff_isIso (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] {X Y : C} (f : X ⟶ Y) :
    Function.Bijective (F.map f) ↔ IsIso f :=
  (isIso_iff_bijective F f).symm

/-- Transport of the `FiberFunctor` axioms `(G4)`–`(G6)` along a natural isomorphism `F ≅ G`. -/
theorem of_iso {F G : C ⥤ FintypeCat.{w}} [FiberFunctor F] (e : F ≅ G) : FiberFunctor G where
  preservesTerminalObjects := preservesLimitsOfShape_of_natIso e
  preservesPullbacks := preservesLimitsOfShape_of_natIso e
  preservesFiniteCoproducts := ⟨fun _ ↦ preservesColimitsOfShape_of_natIso e⟩
  preservesEpis := Functor.PreservesEpimorphisms.of_iso e
  preservesQuotientsByFiniteGroups _ := preservesColimitsOfShape_of_natIso e
  reflectsIsos := reflectsIsomorphisms_of_iso e

end PreGalois
end PreGaloisCategory.FiberFunctor

namespace GaloisCategory
section BalancedAndImages

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- Every Galois category is balanced: every monic epimorphism is an isomorphism. -/
instance instBalanced : Balanced C where
  isIso_of_mono_of_epi f _ _ := by
    let F := CategoryTheory.GaloisCategory.getFiberFunctor C
    rw [FiberFunctor.isIso_iff_bijective F f]
    exact ⟨(FiberFunctor.mono_iff_injective F f).mp inferInstance,
      (FiberFunctor.epi_iff_surjective F f).mp inferInstance⟩

/-- Initial objects in a Galois category are strict: any morphism to one is an isomorphism. -/
theorem isIso_of_isInitial {X I : C} (hI : IsInitial I) (f : X ⟶ I) : IsIso f := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  have hEmpty : IsEmpty (F.obj I) := (initial_iff_fiber_empty F I).mp ⟨hI⟩
  rw [FiberFunctor.isIso_iff_bijective F f]
  exact ⟨fun x ↦ (hEmpty.false (F.map f x)).elim, fun y ↦ (hEmpty.false y).elim⟩

/-- Any object admitting a morphism to an initial object in a Galois category is itself initial. -/
noncomputable def isInitialOfHomIsInitial {X I : C} (hI : IsInitial I) (f : X ⟶ I) :
    IsInitial X := by
  have : IsIso f := isIso_of_isInitial hI f
  exact hI.ofIso (asIso f).symm

/-- Existence of a morphism `X ⟶ I` into an initial object forces `X` to be initial. -/
theorem isInitial_of_hom_isInitial {X I : C} (hI : IsInitial I) (f : X ⟶ I) :
    Nonempty (IsInitial X) :=
  ⟨isInitialOfHomIsInitial hI f⟩

/-- Every Galois category has strict initial objects. -/
instance instHasStrictInitialObjects : HasStrictInitialObjects C := ⟨fun f hI ↦
  isIso_of_isInitial hI f⟩

/-- Every epimorphism in a Galois category is a strong epimorphism. -/
theorem strongEpi_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : StrongEpi f :=
  StrongEpi.mk' fun A B z _ u v sq ↦ by
    let p₁ : pullback z v ⟶ A := pullback.fst z v
    let p₂ : pullback z v ⟶ Y := pullback.snd z v
    let l : X ⟶ pullback z v := pullback.lift u f sq.w
    have : Mono p₂ := pullback.snd_of_mono
    have : Epi p₂ := epi_of_epi_fac (pullback.lift_snd u f sq.w)
    have : IsIso p₂ := isIso_of_mono_of_epi p₂
    refine CommSq.HasLift.mk' ⟨inv p₂ ≫ p₁, ?_, by simp [p₁, p₂, pullback.condition]⟩
    have hl : f ≫ inv p₂ = l := by rw [IsIso.comp_inv_eq]; exact (pullback.lift_snd u f sq.w).symm
    rw [← Category.assoc, hl, pullback.lift_fst]

/-- Every Galois category is a `StrongEpiCategory`. -/
instance instStrongEpiCategory : StrongEpiCategory C := ⟨fun f _ ↦
  GaloisCategory.strongEpi_of_epi f⟩

/-- Every Galois category admits strong epi–mono factorizations, recovering Lenstra's `(G3)`. -/
instance instHasStrongEpiMonoFactorisations : HasStrongEpiMonoFactorisations C where
  has_fac {X Y} f := by
    let F := CategoryTheory.GaloisCategory.getFiberFunctor C
    let H := functorToAction F
    let S : Set (F.obj Y) := Set.range (F.map f)
    have : Fintype S := Fintype.ofFinite S
    let mulActFintype : MulAction (Aut F) (FintypeCat.of S) :=
      { smul σ y := ⟨σ • y.val, by
          rcases y with ⟨_, x, rfl⟩
          exact ⟨σ • x, (mulAction_naturality F σ f x).symm⟩⟩
        one_smul y := Subtype.ext (one_smul (Aut F) y.val)
        mul_smul σ τ y := Subtype.ext (mul_smul σ τ y.val) }
    let I_act : Action FintypeCat.{u₂} (Aut F) := Action.FintypeCat.ofMulAction (Aut F) ↧S
    let m_act : I_act ⟶ H.obj Y := { hom := FintypeCat.homMk Subtype.val, comm _ := rfl }
    have hm_act : Mono m_act := ConcreteCategory.mono_of_injective _ Subtype.val_injective
    let e_act : H.obj X ⟶ I_act :=
      { hom := FintypeCat.homMk (fun x ↦ ⟨F.map f x, x, rfl⟩)
        comm σ := by ext x; exact Subtype.ext (mulAction_naturality F σ f x).symm }
    obtain ⟨Z, m, u, hm, hum⟩ := exists_lift_of_mono F Y I_act m_act
    obtain ⟨e, he⟩ := H.map_surjective (e_act ≫ u.hom)
    have hfac : e ≫ m = f := H.map_injective (by
      rw [H.map_comp, he, Category.assoc, hum]; ext x; rfl)
    have he_epi : Epi e := by
      rw [FiberFunctor.epi_iff_surjective F e]
      have hsurj_e_act : Function.Surjective e_act.hom := fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩
      have hbij_u : Function.Bijective u.hom.hom :=
        ConcreteCategory.bijective_of_isIso u.hom.hom
      have hcomp : F.map e = e_act.hom ≫ u.hom.hom := by change (H.map e).hom = _; rw [he]; rfl
      rw [hcomp]
      exact hbij_u.surjective.comp hsurj_e_act
    have : StrongEpi e := GaloisCategory.strongEpi_of_epi e
    exact ⟨{ I := Z, m := m, e := e, fac := hfac }⟩

end BalancedAndImages
end GaloisCategory

/-! ### 2. Topological Fundamental Group, Open Stabilizers, Degree, and Split-Triviality -/

namespace PreGaloisCategory
section FundamentalGroup

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
  (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] (G : Type*) [Group G] [∀ X, MulAction G (F.obj X)]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFundamentalGroup F G]

/-- Canonical topological group isomorphism `G ≃ₜ* Aut F` for a fundamental group `G` of `F`. -/
noncomputable def toAutContinuousMulEquiv : G ≃ₜ* Aut F where
  __ := toAutMulEquiv F G
  continuous_toFun := (toAutHomeo F G).continuous
  continuous_invFun := (toAutHomeo F G).continuous_symm

/-- Evaluating `toAutContinuousMulEquiv F G` at `g` gives `toAut F G g`. -/
@[simp, grind =]
theorem toAutContinuousMulEquiv_apply (g : G) : toAutContinuousMulEquiv F G g = toAut F G g := rfl

/-- The underlying multiplicative equivalence of `toAutContinuousMulEquiv F G` is
`toAutMulEquiv F G`. -/
theorem toAutContinuousMulEquiv_toMulEquiv :
    (toAutContinuousMulEquiv F G).toMulEquiv = toAutMulEquiv F G := rfl

/-- Coercing `toAutContinuousMulEquiv F G` to `G ≃* Aut F` yields `toAutMulEquiv F G`. -/
@[simp, grind =]
theorem coe_toAutContinuousMulEquiv_toMulEquiv :
    ((toAutContinuousMulEquiv F G : G ≃* Aut F)) = toAutMulEquiv F G := rfl

/-- The underlying homeomorphism of `toAutContinuousMulEquiv F G` is `toAutHomeo F G`. -/
@[simp]
theorem toAutContinuousMulEquiv_toHomeomorph :
    (toAutContinuousMulEquiv F G).toHomeomorph = toAutHomeo F G := rfl

/-- Applying `toAut F G` to `(toAutContinuousMulEquiv F G).symm σ` recovers the fiber action of
`σ`. -/
theorem toAutContinuousMulEquiv_symm_hom_app_apply (σ : Aut F) {X : C} (x : F.obj X) :
    (toAut F G ((toAutContinuousMulEquiv F G).symm σ)).asIso.hom.app X x = σ.asIso.hom.app X x := by
  have h : toAut F G ((toAutContinuousMulEquiv F G).symm σ) = σ :=
    (toAutContinuousMulEquiv F G).apply_symm_apply σ
  rw [h]

/-- The `G`-action of `(toAutContinuousMulEquiv F G).symm σ` on `x : F.obj X` agrees with
`σ.asIso.hom.app X x`. -/
@[simp, grind =]
theorem toAutContinuousMulEquiv_symm_smul (σ : Aut F) {X : C} (x : F.obj X) :
    ((toAutContinuousMulEquiv F G).symm σ) • x = σ.asIso.hom.app X x := by
  rw [← toAut_hom_app_apply, toAutContinuousMulEquiv_symm_hom_app_apply]

end FundamentalGroup
section OpenStabilizer

variable {C : Type u₁} [Category.{u₂} C] (F : C ⥤ FintypeCat.{w}) (G : Type*) [Group G]
  [TopologicalSpace G] [∀ X, MulAction G (F.obj X)] [∀ X, ContinuousSMul G (F.obj X)]

/-- Open stabilizer subgroup `Stab_G(x) ≤ G` of a fiber point `x : F.obj X`. -/
def openStabilizer (X : C) (x : F.obj X) : OpenSubgroup G :=
  ⟨MulAction.stabilizer G x, stabilizer_isOpen G x⟩

/-- Defining equation for `openStabilizer F G X x`. -/
theorem openStabilizer_def (X : C) (x : F.obj X) :
    openStabilizer F G X x = ⟨MulAction.stabilizer G x, stabilizer_isOpen G x⟩ := rfl

/-- The underlying subgroup of `openStabilizer F G X x` is `MulAction.stabilizer G x`. -/
@[simp]
theorem openStabilizer_toSubgroup (X : C) (x : F.obj X) :
    (openStabilizer F G X x).toSubgroup = MulAction.stabilizer G x := rfl

/-- Membership characterization for `openStabilizer F G X x`. -/
@[simp, grind =]
theorem mem_openStabilizer_iff (X : C) (x : F.obj X) {g : G} :
    g ∈ openStabilizer F G X x ↔ g • x = x := Iff.rfl

/-- Translating `x : F.obj X` by `g : G` conjugates `openStabilizer F G X x` by `MulAut.conj g`. -/
theorem openStabilizer_smul (X : C) (g : G) (x : F.obj X) :
    (openStabilizer F G X (g • x)).toSubgroup =
      (openStabilizer F G X x).toSubgroup.map (MulAut.conj g).toMonoidHom :=
  MulAction.stabilizer_smul_eq_stabilizer_map_conj g x

end OpenStabilizer
section SplitTrivialDef

variable {C : Type u₁} [Category.{u₂} C] [PreGaloisCategory C]

/-- `X` is *split-trivial* if it is isomorphic to a finite coproduct of copies of `⊤_ C`. -/
def IsSplitTrivial (X : C) : Prop :=
  ∃ (ι : Type) (_ : Finite ι), Nonempty ((∐ fun _ : ι ↦ ⊤_ C) ≅ X)

/-- Defining equivalence for `PreGaloisCategory.IsSplitTrivial`. -/
@[grind =]
theorem isSplitTrivial_iff (X : C) :
    IsSplitTrivial X ↔ ∃ (ι : Type) (_ : Finite ι), Nonempty ((∐ fun _ : ι ↦ ⊤_ C) ≅ X) := Iff.rfl

end SplitTrivialDef
end PreGaloisCategory

namespace GaloisCategory
section DegreeDef

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- Intrinsic fiber-independent degree `Nat.card ((getFiberFunctor C).obj X)` of `X : C`. -/
noncomputable def degree (X : C) : ℕ :=
  Nat.card ((CategoryTheory.GaloisCategory.getFiberFunctor C).obj X)

/-- Defining equation for `GaloisCategory.degree`. -/
theorem degree_def (X : C) :
    degree X = Nat.card ((CategoryTheory.GaloisCategory.getFiberFunctor C).obj X) := rfl

end DegreeDef
end GaloisCategory

/-! ### 3. Degree Arithmetic, Terminal Connectedness, Fiber Equicardinality, and Divisibility -/

namespace PreGaloisCategory
section TerminalConnectedAndGalois

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- Every terminal object in a Galois category is connected. -/
theorem isConnected_of_isTerminal {X : C} (hX : IsTerminal X) : IsConnected X := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  let hU : Unique (F.obj X) :=
    Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj (F ⋙ FintypeCat.incl) X hX)
  refine ⟨not_initial_of_inhabited F hU.default, fun Y i _ hni ↦ ?_⟩
  obtain ⟨y⟩ := (not_initial_iff_fiber_nonempty F Y).mp hni
  rw [FiberFunctor.isIso_iff_bijective F i]
  exact ⟨(FiberFunctor.mono_iff_injective F i).mp inferInstance,
    fun _ ↦ ⟨y, Subsingleton.elim _ _⟩⟩

/-- The chosen terminal object `⊤_ C` of a Galois category is connected. -/
instance instIsConnectedTop : IsConnected (⊤_ C) := isConnected_of_isTerminal terminalIsTerminal

/-- Every terminal object in a Galois category is a Galois object. -/
theorem isGalois_of_isTerminal {X : C} (hX : IsTerminal X) : IsGalois X := by
  have : IsConnected X := isConnected_of_isTerminal hX
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  let hU : Unique (F.obj X) :=
    Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj (F ⋙ FintypeCat.incl) X hX)
  rw [isGalois_iff_pretransitive F X]
  exact ⟨fun x y ↦ ⟨1, by simp [Subsingleton.elim x y]⟩⟩

/-- The chosen terminal object `⊤_ C` of a Galois category is a Galois object. -/
instance instIsGaloisTop : IsGalois (⊤_ C) := isGalois_of_isTerminal terminalIsTerminal

end TerminalConnectedAndGalois
end PreGaloisCategory

namespace GaloisCategory
section DegreeArithmetic

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- Every fiber functor `F` computes the intrinsic degree `Nat.card (F.obj X) = degree X`. -/
@[simp, grind =]
theorem card_fiber_eq_degree (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] (X : C) :
    Nat.card (F.obj X) = degree X := by
  let F' : C ⥤ FintypeCat.{u₂} := F ⋙ FintypeCat.uSwitch.{w, u₂}
  obtain ⟨e⟩ := FiberFunctor.nonempty_iso F' (CategoryTheory.GaloisCategory.getFiberFunctor C)
  exact (Nat.card_congr (F.obj X).uSwitchEquiv.symm).trans
    (Nat.card_congr (FintypeCat.equivEquivIso.symm (e.app X)))

/-- Isomorphic objects of a Galois category have equal degree. -/
theorem degree_congr {X Y : C} (e : X ≅ Y) : degree X = degree Y :=
  card_fiber_eq_of_iso _ e

/-- An object in a Galois category has degree `0` if and only if it is initial. -/
theorem degree_eq_zero_iff (X : C) : degree X = 0 ↔ Nonempty (IsInitial X) := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  rw [initial_iff_fiber_empty F X, ← Finite.card_eq_zero_iff, degree_def]

/-- An object in a Galois category has positive degree if and only if it is not initial. -/
theorem degree_pos_iff (X : C) : 0 < degree X ↔ (IsInitial X → False) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, degree_eq_zero_iff, not_nonempty_iff]
  exact ⟨fun h hI ↦ h.false hI, fun h ↦ ⟨h⟩⟩

/-- Every connected object in a Galois category has positive degree. -/
theorem degree_pos_of_isConnected (X : C) [PreGaloisCategory.IsConnected X] : 0 < degree X :=
  (degree_pos_iff X).mpr IsConnected.notInitial

/-- An object in a Galois category has degree `1` if and only if it is terminal. -/
theorem degree_eq_one_iff_isTerminal (X : C) : degree X = 1 ↔ Nonempty (IsTerminal X) := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  have hEquiv : IsTerminal X ≃ Unique (F.obj X) :=
    (IsTerminal.isTerminalIffObj (F ⋙ FintypeCat.incl) X).trans
      (Types.isTerminalEquivUnique ((F ⋙ FintypeCat.incl).obj X))
  rw [Equiv.nonempty_congr hEquiv, degree_def, Nat.card_eq_one_iff_unique]
  exact ⟨fun ⟨hS, ⟨x⟩⟩ ↦ ⟨{ default := x, uniq := fun y ↦ hS.elim y x }⟩,
    fun ⟨hU⟩ ↦ ⟨inferInstance, ⟨hU.default⟩⟩⟩

/-- The terminal object `⊤_ C` has degree `1`. -/
@[simp, grind =]
theorem degree_top : degree (⊤_ C) = 1 :=
  (degree_eq_one_iff_isTerminal _).mpr ⟨terminalIsTerminal⟩

/-- Degree is additive on binary coproducts. -/
@[simp, grind =]
theorem degree_coprod (X Y : C) : degree (X ⨿ Y) = degree X + degree Y :=
  card_fiber_coprod_eq_sum (CategoryTheory.GaloisCategory.getFiberFunctor C) X Y

/-- Degree is multiplicative on binary products. -/
@[simp, grind =]
theorem degree_prod (X Y : C) : degree (X ⨯ Y) = degree X * degree Y := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  rw [degree_def, degree_def, degree_def, Nat.card_congr (fiberBinaryProductEquiv F X Y),
    Nat.card_prod]

/-- Degree of a finite indexed coproduct equals the sum of the degrees of its summands. -/
theorem degree_sigma {ι : Type*} [Fintype ι] (X : ι → C) :
    degree (∐ X) = ∑ i, degree (X i) := by
  let F' : C ⥤ FintypeCat.{0} :=
    CategoryTheory.GaloisCategory.getFiberFunctor C ⋙ FintypeCat.uSwitch.{u₂, 0}
  have h1 (Y : C) : degree Y = Nat.card (F'.obj Y) := (card_fiber_eq_degree F' Y).symm
  rw [h1]
  let e0 : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let X' : Fin (Fintype.card ι) → C := fun j ↦ X (e0.symm j)
  let isoSigma : ∐ X ≅ ∐ X' := (Sigma.whiskerEquiv e0.symm (fun _ ↦ Iso.refl _)).symm
  rw [card_fiber_eq_of_iso F' isoSigma]
  let is : (F' ⋙ FintypeCat.incl).obj (∐ X') ≅ Σ j, (F'.obj (X' j)).obj :=
    PreservesCoproduct.iso (F' ⋙ FintypeCat.incl) X' ≪≫
      Types.coproductIso (fun j ↦ (F'.obj (X' j)).obj)
  have h3 : Nat.card (F'.obj (∐ X')) = Nat.card (Σ j, F'.obj (X' j)) :=
    Nat.card_congr is.toEquiv
  rw [h3, Nat.card_sigma, Equiv.sum_comp e0.symm (fun i ↦ Nat.card (F'.obj (X i)))]
  exact Finset.sum_congr rfl fun i _ ↦ (h1 (X i)).symm

/-- Degree of a finite indexed product equals the product of the degrees of its factors. -/
theorem degree_pi {ι : Type*} [Fintype ι] (X : ι → C) :
    degree (∏ᶜ X) = ∏ i, degree (X i) := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  let e1 : F.obj (∏ᶜ X) ≅ ∏ᶜ fun i ↦ F.obj (X i) := PreservesProduct.iso F X
  let e2 : (∏ᶜ fun i ↦ F.obj (X i) : FintypeCat.{u₂}) ≃ ∀ i, F.obj (X i) :=
    Limits.FintypeCat.productEquiv fun i ↦ F.obj (X i)
  rw [degree_def, Nat.card_congr ((FintypeCat.equivEquivIso.symm e1).trans e2), Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (degree_def (X i)).symm

/-- All point preimages of a morphism `f : A ⟶ B` into a connected object `B` are equicardinal. -/
theorem card_fiber_preimage_eq (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] {A B : C}
    [PreGaloisCategory.IsConnected B] (f : A ⟶ B) (b₁ b₂ : F.obj B) :
    Nat.card {a : F.obj A // F.map f a = b₁} = Nat.card {a : F.obj A // F.map f a = b₂} := by
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Aut F) b₁ b₂
  refine Nat.card_congr
    { toFun := fun ⟨a, ha⟩ ↦ ⟨σ • a, by rw [← mulAction_naturality, ha, hσ]⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨σ⁻¹ • a, by rw [← mulAction_naturality, ha, ← hσ, inv_smul_smul]⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (inv_smul_smul σ a)
      right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (smul_inv_smul σ a) }

/-- Sheet count over `b : F.obj B` times `degree B` equals `degree A` when `B` is connected. -/
theorem card_fiber_preimage_mul_degree (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] {A B : C}
    [PreGaloisCategory.IsConnected B] (f : A ⟶ B) (b : F.obj B) :
    Nat.card {a : F.obj A // F.map f a = b} * degree B = degree A := by
  let hFB : Fintype (F.obj B) := Fintype.ofFinite (F.obj B)
  have hdegA : degree A = Nat.card (F.obj A) := (card_fiber_eq_degree F A).symm
  have hdegB : degree B = Fintype.card (F.obj B) := by
    rw [← card_fiber_eq_degree F B, Nat.card_eq_fintype_card]
  rw [hdegA, Nat.card_congr (Equiv.sigmaFiberEquiv (F.map f)).symm, Nat.card_sigma]
  have hconst (b' : F.obj B) :
      Nat.card {a : F.obj A // F.map f a = b'} = Nat.card {a : F.obj A // F.map f a = b} :=
    card_fiber_preimage_eq F f b' b
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, hdegB]

/-- For any morphism `f : A ⟶ B` into a connected object `B`, `degree B` divides `degree A`. -/
theorem degree_dvd_of_hom {A B : C} [PreGaloisCategory.IsConnected B] (f : A ⟶ B) :
    degree B ∣ degree A := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  obtain ⟨b⟩ := nonempty_fiber_of_isConnected F B
  exact ⟨Nat.card {a : F.obj A // F.map f a = b},
    (card_fiber_preimage_mul_degree F f b).symm.trans (mul_comm _ _)⟩

/-- A monomorphism is an isomorphism iff its source and target have equal degree. -/
theorem isIso_iff_degree_eq_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    IsIso f ↔ degree X = degree Y := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  exact ⟨fun _ ↦ degree_congr (asIso f), fun h ↦ isIso_of_mono_of_eq_card_fiber F f h⟩

/-- An epimorphism is an isomorphism iff its source and target have equal degree. -/
theorem isIso_iff_degree_eq_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] :
    IsIso f ↔ degree X = degree Y := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  refine ⟨fun _ ↦ degree_congr (asIso f), fun h ↦ ?_⟩
  let hFX : Fintype (F.obj X) := Fintype.ofFinite (F.obj X)
  let hFY : Fintype (F.obj Y) := Fintype.ofFinite (F.obj Y)
  have hcard : Fintype.card (F.obj X) = Fintype.card (F.obj Y) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_fiber_eq_degree F X,
      card_fiber_eq_degree F Y, h]
  rw [FiberFunctor.isIso_iff_bijective F f, Fintype.bijective_iff_surjective_and_card]
  exact ⟨(FiberFunctor.epi_iff_surjective F f).mp inferInstance, hcard⟩

/-- A morphism between connected objects is an isomorphism iff their degrees are equal. -/
theorem isIso_iff_degree_eq_of_isConnected {A B : C} [PreGaloisCategory.IsConnected A]
    [PreGaloisCategory.IsConnected B]
    (f : A ⟶ B) : IsIso f ↔ degree A = degree B := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  have : Epi f := epi_of_nonempty_of_isConnected F f
  exact isIso_iff_degree_eq_of_epi f

end DegreeArithmetic
end GaloisCategory

namespace PreGaloisCategory
section StabilizerIndex

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- Index of `openStabilizer F G X x` in a fundamental group `G` equals `degree X`. -/
theorem index_openStabilizer_eq_degree (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] (G : Type*)
    [Group G] [∀ X, MulAction G (F.obj X)] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [IsFundamentalGroup F G] (X : C) [IsConnected X] (x : F.obj X) :
    (openStabilizer F G X x).toSubgroup.index = GaloisCategory.degree X := by
  rw [openStabilizer_toSubgroup, MulAction.index_stabilizer_of_transitive G x,
    GaloisCategory.card_fiber_eq_degree F X]

end StabilizerIndex

/-! ### 4. Automorphism Order, `IsGalois` Transport, and Split-Trivial Characterization -/

section AutOrderAndIsGalois

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- For any connected object `A`, `Nat.card (Aut A)` divides `degree A`. -/
theorem card_aut_dvd_degree (A : C) [IsConnected A] :
    Nat.card (Aut A) ∣ GaloisCategory.degree A := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  let Ω := MulAction.orbitRel.Quotient (Aut A) (F.obj A)
  have hΩ_fin : Finite Ω := Quot.finite _
  let hΩ : Fintype Ω := Fintype.ofFinite Ω
  have heq : F.obj A ≃ Σ ω : Ω, MulAction.orbit (Aut A) ω.out :=
    MulAction.selfEquivSigmaOrbits (Aut A) (F.obj A)
  have horb (ω : Ω) : Nat.card (MulAction.orbit (Aut A) ω.out) = Nat.card (Aut A) := by
    refine (Nat.card_congr ?_).symm
    exact Equiv.ofBijective
      (fun σ : Aut A ↦ (⟨σ • ω.out, MulAction.mem_orbit _ σ⟩ : MulAction.orbit (Aut A) ω.out))
      ⟨fun _ _ h ↦ evaluation_aut_injective_of_isConnected F A ω.out (Subtype.ext_iff.mp h),
       fun ⟨_, σ, hσ⟩ ↦ ⟨σ, Subtype.ext hσ⟩⟩
  rw [GaloisCategory.degree_def, Nat.card_congr heq, Nat.card_sigma]
  simp_rw [horb]
  rw [Finset.sum_const, smul_eq_mul]
  exact dvd_mul_left _ _

/-- For a Galois object `A`, the order of `Aut A` equals `GaloisCategory.degree A`. -/
@[simp]
theorem card_aut_eq_degree_of_isGalois (A : C) [IsGalois A] :
    Nat.card (Aut A) = GaloisCategory.degree A := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected F A
  exact Nat.card_congr (evaluationEquivOfIsGalois F A a)

/-- A connected object `A` is Galois iff `Nat.card (Aut A) = degree A`. -/
theorem isGalois_iff_card_aut_eq_degree (A : C) [IsConnected A] :
    IsGalois A ↔ Nat.card (Aut A) = GaloisCategory.degree A := by
  refine ⟨fun _ ↦ card_aut_eq_degree_of_isGalois A, fun h ↦ ?_⟩
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  rw [isGalois_iff_pretransitive F A]
  refine ⟨fun x y ↦ ?_⟩
  let hfinAut : Fintype (Aut A) := Fintype.ofFinite (Aut A)
  let hfinFib : Fintype (F.obj A) := Fintype.ofFinite (F.obj A)
  have hcard : Fintype.card (Aut A) = Fintype.card (F.obj A) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      GaloisCategory.card_fiber_eq_degree F A, h]
  have hbij : Function.Bijective (fun σ : Aut A ↦ σ • x) :=
    (Fintype.bijective_iff_injective_and_card (fun σ : Aut A ↦ σ • x)).mpr
      ⟨evaluation_aut_injective_of_isConnected F A x, hcard⟩
  exact hbij.surjective y

/-- An object isomorphic to a Galois object is Galois. -/
theorem IsGalois.of_iso {A B : C} (e : A ≅ B) [IsGalois A] : IsGalois B := by
  have : IsConnected B := IsConnected.of_iso e
  rw [isGalois_iff_card_aut_eq_degree]
  have hAut : Nat.card (Aut A) = Nat.card (Aut B) := Nat.card_congr e.conjAut.toEquiv
  have hDeg : GaloisCategory.degree A = GaloisCategory.degree B := GaloisCategory.degree_congr e
  rw [← hAut, ← hDeg, card_aut_eq_degree_of_isGalois]

/-- Being a Galois object is invariant under isomorphism. -/
theorem isGalois_congr {A B : C} (e : A ≅ B) : IsGalois A ↔ IsGalois B :=
  ⟨fun _ ↦ IsGalois.of_iso e, fun _ ↦ IsGalois.of_iso e.symm⟩

end AutOrderAndIsGalois
end PreGaloisCategory

namespace Functor
section EquivalenceIsGalois

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
  {D : Type v₁} [Category.{v₂} D] [GaloisCategory D]

/-- An equivalence `K : C ⥤ D` of Galois categories preserves and reflects `IsGalois`. -/
@[simp]
theorem isGalois_obj_iff (K : C ⥤ D) [K.IsEquivalence] (A : C) :
    IsGalois (K.obj A) ↔ IsGalois A := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor D
  have : FiberFunctor (K ⋙ F) := TauCeti.fiberFunctor_comp_of_equivalence K.asEquivalence F
  have hAut : Nat.card (Aut (K.obj A)) = Nat.card (Aut A) :=
    Nat.card_congr
      ((Functor.FullyFaithful.ofFullyFaithful K).autMulEquivOfFullyFaithful A).symm.toEquiv
  have hDeg : GaloisCategory.degree (K.obj A) = GaloisCategory.degree A := by
    rw [← GaloisCategory.card_fiber_eq_degree F (K.obj A),
      ← GaloisCategory.card_fiber_eq_degree (K ⋙ F) A]
    rfl
  by_cases hConn : PreGaloisCategory.IsConnected A
  · have : PreGaloisCategory.IsConnected (K.obj A) := (K.isConnected_obj_iff A).mpr hConn
    rw [isGalois_iff_card_aut_eq_degree, isGalois_iff_card_aut_eq_degree, hAut, hDeg]
  · exact ⟨fun h ↦ False.elim (hConn ((K.isConnected_obj_iff A).mp h.toIsConnected)),
      fun h ↦ False.elim (hConn h.toIsConnected)⟩

end EquivalenceIsGalois
end Functor

namespace PreGaloisCategory
section SplitTrivialPreGalois

variable {C : Type u₁} [Category.{u₂} C] [PreGaloisCategory C]

/-- The terminal object `⊤_ C` of any pre-Galois category is split-trivial. -/
theorem isSplitTrivial_top : IsSplitTrivial (⊤_ C) :=
  ⟨Unit, inferInstance, ⟨colimit.isoColimitCocone
    ⟨Cofan.mk (⊤_ C) (fun _ : Unit ↦ 𝟙 (⊤_ C)),
     Cofan.IsColimit.mk _ (fun s ↦ s.inj ()) (fun _ _ ↦ Category.id_comp _)
       (fun _ m hm ↦ (Category.id_comp m).symm.trans (hm ()))⟩⟩⟩

/-- Split-triviality transports along isomorphisms. -/
theorem IsSplitTrivial.of_iso {X Y : C} (e : X ≅ Y) (h : IsSplitTrivial X) :
    IsSplitTrivial Y := by
  obtain ⟨ι, hfin, ⟨u⟩⟩ := h
  exact ⟨ι, hfin, ⟨u ≪≫ e⟩⟩

/-- Split-triviality is invariant under isomorphism. -/
theorem isSplitTrivial_congr {X Y : C} (e : X ≅ Y) : IsSplitTrivial X ↔ IsSplitTrivial Y :=
  ⟨IsSplitTrivial.of_iso e, IsSplitTrivial.of_iso e.symm⟩

/-- Binary coproducts of split-trivial objects are split-trivial. -/
theorem IsSplitTrivial.coprod {X Y : C} (hX : IsSplitTrivial X) (hY : IsSplitTrivial Y) :
    IsSplitTrivial (X ⨿ Y) := by
  obtain ⟨ι₁, hf₁, ⟨e₁⟩⟩ := hX
  obtain ⟨ι₂, hf₂, ⟨e₂⟩⟩ := hY
  let cSum : Cofan (fun _ : ι₁ ⊕ ι₂ ↦ ⊤_ C) :=
    Cofan.mk (X ⨿ Y) (fun k ↦ match k with
      | Sum.inl i => Sigma.ι (fun _ : ι₁ ↦ ⊤_ C) i ≫ e₁.hom ≫ coprod.inl
      | Sum.inr j => Sigma.ι (fun _ : ι₂ ↦ ⊤_ C) j ≫ e₂.hom ≫ coprod.inr)
  let hColim : IsColimit cSum :=
    Cofan.IsColimit.mk cSum
      (fun s ↦ coprod.desc
        (e₁.inv ≫ Sigma.desc (fun i ↦ s.inj (Sum.inl i)))
        (e₂.inv ≫ Sigma.desc (fun j ↦ s.inj (Sum.inr j))))
      (fun _ k ↦ by cases k <;> simp [cSum])
      (fun s m hm ↦ by
        apply coprod.hom_ext
        · rw [← cancel_epi e₁.hom]
          exact Sigma.hom_ext _ _ fun i ↦ by simpa [cSum] using hm (Sum.inl i)
        · rw [← cancel_epi e₂.hom]
          exact Sigma.hom_ext _ _ fun j ↦ by simpa [cSum] using hm (Sum.inr j))
  exact ⟨ι₁ ⊕ ι₂, inferInstance, ⟨colimit.isoColimitCocone ⟨cSum, hColim⟩⟩⟩

end SplitTrivialPreGalois
section SplitTrivialGalois

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

/-- `X` is split-trivial iff `Aut F` acts trivially on `F.obj X`. -/
theorem isSplitTrivial_iff_forall_aut_smul_eq (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (X : C) :
    IsSplitTrivial X ↔ ∀ (σ : Aut F) (x : F.obj X), σ • x = x := by
  let H := functorToAction F
  let hUnique : Unique (F.obj (⊤_ C)) :=
    Types.isTerminalEquivUnique _
      (IsTerminal.isTerminalObj (F ⋙ FintypeCat.incl) (⊤_ C) terminalIsTerminal)
  refine ⟨?_, ?_⟩
  · rintro ⟨ι, hfin, ⟨e⟩⟩ σ x
    have hF : Fintype ι := Fintype.ofFinite ι
    obtain ⟨⟨i⟩, y, hy⟩ := Limits.FintypeCat.jointly_surjective
      (Discrete.functor (fun _ : ι ↦ ⊤_ C) ⋙ F)
      (F.mapCocone (colimit.cocone (Discrete.functor (fun _ : ι ↦ ⊤_ C))))
      (isColimitOfPreserves F (colimit.isColimit _))
      (F.map e.inv x)
    let y' : F.obj (⊤_ C) := y
    have hy' : F.map (Sigma.ι (fun _ : ι ↦ ⊤_ C) i ≫ e.hom) y' = x := by
      rw [F.map_comp, FintypeCat.comp_apply, show F.map (Sigma.ι _ i) y' = F.map e.inv x from hy]
      exact FintypeCat.inv_hom_id_apply (F.mapIso e) x
    rw [← hy', mulAction_naturality, Subsingleton.elim (σ • y') y']
  · intro htriv
    let hFX : Fintype (F.obj X) := Fintype.ofFinite (F.obj X)
    let n := Fintype.card (F.obj X)
    let eqv : Fin n ≃ F.obj X := (Fintype.equivFin (F.obj X)).symm
    let Z : C := ∐ fun _ : Fin n ↦ ⊤_ C
    let ptHom (j : Fin n) : H.obj (⊤_ C) ⟶ H.obj X :=
      { hom := FintypeCat.homMk (fun _ ↦ eqv j)
        comm σ := by ext; exact (htriv σ (eqv j)).symm }
    let isoPres : H.obj Z ≅ ∐ fun _ : Fin n ↦ H.obj (⊤_ C) :=
      PreservesCoproduct.iso H (fun _ : Fin n ↦ ⊤_ C)
    obtain ⟨f, hf⟩ := H.map_surjective (isoPres.hom ≫ Sigma.desc ptHom)
    have hsurj : Function.Surjective (F.map f) := fun x ↦ by
      let j := eqv.symm x
      let t0 : F.obj (⊤_ C) := hUnique.default
      refine ⟨F.map (Sigma.ι (fun _ : Fin n ↦ ⊤_ C) j) t0, ?_⟩
      have hiso : H.map (Sigma.ι (fun _ : Fin n ↦ ⊤_ C) j) ≫ isoPres.hom =
          Sigma.ι (fun _ : Fin n ↦ H.obj (⊤_ C)) j := by
        rw [← Iso.eq_comp_inv]; exact (ι_comp_sigmaComparison H _ j).symm
      have hcomp : H.map (Sigma.ι (fun _ : Fin n ↦ ⊤_ C) j) ≫ H.map f = ptHom j := by
        rw [hf, ← Category.assoc, hiso, Sigma.ι_comp_desc]
      exact congr($(congrArg Action.Hom.hom hcomp) t0).trans (eqv.apply_symm_apply x)
    let hFZ : Fintype (F.obj Z) := Fintype.ofFinite (F.obj Z)
    have hcardZ : Fintype.card (F.obj Z) = Fintype.card (F.obj X) := by
      rw [← Nat.card_eq_fintype_card, GaloisCategory.card_fiber_eq_degree F Z,
        GaloisCategory.degree_sigma]
      simp [n]
    have hbij : Function.Bijective (F.map f) :=
      (Fintype.bijective_iff_surjective_and_card (F.map f)).mpr ⟨hsurj, hcardZ⟩
    have : IsIso f := (FiberFunctor.isIso_iff_bijective F f).mpr hbij
    exact ⟨Fin n, inferInstance, ⟨asIso f⟩⟩

/-- `X` is split-trivial iff a fundamental group `G` of `F` acts trivially on `F.obj X`. -/
theorem isSplitTrivial_iff_forall_smul_eq (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] (G : Type*)
    [Group G] [∀ Y, MulAction G (F.obj Y)] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [IsFundamentalGroup F G] (X : C) :
    IsSplitTrivial X ↔ ∀ (g : G) (x : F.obj X), g • x = x := by
  rw [isSplitTrivial_iff_forall_aut_smul_eq F X]
  refine ⟨fun h g x ↦ ?_, fun h σ x ↦ ?_⟩
  · simpa only [mulAction_def, toAut_hom_app_apply] using h (toAut F G g) x
  · obtain ⟨g, rfl⟩ := (toAut_bijective F G).surjective σ
    simpa only [mulAction_def, toAut_hom_app_apply] using h g x

/-- A connected object in a Galois category is split-trivial if and only if it is terminal. -/
theorem isSplitTrivial_iff_isTerminal (X : C) [IsConnected X] :
    IsSplitTrivial X ↔ Nonempty (IsTerminal X) := by
  refine ⟨?_, fun ⟨hT⟩ ↦ IsSplitTrivial.of_iso (IsTerminal.uniqueUpToIso terminalIsTerminal hT)
    isSplitTrivial_top⟩
  intro hsplit
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  rw [isSplitTrivial_iff_forall_aut_smul_eq F X] at hsplit
  let a₀ : F.obj X := (nonempty_fiber_of_isConnected F X).some
  have hUnique : Unique (F.obj X) := ⟨⟨a₀⟩, fun x ↦ by
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Aut F) a₀ x; exact hσ.symm.trans (hsplit σ a₀)⟩
  have hEquiv : IsTerminal X ≃ Unique (F.obj X) :=
    (IsTerminal.isTerminalIffObj (F ⋙ FintypeCat.incl) X).trans
      (Types.isTerminalEquivUnique ((F ⋙ FintypeCat.incl).obj X))
  exact ⟨hEquiv.symm hUnique⟩

end SplitTrivialGalois
end PreGaloisCategory

/-! ### 5. Domain-Authentic `[Nontrivial]` $S_3$ Witnesses -/

namespace GaloisCategory
section PermThreeWitnesses

/-- Standard degree-`3` object `Fin 3` in `Action FintypeCat (Equiv.Perm (Fin 3))`. -/
def stdPermThreeAction : Action FintypeCat.{0} (Equiv.Perm (Fin 3)) :=
  Action.FintypeCat.ofMulAction (Equiv.Perm (Fin 3)) (FintypeCat.of (Fin 3))

/-- Unfolding equation for `stdPermThreeAction`. -/
theorem stdPermThreeAction_def : stdPermThreeAction =
    Action.FintypeCat.ofMulAction (Equiv.Perm (Fin 3)) (FintypeCat.of (Fin 3)) := rfl

/-- The underlying finite set of `stdPermThreeAction` is `FintypeCat.of (Fin 3)`. -/
@[simp]
theorem stdPermThreeAction_V : stdPermThreeAction.V = FintypeCat.of (Fin 3) := rfl

private instance instIsPretransitivePermThreeFinThree :
    MulAction.IsPretransitive (Equiv.Perm (Fin 3)) (Fin 3) where
  exists_smul_eq i j := ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩

/-- `stdPermThreeAction` is a connected object of `Action FintypeCat (Equiv.Perm (Fin 3))`. -/
instance instIsConnectedStdPermThreeAction : PreGaloisCategory.IsConnected stdPermThreeAction :=
  FintypeCat.Action.isConnected_of_transitive (Equiv.Perm (Fin 3)) (FintypeCat.of (Fin 3))

/-- The underlying fiber of `stdPermThreeAction` is `[Nontrivial]`. -/
scoped instance instNontrivialStdPermThreeActionV : Nontrivial stdPermThreeAction.V :=
  inferInstanceAs (Nontrivial (Fin 3))

/-- `stdPermThreeAction` has intrinsic degree `3`. -/
@[simp] theorem degree_stdPermThreeAction : degree stdPermThreeAction = 3 :=
  (card_fiber_eq_degree (Action.forget FintypeCat _) _).symm.trans (Nat.card_fin 3)

/-- `stdPermThreeAction` is connected of degree `3` over $S_3$, but is not Galois. -/
theorem not_isGalois_stdPermThreeAction : ¬ IsGalois stdPermThreeAction := by
  intro hgal
  have htrans : MulAction.IsPretransitive (Aut stdPermThreeAction)
      ((Action.forget FintypeCat (Equiv.Perm (Fin 3))).obj stdPermThreeAction) :=
    isPretransitive_of_isGalois (Action.forget FintypeCat (Equiv.Perm (Fin 3))) stdPermThreeAction
  obtain ⟨φ, hφ⟩ := htrans.exists_smul_eq (0 : Fin 3) (1 : Fin 3)
  let f : Fin 3 → Fin 3 := φ.asIso.hom.hom
  have hcomm : f ((Equiv.swap (1 : Fin 3) 2) 0) = (Equiv.swap (1 : Fin 3) 2) (f 0) :=
    congr($(φ.asIso.hom.comm (Equiv.swap (1 : Fin 3) 2)) (0 : Fin 3))
  rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide, show f 0 = 1 from hφ] at hcomm
  exact absurd hcomm (by decide)

/-- The automorphism group of `stdPermThreeAction` over $S_3$ is trivial (`Nat.card = 1 < 3`). -/
theorem card_aut_stdPermThreeAction : Nat.card (Aut stdPermThreeAction) = 1 := by
  have hdvd : Nat.card (Aut stdPermThreeAction) ∣ 3 := by
    simpa only [degree_stdPermThreeAction] using card_aut_dvd_degree stdPermThreeAction
  have hne3 : Nat.card (Aut stdPermThreeAction) ≠ 3 := fun h3 ↦
    not_isGalois_stdPermThreeAction
      ((isGalois_iff_card_aut_eq_degree stdPermThreeAction).mpr
        (h3.trans degree_stdPermThreeAction.symm))
  exact (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hdvd).resolve_right hne3

/-- `stdPermThreeAction` is **not** split-trivial because it is connected of degree `3 ≠ 1`. -/
theorem not_isSplitTrivial_stdPermThreeAction : ¬ IsSplitTrivial stdPermThreeAction := by
  rw [isSplitTrivial_iff_isTerminal, ← degree_eq_one_iff_isTerminal, degree_stdPermThreeAction]
  decide

/-- Left regular degree-`6` object in `Action FintypeCat (Equiv.Perm (Fin 3))`. -/
def regPermThreeAction : Action FintypeCat.{0} (Equiv.Perm (Fin 3)) :=
  Action.FintypeCat.ofMulAction (Equiv.Perm (Fin 3)) (FintypeCat.of (Equiv.Perm (Fin 3)))

/-- Unfolding equation for `regPermThreeAction`. -/
theorem regPermThreeAction_def : regPermThreeAction =
    Action.FintypeCat.ofMulAction (Equiv.Perm (Fin 3)) (FintypeCat.of (Equiv.Perm (Fin 3))) := rfl

/-- The underlying finite set of `regPermThreeAction` is `FintypeCat.of (Equiv.Perm (Fin 3))`. -/
@[simp]
theorem regPermThreeAction_V : regPermThreeAction.V = FintypeCat.of (Equiv.Perm (Fin 3)) := rfl

private instance instIsPretransitivePermThreeSelf :
    MulAction.IsPretransitive (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) where
  exists_smul_eq σ τ := ⟨τ * σ⁻¹, inv_mul_cancel_right τ σ⟩

/-- The left regular $S_3$-object `regPermThreeAction` is connected. -/
instance instIsConnectedRegPermThreeAction : PreGaloisCategory.IsConnected regPermThreeAction :=
  FintypeCat.Action.isConnected_of_transitive (Equiv.Perm (Fin 3))
    (FintypeCat.of (Equiv.Perm (Fin 3)))

/-- The underlying fiber of `regPermThreeAction` is `[Nontrivial]`. -/
scoped instance instNontrivialRegPermThreeActionV : Nontrivial regPermThreeAction.V :=
  inferInstanceAs (Nontrivial (Equiv.Perm (Fin 3)))

/-- `regPermThreeAction` is Galois via right-multiplication automorphisms. -/
instance instIsGaloisRegPermThreeAction : IsGalois regPermThreeAction := by
  rw [isGalois_iff_pretransitive (Action.forget FintypeCat (Equiv.Perm (Fin 3)))
    regPermThreeAction]
  refine ⟨fun (σ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin 3)) ↦ ?_⟩
  let g : Equiv.Perm (Fin 3) := σ⁻¹ * τ
  let eqv : Equiv.Perm (Fin 3) ≃ Equiv.Perm (Fin 3) :=
    ⟨(· * g), (· * g⁻¹), fun x ↦ mul_inv_cancel_right x g, fun x ↦ inv_mul_cancel_right x g⟩
  refine ⟨.of (Action.mkIso (FintypeCat.equivEquivIso eqv) fun h ↦ by
    ext (x : Equiv.Perm (Fin 3)); exact mul_assoc h x g), mul_inv_cancel_left σ τ⟩

/-- The left regular $S_3$-object `regPermThreeAction` has intrinsic degree `6`. -/
@[simp]
theorem degree_regPermThreeAction : degree regPermThreeAction = 6 := by
  rw [← card_fiber_eq_degree (Action.forget FintypeCat (Equiv.Perm (Fin 3))) regPermThreeAction]
  change Nat.card (Equiv.Perm (Fin 3)) = 6
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- The `2`-element trivial `Equiv.Perm (Fin 3)`-object on `Fin 2`. -/
def trivTwoPermThreeAction : Action FintypeCat.{0} (Equiv.Perm (Fin 3)) :=
  Action.trivial (Equiv.Perm (Fin 3)) (FintypeCat.of (Fin 2))

/-- Unfolding equation for `trivTwoPermThreeAction`. -/
theorem trivTwoPermThreeAction_def :
    trivTwoPermThreeAction = Action.trivial (Equiv.Perm (Fin 3)) (FintypeCat.of (Fin 2)) := rfl

/-- The underlying finite set of `trivTwoPermThreeAction` is `FintypeCat.of (Fin 2)`. -/
@[simp]
theorem trivTwoPermThreeAction_V : trivTwoPermThreeAction.V = FintypeCat.of (Fin 2) := rfl

/-- The underlying fiber of `trivTwoPermThreeAction` is `[Nontrivial]`. -/
scoped instance instNontrivialTrivTwoPermThreeActionV : Nontrivial trivTwoPermThreeAction.V :=
  inferInstanceAs (Nontrivial (Fin 2))

/-- `trivTwoPermThreeAction` has intrinsic degree `2`. -/
@[simp] theorem degree_trivTwoPermThreeAction : degree trivTwoPermThreeAction = 2 :=
  (card_fiber_eq_degree (Action.forget FintypeCat _) _).symm.trans (Nat.card_fin 2)

/-- `trivTwoPermThreeAction` is **not** connected because $S_3$ acts trivially on `Fin 2`. -/
theorem not_isConnected_trivTwoPermThreeAction :
    ¬ PreGaloisCategory.IsConnected trivTwoPermThreeAction := by
  intro hconn
  have htrans : MulAction.IsPretransitive (Equiv.Perm (Fin 3)) trivTwoPermThreeAction.V :=
    FintypeCat.Action.pretransitive_of_isConnected (Equiv.Perm (Fin 3)) trivTwoPermThreeAction
  let z0 : trivTwoPermThreeAction.V := (0 : Fin 2)
  obtain ⟨σ, hσ⟩ := htrans.exists_smul_eq z0 ((1 : Fin 2) : trivTwoPermThreeAction.V)
  have h01 : (0 : Fin 2) = (1 : Fin 2) := (rfl : z0 = σ • z0).trans hσ
  exact Fin.zero_ne_one h01

/-- `trivTwoPermThreeAction` is a non-connected split-trivial object of degree `2`. -/
theorem isSplitTrivial_trivTwoPermThreeAction : IsSplitTrivial trivTwoPermThreeAction := by
  let F := Action.forget FintypeCat (Equiv.Perm (Fin 3))
  rw [isSplitTrivial_iff_forall_aut_smul_eq F]
  intro σ x
  let T : Action FintypeCat.{0} (Equiv.Perm (Fin 3)) := ⊤_ _
  let hUnique : Unique (F.obj T) :=
    Types.isTerminalEquivUnique _
      (IsTerminal.isTerminalObj (F ⋙ FintypeCat.incl) T terminalIsTerminal)
  let fx : T ⟶ trivTwoPermThreeAction := { hom := FintypeCat.homMk (fun _ ↦ x), comm _ := rfl }
  have hx : F.map fx hUnique.default = x := rfl
  rw [← hx, mulAction_naturality, hUnique.uniq (σ • hUnique.default)]

end PermThreeWitnesses
end GaloisCategory

end CategoryTheory

end

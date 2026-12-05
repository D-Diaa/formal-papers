module

public import PaperLib.Order.Frame.Point

/-!
# Standard Sobrification of Topological Spaces

Develops the standard sobrification $X^{\mathrm{s}}$ (`TopologicalSpace.Sobrification X`) of an
arbitrary topological space $X$ under standard Lean axioms, equipping the irreducible closed
subsets of $X$ with the hull-kernel ($\diamond$) topology, establishing its frame isomorphism of
opens $𝒪(X) \simeq 𝒪(X^{\mathrm{s}})$ and homeomorphism $X^{\mathrm{s}} \simeq \mathrm{pt}(𝒪(X))$
with the localic spectrum `Locale.PT (Opens X)`, proving sobriety (`T0Space` and `QuasiSober`) and
functoriality on `TopCat`, and providing concrete separating witnesses on the two-point indiscrete
space and Sierpiński space `Prop`.

## Main declarations

- `TopologicalSpace.Sobrification`, `TopologicalSpace.Sobrification.orderIsoIrreducibleCloseds`:
  the standard sobrification $X^{\mathrm{s}}$ and its inclusion order isomorphism.
- `TopologicalSpace.Sobrification.diamond`, `TopologicalSpace.Sobrification.instTopologicalSpace`,
  `TopologicalSpace.Sobrification.diamondOpens`, `TopologicalSpace.Sobrification.diamondFrameHom`,
  `TopologicalSpace.Sobrification.diamondOrderIso`: hull-kernel ($\diamond$) opens, topology, and
  frame/order isomorphism `Opens X ≃o Opens (Sobrification X)`.
- `TopologicalSpace.Sobrification.unit`, `TopologicalSpace.Sobrification.map`: spatial unit map
  `C(X, Sobrification X)` and covariant functorial action on continuous maps.
- `TopologicalSpace.Sobrification.toPTOpens`, `TopologicalSpace.Sobrification.ofPTOpens`,
  `TopologicalSpace.Sobrification.homeomorphPTOpens`,
  `TopologicalSpace.Sobrification.instT0Space`, `TopologicalSpace.Sobrification.instQuasiSober`,
  `TopologicalSpace.Sobrification.bijective_unit_iff`,
  `TopologicalSpace.Sobrification.isHomeomorph_unit_iff`,
  `TopologicalSpace.Sobrification.homeomorphOfSober`,
  `TopologicalSpace.Sobrification.eq_singleton_of_t1_quasiSober`: localic spectrum homeomorphism,
  unconditional sobriety, and characterizations of sober and sober-$T_1$ spaces.
- `TopCat.sobrification`, `TopCat.sobrificationUnit`, `TopCat.sobrificationIsoPtOpens`: endofunctor,
  unit natural transformation, and natural isomorphism `TopCat.sobrification ≅ topToLocale ⋙ pt`.
- `TopologicalSpace.Sobrification.instSubsingletonTrivialBool`,
  `TopologicalSpace.Sobrification.instUniqueTrivialBool`,
  `TopologicalSpace.Sobrification.not_nonempty_homeomorph_trivial_bool`,
  `TopologicalSpace.Sobrification.isHomeomorph_unit_prop`,
  `TopologicalSpace.Sobrification.instNontrivialProp`: concrete separating witnesses on
  `TopCat.trivial.obj Bool` and `Prop`.
-/

public section

open CategoryTheory Order Set Topology

universe u v w

namespace TopologicalSpace

/-- The standard sobrification $X^{\mathrm{s}}$ of a topological space $X$, whose points are
the irreducible closed subsets of $X$ equipped with the hull-kernel ($\diamond$) topology. -/
structure Sobrification (X : Type u) [TopologicalSpace X] where
  /-- Construct a point of the sobrification from an irreducible closed subset. -/
  ofIrreducibleCloseds ::
  /-- Underlying irreducible closed subset of $X$. -/
  toIrreducibleCloseds : IrreducibleCloseds X

namespace Sobrification

/-! ### 1. Underlying Carrier and Inclusion Order -/

section CarrierImplicit
variable {X : Type u} [TopologicalSpace X]

/-- `SetLike` structure identifying a point of `Sobrification X` with its underlying irreducible
closed subset of `X`. -/
instance instSetLike : SetLike (Sobrification X) X where
  coe C := (C.toIrreducibleCloseds : Set X)
  coe_injective C D h := by cases C; cases D; congr; exact SetLike.coe_injective h

/-- Two points of `Sobrification X` are equal if their underlying subsets of `X` coincide. -/
@[ext] theorem ext {C D : Sobrification X} (h : (C : Set X) = D) : C = D := SetLike.ext' h

/-- Partial order on `Sobrification X` given by inclusion of underlying subsets of `X`. -/
instance instPartialOrder : PartialOrder (Sobrification X) := .ofSetLike (Sobrification X)

/-- Inclusion characterization of the partial order on `Sobrification X`. -/
@[grind =] theorem le_iff_subset {C D : Sobrification X} : C ≤ D ↔ (C : Set X) ⊆ D := by rfl

@[simp] theorem coe_ofIrreducibleCloseds (C : IrreducibleCloseds X) :
    ((ofIrreducibleCloseds C : Sobrification X) : Set X) = C := by rfl

@[simp] theorem toIrreducibleCloseds_ofIrreducibleCloseds (C : IrreducibleCloseds X) :
    (ofIrreducibleCloseds C).toIrreducibleCloseds = C := by rfl

@[simp] theorem ofIrreducibleCloseds_toIrreducibleCloseds (C : Sobrification X) :
    ofIrreducibleCloseds C.toIrreducibleCloseds = C := by rfl

/-- Every point of `Sobrification X` has an irreducible underlying subset of `X`. -/
theorem isIrreducible (C : Sobrification X) : IsIrreducible (C : Set X) :=
  C.toIrreducibleCloseds.isIrreducible

/-- Every point of `Sobrification X` has a closed underlying subset of `X`. -/
theorem isClosed (C : Sobrification X) : IsClosed (C : Set X) := C.toIrreducibleCloseds.isClosed

/-- Every point of `Sobrification X` has a nonempty underlying subset of `X`. -/
theorem nonempty_coe (C : Sobrification X) : (C : Set X).Nonempty := C.isIrreducible.nonempty
end CarrierImplicit

/-- Canonical order isomorphism identifying `Sobrification X` with `IrreducibleCloseds X`. -/
def orderIsoIrreducibleCloseds (X : Type u) [TopologicalSpace X] :
    Sobrification X ≃o IrreducibleCloseds X where
  toFun := toIrreducibleCloseds
  invFun := ofIrreducibleCloseds
  left_inv := ofIrreducibleCloseds_toIrreducibleCloseds
  right_inv := toIrreducibleCloseds_ofIrreducibleCloseds
  map_rel_iff' := Iff.rfl

/-- Unfolding equation for `TopologicalSpace.Sobrification.orderIsoIrreducibleCloseds`. -/
theorem orderIsoIrreducibleCloseds_def (X : Type u) [TopologicalSpace X] :
    ⇑(orderIsoIrreducibleCloseds X) = toIrreducibleCloseds := by rfl

@[simp] theorem orderIsoIrreducibleCloseds_apply {X : Type u} [TopologicalSpace X]
    (C : Sobrification X) : orderIsoIrreducibleCloseds X C = C.toIrreducibleCloseds := by rfl

@[simp] theorem orderIsoIrreducibleCloseds_symm_apply {X : Type u} [TopologicalSpace X]
    (C : IrreducibleCloseds X) :
    (orderIsoIrreducibleCloseds X).symm C = ofIrreducibleCloseds C := by rfl

/-! ### 2. Hull-Kernel ($\diamond$) Opens and Topological Structure -/

section DiamondImplicit
variable {X : Type u} [TopologicalSpace X]

/-- The hull-kernel ($\diamond$) open subset of `Sobrification X` associated to `U : Opens X`,
consisting of all irreducible closed subsets `C` meeting `U`. -/
def diamond (U : Opens X) : Set (Sobrification X) := {C | ((C : Set X) ∩ U).Nonempty}

/-- Unfolding equation for `TopologicalSpace.Sobrification.diamond`. -/
theorem diamond_def (U : Opens X) :
    diamond U = {C : Sobrification X | ((C : Set X) ∩ U).Nonempty} := by rfl

/-- Membership characterization for `TopologicalSpace.Sobrification.diamond`. -/
@[grind =] theorem mem_diamond_iff {U : Opens X} {C : Sobrification X} :
    C ∈ diamond U ↔ ((C : Set X) ∩ U).Nonempty := by rfl

@[simp] theorem diamond_bot : diamond (⊥ : Opens X) = ∅ := by ext C; simp [mem_diamond_iff]

@[simp] theorem diamond_top : diamond (⊤ : Opens X) = Set.univ := by
  ext C; simp [mem_diamond_iff, C.nonempty_coe]

@[simp] theorem diamond_inf (U V : Opens X) : diamond (U ⊓ V) = diamond U ∩ diamond V := by
  ext C; simp only [mem_diamond_iff, Opens.coe_inf, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨h.mono (Set.inter_subset_inter_right _ Set.inter_subset_left),
      h.mono (Set.inter_subset_inter_right _ Set.inter_subset_right)⟩,
    fun ⟨hU, hV⟩ ↦ C.isIrreducible.isPreirreducible U V U.isOpen V.isOpen hU hV⟩

@[simp] theorem diamond_sup (U V : Opens X) : diamond (U ⊔ V) = diamond U ∪ diamond V := by
  ext C; simp only [mem_diamond_iff, Opens.coe_sup, Set.inter_union_distrib_left,
    Set.union_nonempty, Set.mem_union]

/-- Arbitrary suprema in `Opens X` map to indexed unions under `diamond`. -/
theorem diamond_sSup (S : Set (Opens X)) : diamond (sSup S) = ⋃ U ∈ S, diamond U := by
  ext C; simp only [mem_diamond_iff, Opens.coe_sSup, Set.inter_iUnion₂, Set.nonempty_iUnion,
    Set.mem_iUnion, exists_prop]

/-- Indexed suprema in `Opens X` map to indexed unions under `diamond`. -/
theorem diamond_iSup {ι : Sort*} (U : ι → Opens X) : diamond (⨆ i, U i) = ⋃ i, diamond (U i) := by
  ext C; simp only [mem_diamond_iff, Opens.coe_iSup, Set.inter_iUnion, Set.nonempty_iUnion,
    Set.mem_iUnion]

/-- Hull-kernel ($\diamond$) topology on `Sobrification X`, whose open subsets are precisely the
sets `diamond U` for `U : Opens X`. -/
instance instTopologicalSpace : TopologicalSpace (Sobrification X) where
  IsOpen S := ∃ U : Opens X, S = diamond U
  isOpen_univ := ⟨⊤, diamond_top.symm⟩
  isOpen_inter := by rintro _ _ ⟨U, rfl⟩ ⟨V, rfl⟩; exact ⟨U ⊓ V, (diamond_inf U V).symm⟩
  isOpen_sUnion := by
    intro S hS; choose f hf using hS; refine ⟨⨆ s : S, f s.1 s.2, ?_⟩
    rw [diamond_iSup, Set.sUnion_eq_iUnion]; exact iUnion_congr fun s ↦ hf s.1 s.2

/-- Openness characterization on `Sobrification X`: open subsets are `diamond U` (`U : Opens X`). -/
theorem isOpen_iff {S : Set (Sobrification X)} : IsOpen S ↔ ∃ U : Opens X, S = diamond U := by rfl

/-- Every hull-kernel set `diamond U` is open in `Sobrification X`. -/
theorem isOpen_diamond (U : Opens X) : IsOpen (diamond U) := ⟨U, rfl⟩

/-- Bundled hull-kernel open subset `diamond U` in `Opens (Sobrification X)`. -/
def diamondOpens (U : Opens X) : Opens (Sobrification X) := ⟨diamond U, isOpen_diamond U⟩

/-- Unfolding equation for `TopologicalSpace.Sobrification.diamondOpens`. -/
theorem diamondOpens_def (U : Opens X) : diamondOpens U = ⟨diamond U, isOpen_diamond U⟩ := by rfl

@[simp] theorem coe_diamondOpens (U : Opens X) :
    (diamondOpens U : Set (Sobrification X)) = diamond U := by rfl

@[simp, grind =] theorem mem_diamondOpens_iff {U : Opens X} {C : Sobrification X} :
    C ∈ diamondOpens U ↔ C ∈ diamond U := by rfl

private lemma closure_singleton_inter_open_nonempty_iff {U : Opens X} {x : X} :
    (closure ({x} : Set X) ∩ U).Nonempty ↔ x ∈ U := by
  refine ⟨fun ⟨y, hycl, hyU⟩ ↦ ?_, fun hxU ↦ ⟨x, subset_closure rfl, hxU⟩⟩
  obtain ⟨z, hzU, hzx⟩ := mem_closure_iff.mp hycl U U.isOpen hyU
  rwa [Set.mem_singleton_iff.mp hzx] at hzU

private lemma diamondOpens_le_iff {U V : Opens X} : diamondOpens U ≤ diamondOpens V ↔ U ≤ V := by
  refine ⟨fun h x hxU ↦ ?_, fun h C hC ↦ hC.mono (Set.inter_subset_inter_right _ h)⟩
  let C : Sobrification X :=
    ofIrreducibleCloseds ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hCU : C ∈ diamondOpens U := by
    rw [mem_diamondOpens_iff, mem_diamond_iff]; exact ⟨x, subset_closure rfl, hxU⟩
  exact closure_singleton_inter_open_nonempty_iff.mp
    (mem_diamond_iff.mp (mem_diamondOpens_iff.mp (h hCU)))
end DiamondImplicit

section DiamondExplicit
variable (X : Type u) [TopologicalSpace X]

/-- Frame homomorphism `Opens X → Opens (Sobrification X)` sending `U` to `diamondOpens U`. -/
def diamondFrameHom : FrameHom (Opens X) (Opens (Sobrification X)) where
  toFun := diamondOpens
  map_inf' U V := Opens.ext (diamond_inf U V)
  map_top' := Opens.ext diamond_top
  map_sSup' S := Opens.ext <| by
    simp only [Opens.coe_sSup, Set.biUnion_image, coe_diamondOpens, diamond_sSup]

/-- Unfolding equation for `TopologicalSpace.Sobrification.diamondFrameHom`. -/
theorem diamondFrameHom_def : ⇑(diamondFrameHom X) = diamondOpens := by rfl

/-- Canonical order isomorphism `Opens X ≃o Opens (Sobrification X)` induced by `diamondOpens`. -/
def diamondOrderIso : Opens X ≃o Opens (Sobrification X) where
  toFun := diamondOpens
  invFun W := sSup {U : Opens X | diamondOpens U ≤ W}
  left_inv U := by
    simp_rw [diamondOpens_le_iff]
    exact le_antisymm (sSup_le fun _ h ↦ h) (le_sSup (Set.mem_ofPred.mpr le_rfl))
  right_inv W := by
    obtain ⟨U, hU⟩ := isOpen_iff.mp W.isOpen
    rw [show W = diamondOpens U from Opens.ext hU]; simp_rw [diamondOpens_le_iff]
    exact congrArg diamondOpens
      (le_antisymm (sSup_le fun _ h ↦ h) (le_sSup (Set.mem_ofPred.mpr le_rfl)))
  map_rel_iff' := diamondOpens_le_iff

/-- Unfolding equation for `TopologicalSpace.Sobrification.diamondOrderIso`. -/
theorem diamondOrderIso_def : ⇑(diamondOrderIso X) = diamondOpens := by rfl
end DiamondExplicit

@[simp] theorem diamondFrameHom_apply {X : Type u} [TopologicalSpace X] (U : Opens X) :
    diamondFrameHom X U = diamondOpens U := by rfl

@[simp] theorem diamondOrderIso_apply {X : Type u} [TopologicalSpace X] (U : Opens X) :
    diamondOrderIso X U = diamondOpens U := by rfl

/-! ### 3. Spatial Unit Map and Covariant Functoriality -/

section UnitExplicit
variable (X : Type u) [TopologicalSpace X]

/-- Canonical continuous unit map $\eta_X : X \to X^{\mathrm{s}}$ sending $x$ to $\overline{\{x\}}$.
-/
def unit : C(X, Sobrification X) where
  toFun x := ofIrreducibleCloseds ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  continuous_toFun := continuous_def.mpr fun S hS ↦ by
    obtain ⟨U, rfl⟩ := isOpen_iff.mp hS
    have hpre : (fun x : X ↦ ofIrreducibleCloseds
        ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩) ⁻¹' diamond U = U :=
      Set.ext fun _ ↦ closure_singleton_inter_open_nonempty_iff
    rw [hpre]; exact U.isOpen

/-- Unfolding equation for `TopologicalSpace.Sobrification.unit`. -/
theorem unit_def : ⇑(unit X) = fun x ↦
    ofIrreducibleCloseds ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩ := by rfl

/-- `Sobrification X` is empty if and only if `X` is empty. -/
theorem isEmpty_iff : IsEmpty (Sobrification X) ↔ IsEmpty X :=
  ⟨fun h ↦ ⟨fun x ↦ h.false (unit X x)⟩,
    fun h ↦ ⟨fun C ↦ let ⟨x, _⟩ := C.nonempty_coe; h.false x⟩⟩
end UnitExplicit

section UnitImplicit
variable {X : Type u} [TopologicalSpace X]

@[simp] theorem coe_unit_apply (x : X) :
    ((unit X x : Sobrification X) : Set X) = closure {x} := by rfl

@[simp] theorem mem_unit_iff {x y : X} : y ∈ unit X x ↔ x ⤳ y := specializes_iff_mem_closure.symm

@[simp] theorem unit_mem_diamond_iff {U : Opens X} {x : X} : unit X x ∈ diamond U ↔ x ∈ U :=
  closure_singleton_inter_open_nonempty_iff

@[simp] theorem preimage_unit_diamond (U : Opens X) : unit X ⁻¹' diamond U = U :=
  Set.ext fun _ ↦ closure_singleton_inter_open_nonempty_iff

/-- Two points have the same image under `unit X` if and only if they are topologically inseparable.
-/
theorem unit_eq_unit_iff {x y : X} : unit X x = unit X y ↔ Inseparable x y :=
  SetLike.ext'_iff.trans inseparable_iff_closure_eq.symm

/-- `Sobrification X` is empty whenever `X` is empty. -/
instance instIsEmpty [IsEmpty X] : IsEmpty (Sobrification X) := (isEmpty_iff X).mpr ‹_›

/-- `Sobrification X` is nonempty whenever `X` is nonempty. -/
instance instNonempty [Nonempty X] : Nonempty (Sobrification X) := Nonempty.map (unit X) ‹_›
end UnitImplicit

section MapSection
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private lemma closure_image_inter_open_nonempty_iff (f : C(X, Y)) (C : Sobrification X)
    (V : Opens Y) :
    (closure (f '' (C : Set X)) ∩ V).Nonempty ↔ ((C : Set X) ∩ Opens.comap f V).Nonempty := by
  rw [closure_inter_open_nonempty_iff V.isOpen]
  exact ⟨fun ⟨_, ⟨x, hxC, rfl⟩, hfxV⟩ ↦ ⟨x, hxC, hfxV⟩,
    fun ⟨x, hxC, hfxV⟩ ↦ ⟨f x, ⟨x, hxC, rfl⟩, hfxV⟩⟩

/-- Functorial action of a continuous map `f : C(X, Y)` on sobrifications, sending `C` to
$\overline{f(C)}$. -/
def map (f : C(X, Y)) : C(Sobrification X, Sobrification Y) where
  toFun C := ofIrreducibleCloseds (IrreducibleCloseds.map f f.continuous C.toIrreducibleCloseds)
  continuous_toFun := continuous_def.mpr fun S hS ↦ by
    obtain ⟨V, rfl⟩ := isOpen_iff.mp hS
    have hpre : (fun C : Sobrification X ↦ ofIrreducibleCloseds
        (IrreducibleCloseds.map f f.continuous C.toIrreducibleCloseds)) ⁻¹' diamond V =
          diamond (Opens.comap f V) :=
      Set.ext fun C ↦ closure_image_inter_open_nonempty_iff f C V
    rw [hpre]; exact isOpen_diamond (Opens.comap f V)

/-- Unfolding equation for `TopologicalSpace.Sobrification.map`. -/
theorem map_def (f : C(X, Y)) : ⇑(map f) = fun C ↦
    ofIrreducibleCloseds (IrreducibleCloseds.map f f.continuous C.toIrreducibleCloseds) := by rfl

@[simp] theorem coe_map_apply (f : C(X, Y)) (C : Sobrification X) :
    ((map f C : Sobrification Y) : Set Y) = closure (f '' (C : Set X)) := by rfl

@[simp] theorem map_mem_diamond_iff {f : C(X, Y)} {V : Opens Y} {C : Sobrification X} :
    map f C ∈ diamond V ↔ C ∈ diamond (Opens.comap f V) :=
  closure_image_inter_open_nonempty_iff f C V

@[simp] theorem preimage_map_diamond (f : C(X, Y)) (V : Opens Y) :
    map f ⁻¹' diamond V = diamond (Opens.comap f V) :=
  Set.ext fun C ↦ closure_image_inter_open_nonempty_iff f C V

@[simp] theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) : map (g.comp f) = (map g).comp (map f) :=
  ContinuousMap.ext fun C ↦ ext <| by
    simp only [ContinuousMap.comp_apply, coe_map_apply, ← Set.image_image]
    exact (closure_image_closure g.continuous).symm

@[simp] theorem map_unit_apply (f : C(X, Y)) (x : X) : map f (unit X x) = unit Y (f x) :=
  ext <| by
    simp only [coe_map_apply, coe_unit_apply]
    rw [closure_image_closure f.continuous, Set.image_singleton]
end MapSection

@[simp] theorem map_id (X : Type u) [TopologicalSpace X] :
    map (ContinuousMap.id X) = ContinuousMap.id (Sobrification X) :=
  ContinuousMap.ext fun C ↦ ext <| by simp [C.isClosed.closure_eq]

/-! ### 4. Localic Spectrum Homeomorphism and Sobriety -/

section LocalicImplicit
variable {X : Type u} [TopologicalSpace X]

/-- Localic point of `Opens X` associated to `C : Sobrification X`, sending `U` to
`((C : Set X) ∩ U).Nonempty`. -/
def toPTOpens (C : Sobrification X) : Locale.PT (Opens X) where
  toFun U := ((C : Set X) ∩ U).Nonempty
  map_inf' U V := propext <| by
    simp only [← mem_diamond_iff, diamond_inf, Set.mem_inter_iff, inf_Prop_eq]
  map_top' := eq_true <| by simp only [← mem_diamond_iff, diamond_top, Set.mem_univ]
  map_sSup' S := propext <| by
    simp only [← mem_diamond_iff, diamond_sSup, Set.mem_iUnion, exists_prop, sSup_Prop_eq,
      Set.mem_image, exists_exists_and_eq_and]

/-- Unfolding equation for `TopologicalSpace.Sobrification.toPTOpens`. -/
theorem toPTOpens_def (C : Sobrification X) :
    ⇑(toPTOpens C) = fun U : Opens X ↦ ((C : Set X) ∩ U).Nonempty := by rfl

@[simp, grind =] theorem toPTOpens_apply (C : Sobrification X) (U : Opens X) :
    toPTOpens C U ↔ ((C : Set X) ∩ U).Nonempty := by rfl

/-- Point of `Sobrification X` associated to a localic point `ξ : Locale.PT (Opens X)`, whose
underlying irreducible closed subset is `(sSup {U : Opens X | ¬ ξ U} : Set X)ᶜ`. -/
def ofPTOpens (ξ : Locale.PT (Opens X)) : Sobrification X :=
  ofIrreducibleCloseds ⟨((sSup {U : Opens X | ¬ ξ U} : Opens X) : Set X)ᶜ,
    Locale.isIrreducible_compl_primeElement ξ,
    (sSup {U : Opens X | ¬ ξ U} : Opens X).isOpen.isClosed_compl⟩

/-- Unfolding equation for `TopologicalSpace.Sobrification.ofPTOpens`. -/
theorem ofPTOpens_def (ξ : Locale.PT (Opens X)) :
    ofPTOpens ξ = ofIrreducibleCloseds ⟨((sSup {U : Opens X | ¬ ξ U} : Opens X) : Set X)ᶜ,
      Locale.isIrreducible_compl_primeElement ξ,
      (sSup {U : Opens X | ¬ ξ U} : Opens X).isOpen.isClosed_compl⟩ := by rfl

/-- Underlying carrier set of `ofPTOpens ξ`. -/
theorem coe_ofPTOpens (ξ : Locale.PT (Opens X)) :
    ((ofPTOpens ξ : Sobrification X) : Set X) =
      ((sSup {U : Opens X | ¬ ξ U} : Opens X) : Set X)ᶜ := by rfl

@[simp] theorem mem_ofPTOpens_diamond_iff {ξ : Locale.PT (Opens X)} {U : Opens X} :
    ofPTOpens ξ ∈ diamond U ↔ ξ U := Locale.nonempty_compl_primeElement_inter_iff ξ U

@[simp] theorem toPTOpens_ofPTOpens (ξ : Locale.PT (Opens X)) : toPTOpens (ofPTOpens ξ) = ξ :=
  FrameHom.ext fun U ↦ propext (Locale.nonempty_compl_primeElement_inter_iff ξ U)

@[simp] theorem ofPTOpens_toPTOpens (C : Sobrification X) : ofPTOpens (toPTOpens C) = C := by
  ext x
  let U₀ : Opens X := ⟨(C : Set X)ᶜ, C.isClosed.isOpen_compl⟩
  have hprime : sSup {U : Opens X | ¬ toPTOpens C U} = U₀ :=
    le_antisymm (sSup_le fun U hU y hyU hyC ↦ hU ⟨y, hyC, hyU⟩)
      (le_sSup fun ⟨y, hyC, hynotC⟩ ↦ hynotC hyC)
  change x ∈ ((sSup {U : Opens X | ¬ toPTOpens C U} : Opens X) : Set X)ᶜ ↔ x ∈ (C : Set X)
  rw [hprime]; exact compl_compl (C : Set X) ▸ Iff.rfl

@[simp] theorem toPTOpens_unit_apply (x : X) :
    toPTOpens (unit X x) = Locale.localePointOfSpacePoint X x :=
  FrameHom.ext fun _ ↦ propext closure_singleton_inter_open_nonempty_iff
end LocalicImplicit

section LocalicExplicit
variable (X : Type u) [TopologicalSpace X]

/-- Canonical homeomorphism `Sobrification X ≃ₜ Locale.PT (Opens X)` between the concrete
irreducible-closed sobrification and the localic spectrum of `Opens X`. -/
def homeomorphPTOpens : Sobrification X ≃ₜ Locale.PT (Opens X) where
  toFun := toPTOpens
  invFun := ofPTOpens
  left_inv := ofPTOpens_toPTOpens
  right_inv := toPTOpens_ofPTOpens
  continuous_toFun := continuous_def.mpr fun S hS ↦ by
    obtain ⟨U, rfl⟩ := (Locale.PT.isOpen_iff (Opens X) S).mp hS; exact isOpen_diamond U
  continuous_invFun := continuous_def.mpr fun S hS ↦ by
    obtain ⟨U, rfl⟩ := isOpen_iff.mp hS
    exact (Locale.PT.isOpen_iff (Opens X) _).mpr
      ⟨U, Set.ext fun ξ ↦ (Locale.nonempty_compl_primeElement_inter_iff ξ U).symm⟩

/-- Unfolding equation for `TopologicalSpace.Sobrification.homeomorphPTOpens`. -/
theorem homeomorphPTOpens_def : ⇑(homeomorphPTOpens X) = toPTOpens := by rfl

/-- The spatial unit `unit X` is bijective if and only if `X` is sober (`T0Space X ∧ QuasiSober X`).
-/
theorem bijective_unit_iff : Function.Bijective (unit X) ↔ T0Space X ∧ QuasiSober X := by
  refine ⟨fun ⟨hinj, hsurj⟩ ↦ ⟨?_, ⟨fun {S} hSirr hScl ↦ ?_⟩⟩, fun ⟨ht0, hqs⟩ ↦ ⟨?_, ?_⟩⟩
  · exact (t0Space_iff_inseparable X).mpr fun _ _ hxy ↦ hinj (unit_eq_unit_iff.mpr hxy)
  · obtain ⟨x, hx⟩ := hsurj (ofIrreducibleCloseds ⟨S, hSirr, hScl⟩)
    exact ⟨x, congrArg SetLike.coe hx⟩
  · intro x y hxy; exact @Inseparable.eq X _ ht0 x y (unit_eq_unit_iff.mp hxy)
  · intro C
    obtain ⟨x, hx⟩ := @QuasiSober.sober X _ hqs (C : Set X) C.isIrreducible C.isClosed
    exact ⟨x, ext hx⟩

/-- The spatial unit `unit X` is a homeomorphism if and only if `X` is sober
(`T0Space X ∧ QuasiSober X`). -/
theorem isHomeomorph_unit_iff : IsHomeomorph (unit X) ↔ T0Space X ∧ QuasiSober X := by
  rw [(Locale.t0Space_and_quasiSober_iff_isHomeomorph_localePointOfSpacePoint (X := X))]
  have hcomp : (homeomorphPTOpens X : Sobrification X → Locale.PT (Opens X)) ∘ unit X =
      Locale.localePointOfSpacePoint X := funext toPTOpens_unit_apply
  rw [← hcomp]; refine ⟨fun hu ↦ (homeomorphPTOpens X).isHomeomorph.comp hu, fun h ↦ ?_⟩
  have hinv : (unit X : X → Sobrification X) =
      (homeomorphPTOpens X).symm ∘ ((homeomorphPTOpens X) ∘ unit X) :=
    funext fun x ↦ ((homeomorphPTOpens X).symm_apply_apply (unit X x)).symm
  rw [hinv]; exact (homeomorphPTOpens X).symm.isHomeomorph.comp h
end LocalicExplicit

section SobrietyImplicit
variable {X : Type u} [TopologicalSpace X]

@[simp] theorem homeomorphPTOpens_apply (C : Sobrification X) :
    homeomorphPTOpens X C = toPTOpens C := by rfl

@[simp] theorem homeomorphPTOpens_symm_apply (ξ : Locale.PT (Opens X)) :
    (homeomorphPTOpens X).symm ξ = ofPTOpens ξ := by rfl

/-- `homeomorphPTOpens X` intertwines `unit X` with `Locale.localePointOfSpacePoint X`. -/
theorem homeomorphPTOpens_unit_apply (x : X) :
    homeomorphPTOpens X (unit X x) = Locale.localePointOfSpacePoint X x :=
  toPTOpens_unit_apply x

/-- Topological specialization `C ⤳ D` in `Sobrification X` coincides with reverse set inclusion
`D ≤ C`. -/
theorem specializes_iff_ge {C D : Sobrification X} : (C ⤳ D) ↔ D ≤ C := by
  rw [← (homeomorphPTOpens X).isInducing.specializes_iff, homeomorphPTOpens_apply,
    homeomorphPTOpens_apply, Locale.PT.specializes_iff_ge]
  refine ⟨fun h x hxD ↦ ?_, fun h U hDU ↦ hDU.mono (Set.inter_subset_inter_left _ h)⟩
  by_contra hxC
  obtain ⟨y, hyC, hynotC⟩ := h ⟨(C : Set X)ᶜ, C.isClosed.isOpen_compl⟩ ⟨x, hxD, hxC⟩
  exact hynotC hyC

/-- For every topological space `X`, `Sobrification X` is a `T₀` space. -/
instance instT0Space : T0Space (Sobrification X) :=
  (t0Space_iff_inseparable (Sobrification X)).mpr fun _ _ h ↦
    le_antisymm (specializes_iff_ge.mp h.symm.specializes) (specializes_iff_ge.mp h.specializes)

/-- For every topological space `X`, `Sobrification X` is quasi-sober (and hence sober). -/
instance instQuasiSober : QuasiSober (Sobrification X) :=
  (homeomorphPTOpens X).isClosedEmbedding.quasiSober

/-- In a `T₁` space `X`, the underlying set of `unit X x` is the singleton `{x}`. -/
theorem coe_unit_of_t1 [T1Space X] (x : X) :
    ((unit X x : Sobrification X) : Set X) = {x} := by simp

/-- In a `T₁` quasi-sober space `X`, every point of `Sobrification X` has a unique singleton
representation `{x}`. -/
theorem eq_singleton_of_t1_quasiSober [T1Space X] [QuasiSober X] (C : Sobrification X) :
    ∃! x : X, (C : Set X) = {x} := by
  obtain ⟨x, hx⟩ := QuasiSober.sober C.isIrreducible C.isClosed
  have hCx : (C : Set X) = {x} := hx.def.symm.trans closure_singleton
  exact ⟨x, hCx, fun y hy ↦ Set.singleton_eq_singleton_iff.mp (hy.symm.trans hCx)⟩
end SobrietyImplicit

section SoberHomeomorphExplicit
variable (X : Type u) [TopologicalSpace X] [T0Space X] [QuasiSober X]

/-- For a sober (`T0Space` and `QuasiSober`) space `X`, the unit map upgrades to a canonical
homeomorphism `X ≃ₜ Sobrification X`. -/
noncomputable def homeomorphOfSober : X ≃ₜ Sobrification X where
  toFun := unit X
  invFun C := C.isIrreducible.genericPoint
  left_inv x :=
    ((unit X x).isIrreducible.isGenericPoint_genericPoint (unit X x).isClosed).eq
      isGenericPoint_closure
  right_inv C := ext (C.isIrreducible.closure_genericPoint C.isClosed)
  continuous_toFun := (unit X).continuous
  continuous_invFun := continuous_def.mpr fun A hA ↦ by
    have hpre : {C : Sobrification X | C.isIrreducible.genericPoint ∈ A} = diamond ⟨A, hA⟩ :=
      Set.ext fun C ↦
        (C.isIrreducible.isGenericPoint_genericPoint C.isClosed).mem_open_set_iff hA
    change IsOpen {C : Sobrification X | C.isIrreducible.genericPoint ∈ A}
    rw [hpre]; exact isOpen_diamond ⟨A, hA⟩

/-- Unfolding equation for `TopologicalSpace.Sobrification.homeomorphOfSober`. -/
theorem homeomorphOfSober_def : ⇑(homeomorphOfSober X) = unit X := by rfl
end SoberHomeomorphExplicit

@[simp] theorem homeomorphOfSober_apply {X : Type u} [TopologicalSpace X] [T0Space X] [QuasiSober X]
    (x : X) : homeomorphOfSober X x = unit X x := by rfl

end Sobrification
end TopologicalSpace

/-! ### 5. Categorical Sobrification on `TopCat` -/

namespace TopCat
open TopologicalSpace

/-- Standard sobrification endofunctor on `TopCat.{u}`. -/
@[expose] def sobrification : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (Sobrification X)
  map f := TopCat.ofHom (Sobrification.map f.hom)
  map_id X := Hom.ext (Sobrification.map_id X)
  map_comp f g := Hom.ext (Sobrification.map_comp g.hom f.hom)

@[simp] theorem sobrification_obj (X : TopCat.{u}) :
    sobrification.obj X = TopCat.of (Sobrification X) := by rfl

@[simp] theorem sobrification_map {X Y : TopCat.{u}} (f : X ⟶ Y) :
    sobrification.map f = TopCat.ofHom (Sobrification.map f.hom) := by rfl

/-- Spatial unit natural transformation `𝟭 TopCat.{u} ⟶ TopCat.sobrification.{u}`. -/
def sobrificationUnit : 𝟭 TopCat.{u} ⟶ sobrification.{u} where
  app X := TopCat.ofHom (Sobrification.unit X)
  naturality _ _ f := Hom.ext <| ContinuousMap.ext fun x ↦
    (Sobrification.map_unit_apply f.hom x).symm

@[simp] theorem sobrificationUnit_app (X : TopCat.{u}) :
    sobrificationUnit.app X = TopCat.ofHom (Sobrification.unit X) := by rfl

/-- Canonical natural isomorphism identifying `TopCat.sobrification` with the composite
`topToLocale ⋙ Locale.pt`. -/
def sobrificationIsoPtOpens : sobrification.{u} ≅ topToLocale.{u} ⋙ Locale.pt.{u} :=
  NatIso.ofComponents
    (fun X ↦ TopCat.isoOfHomeo (Sobrification.homeomorphPTOpens X))
    (fun f ↦ Hom.ext <| ContinuousMap.ext fun C ↦ FrameHom.ext fun V ↦
      propext (Sobrification.map_mem_diamond_iff (f := f.hom) (V := V) (C := C)))

@[simp] theorem sobrificationIsoPtOpens_hom_app (X : TopCat.{u}) :
    sobrificationIsoPtOpens.hom.app X =
      TopCat.ofHom (Sobrification.homeomorphPTOpens X :
        C(Sobrification X, Locale.PT (Opens X))) := by rfl

@[simp] theorem sobrificationIsoPtOpens_inv_app (X : TopCat.{u}) :
    sobrificationIsoPtOpens.inv.app X =
      TopCat.ofHom ((Sobrification.homeomorphPTOpens X).symm :
        C(Locale.PT (Opens X), Sobrification X)) := by rfl
end TopCat

/-! ### 6. Concrete Separating Witnesses -/

namespace TopologicalSpace.Sobrification

private lemma eq_univ_of_mem_sobrification_trivial_bool
    (C : Sobrification (TopCat.trivial.obj Bool)) :
    (C : Set (TopCat.trivial.obj Bool)) = Set.univ := by
  have hopen : @IsOpen Bool ⊤ ((C : Set (TopCat.trivial.obj Bool))ᶜ) := C.isClosed.isOpen_compl
  rcases (isOpen_top_iff _).mp hopen with hemp | huniv
  · exact compl_empty_iff.mp hemp
  · obtain ⟨x, hx⟩ := C.nonempty_coe
    exact False.elim ((huniv ▸ Set.mem_univ x : x ∈ (C : Set (TopCat.trivial.obj Bool))ᶜ) hx)

/-- The sobrification of the two-point indiscrete space `TopCat.trivial.obj Bool` is a subsingleton:
its two topologically inseparable points collapse to the single irreducible closed set `Set.univ`.
-/
instance instSubsingletonTrivialBool : Subsingleton (Sobrification (TopCat.trivial.obj Bool)) :=
  ⟨fun C D ↦ ext ((eq_univ_of_mem_sobrification_trivial_bool C).trans
    (eq_univ_of_mem_sobrification_trivial_bool D).symm)⟩

/-- Unique-inhabitant structure on `Sobrification (TopCat.trivial.obj Bool)` with default point
`unit (TopCat.trivial.obj Bool) true`. -/
instance instUniqueTrivialBool : Unique (Sobrification (TopCat.trivial.obj Bool)) where
  default := unit (TopCat.trivial.obj Bool) (true : Bool)
  uniq C := Subsingleton.elim C _

/-- The two-point indiscrete space `TopCat.trivial.obj Bool` is not homeomorphic to its
sobrification. -/
theorem not_nonempty_homeomorph_trivial_bool :
    ¬ Nonempty (Sobrification (TopCat.trivial.obj Bool) ≃ₜ TopCat.trivial.obj Bool) := by
  rintro ⟨e⟩
  let t : TopCat.trivial.obj Bool := (true : Bool)
  let f : TopCat.trivial.obj Bool := (false : Bool)
  exact Bool.noConfusion (e.symm.injective (Subsingleton.elim (e.symm t) (e.symm f)))

private lemma t0Space_prop : T0Space Prop :=
  (t0Space_iff_inseparable Prop).mpr fun _ _ hpq ↦ propext
    ⟨fun hp ↦ Set.mem_singleton_iff.mp
        ((hpq.mem_open_iff isOpen_singleton_true).mp (Set.mem_singleton_iff.mpr (eq_true hp))) ▸
      trivial,
     fun hq ↦ Set.mem_singleton_iff.mp
        ((hpq.mem_open_iff isOpen_singleton_true).mpr (Set.mem_singleton_iff.mpr (eq_true hq))) ▸
      trivial⟩

private lemma quasiSober_prop : QuasiSober Prop where
  sober {S} hSirr hScl := by
    by_cases hT : True ∈ S
    · refine ⟨True, isGenericPoint_def.mpr (Set.Subset.antisymm
        (hScl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hT)) fun p _ ↦ ?_)⟩
      rw [← specializes_iff_mem_closure]
      by_cases hp : p
      · exact eq_true hp ▸ specializes_rfl
      · exact eq_false hp ▸ specializes_iff_nhds.mpr (by rw [nhds_false]; exact le_top)
    · refine ⟨False, isGenericPoint_def.mpr ?_⟩
      obtain ⟨p, hpS⟩ := hSirr.nonempty
      have hpF : p = False := eq_false fun hp ↦ hT (eq_true hp ▸ hpS)
      have hS_eq : S = {False} := Set.Subset.antisymm
        (fun _ hqS ↦ Set.mem_singleton_iff.mpr (eq_false fun hq ↦ hT (eq_true hq ▸ hqS)))
        (Set.singleton_subset_iff.mpr (hpF ▸ hpS))
      have hcompl : ({True} : Set Prop)ᶜ = {False} :=
        Set.ext fun q ↦ ⟨fun hq ↦ Set.mem_singleton_iff.mpr
          (eq_false fun h ↦ hq (Set.mem_singleton_iff.mpr (eq_true h))),
          fun hq hT' ↦ true_ne_false
            ((Set.mem_singleton_iff.mp hT').symm.trans (Set.mem_singleton_iff.mp hq))⟩
      rw [hS_eq, (hcompl ▸ isOpen_singleton_true.isClosed_compl : IsClosed ({False} : Set Prop)
        ).closure_eq]

/-- On Sierpiński space `Prop`, the spatial unit `unit Prop` is a homeomorphism. -/
theorem isHomeomorph_unit_prop : IsHomeomorph (unit Prop) :=
  (isHomeomorph_unit_iff Prop).mpr ⟨t0Space_prop, quasiSober_prop⟩

/-- `Sobrification Prop` has at least two distinct points (`unit Prop True ≠ unit Prop False`). -/
instance instNontrivialProp : Nontrivial (Sobrification Prop) :=
  ⟨⟨unit Prop True, unit Prop False,
    fun h ↦ true_ne_false (isHomeomorph_unit_prop.injective h)⟩⟩

/-- Explicit witness theorem that `Sobrification Prop` is nontrivial. -/
theorem nontrivial_prop : Nontrivial (Sobrification Prop) := inferInstance

end TopologicalSpace.Sobrification

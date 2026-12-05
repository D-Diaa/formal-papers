module

public import PaperLib.Topology.TopologicalSpace.BishopSpace.Basic

/-!
# Positivity Neighborhoods, `F`-Complement, and Point Separation in Bishop Spaces

This module develops the canonical point-set neighborhood and separation theory associated with a
Bishop topology `F : BishopTopology X`, following Bishop (1967) and Bridges and Petrakis.

Every function `f : X → ℝ` determines its positivity set `BishopTopology.posSet f` and zero set
`BishopTopology.zeroSet f`. Indexing `posSet` over `f ∈ F` equips `(X, F)` with its canonical
Bishop neighborhood space `F.toNeighborhoodSpace` and underlying `TopologicalSpace X`
(`F.toTopologicalSpace`), whose open sets, positive closure operator, and closed sets agree with
`F.IsOpen`, `F.closure`, and `F.IsClosed`. On `(ℝ, bicReal)`, these coincide with the standard
Euclidean open sets, closure, and closed sets. Every Bishop morphism is neighborhood-continuous, and
every `f ∈ F` has `F`-closed non-positivity set `(posSet f)ᶜ = {x | f x ≤ 0}` and `F`-closed zero
set `zeroSet f`.

For an arbitrary subset `C ⊆ X`, the affirmative `F`-complement `F.fCompl C` consists of points `x`
admitting `f ∈ F` with `0 < f x` and `f = 0` on `C`; it is the largest `F`-open subset of `X`
disjoint from `C` (and classically equals `Cᶜ` whenever `C` is `F`-closed). Finally, the canonical
point-separation apartness `F.Apart x y` (`∃ f ∈ F, f x ≠ f y`) admits `[0, 1]`-normalized
Urysohn-type witnesses; point separation `F.IsSeparating` is equivalent both to tightness of
`F.Apart` and to `F`-closedness of all singletons `{x}` (inducing a Hausdorff `T2Space`), and closed
sets as well as point separation are preserved under binary products `F.prod G`.

## Main declarations

- `PaperLib.BishopTopology.posSet`, `PaperLib.BishopTopology.zeroSet`,
  `PaperLib.BishopTopology.IsOpen`, `PaperLib.BishopTopology.closure`,
  `PaperLib.BishopTopology.IsClosed`
- `PaperLib.BishopTopology.FNotMemWitness`, `PaperLib.BishopTopology.fCompl`
- `PaperLib.BishopTopology.Apart`, `PaperLib.BishopTopology.IsSeparating`
- `PaperLib.BishopTopology.toNeighborhoodSpace`, `PaperLib.BishopTopology.toTopologicalSpace`
- `PaperLib.BishopTopology.bicReal_isOpen_iff`, `PaperLib.BishopTopology.bicReal_closure_eq`,
  `PaperLib.BishopTopology.bicReal_isClosed_iff`
- `PaperLib.BishopTopology.IsMor.isContinuous_toNeighborhoodSpace`,
  `PaperLib.BishopTopology.IsMor.isOpen_preimage`,
  `PaperLib.BishopTopology.IsMor.image_closure_subset`,
  `PaperLib.BishopTopology.IsMor.isClosed_preimage`
- `PaperLib.BishopEquiv.image_closure_eq`, `PaperLib.BishopEquiv.preimage_closure_eq`,
  `PaperLib.BishopEquiv.isOpen_image_iff`, `PaperLib.BishopEquiv.isClosed_image_iff`,
  `PaperLib.BishopEquiv.isSeparating_iff`
- `PaperLib.BishopTopology.isClosed_compl_posSet`, `PaperLib.BishopTopology.isClosed_zeroSet`
- `PaperLib.BishopTopology.isOpen_fCompl`, `PaperLib.BishopTopology.fCompl_subset_compl`,
  `PaperLib.BishopTopology.subset_fCompl_of_isOpen_subset_compl`,
  `PaperLib.BishopTopology.IsClosed.fCompl_eq_compl`
- `PaperLib.BishopTopology.apart_iff_exists_unit_sep`, `PaperLib.BishopTopology.isSeparating_tfae`,
  `PaperLib.BishopTopology.t2Space_toTopologicalSpace_of_isSeparating`
- `PaperLib.BishopTopology.closure_prod_subset`, `PaperLib.BishopTopology.closure_prod_eq`,
  `PaperLib.BishopTopology.IsClosed.prod`, `PaperLib.BishopTopology.IsSeparating.prod`
-/

public section

open Function Set

universe u v w

namespace PaperLib

namespace BishopTopology

/-! ### Core definitions: positivity sets, zero sets, `F`-closure, `F`-complement, and apartness -/

section CoreDefs

/-- The *positivity set* `U(f) = {x : X | 0 < f x}` of a real-valued function `f : X → ℝ`. -/
@[expose]
def posSet {X : Type u} (f : X → ℝ) : Set X := {x : X | 0 < f x}

theorem posSet_def {X : Type u} (f : X → ℝ) : posSet f = {x : X | 0 < f x} := rfl

@[simp, grind =] theorem mem_posSet_iff {X : Type u} {f : X → ℝ} {x : X} :
    x ∈ posSet f ↔ 0 < f x := Iff.rfl

/-- The positivity set of a positive constant function on `X` is `Set.univ`. -/
theorem posSet_const_of_pos {X : Type u} {c : ℝ} (hc : 0 < c) :
    posSet (Function.const X c) = Set.univ :=
  eq_univ_of_forall fun _ ↦ hc

/-- The positivity set of a non-positive constant function on `X` is empty. -/
theorem posSet_const_of_nonpos {X : Type u} {c : ℝ} (hc : c ≤ 0) :
    posSet (Function.const X c) = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hx ↦ not_lt_of_ge hc (mem_posSet_iff.mp hx)

@[simp] theorem posSet_one {X : Type u} : posSet (1 : X → ℝ) = Set.univ :=
  eq_univ_of_forall fun _ ↦ mem_posSet_iff.mpr (by simp)

@[simp] theorem posSet_zero {X : Type u} : posSet (0 : X → ℝ) = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hx ↦ by simp at hx

/-- `U(f ⊓ g) = U(f) ∩ U(g)` for pointwise infima of real-valued functions. -/
theorem posSet_inf {X : Type u} (f g : X → ℝ) : posSet (f ⊓ g) = posSet f ∩ posSet g := by
  ext x; simp only [mem_posSet_iff, mem_inter_iff, Pi.inf_apply, lt_inf_iff]

/-- `U(f ⊔ g) = U(f) ∪ U(g)` for pointwise suprema of real-valued functions. -/
theorem posSet_sup {X : Type u} (f g : X → ℝ) : posSet (f ⊔ g) = posSet f ∪ posSet g := by
  ext x; simp only [mem_posSet_iff, mem_union, Pi.sup_apply, lt_sup_iff]

/-- Preimage of a positivity set along `h : X → Y` equals `posSet (g ∘ h)`. -/
theorem posSet_comp {X : Type u} {Y : Type v} (g : Y → ℝ) (h : X → Y) :
    posSet (g ∘ h) = h ⁻¹' posSet g := rfl

/-- Complement of a positivity set: `(posSet f)ᶜ = {x : X | f x ≤ 0}`. -/
theorem compl_posSet_eq {X : Type u} (f : X → ℝ) : (posSet f)ᶜ = {x : X | f x ≤ 0} := by
  ext x; simp only [mem_compl_iff, mem_posSet_iff, mem_ofPred_eq, not_lt]

/-- The *zero set* `ζ(f) = {x : X | f x = 0}` of a real-valued function `f : X → ℝ`. -/
@[expose]
def zeroSet {X : Type u} (f : X → ℝ) : Set X := {x : X | f x = 0}

theorem zeroSet_def {X : Type u} (f : X → ℝ) : zeroSet f = {x : X | f x = 0} := rfl

@[simp, grind =] theorem mem_zeroSet_iff {X : Type u} {f : X → ℝ} {x : X} :
    x ∈ zeroSet f ↔ f x = 0 := Iff.rfl

@[simp] theorem zeroSet_zero {X : Type u} : zeroSet (0 : X → ℝ) = Set.univ :=
  eq_univ_of_forall fun _ ↦ rfl

/-- Negating `f : X → ℝ` preserves its zero set: `ζ(-f) = ζ(f)`. -/
@[simp] theorem zeroSet_neg {X : Type u} (f : X → ℝ) : zeroSet (-f) = zeroSet f := by
  ext x; simp only [mem_zeroSet_iff, Pi.neg_apply, neg_eq_zero]

/-- Preimage of a zero set along `h : X → Y` equals `zeroSet (g ∘ h)`. -/
theorem zeroSet_comp {X : Type u} {Y : Type v} (g : Y → ℝ) (h : X → Y) :
    zeroSet (g ∘ h) = h ⁻¹' zeroSet g := rfl

/-- `ζ(f) = (U(f))ᶜ ∩ (U(-f))ᶜ` for every `f : X → ℝ`. -/
theorem zeroSet_eq_compl_posSet_inter_compl_posSet_neg {X : Type u} (f : X → ℝ) :
    zeroSet f = (posSet f)ᶜ ∩ (posSet (-f))ᶜ := by
  ext x
  simp only [mem_zeroSet_iff, mem_inter_iff, mem_compl_iff, mem_posSet_iff, Pi.neg_apply, not_lt,
    neg_nonpos]
  exact le_antisymm_iff

/-- A subset `O ⊆ X` is *`F`-open* if every `x ∈ O` admits `f ∈ F` with `0 < f x` and
`posSet f ⊆ O`. -/
@[expose]
def IsOpen {X : Type u} (F : BishopTopology X) (O : Set X) : Prop :=
  ∀ x ∈ O, ∃ f ∈ F, 0 < f x ∧ posSet f ⊆ O

theorem isOpen_def {X : Type u} (F : BishopTopology X) (O : Set X) :
    F.IsOpen O = (∀ x ∈ O, ∃ f ∈ F, 0 < f x ∧ posSet f ⊆ O) := rfl

theorem isOpen_iff {X : Type u} {F : BishopTopology X} {O : Set X} :
    F.IsOpen O ↔ ∀ x ∈ O, ∃ f ∈ F, 0 < f x ∧ posSet f ⊆ O := Iff.rfl

/-- Positive *`F`-closure* of `C ⊆ X`: points `x : X` such that every `f ∈ F` positive at `x` is
positive at some point of `C`. -/
@[expose]
def closure {X : Type u} (F : BishopTopology X) (C : Set X) : Set X :=
  {x : X | ∀ f ∈ F, 0 < f x → ∃ c ∈ C, 0 < f c}

theorem closure_def {X : Type u} (F : BishopTopology X) (C : Set X) :
    F.closure C = {x : X | ∀ f ∈ F, 0 < f x → ∃ c ∈ C, 0 < f c} := rfl

@[grind =] theorem mem_closure_iff {X : Type u} {F : BishopTopology X} {C : Set X} {x : X} :
    x ∈ F.closure C ↔ ∀ f ∈ F, 0 < f x → ∃ c ∈ C, 0 < f c := Iff.rfl

/-- A subset `C ⊆ X` is *`F`-closed* if `F.closure C ⊆ C`. -/
@[expose]
def IsClosed {X : Type u} (F : BishopTopology X) (C : Set X) : Prop := F.closure C ⊆ C

theorem isClosed_def {X : Type u} (F : BishopTopology X) (C : Set X) :
    F.IsClosed C = (F.closure C ⊆ C) := rfl

theorem isClosed_iff {X : Type u} {F : BishopTopology X} {C : Set X} :
    F.IsClosed C ↔ F.closure C ⊆ C := Iff.rfl

/-- Witness predicate that `f : X → ℝ` separates `x : X` positively from `C ⊆ X`: `0 < f x` and
`f` vanishes identically on `C`. -/
@[expose]
def FNotMemWitness {X : Type u} (f : X → ℝ) (x : X) (C : Set X) : Prop :=
  0 < f x ∧ ∀ c ∈ C, f c = 0

theorem fNotMemWitness_def {X : Type u} (f : X → ℝ) (x : X) (C : Set X) :
    FNotMemWitness f x C = (0 < f x ∧ ∀ c ∈ C, f c = 0) := rfl

theorem fNotMemWitness_iff {X : Type u} {f : X → ℝ} {x : X} {C : Set X} :
    FNotMemWitness f x C ↔ 0 < f x ∧ ∀ c ∈ C, f c = 0 := Iff.rfl

/-- The affirmative *`F`-complement* `X \_{F} C` of `C ⊆ X`: points `x : X` admitting `f ∈ F`
with `0 < f x` and `∀ c ∈ C, f c = 0`. -/
@[expose]
def fCompl {X : Type u} (F : BishopTopology X) (C : Set X) : Set X :=
  {x : X | ∃ f ∈ F, FNotMemWitness f x C}

theorem fCompl_def {X : Type u} (F : BishopTopology X) (C : Set X) :
    F.fCompl C = {x : X | ∃ f ∈ F, FNotMemWitness f x C} := rfl

@[grind =] theorem mem_fCompl_iff {X : Type u} {F : BishopTopology X} {C : Set X} {x : X} :
    x ∈ F.fCompl C ↔ ∃ f ∈ F, 0 < f x ∧ ∀ c ∈ C, f c = 0 := Iff.rfl

/-- Canonical *`F`-apartness* `x ≠_F y`: there exists `f ∈ F` with `f x ≠ f y`. -/
@[expose]
def Apart {X : Type u} (F : BishopTopology X) (x y : X) : Prop := ∃ f ∈ F, f x ≠ f y

theorem apart_def {X : Type u} (F : BishopTopology X) (x y : X) :
    F.Apart x y = (∃ f ∈ F, f x ≠ f y) := rfl

theorem apart_iff {X : Type u} {F : BishopTopology X} {x y : X} :
    F.Apart x y ↔ ∃ f ∈ F, f x ≠ f y := Iff.rfl

@[simp] theorem apart_irrefl {X : Type u} (F : BishopTopology X) (x : X) : ¬ F.Apart x x := by
  rintro ⟨_, _, hne⟩; exact hne rfl

/-- `F`-apartness is symmetric. -/
theorem Apart.symm {X : Type u} {F : BishopTopology X} {x y : X} (h : F.Apart x y) :
    F.Apart y x := by
  obtain ⟨f, hf, hne⟩ := apart_iff.mp h; exact apart_iff.mpr ⟨f, hf, hne.symm⟩

theorem apart_comm {X : Type u} {F : BishopTopology X} {x y : X} : F.Apart x y ↔ F.Apart y x :=
  ⟨Apart.symm, Apart.symm⟩

/-- Points that are `F`-apart are distinct. -/
theorem Apart.ne {X : Type u} {F : BishopTopology X} {x y : X} (h : F.Apart x y) : x ≠ y := by
  rintro rfl; exact F.apart_irrefl x h

/-- `F`-apartness is cotransitive: if `F.Apart x y`, then for any `z : X`, either `F.Apart x z`
or `F.Apart z y`. -/
theorem Apart.cotrans {X : Type u} {F : BishopTopology X} {x y : X} (h : F.Apart x y) (z : X) :
    F.Apart x z ∨ F.Apart z y := by
  obtain ⟨f, hf, hne⟩ := apart_iff.mp h
  rcases ne_or_eq (f x) (f z) with hxz | hxz
  · exact Or.inl (apart_iff.mpr ⟨f, hf, hxz⟩)
  · exact Or.inr (apart_iff.mpr ⟨f, hf, hxz ▸ hne⟩)

/-- A Bishop topology `F` on `X` is *separating* (separates points) if `(∀ f ∈ F, f x = f y)`
implies `x = y`. -/
@[expose]
def IsSeparating {X : Type u} (F : BishopTopology X) : Prop :=
  ∀ ⦃x y : X⦄, (∀ f ∈ F, f x = f y) → x = y

theorem isSeparating_def {X : Type u} (F : BishopTopology X) :
    F.IsSeparating = (∀ ⦃x y : X⦄, (∀ f ∈ F, f x = f y) → x = y) := rfl

theorem isSeparating_iff {X : Type u} {F : BishopTopology X} :
    F.IsSeparating ↔ ∀ ⦃x y : X⦄, (∀ f ∈ F, f x = f y) → x = y := Iff.rfl

/-- Finer Bishop topologies inherit point separation from coarser ones. -/
theorem IsSeparating.mono {X : Type u} {F₁ F₂ : BishopTopology X} (hF : F₁ ≤ F₂)
    (hsep : F₁.IsSeparating) : F₂.IsSeparating :=
  fun {_ _} hxy ↦ isSeparating_iff.mp hsep fun f hf ↦ hxy f (hF hf)

end CoreDefs

/-! ### Canonical Bishop neighborhood space, open/closed calculus, and `Bic(ℝ)` -/

section NeighborhoodBasic
variable {X : Type u} {F : BishopTopology X}

/-- The canonical `BishopNeighborhoodSpace X F` induced by `F : BishopTopology X`, with basic
neighborhoods `U(f) = posSet f` indexed by `f : F`. -/
@[expose]
def toNeighborhoodSpace (F : BishopTopology X) : BishopNeighborhoodSpace X F where
  nbhd f := posSet f.1
  covering _ := ⟨⟨1, F.one_mem⟩, mem_posSet_iff.mpr (by simp)⟩
  filtering {_ f g} hxf hxg :=
    ⟨⟨f.1 ⊓ g.1, F.inf_mem f.2 g.2⟩,
      mem_posSet_iff.mpr (lt_inf_iff.mpr ⟨mem_posSet_iff.mp hxf, mem_posSet_iff.mp hxg⟩),
      (posSet_inf f.1 g.1).subset⟩

@[simp] theorem toNeighborhoodSpace_nbhd (F : BishopTopology X) (f : F) :
    F.toNeighborhoodSpace.nbhd f = posSet f.1 := rfl

/-- A set `O` is open in `F.toNeighborhoodSpace` if and only if `O` is `F`-open. -/
@[simp] theorem toNeighborhoodSpace_isOpen_iff {O : Set X} :
    F.toNeighborhoodSpace.IsOpen O ↔ F.IsOpen O := by
  rw [BishopNeighborhoodSpace.isOpen_iff, isOpen_iff]
  exact ⟨fun h x hx ↦ let ⟨f, hxf, hfO⟩ := h x hx; ⟨f.1, f.2, mem_posSet_iff.mp hxf, hfO⟩,
    fun h x hx ↦ let ⟨f, hfF, hxf, hfO⟩ := h x hx; ⟨⟨f, hfF⟩, mem_posSet_iff.mpr hxf, hfO⟩⟩

/-- Closure in `F.toNeighborhoodSpace` coincides with `F.closure`. -/
@[simp] theorem toNeighborhoodSpace_closure_eq (F : BishopTopology X) (C : Set X) :
    F.toNeighborhoodSpace.closure C = F.closure C := by
  ext x; rw [BishopNeighborhoodSpace.mem_closure_iff, mem_closure_iff]
  refine ⟨fun h f hf hfx ↦ ?_, fun h f hfx ↦ ?_⟩
  · obtain ⟨c, hcf, hcC⟩ := h ⟨f, hf⟩ (mem_posSet_iff.mpr hfx)
    exact ⟨c, hcC, mem_posSet_iff.mp hcf⟩
  · obtain ⟨c, hcC, hcf⟩ := h f.1 f.2 (mem_posSet_iff.mp hfx)
    exact ⟨c, mem_posSet_iff.mpr hcf, hcC⟩

/-- A set `C` is closed in `F.toNeighborhoodSpace` if and only if `C` is `F`-closed. -/
@[simp] theorem toNeighborhoodSpace_isClosed_iff {C : Set X} :
    F.toNeighborhoodSpace.IsClosed C ↔ F.IsClosed C := by
  rw [BishopNeighborhoodSpace.isClosed_iff, isClosed_iff, toNeighborhoodSpace_closure_eq]

/-- The point-set `TopologicalSpace X` induced by `F : BishopTopology X` (kept as a non-instance
definition). -/
@[expose, instance_reducible]
def toTopologicalSpace (F : BishopTopology X) : TopologicalSpace X :=
  F.toNeighborhoodSpace.toTopologicalSpace

@[simp high] theorem toTopologicalSpace_isOpen_iff {O : Set X} :
    @_root_.IsOpen X F.toTopologicalSpace O ↔ F.IsOpen O :=
  F.toNeighborhoodSpace.toTopologicalSpace_isOpen_iff.trans F.toNeighborhoodSpace_isOpen_iff

/-- Topological closure in `F.toTopologicalSpace` agrees with `F.closure`. -/
theorem closure_eq_topologicalClosure (F : BishopTopology X) (C : Set X) :
    @_root_.closure X F.toTopologicalSpace C = F.closure C :=
  (F.toNeighborhoodSpace.closure_eq_topologicalClosure C).trans (F.toNeighborhoodSpace_closure_eq C)

/-- Topological closedness in `F.toTopologicalSpace` agrees with `F.IsClosed`. -/
theorem isClosed_iff_topologicalIsClosed {C : Set X} :
    @_root_.IsClosed X F.toTopologicalSpace C ↔ F.IsClosed C :=
  F.toNeighborhoodSpace.isClosed_iff_topologicalIsClosed.trans F.toNeighborhoodSpace_isClosed_iff

/-- Classical duality between `F`-closedness and `F`-openness of complements. -/
theorem isClosed_iff_isOpen_compl {C : Set X} : F.IsClosed C ↔ F.IsOpen Cᶜ := by
  let _ : TopologicalSpace X := F.toTopologicalSpace
  rw [← F.isClosed_iff_topologicalIsClosed, ← isOpen_compl_iff, F.toTopologicalSpace_isOpen_iff]

theorem IsClosed.isOpen_compl {C : Set X} (hC : F.IsClosed C) : F.IsOpen Cᶜ :=
  isClosed_iff_isOpen_compl.mp hC

theorem IsOpen.isClosed_compl {O : Set X} (hO : F.IsOpen O) : F.IsClosed Oᶜ := by
  rw [isClosed_iff_isOpen_compl, compl_compl]; exact hO

/-- Every positivity set `posSet f` of `f ∈ F` is `F`-open. -/
theorem isOpen_posSet {f : X → ℝ} (hf : f ∈ F) : F.IsOpen (posSet f) :=
  toNeighborhoodSpace_isOpen_iff.mp (F.toNeighborhoodSpace.isOpen_nbhd ⟨f, hf⟩)

@[simp] theorem isOpen_empty (F : BishopTopology X) : F.IsOpen ∅ :=
  toNeighborhoodSpace_isOpen_iff.mp F.toNeighborhoodSpace.isOpen_empty

@[simp] theorem isOpen_univ (F : BishopTopology X) : F.IsOpen Set.univ :=
  toNeighborhoodSpace_isOpen_iff.mp F.toNeighborhoodSpace.isOpen_univ

/-- Binary unions of `F`-open sets are `F`-open. -/
theorem IsOpen.union {O₁ O₂ : Set X} (h₁ : F.IsOpen O₁) (h₂ : F.IsOpen O₂) :
    F.IsOpen (O₁ ∪ O₂) :=
  toNeighborhoodSpace_isOpen_iff.mp
    ((toNeighborhoodSpace_isOpen_iff.mpr h₁).union (toNeighborhoodSpace_isOpen_iff.mpr h₂))

/-- Binary intersections of `F`-open sets are `F`-open. -/
theorem IsOpen.inter {O₁ O₂ : Set X} (h₁ : F.IsOpen O₁) (h₂ : F.IsOpen O₂) :
    F.IsOpen (O₁ ∩ O₂) :=
  toNeighborhoodSpace_isOpen_iff.mp
    ((toNeighborhoodSpace_isOpen_iff.mpr h₁).inter (toNeighborhoodSpace_isOpen_iff.mpr h₂))

/-- Arbitrary unions of `F`-open sets are `F`-open. -/
theorem IsOpen.sUnion {𝒮 : Set (Set X)} (h : ∀ O ∈ 𝒮, F.IsOpen O) : F.IsOpen (⋃₀ 𝒮) :=
  toNeighborhoodSpace_isOpen_iff.mp
    (BishopNeighborhoodSpace.IsOpen.sUnion fun O hO ↦ toNeighborhoodSpace_isOpen_iff.mpr (h O hO))

/-- Indexed unions of `F`-open sets are `F`-open. -/
theorem IsOpen.iUnion {α : Sort*} {O : α → Set X} (h : ∀ a, F.IsOpen (O a)) :
    F.IsOpen (⋃ a, O a) :=
  toNeighborhoodSpace_isOpen_iff.mp
    (BishopNeighborhoodSpace.IsOpen.iUnion fun a ↦ toNeighborhoodSpace_isOpen_iff.mpr (h a))

/-- Monotonicity of openness along `F₁ ≤ F₂`. -/
theorem IsOpen.mono {F₁ F₂ : BishopTopology X} (hF : F₁ ≤ F₂) {O : Set X} (hO : F₁.IsOpen O) :
    F₂.IsOpen O := by
  rw [isOpen_iff] at hO ⊢; intro x hx
  obtain ⟨f, hf, hfx, hfO⟩ := hO x hx; exact ⟨f, hF hf, hfx, hfO⟩

/-- Every subset `C ⊆ X` is contained in its `F`-closure `F.closure C`. -/
theorem subset_closure (F : BishopTopology X) (C : Set X) : C ⊆ F.closure C := by
  rw [← toNeighborhoodSpace_closure_eq]; exact F.toNeighborhoodSpace.subset_closure C

/-- `F`-closure is monotone with respect to subset inclusion. -/
theorem closure_mono {A B : Set X} (h : A ⊆ B) : F.closure A ⊆ F.closure B := by
  rw [← toNeighborhoodSpace_closure_eq, ← toNeighborhoodSpace_closure_eq]
  exact F.toNeighborhoodSpace.closure_mono h

/-- Antitonicity of closure along `F₁ ≤ F₂`: finer Bishop topologies have smaller closures. -/
theorem closure_anti {F₁ F₂ : BishopTopology X} (hF : F₁ ≤ F₂) (C : Set X) :
    F₂.closure C ⊆ F₁.closure C :=
  fun _ hx f hf hfx ↦ mem_closure_iff.mp hx f (hF hf) hfx

/-- `F`-closure is idempotent: `F.closure (F.closure C) = F.closure C`. -/
@[simp] theorem closure_closure (F : BishopTopology X) (C : Set X) :
    F.closure (F.closure C) = F.closure C := by
  simpa only [toNeighborhoodSpace_closure_eq] using F.toNeighborhoodSpace.closure_closure C

/-- Constructive inclusion `F.closure A ∪ F.closure B ⊆ F.closure (A ∪ B)`. -/
theorem closure_union_subset (F : BishopTopology X) (A B : Set X) :
    F.closure A ∪ F.closure B ⊆ F.closure (A ∪ B) := by
  simpa only [toNeighborhoodSpace_closure_eq] using F.toNeighborhoodSpace.closure_union_subset A B

/-- Classical preservation of binary unions by `F.closure`. -/
@[simp] theorem closure_union (F : BishopTopology X) (A B : Set X) :
    F.closure (A ∪ B) = F.closure A ∪ F.closure B := by
  simpa only [toNeighborhoodSpace_closure_eq] using F.toNeighborhoodSpace.closure_union A B

/-- A subset `C ⊆ X` is `F`-closed if and only if `F.closure C = C`. -/
theorem isClosed_iff_closure_eq {C : Set X} : F.IsClosed C ↔ F.closure C = C := by
  rw [← toNeighborhoodSpace_isClosed_iff, BishopNeighborhoodSpace.isClosed_iff_closure_eq,
    toNeighborhoodSpace_closure_eq]

@[simp] theorem isClosed_closure (F : BishopTopology X) (C : Set X) :
    F.IsClosed (F.closure C) :=
  toNeighborhoodSpace_isClosed_iff.mp
    (by simpa only [toNeighborhoodSpace_closure_eq] using F.toNeighborhoodSpace.isClosed_closure C)

@[simp] theorem closure_empty (F : BishopTopology X) : F.closure ∅ = ∅ := by
  simpa only [toNeighborhoodSpace_closure_eq] using F.toNeighborhoodSpace.closure_empty

@[simp] theorem closure_univ (F : BishopTopology X) : F.closure Set.univ = Set.univ := by
  simpa only [toNeighborhoodSpace_closure_eq] using F.toNeighborhoodSpace.closure_univ

@[simp] theorem isClosed_empty (F : BishopTopology X) : F.IsClosed ∅ :=
  toNeighborhoodSpace_isClosed_iff.mp F.toNeighborhoodSpace.isClosed_empty

@[simp] theorem isClosed_univ (F : BishopTopology X) : F.IsClosed Set.univ :=
  toNeighborhoodSpace_isClosed_iff.mp F.toNeighborhoodSpace.isClosed_univ

/-- Binary intersections of `F`-closed sets are `F`-closed. -/
theorem IsClosed.inter {C₁ C₂ : Set X} (h₁ : F.IsClosed C₁) (h₂ : F.IsClosed C₂) :
    F.IsClosed (C₁ ∩ C₂) :=
  toNeighborhoodSpace_isClosed_iff.mp
    ((toNeighborhoodSpace_isClosed_iff.mpr h₁).inter (toNeighborhoodSpace_isClosed_iff.mpr h₂))

/-- Classical closure of `F`-closed sets under binary unions. -/
theorem IsClosed.union {C₁ C₂ : Set X} (h₁ : F.IsClosed C₁) (h₂ : F.IsClosed C₂) :
    F.IsClosed (C₁ ∪ C₂) := by
  rw [isClosed_iff, closure_union]
  exact union_subset_union (isClosed_iff.mp h₁) (isClosed_iff.mp h₂)

/-- Arbitrary intersections of `F`-closed sets are `F`-closed. -/
theorem isClosed_sInter {𝒞 : Set (Set X)} (h : ∀ C ∈ 𝒞, F.IsClosed C) : F.IsClosed (⋂₀ 𝒞) :=
  toNeighborhoodSpace_isClosed_iff.mp
    (BishopNeighborhoodSpace.isClosed_sInter fun C hC ↦
      toNeighborhoodSpace_isClosed_iff.mpr (h C hC))

/-- Indexed intersections of `F`-closed sets are `F`-closed. -/
theorem isClosed_iInter {α : Sort*} {C : α → Set X} (h : ∀ a, F.IsClosed (C a)) :
    F.IsClosed (⋂ a, C a) :=
  toNeighborhoodSpace_isClosed_iff.mp
    (BishopNeighborhoodSpace.isClosed_iInter fun a ↦ toNeighborhoodSpace_isClosed_iff.mpr (h a))

/-- Monotonicity of closedness along `F₁ ≤ F₂`. -/
theorem IsClosed.mono {F₁ F₂ : BishopTopology X} (hF : F₁ ≤ F₂) {C : Set X} (hC : F₁.IsClosed C) :
    F₂.IsClosed C :=
  (closure_anti hF C).trans hC
end NeighborhoodBasic

section BicReal

/-- A subset `O ⊆ ℝ` is `bicReal`-open if and only if `O` is open in the standard Euclidean
topology on `ℝ`. -/
@[simp] theorem bicReal_isOpen_iff {O : Set ℝ} : bicReal.IsOpen O ↔ _root_.IsOpen O := by
  rw [isOpen_iff]
  refine ⟨fun hO ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_, fun hO x hx ↦ ?_⟩
  · obtain ⟨φ, hφ, hφx, hφO⟩ := hO x hx
    exact ⟨posSet φ, hφO, isOpen_Ioi.preimage (mem_bicReal_iff_continuous.mp hφ), hφx⟩
  · obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO x hx
    refine ⟨fun t ↦ r - |t - x|,
      mem_bicReal_iff_continuous.mpr (by fun_prop), by simp [hr], fun t ht ↦ hrO ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    linarith [mem_posSet_iff.mp ht]

/-- `bicReal.toTopologicalSpace` is equal to the standard Euclidean `TopologicalSpace ℝ`. -/
theorem bicReal_toTopologicalSpace :
    bicReal.toTopologicalSpace = (inferInstance : TopologicalSpace ℝ) :=
  TopologicalSpace.ext <| funext fun _ ↦
    propext (bicReal.toTopologicalSpace_isOpen_iff.trans bicReal_isOpen_iff)

/-- `bicReal`-closure on `ℝ` coincides with standard Euclidean topological closure. -/
@[simp] theorem bicReal_closure_eq (C : Set ℝ) : bicReal.closure C = _root_.closure C := by
  rw [← bicReal.closure_eq_topologicalClosure C, bicReal_toTopologicalSpace]

/-- `bicReal`-closedness on `ℝ` coincides with standard Euclidean closedness. -/
@[simp] theorem bicReal_isClosed_iff {C : Set ℝ} : bicReal.IsClosed C ↔ _root_.IsClosed C := by
  rw [← bicReal.isClosed_iff_topologicalIsClosed, bicReal_toTopologicalSpace]

end BicReal

section Morphisms
variable {X : Type u} {Y : Type v} {F : BishopTopology X} {G : BishopTopology Y}

/-- Every Bishop morphism `h ∈ Mor(F, G)` is neighborhood-continuous from `F.toNeighborhoodSpace`
to `G.toNeighborhoodSpace`. -/
theorem IsMor.isContinuous_toNeighborhoodSpace {h : X → Y} (hh : F.IsMor G h) :
    F.toNeighborhoodSpace.IsContinuous G.toNeighborhoodSpace h := by
  rw [BishopNeighborhoodSpace.isContinuous_iff]
  intro g
  rw [toNeighborhoodSpace_nbhd, ← posSet_comp, toNeighborhoodSpace_isOpen_iff]
  exact F.isOpen_posSet (isMor_iff.mp hh g.1 g.2)

/-- Every Bishop morphism `h ∈ Mor(F, G)` is continuous between `F.toTopologicalSpace` and
`G.toTopologicalSpace`. -/
theorem IsMor.continuous_toTopologicalSpace {h : X → Y} (hh : F.IsMor G h) :
    @Continuous X Y F.toTopologicalSpace G.toTopologicalSpace h := by
  let _ : TopologicalSpace X := F.toTopologicalSpace
  let _ : TopologicalSpace Y := G.toTopologicalSpace
  refine continuous_def.mpr fun V hV ↦ ?_
  rw [F.toTopologicalSpace_isOpen_iff]
  rw [G.toTopologicalSpace_isOpen_iff] at hV
  exact toNeighborhoodSpace_isOpen_iff.mp
    (hh.isContinuous_toNeighborhoodSpace.isOpen_preimage (toNeighborhoodSpace_isOpen_iff.mpr hV))

/-- Preimages of `G`-open sets along `h ∈ Mor(F, G)` are `F`-open. -/
theorem IsMor.isOpen_preimage {h : X → Y} (hh : F.IsMor G h) {V : Set Y} (hV : G.IsOpen V) :
    F.IsOpen (h ⁻¹' V) :=
  toNeighborhoodSpace_isOpen_iff.mp
    (hh.isContinuous_toNeighborhoodSpace.isOpen_preimage (toNeighborhoodSpace_isOpen_iff.mpr hV))

/-- Every Bishop morphism `h ∈ Mor(F, G)` satisfies `h '' F.closure A ⊆ G.closure (h '' A)`. -/
theorem IsMor.image_closure_subset {h : X → Y} (hh : F.IsMor G h) (A : Set X) :
    h '' F.closure A ⊆ G.closure (h '' A) := by
  simpa only [toNeighborhoodSpace_closure_eq] using
    hh.isContinuous_toNeighborhoodSpace.image_closure_subset A

/-- Preimages of `G`-closed sets along `h ∈ Mor(F, G)` are `F`-closed. -/
theorem IsMor.isClosed_preimage {h : X → Y} (hh : F.IsMor G h) {D : Set Y} (hD : G.IsClosed D) :
    F.IsClosed (h ⁻¹' D) :=
  toNeighborhoodSpace_isClosed_iff.mp
    (hh.isContinuous_toNeighborhoodSpace.isClosed_preimage
      (toNeighborhoodSpace_isClosed_iff.mpr hD))

/-- Bishop morphisms are strongly extensional with respect to apartness: `G.Apart (h x) (h y)`
implies `F.Apart x y`. -/
theorem IsMor.apart_of_apart {h : X → Y} (hh : F.IsMor G h) {x y : X}
    (hxy : G.Apart (h x) (h y)) : F.Apart x y := by
  obtain ⟨g, hg, hne⟩ := apart_iff.mp hxy
  exact apart_iff.mpr ⟨g ∘ h, isMor_iff.mp hh g hg, hne⟩

end Morphisms

section ZeroAndSublevelSets
variable {X : Type u} {F : BishopTopology X}

/-- For every `f ∈ F`, the complement `(posSet f)ᶜ` is `F`-closed in `X`. -/
theorem isClosed_compl_posSet {f : X → ℝ} (hf : f ∈ F) : F.IsClosed (posSet f)ᶜ := by
  rw [isClosed_iff]
  intro x hx hpos
  obtain ⟨c, hc, hfc⟩ := mem_closure_iff.mp hx f hf (mem_posSet_iff.mp hpos)
  exact hc (mem_posSet_iff.mpr hfc)

/-- For every `f ∈ F`, the non-positivity set `{x : X | f x ≤ 0}` is `F`-closed in `X`. -/
theorem isClosed_setOf_nonpos {f : X → ℝ} (hf : f ∈ F) : F.IsClosed {x : X | f x ≤ 0} :=
  compl_posSet_eq f ▸ F.isClosed_compl_posSet hf

/-- For every `f ∈ F`, the non-negativity set `{x : X | 0 ≤ f x}` is `F`-closed in `X`. -/
theorem isClosed_setOf_nonneg {f : X → ℝ} (hf : f ∈ F) : F.IsClosed {x : X | 0 ≤ f x} := by
  have heq : {x : X | 0 ≤ f x} = (posSet (-f))ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_posSet_iff, Pi.neg_apply, not_lt, neg_nonpos]
  exact heq ▸ F.isClosed_compl_posSet (F.neg_mem hf)

/-- For every `f ∈ F`, the zero set `zeroSet f = {x : X | f x = 0}` is `F`-closed in `X`. -/
theorem isClosed_zeroSet {f : X → ℝ} (hf : f ∈ F) : F.IsClosed (zeroSet f) := by
  rw [zeroSet_eq_compl_posSet_inter_compl_posSet_neg]
  exact (F.isClosed_compl_posSet hf).inter (F.isClosed_compl_posSet (F.neg_mem hf))

/-- Strict sublevel/comparison sets `{x : X | f x < g x}` of `f, g ∈ F` are `F`-open. -/
theorem isOpen_setOf_lt {f g : X → ℝ} (hf : f ∈ F) (hg : g ∈ F) :
    F.IsOpen {x : X | f x < g x} := by
  have heq : {x : X | f x < g x} = posSet (g - f) := by
    ext x; simp only [mem_ofPred_eq, mem_posSet_iff, Pi.sub_apply, sub_pos]
  exact heq ▸ F.isOpen_posSet (F.sub_mem hg hf)

/-- Weak comparison sets `{x : X | f x ≤ g x}` of `f, g ∈ F` are `F`-closed. -/
theorem isClosed_setOf_le {f g : X → ℝ} (hf : f ∈ F) (hg : g ∈ F) :
    F.IsClosed {x : X | f x ≤ g x} := by
  have heq : {x : X | f x ≤ g x} = {x : X | (f - g) x ≤ 0} := by
    ext x; simp only [mem_ofPred_eq, Pi.sub_apply, sub_nonpos]
  exact heq ▸ F.isClosed_setOf_nonpos (F.sub_mem hf hg)

/-- Equalizer sets `{x : X | f x = g x}` of `f, g ∈ F` are `F`-closed. -/
theorem isClosed_setOf_eq {f g : X → ℝ} (hf : f ∈ F) (hg : g ∈ F) :
    F.IsClosed {x : X | f x = g x} := by
  have heq : {x : X | f x = g x} = zeroSet (f - g) := by
    ext x; simp only [mem_ofPred_eq, mem_zeroSet_iff, Pi.sub_apply, sub_eq_zero]
  exact heq ▸ F.isClosed_zeroSet (F.sub_mem hf hg)

end ZeroAndSublevelSets

/-! ### Trivial (`const`) and discrete (`top`) Bishop topologies -/

section ConstAndTop
variable {X : Type u}

/-- In the trivial Bishop topology `const X`, the closure of any nonempty subset `C ⊆ X` is
`Set.univ`. -/
theorem const_closure_of_nonempty {C : Set X} (hC : C.Nonempty) :
    (const X).closure C = Set.univ := by
  obtain ⟨c₀, hc₀⟩ := hC
  refine eq_univ_of_forall fun x ↦ mem_closure_iff.mpr ?_
  rintro _ ⟨a, rfl⟩ ha; exact ⟨c₀, hc₀, ha⟩

/-- A subset `O ⊆ X` is `(const X)`-open if and only if `O = ∅` or `O = Set.univ`. -/
theorem const_isOpen_iff {O : Set X} : (const X).IsOpen O ↔ O = ∅ ∨ O = Set.univ := by
  refine ⟨fun hO ↦ ?_, ?_⟩
  · by_cases hne : O.Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨_, ⟨c, rfl⟩, hc, hcO⟩ := isOpen_iff.mp hO x hx
      simp only [Function.const_apply] at hc
      rw [posSet_const_of_pos hc, univ_subset_iff] at hcO; exact Or.inr hcO
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)
  · rintro (rfl | rfl)
    · exact (const X).isOpen_empty
    · exact (const X).isOpen_univ

/-- A subset `C ⊆ X` is `(const X)`-closed if and only if `C = ∅` or `C = Set.univ`. -/
theorem const_isClosed_iff {C : Set X} : (const X).IsClosed C ↔ C = ∅ ∨ C = Set.univ := by
  refine ⟨fun hC ↦ ?_, ?_⟩
  · by_cases hne : C.Nonempty
    · have huniv := const_closure_of_nonempty hne
      rw [isClosed_iff, huniv, univ_subset_iff] at hC; exact Or.inr hC
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)
  · rintro (rfl | rfl)
    · exact (const X).isClosed_empty
    · exact (const X).isClosed_univ

/-- No two points of `X` are apart in the constant Bishop topology `const X`. -/
@[simp] theorem const_not_apart (x y : X) : ¬ (const X).Apart x y := by
  rintro ⟨_, ⟨c, rfl⟩, hne⟩; exact hne rfl

/-- `const X` is separating if and only if `X` is a subsingleton. -/
theorem const_isSeparating_iff : (const X).IsSeparating ↔ Subsingleton X := by
  rw [isSeparating_iff, subsingleton_iff]
  refine ⟨fun h x y ↦ h ?_, fun h x y _ ↦ h x y⟩
  rintro _ ⟨c, rfl⟩; rfl

/-- Every subset `O ⊆ X` is open in the discrete Bishop topology `top X`. -/
@[simp] theorem top_isOpen (O : Set X) : (top X).IsOpen O := by
  classical
  rw [isOpen_iff]; intro x hx
  refine ⟨fun y ↦ if y = x then 1 else 0, mem_top _, by simp, fun y hy ↦ ?_⟩
  rw [mem_posSet_iff] at hy
  split_ifs at hy with hyx
  · exact hyx ▸ hx
  · exact absurd hy (lt_irrefl 0)

/-- In the discrete Bishop topology `top X`, every subset equals its closure. -/
@[simp] theorem top_closure_eq (C : Set X) : (top X).closure C = C := by
  classical
  refine Subset.antisymm (fun x hx ↦ ?_) ((top X).subset_closure C)
  by_contra hxC
  obtain ⟨c, hcC, hpos⟩ :=
    mem_closure_iff.mp hx (fun y ↦ if y = x then 1 else 0) (mem_top _) (by simp)
  split_ifs at hpos with hcx
  · exact hxC (hcx ▸ hcC)
  · exact lt_irrefl 0 hpos

/-- Every subset `C ⊆ X` is closed in the discrete Bishop topology `top X`. -/
@[simp] theorem top_isClosed (C : Set X) : (top X).IsClosed C := by
  rw [isClosed_iff, top_closure_eq]

@[simp] theorem top_apart_iff {x y : X} : (top X).Apart x y ↔ x ≠ y := by
  classical
  refine ⟨Apart.ne, fun hxy ↦ apart_iff.mpr ⟨fun z ↦ if z = x then 1 else 0, mem_top _, ?_⟩⟩
  simp [Ne.symm hxy]

/-- The discrete Bishop topology `top X` is separating on every type `X`. -/
@[simp] theorem isSeparating_top (X : Type u) : (top X).IsSeparating := by
  classical
  intro x y hxy; by_contra hne
  have heq := hxy (fun z ↦ if z = x then 1 else 0) (mem_top _)
  simp [Ne.symm hne] at heq
end ConstAndTop

/-! ### Optimality of the `F`-complement -/

section FComplement
variable {X : Type u} {F : BishopTopology X}

/-- The `F`-complement `F.fCompl C` of any subset `C ⊆ X` is `F`-open. -/
theorem isOpen_fCompl (F : BishopTopology X) (C : Set X) : F.IsOpen (F.fCompl C) := by
  rw [isOpen_iff]; intro x hx
  obtain ⟨f, hfF, hfx, hfC⟩ := mem_fCompl_iff.mp hx
  exact ⟨f, hfF, hfx, fun u hu ↦ mem_fCompl_iff.mpr ⟨f, hfF, mem_posSet_iff.mp hu, hfC⟩⟩

/-- The `F`-complement `F.fCompl C` is disjoint from `C`, i.e., `F.fCompl C ⊆ Cᶜ`. -/
theorem fCompl_subset_compl (F : BishopTopology X) (C : Set X) : F.fCompl C ⊆ Cᶜ := by
  intro x hx hxC
  obtain ⟨f, _, hfx, hfC⟩ := mem_fCompl_iff.mp hx
  exact hfx.ne' (hfC x hxC)

/-- Optimality of `F.fCompl C`: every `F`-open subset `O ⊆ Cᶜ` satisfies `O ⊆ F.fCompl C`. Thus
`F.fCompl C` is the largest `F`-open subset of `X` disjoint from `C`. -/
theorem subset_fCompl_of_isOpen_subset_compl {O C : Set X} (hO : F.IsOpen O) (hOC : O ⊆ Cᶜ) :
    O ⊆ F.fCompl C := by
  intro x hxO
  obtain ⟨g, hgF, hgx, hgO⟩ := isOpen_iff.mp hO x hxO
  refine mem_fCompl_iff.mpr ⟨g ⊔ 0, F.sup_mem hgF F.zero_mem, ?_, fun c hcC ↦ ?_⟩
  · simp only [Pi.sup_apply, Pi.zero_apply, lt_sup_iff]; exact Or.inl hgx
  · simp only [Pi.sup_apply, Pi.zero_apply]
    refine sup_eq_right.mpr ?_; by_contra hnot
    exact hOC (hgO (mem_posSet_iff.mpr (lt_of_not_ge hnot))) hcC

/-- `F.fCompl` is antitone with respect to subset inclusion. -/
theorem fCompl_anti {C₁ C₂ : Set X} (h : C₁ ⊆ C₂) : F.fCompl C₂ ⊆ F.fCompl C₁ := by
  intro x hx
  obtain ⟨f, hfF, hfx, hfC₂⟩ := mem_fCompl_iff.mp hx
  exact mem_fCompl_iff.mpr ⟨f, hfF, hfx, fun c hc₁ ↦ hfC₂ c (h hc₁)⟩

/-- `F.fCompl C` equals the topological interior of `Cᶜ` in `F.toTopologicalSpace`. -/
theorem fCompl_eq_interior_compl (F : BishopTopology X) (C : Set X) :
    F.fCompl C = @interior X F.toTopologicalSpace Cᶜ := by
  let _ : TopologicalSpace X := F.toTopologicalSpace
  refine Subset.antisymm
    (interior_maximal (F.fCompl_subset_compl C)
      (F.toTopologicalSpace_isOpen_iff.mpr (F.isOpen_fCompl C)))
    (subset_fCompl_of_isOpen_subset_compl
      (F.toTopologicalSpace_isOpen_iff.mp isOpen_interior) interior_subset)

/-- Classical complete-regularity corollary: for every `F`-closed subset `C ⊆ X`, its affirmative
`F`-complement equals its set-theoretic complement `Cᶜ`. -/
theorem IsClosed.fCompl_eq_compl {C : Set X} (hC : F.IsClosed C) : F.fCompl C = Cᶜ :=
  Subset.antisymm (F.fCompl_subset_compl C)
    (subset_fCompl_of_isOpen_subset_compl hC.isOpen_compl Subset.rfl)

/-- Classical point-to-closed separation: if `C ⊆ X` is `F`-closed and `x ∉ C`, then
`x ∈ F.fCompl C` (there exists `f ∈ F` with `0 < f x` vanishing on `C`). -/
theorem mem_fCompl_of_isClosed_notMem {C : Set X} {x : X} (hC : F.IsClosed C) (hx : x ∉ C) :
    x ∈ F.fCompl C :=
  hC.fCompl_eq_compl.symm ▸ hx

@[simp] theorem top_fCompl_eq (C : Set X) : (top X).fCompl C = Cᶜ :=
  (top_isClosed C).fCompl_eq_compl
end FComplement

/-! ### Normalized separation, tightness of apartness, closed singletons, and Hausdorffness -/

section Separation
variable {X : Type u} {F : BishopTopology X}

/-- Normalized `[0, 1]` separation characterization of `F`-apartness: `F.Apart x y` holds iff
there exists `f ∈ F` taking values in `[0, 1]` with `f x = 1` and `f y = 0`. -/
theorem apart_iff_exists_unit_sep {x y : X} :
    F.Apart x y ↔ ∃ f ∈ F, (∀ z : X, 0 ≤ f z ∧ f z ≤ 1) ∧ f x = 1 ∧ f y = 0 := by
  refine ⟨fun hxy ↦ ?_, fun ⟨f, hf, _, hfx, hfy⟩ ↦ apart_iff.mpr ⟨f, hf, by linarith⟩⟩
  obtain ⟨g, hg, hgxy⟩ := apart_iff.mp hxy
  set d : ℝ := |g x - g y|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hgxy)
  let φ : ℝ → ℝ := fun t ↦ min 1 (max 0 (d⁻¹ * |t - g y|))
  have hφ : Continuous φ := by fun_prop
  refine ⟨φ ∘ g, F.continuous_comp_mem hφ hg, fun z ↦ ?_, ?_, ?_⟩
  · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  · change min 1 (max 0 (d⁻¹ * d)) = 1
    rw [inv_mul_cancel₀ hd.ne', max_eq_right zero_le_one, min_self]
  · simp [φ]

/-- On `(ℝ, bicReal)`, two real numbers are `bicReal`-apart if and only if they are unequal. -/
@[simp] theorem bicReal_apart_iff {a b : ℝ} : bicReal.Apart a b ↔ a ≠ b :=
  ⟨Apart.ne, fun hab ↦ apart_iff.mpr ⟨_root_.id, mem_bicReal_iff_continuous.mpr continuous_id, hab⟩⟩

/-- The Euclidean Bishop topology `bicReal` on `ℝ` is separating. -/
@[simp] theorem isSeparating_bicReal : bicReal.IsSeparating :=
  fun _ _ h ↦ h _root_.id (mem_bicReal_iff_continuous.mpr continuous_id)

/-- `F` is separating if and only if the apartness relation `F.Apart` is tight. -/
theorem isSeparating_iff_apart_tight :
    F.IsSeparating ↔ ∀ x y : X, ¬ F.Apart x y → x = y := by
  rw [isSeparating_iff]
  refine ⟨fun h x y hnot ↦ h fun f hf ↦ ?_, fun h x y hfg ↦ h x y ?_⟩
  · by_contra hne
    exact hnot (apart_iff.mpr ⟨f, hf, hne⟩)
  · rintro ⟨f, hf, hne⟩
    exact hne (hfg f hf)

/-- `F` is separating if and only if every singleton `{x}` (`x : X`) is `F`-closed in `X`. -/
theorem isSeparating_iff_forall_isClosed_singleton :
    F.IsSeparating ↔ ∀ x : X, F.IsClosed ({x} : Set X) := by
  refine ⟨fun hsep x y hy ↦ ?_, fun hsing ↦ isSeparating_iff.mpr fun {x y} hxy ↦ ?_⟩
  · rw [mem_singleton_iff]
    refine isSeparating_iff_apart_tight.mp hsep y x fun hyx ↦ ?_
    obtain ⟨f, hf, _, hfy, hfx⟩ := apart_iff_exists_unit_sep.mp hyx
    obtain ⟨c, hc, hfc⟩ := mem_closure_iff.mp hy f hf (by linarith)
    rw [mem_singleton_iff.mp hc, hfx] at hfc
    exact lt_irrefl 0 hfc
  · have hy : y ∈ F.closure ({x} : Set X) :=
      mem_closure_iff.mpr fun f hf hfy ↦ ⟨x, mem_singleton x, (hxy f hf).symm ▸ hfy⟩
    exact (mem_singleton_iff.mp (hsing x hy)).symm

/-- Every singleton in a separating Bishop topology is `F`-closed. -/
theorem IsSeparating.isClosed_singleton (hsep : F.IsSeparating) (x : X) :
    F.IsClosed ({x} : Set X) :=
  isSeparating_iff_forall_isClosed_singleton.mp hsep x

/-- Tightness of `F.Apart` is equivalent to `F`-closedness of all singletons in `X`. -/
theorem apart_tight_iff_forall_isClosed_singleton :
    (∀ x y : X, ¬ F.Apart x y → x = y) ↔ ∀ x : X, F.IsClosed ({x} : Set X) :=
  isSeparating_iff_apart_tight.symm.trans isSeparating_iff_forall_isClosed_singleton

/-- Equivalence of point separation, tightness of `F.Apart`, and `F`-closedness of singletons. -/
theorem isSeparating_tfae (F : BishopTopology X) :
    List.TFAE [F.IsSeparating, ∀ x y : X, ¬ F.Apart x y → x = y,
      ∀ x : X, F.IsClosed ({x} : Set X)] :=
  List.tfae_of_forall (b := F.IsSeparating) fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Iff.rfl
    · exact F.isSeparating_iff_apart_tight.symm
    · exact F.isSeparating_iff_forall_isClosed_singleton.symm

/-- If `F` is separating, then the induced topological space `F.toTopologicalSpace` is Hausdorff
(`T2Space`). -/
theorem t2Space_toTopologicalSpace_of_isSeparating (hsep : F.IsSeparating) :
    @T2Space X F.toTopologicalSpace := by
  let _ : TopologicalSpace X := F.toTopologicalSpace
  refine ⟨fun {x y} hxy ↦ ?_⟩
  have hap : F.Apart x y := by
    by_contra hnot; exact hxy (isSeparating_iff_apart_tight.mp hsep x y hnot)
  obtain ⟨f, hf, _, hfx, hfy⟩ := apart_iff_exists_unit_sep.mp hap
  have hu : f - Function.const X (1 / 2) ∈ F := F.sub_mem hf (F.const_mem (1 / 2))
  have hv : Function.const X (1 / 2) - f ∈ F := F.sub_mem (F.const_mem (1 / 2)) hf
  refine ⟨posSet (f - Function.const X (1 / 2)), posSet (Function.const X (1 / 2) - f),
    F.toTopologicalSpace_isOpen_iff.mpr (F.isOpen_posSet hu),
    F.toTopologicalSpace_isOpen_iff.mpr (F.isOpen_posSet hv), ?_, ?_,
    Set.disjoint_left.mpr fun z hzu hzv ↦ ?_⟩
  · simp only [mem_posSet_iff, Pi.sub_apply, Function.const_apply]; linarith
  · simp only [mem_posSet_iff, Pi.sub_apply, Function.const_apply]; linarith
  · simp only [mem_posSet_iff, Pi.sub_apply, Function.const_apply] at hzu hzv; linarith

/-- Conversely, if `F.toTopologicalSpace` is `T₁`, then `F` is separating. -/
theorem isSeparating_of_t1Space_toTopologicalSpace (ht1 : @T1Space X F.toTopologicalSpace) :
    F.IsSeparating := by
  let _ : TopologicalSpace X := F.toTopologicalSpace
  exact isSeparating_iff_forall_isClosed_singleton.mpr fun x ↦
    F.isClosed_iff_topologicalIsClosed.mp isClosed_singleton

/-- `F.toTopologicalSpace` is Hausdorff (`T2Space`) if and only if `F` is separating. -/
theorem t2Space_toTopologicalSpace_iff :
    @T2Space X F.toTopologicalSpace ↔ F.IsSeparating := by
  let _ : TopologicalSpace X := F.toTopologicalSpace
  exact ⟨fun _ ↦ isSeparating_of_t1Space_toTopologicalSpace inferInstance,
    t2Space_toTopologicalSpace_of_isSeparating⟩

end Separation

/-! ### Bounded subtopology agreement -/

section BoundedAgreement
variable {X : Type u} {F : BishopTopology X}

private theorem exists_bounded_unit_cutoff {f : X → ℝ} (hf : f ∈ F) :
    ∃ g ∈ F.bounded, posSet g = posSet f ∧ zeroSet f ⊆ zeroSet g := by
  let φ : ℝ → ℝ := fun t ↦ min 1 (max 0 t)
  have hφ : Continuous φ := by fun_prop
  refine ⟨φ ∘ f, mem_bounded_iff.mpr ⟨F.continuous_comp_mem hφ hf, 1, zero_le_one, fun x ↦ ?_⟩,
    ?_, fun x hx ↦ ?_⟩
  · exact abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans
      (le_min zero_le_one (le_max_left _ _)), min_le_left _ _⟩
  · ext x; simp only [mem_posSet_iff, Function.comp_apply, φ, lt_min_iff, lt_max_iff, lt_irrefl,
      false_or, zero_lt_one, true_and]
  · simp only [mem_zeroSet_iff] at hx ⊢; simp [φ, hx]

@[simp] theorem bounded_isOpen_iff {O : Set X} : F.bounded.IsOpen O ↔ F.IsOpen O := by
  refine ⟨fun h ↦ h.mono F.bounded_le, fun h ↦ isOpen_iff.mpr fun x hx ↦ ?_⟩
  obtain ⟨f, hf, hfx, hfO⟩ := isOpen_iff.mp h x hx
  obtain ⟨g, hg, hgf, _⟩ := exists_bounded_unit_cutoff hf
  exact ⟨g, hg, mem_posSet_iff.mp (hgf ▸ mem_posSet_iff.mpr hfx), hgf ▸ hfO⟩

@[simp] theorem bounded_closure_eq (F : BishopTopology X) (C : Set X) :
    F.bounded.closure C = F.closure C := by
  refine Subset.antisymm (fun x hx ↦ mem_closure_iff.mpr fun f hf hfx ↦ ?_)
    (closure_anti F.bounded_le C)
  obtain ⟨g, hg, hgf, _⟩ := exists_bounded_unit_cutoff hf
  obtain ⟨c, hcC, hgc⟩ :=
    mem_closure_iff.mp hx g hg (mem_posSet_iff.mp (hgf ▸ mem_posSet_iff.mpr hfx))
  exact ⟨c, hcC, mem_posSet_iff.mp (hgf ▸ mem_posSet_iff.mpr hgc)⟩

@[simp] theorem bounded_isClosed_iff {C : Set X} : F.bounded.IsClosed C ↔ F.IsClosed C := by
  rw [isClosed_iff, isClosed_iff, bounded_closure_eq]

@[simp] theorem bounded_fCompl_eq (F : BishopTopology X) (C : Set X) :
    F.bounded.fCompl C = F.fCompl C := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨f, hf, hfx, hfC⟩ := mem_fCompl_iff.mp hx
    exact mem_fCompl_iff.mpr ⟨f, F.bounded_le hf, hfx, hfC⟩
  · obtain ⟨f, hf, hfx, hfC⟩ := mem_fCompl_iff.mp hx
    obtain ⟨g, hg, hgf, hzero⟩ := exists_bounded_unit_cutoff hf
    exact mem_fCompl_iff.mpr ⟨g, hg, mem_posSet_iff.mp (hgf ▸ mem_posSet_iff.mpr hfx),
      fun c hc ↦ hzero (hfC c hc)⟩

@[simp] theorem bounded_apart_iff {x y : X} : F.bounded.Apart x y ↔ F.Apart x y := by
  refine ⟨fun ⟨f, hf, hne⟩ ↦ apart_iff.mpr ⟨f, F.bounded_le hf, hne⟩, fun hxy ↦ ?_⟩
  obtain ⟨f, hf, hbd, hfx, hfy⟩ := apart_iff_exists_unit_sep.mp hxy
  refine apart_iff.mpr ⟨f, mem_bounded_iff.mpr ⟨hf, 1, zero_le_one, fun z ↦ ?_⟩, by linarith⟩
  exact abs_le.mpr ⟨by linarith [(hbd z).1], (hbd z).2⟩

@[simp] theorem bounded_isSeparating_iff : F.bounded.IsSeparating ↔ F.IsSeparating := by
  simp only [isSeparating_iff_apart_tight, bounded_apart_iff]
end BoundedAgreement

/-! ### Products of closed sets and product separation -/

section Products
variable {X : Type u} {Y : Type v} {F : BishopTopology X} {G : BishopTopology Y}

/-- Inclusion `(F.prod G).closure (C ×ˢ D) ⊆ F.closure C ×ˢ G.closure D` for arbitrary subsets
`C ⊆ X` and `D ⊆ Y`. -/
theorem closure_prod_subset (F : BishopTopology X) (G : BishopTopology Y) (C : Set X)
    (D : Set Y) : (F.prod G).closure (C ×ˢ D) ⊆ F.closure C ×ˢ G.closure D := by
  rintro ⟨x, y⟩ hxy
  refine ⟨mem_closure_iff.mpr fun f hf hfx ↦ ?_, mem_closure_iff.mpr fun g hg hgy ↦ ?_⟩
  · obtain ⟨⟨c, _⟩, ⟨hcC, _⟩, hfc⟩ :=
      mem_closure_iff.mp hxy (f ∘ Prod.fst) (comp_fst_mem_prod hf) hfx
    exact ⟨c, hcC, hfc⟩
  · obtain ⟨⟨_, d⟩, ⟨_, hdD⟩, hgd⟩ :=
      mem_closure_iff.mp hxy (g ∘ Prod.snd) (comp_snd_mem_prod hg) hgy
    exact ⟨d, hdD, hgd⟩

/-- Product closure identity: `(F.prod G).closure (C ×ˢ D) = F.closure C ×ˢ G.closure D`. -/
theorem closure_prod_eq (F : BishopTopology X) (G : BishopTopology Y) (C : Set X) (D : Set Y) :
    (F.prod G).closure (C ×ˢ D) = F.closure C ×ˢ G.closure D := by
  refine Subset.antisymm (closure_prod_subset F G C D) ?_
  rintro ⟨x, y⟩ ⟨hxC, hyD⟩
  refine mem_closure_iff.mpr fun φ hφ hφxy ↦ ?_
  obtain ⟨c, hcC, hφcy⟩ := mem_closure_iff.mp hxC (fun u ↦ φ (u, y)) (sliceLeft_mem hφ y) hφxy
  obtain ⟨d, hdD, hφcd⟩ := mem_closure_iff.mp hyD (fun v ↦ φ (c, v)) (sliceRight_mem hφ c) hφcy
  exact ⟨(c, d), ⟨hcC, hdD⟩, hφcd⟩

/-- Products of open subsets are open in `F.prod G`. -/
theorem IsOpen.prod {U : Set X} {V : Set Y} (hU : F.IsOpen U) (hV : G.IsOpen V) :
    (F.prod G).IsOpen (U ×ˢ V) := by
  have heq : U ×ˢ V = Prod.fst ⁻¹' U ∩ Prod.snd ⁻¹' V := rfl
  exact heq ▸ ((isMor_fst F G).isOpen_preimage hU).inter ((isMor_snd F G).isOpen_preimage hV)

/-- If `C ⊆ X` is `F`-closed and `D ⊆ Y` is `G`-closed, then `C ×ˢ D` is `(F.prod G)`-closed in
`X × Y`. -/
theorem IsClosed.prod {C : Set X} {D : Set Y} (hC : F.IsClosed C) (hD : G.IsClosed D) :
    (F.prod G).IsClosed (C ×ˢ D) :=
  (closure_prod_subset F G C D).trans (prod_mono (isClosed_iff.mp hC) (isClosed_iff.mp hD))

/-- Apartness in a binary product Bishop topology: `(F.prod G).Apart p q` iff `F.Apart p.1 q.1` or
`G.Apart p.2 q.2`. -/
theorem prod_apart_iff {p q : X × Y} :
    (F.prod G).Apart p q ↔ F.Apart p.1 q.1 ∨ G.Apart p.2 q.2 := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  refine ⟨fun hpq ↦ ?_, ?_⟩
  · obtain ⟨φ, hφ, hne⟩ := apart_iff.mp hpq
    rcases ne_or_eq (φ (x₁, y₁)) (φ (x₂, y₁)) with h1 | h1
    · exact Or.inl (apart_iff.mpr ⟨fun u ↦ φ (u, y₁), sliceLeft_mem hφ y₁, h1⟩)
    · exact Or.inr (apart_iff.mpr ⟨fun v ↦ φ (x₂, v), sliceRight_mem hφ x₂,
        fun h2 ↦ hne (h1.trans h2)⟩)
  · rintro (⟨f, hf, hne⟩ | ⟨g, hg, hne⟩)
    · exact apart_iff.mpr ⟨f ∘ Prod.fst, comp_fst_mem_prod hf, hne⟩
    · exact apart_iff.mpr ⟨g ∘ Prod.snd, comp_snd_mem_prod hg, hne⟩

/-- Binary products of separating Bishop topologies are separating. -/
theorem IsSeparating.prod (hF : F.IsSeparating) (hG : G.IsSeparating) :
    (F.prod G).IsSeparating :=
  isSeparating_iff.mpr fun {_ _} hpq ↦ Prod.ext
    (isSeparating_iff.mp hF fun f hf ↦ hpq (f ∘ Prod.fst) (comp_fst_mem_prod hf))
    (isSeparating_iff.mp hG fun g hg ↦ hpq (g ∘ Prod.snd) (comp_snd_mem_prod hg))

/-- Induced Bishop topologies along injective maps preserve point separation. -/
theorem IsSeparating.induced {A : Type w} {ι : A → X} (hF : F.IsSeparating) (hι : Injective ι) :
    (F.induced ι).IsSeparating :=
  isSeparating_iff.mpr fun {_ _} hab ↦ hι <|
    isSeparating_iff.mp hF fun f hf ↦ hab (f ∘ ι) (isMor_iff.mp (isMor_induced ι F) f hf)

/-- Subspace Bishop topologies of separating Bishop topologies are separating. -/
theorem IsSeparating.subspace (hF : F.IsSeparating) (S : Set X) :
    (F.subspace S).IsSeparating :=
  subspace_def F S ▸ hF.induced Subtype.val_injective

end Products

end BishopTopology

/-! ### Preservation of open sets, closures, closed sets, and separation by `BishopEquiv` -/

namespace BishopEquiv
variable {X : Type u} {Y : Type v} {F : BishopTopology X} {G : BishopTopology Y}

private theorem image_eq_symm_preimage (e : BishopEquiv F G) (S : Set X) :
    e '' S = e.symm ⁻¹' S := by
  ext y; simp only [mem_image, mem_preimage]
  exact ⟨by rintro ⟨x, hx, rfl⟩; simpa only [symm_apply_apply] using hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

private theorem symm_preimage_preimage (e : BishopEquiv F G) (S : Set Y) :
    e.symm ⁻¹' (e ⁻¹' S) = S := by
  ext y; simp

/-- A `BishopEquiv` commutes with positive closure under direct image. -/
theorem image_closure_eq (e : BishopEquiv F G) (A : Set X) :
    e '' F.closure A = G.closure (e '' A) := by
  refine Subset.antisymm (e.isMor.image_closure_subset A) fun y hy ↦ ?_
  have hsym := e.symm.isMor.image_closure_subset (e '' A) ⟨y, hy, rfl⟩
  rw [e.symm.image_eq_symm_preimage, symm_symm, preimage_image_eq A (EquivLike.injective e)] at hsym
  exact ⟨e.symm y, hsym, e.apply_symm_apply y⟩

/-- A `BishopEquiv` commutes with positive closure under preimage. -/
theorem preimage_closure_eq (e : BishopEquiv F G) (B : Set Y) :
    e ⁻¹' G.closure B = F.closure (e ⁻¹' B) := by
  rw [← e.symm_symm, ← e.symm.image_eq_symm_preimage, e.symm.image_closure_eq,
    e.symm.image_eq_symm_preimage, symm_symm]

@[simp] theorem isOpen_preimage_iff (e : BishopEquiv F G) {V : Set Y} :
    F.IsOpen (e ⁻¹' V) ↔ G.IsOpen V :=
  ⟨fun hV ↦ e.symm_preimage_preimage V ▸ e.symm.isMor.isOpen_preimage hV,
    e.isMor.isOpen_preimage⟩

@[simp] theorem isOpen_image_iff (e : BishopEquiv F G) {O : Set X} :
    G.IsOpen (e '' O) ↔ F.IsOpen O := by
  rw [e.image_eq_symm_preimage, e.symm.isOpen_preimage_iff]

@[simp] theorem isClosed_preimage_iff (e : BishopEquiv F G) {D : Set Y} :
    F.IsClosed (e ⁻¹' D) ↔ G.IsClosed D :=
  ⟨fun hD ↦ e.symm_preimage_preimage D ▸ e.symm.isMor.isClosed_preimage hD,
    e.isMor.isClosed_preimage⟩

@[simp] theorem isClosed_image_iff (e : BishopEquiv F G) {C : Set X} :
    G.IsClosed (e '' C) ↔ F.IsClosed C := by
  rw [e.image_eq_symm_preimage, e.symm.isClosed_preimage_iff]

@[simp] theorem apart_iff (e : BishopEquiv F G) {x₁ x₂ : X} :
    G.Apart (e x₁) (e x₂) ↔ F.Apart x₁ x₂ :=
  ⟨e.isMor.apart_of_apart, fun h ↦
    e.symm.isMor.apart_of_apart (by simpa only [symm_apply_apply] using h)⟩

/-- Point separation is invariant under Bishop isomorphism. -/
theorem isSeparating_iff (e : BishopEquiv F G) :
    F.IsSeparating ↔ G.IsSeparating := by
  rw [BishopTopology.isSeparating_iff_apart_tight, BishopTopology.isSeparating_iff_apart_tight]
  refine ⟨fun h y₁ y₂ hy ↦ ?_, fun h x₁ x₂ hx ↦ ?_⟩
  · have hx : e.symm y₁ = e.symm y₂ := h (e.symm y₁) (e.symm y₂) (by rwa [e.symm.apart_iff])
    simpa only [apply_symm_apply] using congrArg e hx
  · exact e.toEquiv.injective (h (e x₁) (e x₂) (by rwa [e.apart_iff]))

end BishopEquiv

end PaperLib

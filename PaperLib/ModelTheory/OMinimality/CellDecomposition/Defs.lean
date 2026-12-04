module

public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import PaperLib.ModelTheory.Geometric.OMinimal.DenseLinearOrder
public import PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic

import PaperLib.ModelTheory.OMinimality.Basic

/-!
# Inductive O-Minimal Cells, Cylindrical Decompositions, and Basic Cell Geometry

Binary cell types and their combinatorial dimension and Euler weight
(`FirstOrder.Language.cellTypeDim`, `FirstOrder.Language.cellTypeEuler`), inductive o-minimal cells
(`FirstOrder.Language.IsTypedOMinimalCell`, `FirstOrder.Language.IsOMinimalCell`), cylindrical
cell decompositions over `TauCeti.stackCells` (`FirstOrder.Language.IsOMinimalCellDecomp`),
adaptedness (`FirstOrder.Language.IsAdaptedCellDecomp`), and foundational cell properties:
nonemptiness, projection along `Fin.tail`, parameter definability, local closedness, and definable
connectedness.

## Main declarations

- `FirstOrder.Language.cellTypeDim`, `FirstOrder.Language.cellTypeEuler`.
- `FirstOrder.Language.IsTypedOMinimalCell`, `FirstOrder.Language.IsOMinimalCell`,
  `FirstOrder.Language.IsOMinimalCellDecomp`, `FirstOrder.Language.IsAdaptedCellDecomp`.
- `FirstOrder.Language.IsTypedOMinimalCell.nonempty`,
  `FirstOrder.Language.IsTypedOMinimalCell.image_tail`,
  `FirstOrder.Language.IsTypedOMinimalCell.image_tail_eq`,
  `FirstOrder.Language.IsTypedOMinimalCell.definable`,
  `FirstOrder.Language.IsOMinimalCell.definable`,
  `FirstOrder.Language.IsTypedOMinimalCell.isLocallyClosed`,
  `FirstOrder.Language.IsTypedOMinimalCell.not_exists_definable_open_partition`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder Structure Set Topology

section CellDefs

/-- Combinatorial cell dimension `dim(ι)` of a binary cell type `ι : Fin n → Bool`. -/
def cellTypeDim {n : ℕ} (ι : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ ι i).card

/-- Definitional equality for `FirstOrder.Language.cellTypeDim`. -/
lemma cellTypeDim_def {n : ℕ} (ι : Fin n → Bool) :
    cellTypeDim ι = (Finset.univ.filter fun i ↦ ι i).card := rfl

/-- In dimension `0`, every binary cell type has dimension `0`. -/
@[simp, grind =] theorem cellTypeDim_zero (ι : Fin 0 → Bool) : cellTypeDim ι = 0 := by
  simp [cellTypeDim]

/-- Cons recurrence for `FirstOrder.Language.cellTypeDim`. -/
@[simp, grind =] theorem cellTypeDim_cons {n : ℕ} (b : Bool) (ι : Fin n → Bool) :
    cellTypeDim (Fin.cons b ι) = cellTypeDim ι + (if b then 1 else 0) := by
  rw [cellTypeDim, cellTypeDim, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp [add_comm]

/-- The all-`true` cell type `(true, …, true)` in `Fin n → Bool` has dimension `n`. -/
@[simp, grind =] theorem cellTypeDim_true (n : ℕ) : cellTypeDim (fun _ : Fin n ↦ true) = n := by
  simp [cellTypeDim]

/-- The combinatorial dimension of `ι : Fin n → Bool` is at most `n`. -/
theorem cellTypeDim_le {n : ℕ} (ι : Fin n → Bool) : cellTypeDim ι ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- Combinatorial Euler weight `(-1) ^ cellTypeDim ι ∈ {-1, 1}` of a binary cell type `ι`. -/
def cellTypeEuler {n : ℕ} (ι : Fin n → Bool) : ℤ :=
  (-1) ^ cellTypeDim ι

/-- Definitional equality for `FirstOrder.Language.cellTypeEuler`. -/
lemma cellTypeEuler_def {n : ℕ} (ι : Fin n → Bool) :
    cellTypeEuler ι = (-1) ^ cellTypeDim ι := rfl

/-- In dimension `0`, every binary cell type has Euler weight `1`. -/
@[simp, grind =] theorem cellTypeEuler_zero (ι : Fin 0 → Bool) : cellTypeEuler ι = 1 := by
  simp [cellTypeEuler]

/-- Cons recurrence for `FirstOrder.Language.cellTypeEuler`. -/
@[simp, grind =] theorem cellTypeEuler_cons {n : ℕ} (b : Bool) (ι : Fin n → Bool) :
    cellTypeEuler (Fin.cons b ι) = if b then -cellTypeEuler ι else cellTypeEuler ι := by
  cases b <;> simp [cellTypeEuler, pow_add]

/-- The all-`true` cell type in `Fin n → Bool` has Euler weight `(-1) ^ n`. -/
@[simp, grind =] theorem cellTypeEuler_true (n : ℕ) :
    cellTypeEuler (fun _ : Fin n ↦ true) = (-1) ^ n := by
  simp [cellTypeEuler]

/-- Recursive predicate expressing that `C ⊆ M^n` is an `L`-definable `ι`-cell (`ι : Fin n → Bool`),
placing the new fiber coordinate at index `0` over base coordinates `Fin.tail y ∈ B`. -/
inductive IsTypedOMinimalCell (L : Language) {M : Type*} [LinearOrder M] [TopologicalSpace M]
    [L.Structure M] : ∀ {n : ℕ}, (Fin n → Bool) → Set (Fin n → M) → Prop
  | /-- In dimension `0`, `Set.univ` is the unique `ι`-cell. -/
    zero {ι : Fin 0 → Bool} : IsTypedOMinimalCell L ι Set.univ
  | /-- A `(false, ι)`-cell (section cell) is the graph over a base `ι`-cell `B` of a function
    `f : (Fin n → M) → M` definable over `M` and continuous on `B`. -/
    sectionCell {n : ℕ} {ι : Fin n → Bool} {B : Set (Fin n → M)} {f : (Fin n → M) → M} :
      IsTypedOMinimalCell L ι B → (Set.univ : Set M).DefinableFun L f → ContinuousOn f B →
      IsTypedOMinimalCell L (Fin.cons false ι)
        {y : Fin (n + 1) → M | Fin.tail y ∈ B ∧ y 0 = f (Fin.tail y)}
  | /-- An unbounded `(true, ι)`-cell (full cylinder sector) over a base `ι`-cell `B`. -/
    sectorUniv {n : ℕ} {ι : Fin n → Bool} {B : Set (Fin n → M)} :
      IsTypedOMinimalCell L ι B → Nonempty M →
      IsTypedOMinimalCell L (Fin.cons true ι) {y : Fin (n + 1) → M | Fin.tail y ∈ B}
  | /-- A lower-ray `(true, ι)`-cell `{y | Fin.tail y ∈ B ∧ y 0 < g (Fin.tail y)}`. -/
    sectorIio {n : ℕ} {ι : Fin n → Bool} {B : Set (Fin n → M)} {g : (Fin n → M) → M} :
      IsTypedOMinimalCell L ι B → (Set.univ : Set M).DefinableFun L g → ContinuousOn g B →
      (∀ x ∈ B, ∃ t : M, t < g x) →
      IsTypedOMinimalCell L (Fin.cons true ι)
        {y : Fin (n + 1) → M | Fin.tail y ∈ B ∧ y 0 < g (Fin.tail y)}
  | /-- An upper-ray `(true, ι)`-cell `{y | Fin.tail y ∈ B ∧ f (Fin.tail y) < y 0}`. -/
    sectorIoi {n : ℕ} {ι : Fin n → Bool} {B : Set (Fin n → M)} {f : (Fin n → M) → M} :
      IsTypedOMinimalCell L ι B → (Set.univ : Set M).DefinableFun L f → ContinuousOn f B →
      (∀ x ∈ B, ∃ t : M, f x < t) →
      IsTypedOMinimalCell L (Fin.cons true ι)
        {y : Fin (n + 1) → M | Fin.tail y ∈ B ∧ f (Fin.tail y) < y 0}
  | /-- A bounded-band `(true, ι)`-cell `{y | Fin.tail y ∈ B ∧ f (Fin.tail y) < y 0 < g _}`. -/
    sectorIoo {n : ℕ} {ι : Fin n → Bool} {B : Set (Fin n → M)} {f g : (Fin n → M) → M} :
      IsTypedOMinimalCell L ι B → (Set.univ : Set M).DefinableFun L f →
      (Set.univ : Set M).DefinableFun L g → ContinuousOn f B → ContinuousOn g B →
      (∀ x ∈ B, ∃ t : M, f x < t ∧ t < g x) →
      IsTypedOMinimalCell L (Fin.cons true ι)
        {y : Fin (n + 1) → M | Fin.tail y ∈ B ∧ f (Fin.tail y) < y 0 ∧ y 0 < g (Fin.tail y)}

/-- A subset `C ⊆ M^n` is an `L`-definable cell if it is an `L`-definable `ι`-cell for some `ι`. -/
def IsOMinimalCell (L : Language) {M : Type*} [LinearOrder M] [TopologicalSpace M] [L.Structure M]
    (n : ℕ) (C : Set (Fin n → M)) : Prop :=
  ∃ ι : Fin n → Bool, L.IsTypedOMinimalCell ι C

/-- Definitional equality for `FirstOrder.Language.IsOMinimalCell`. -/
lemma isOMinimalCell_def (L : Language) {M : Type*} [LinearOrder M] [TopologicalSpace M]
    [L.Structure M] (n : ℕ) (C : Set (Fin n → M)) :
    L.IsOMinimalCell n C = ∃ ι : Fin n → Bool, L.IsTypedOMinimalCell ι C := rfl

/-- Existential characterization of `FirstOrder.Language.IsOMinimalCell`. -/
@[grind =] lemma isOMinimalCell_iff {L : Language} {M : Type*} [LinearOrder M]
    [TopologicalSpace M] [L.Structure M] {n : ℕ} {C : Set (Fin n → M)} :
    L.IsOMinimalCell n C ↔ ∃ ι : Fin n → Bool, L.IsTypedOMinimalCell ι C := Iff.rfl

/-- Characterization of `0`-dimensional typed o-minimal cells. -/
@[simp, grind =] theorem isTypedOMinimalCell_zero_iff {L : Language} {M : Type*} [LinearOrder M]
    [TopologicalSpace M] [L.Structure M] {ι : Fin 0 → Bool} {C : Set (Fin 0 → M)} :
    L.IsTypedOMinimalCell ι C ↔ C = Set.univ :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .zero⟩

/-- Characterization of `0`-dimensional o-minimal cells. -/
@[grind =] theorem isOMinimalCell_zero_iff {L : Language} {M : Type*} [LinearOrder M]
    [TopologicalSpace M] [L.Structure M] {C : Set (Fin 0 → M)} :
    L.IsOMinimalCell 0 C ↔ C = Set.univ :=
  ⟨fun ⟨_, h⟩ ↦ isTypedOMinimalCell_zero_iff.mp h, fun h ↦ ⟨Fin.elim0, h ▸ .zero⟩⟩

/-- Recursive predicate expressing that `𝒟` is a cylindrical o-minimal cell decomposition of `M^n`
built from `TauCeti.stackCells` of continuous, strictly ordered `M`-definable functions. -/
inductive IsOMinimalCellDecomp (L : Language) {M : Type*} [LinearOrder M] [TopologicalSpace M]
    [L.Structure M] : ∀ (n : ℕ), Set (Set (Fin n → M)) → Prop
  | /-- In dimension `0`, `{Set.univ}` is the unique cylindrical cell decomposition of `M^0`. -/
    zero : IsOMinimalCellDecomp L 0 {Set.univ}
  | /-- Lift a cylindrical cell decomposition `ℬ` of `M^n` to `M^(n+1)` via `TauCeti.stackCells`. -/
    succ {n : ℕ} {ℬ : Set (Set (Fin n → M))} (k : Set (Fin n → M) → ℕ)
      (θ : ∀ B : Set (Fin n → M), Fin (k B) → (Fin n → M) → M) :
      IsOMinimalCellDecomp L n ℬ →
      (∀ B ∈ ℬ, ∀ i : Fin (k B), (Set.univ : Set M).DefinableFun L (θ B i)) →
      (∀ B ∈ ℬ, ∀ i : Fin (k B), ContinuousOn (θ B i) B) →
      (∀ B ∈ ℬ, ∀ x ∈ B, StrictMono fun i : Fin (k B) ↦ θ B i x) →
      IsOMinimalCellDecomp L (n + 1)
        (⋃ B ∈ ℬ, TauCeti.stackCells B fun i (x : B) ↦ θ B i x.1)

/-- Characterization of `0`-dimensional cylindrical o-minimal cell decompositions. -/
@[simp, grind =] theorem isOMinimalCellDecomp_zero_iff {L : Language} {M : Type*} [LinearOrder M]
    [TopologicalSpace M] [L.Structure M] {𝒟 : Set (Set (Fin 0 → M))} :
    L.IsOMinimalCellDecomp 0 𝒟 ↔ 𝒟 = {Set.univ} :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .zero⟩

/-- Every cylindrical o-minimal cell decomposition has finitely many cells. -/
theorem IsOMinimalCellDecomp.finite {L : Language} {M : Type*} [LinearOrder M]
    [TopologicalSpace M] [L.Structure M] {n : ℕ} {𝒟 : Set (Set (Fin n → M))}
    (h : L.IsOMinimalCellDecomp n 𝒟) : 𝒟.Finite := by
  induction h with
  | zero => exact Set.finite_singleton _
  | succ k θ _ _ _ _ ih =>
    exact ih.biUnion fun B _ ↦ TauCeti.finite_stackCells B fun i (x : B) ↦ θ B i x.1

/-- A collection of cells `𝒟` is *adapted* to `S` if every `E ∈ 𝒟` satisfies `E ⊆ S` or
`Disjoint E S`. -/
def IsAdaptedCellDecomp {α : Type*} (𝒟 : Set (Set α)) (S : Set α) : Prop :=
  ∀ E ∈ 𝒟, E ⊆ S ∨ Disjoint E S

/-- Definitional equality for `FirstOrder.Language.IsAdaptedCellDecomp`. -/
lemma isAdaptedCellDecomp_def {α : Type*} (𝒟 : Set (Set α)) (S : Set α) :
    IsAdaptedCellDecomp 𝒟 S = ∀ E ∈ 𝒟, E ⊆ S ∨ Disjoint E S := rfl

/-- Unfolding characterization of `FirstOrder.Language.IsAdaptedCellDecomp`. -/
@[grind =] lemma isAdaptedCellDecomp_iff {α : Type*} {𝒟 : Set (Set α)} {S : Set α} :
    IsAdaptedCellDecomp 𝒟 S ↔ ∀ E ∈ 𝒟, E ⊆ S ∨ Disjoint E S := Iff.rfl

end CellDefs

section CellGeometry

section TopHelpers

private lemma image_tail_of_forall_exists {M : Type*} {n : ℕ} {B : Set (Fin n → M)}
    {P : (Fin n → M) → M → Prop} (hfib : ∀ x ∈ B, ∃ t : M, P x t) :
    Fin.tail '' {y : Fin (n + 1) → M | Fin.tail y ∈ B ∧ P (Fin.tail y) (y 0)} = B :=
  Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact hy.1) fun x hx ↦
    let ⟨t, ht⟩ := hfib x hx; ⟨Fin.cons t x, ⟨hx, ht⟩, rfl⟩

private lemma image_comp_succ_eq_image_tail {M : Type*} {n : ℕ} (S : Set (Fin (n + 1) → M)) :
    (fun g : Fin (n + 1) → M ↦ g ∘ Fin.succ) '' S = Fin.tail '' S := rfl

private lemma continuous_finTail {X : Type*} [TopologicalSpace X] {n : ℕ} :
    Continuous (Fin.tail : (Fin (n + 1) → X) → Fin n → X) :=
  continuous_pi fun i : Fin n ↦ continuous_apply i.succ

private lemma continuous_cons_map {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] {n : ℕ}
    {f : A → X} {g : A → Fin n → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a : A ↦ (Fin.cons (f a) (g a) : Fin (n + 1) → X)) :=
  continuous_pi fun i ↦ Fin.cases hf (fun j ↦ (continuous_apply j).comp hg) i

private lemma isLocallyClosed_of_subspace {X : Type*} [TopologicalSpace X] {A C : Set X}
    (hCA : C ⊆ A) (hA : IsLocallyClosed A)
    (hC : IsLocallyClosed ((Subtype.val : A → X) ⁻¹' C)) : IsLocallyClosed C := by
  have heq : C = Subtype.val '' ((Subtype.val : A → X) ⁻¹' C) :=
    (Set.image_preimage_eq_inter_range.trans <| by
      rw [Subtype.range_coe, Set.inter_eq_self_of_subset_left hCA]).symm
  exact heq ▸ hC.image IsEmbedding.subtypeVal.isInducing (by simpa using hA)

private lemma isOpen_subspace_image_tail_of_open_in_cylinder {X : Type*} [TopologicalSpace X]
    {n : ℕ} {B : Set (Fin n → X)} {C U : Set (Fin (n + 1) → X)}
    (hCB : C ⊆ Fin.tail ⁻¹' B) (hUC : U ⊆ C)
    (hCopen : IsOpen ((Subtype.val : Fin.tail ⁻¹' B → Fin (n + 1) → X) ⁻¹' C))
    (hUopen : IsOpen ((Subtype.val : C → Fin (n + 1) → X) ⁻¹' U)) :
    IsOpen ((Subtype.val : B → Fin n → X) ⁻¹' (Fin.tail '' U)) := by
  obtain ⟨W₁, hW₁, hUW₁⟩ := isOpen_induced_iff.mp hUopen
  obtain ⟨W₂, hW₂, hCW₂⟩ := isOpen_induced_iff.mp hCopen
  have hUeq : U = Fin.tail ⁻¹' B ∩ (W₂ ∩ W₁) := by
    ext y
    refine ⟨fun hyU ↦ ⟨hCB (hUC hyU),
      (hCW₂ ▸ hUC hyU : (⟨y, hCB (hUC hyU)⟩ : Fin.tail ⁻¹' B) ∈ Subtype.val ⁻¹' W₂),
      (hUW₁ ▸ hyU : (⟨y, hUC hyU⟩ : C) ∈ Subtype.val ⁻¹' W₁)⟩, fun ⟨hyB, hy₂, hy₁⟩ ↦ ?_⟩
    exact (Set.ext_iff.mp hUW₁ ⟨y, (Set.ext_iff.mp hCW₂ ⟨y, hyB⟩).mp hy₂⟩).mp hy₁
  have himg_open : IsOpen (Fin.tail '' (W₂ ∩ W₁)) := by
    have heq : Fin.tail '' (W₂ ∩ W₁) =
        ⋃ t : X, (fun x : Fin n → X ↦ Fin.cons t x) ⁻¹' (W₂ ∩ W₁) := by
      ext x; simp only [mem_image, mem_iUnion, mem_preimage]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨y 0, by rw [← hxy, Fin.cons_self_tail]; exact hy⟩,
        fun ⟨t, ht⟩ ↦ ⟨Fin.cons t x, ht, rfl⟩⟩
    rw [heq]
    exact isOpen_iUnion fun t ↦
      (hW₂.inter hW₁).preimage (continuous_cons_map continuous_const continuous_id)
  have hpre : ((Subtype.val : B → Fin n → X) ⁻¹' (Fin.tail '' U)) =
      (Subtype.val : B → Fin n → X) ⁻¹' (Fin.tail '' (W₂ ∩ W₁)) := by
    rw [hUeq]; ext ⟨x, hxB⟩; simp only [mem_preimage, mem_image, mem_inter_iff]
    exact ⟨fun ⟨y, ⟨_, hyW⟩, hxy⟩ ↦ ⟨y, hyW, hxy⟩,
      fun ⟨y, hyW, hxy⟩ ↦ ⟨y, ⟨hxy.symm ▸ hxB, hyW⟩, hxy⟩⟩
  exact hpre ▸ himg_open.preimage continuous_subtype_val

end TopHelpers

section DefHelpers

private lemma definableMap_tail {L : Language} {M : Type*} [L.Structure M] (n : ℕ) :
    (Set.univ : Set M).DefinableMap L (Fin.tail : (Fin (n + 1) → M) → Fin n → M) :=
  fun j ↦ Set.DefinableFun.proj L (i := j.succ)

end DefHelpers

section BasicCellProps

variable {L : Language} {M : Type*} [LinearOrder M] [TopologicalSpace M] [L.Structure M]

/-- Every `L`-definable `ι`-cell `C ⊆ M^n` is nonempty. -/
theorem IsTypedOMinimalCell.nonempty {n : ℕ} {ι : Fin n → Bool} {C : Set (Fin n → M)}
    (hC : L.IsTypedOMinimalCell ι C) : C.Nonempty := by
  induction hC with
  | zero => exact Set.univ_nonempty
  | @sectionCell _ _ _ f _ _ _ ih => obtain ⟨x, hx⟩ := ih; exact ⟨Fin.cons (f x) x, hx, rfl⟩
  | sectorUniv _ hne ih => obtain ⟨x, hx⟩ := ih; obtain ⟨t⟩ := hne; exact ⟨Fin.cons t x, hx⟩
  | sectorIio _ _ _ hfib ih =>
    obtain ⟨x, hx⟩ := ih; obtain ⟨t, ht⟩ := hfib x hx; exact ⟨Fin.cons t x, hx, ht⟩
  | sectorIoi _ _ _ hfib ih =>
    obtain ⟨x, hx⟩ := ih; obtain ⟨t, ht⟩ := hfib x hx; exact ⟨Fin.cons t x, hx, ht⟩
  | sectorIoo _ _ _ _ _ hfib ih =>
    obtain ⟨x, hx⟩ := ih; obtain ⟨t, ht⟩ := hfib x hx; exact ⟨Fin.cons t x, hx, ht⟩

/-- Projecting an `L`-definable `ι`-cell in `M^(n+1)` along `Fin.tail` yields an `L`-definable
`(Fin.tail ι)`-cell in `M^n`. -/
theorem IsTypedOMinimalCell.image_tail {n : ℕ} {ι : Fin (n + 1) → Bool}
    {C : Set (Fin (n + 1) → M)} (hC : L.IsTypedOMinimalCell ι C) :
    L.IsTypedOMinimalCell (Fin.tail ι) (Fin.tail '' C) := by
  cases hC with
  | @sectionCell _ _ B f hB =>
    rwa [Fin.tail_cons, image_tail_of_forall_exists (P := fun x t ↦ t = f x) fun x _ ↦ ⟨f x, rfl⟩]
  | @sectorUniv _ _ B hB hne =>
    have heq : Fin.tail '' {y : Fin (n + 1) → M | Fin.tail y ∈ B} = B := by
      simpa using image_tail_of_forall_exists (B := B) (P := fun _ _ ↦ True) fun _ _ ↦
        let ⟨t⟩ := hne; ⟨t, trivial⟩
    rwa [Fin.tail_cons, heq]
  | sectorIio hB _ _ hfib => rwa [Fin.tail_cons, image_tail_of_forall_exists hfib]
  | sectorIoi hB _ _ hfib => rwa [Fin.tail_cons, image_tail_of_forall_exists hfib]
  | sectorIoo hB _ _ _ _ hfib => rwa [Fin.tail_cons, image_tail_of_forall_exists hfib]

/-- Every `(b, ι)`-cell `C ⊆ M^(n+1)` projects along `Fin.tail` onto an `L`-definable `ι`-cell
`B ⊆ M^n` satisfying `Fin.tail '' C = B`. -/
theorem IsTypedOMinimalCell.image_tail_eq {n : ℕ} {b : Bool} {ι : Fin n → Bool}
    {C : Set (Fin (n + 1) → M)} (hC : L.IsTypedOMinimalCell (Fin.cons b ι) C) :
    ∃ B : Set (Fin n → M), L.IsTypedOMinimalCell ι B ∧ Fin.tail '' C = B :=
  ⟨Fin.tail '' C, by simpa using hC.image_tail, rfl⟩

/-- Every `L`-definable `ι`-cell `C ⊆ M^n` in an ordered `L`-structure is definable over `M`. -/
theorem IsTypedOMinimalCell.definable [L.IsOrdered] [L.OrderedStructure M]
    {n : ℕ} {ι : Fin n → Bool} {C : Set (Fin n → M)} (hC : L.IsTypedOMinimalCell ι C) :
    (Set.univ : Set M).Definable L C := by
  induction hC with
  | zero => exact Set.definable_univ
  | @sectionCell m _ _ f _ hf _ ih =>
    exact (ih.preimage_comp Fin.succ).inter
      ((Set.DefinableFun.proj L (i := 0)).ofPred_eq (hf.comp (definableMap_tail m)))
  | sectorUniv _ _ ih => exact ih.preimage_comp Fin.succ
  | @sectorIio m _ _ g _ hg _ _ ih =>
    exact (ih.preimage_comp Fin.succ).inter
      ((Set.DefinableFun.proj L (i := 0)).definable_lt (hg.comp (definableMap_tail m)))
  | @sectorIoi m _ _ f _ hf _ _ ih =>
    exact (ih.preimage_comp Fin.succ).inter
      ((hf.comp (definableMap_tail m)).definable_lt (Set.DefinableFun.proj L (i := 0)))
  | @sectorIoo m _ _ f g _ hf hg _ _ _ ih =>
    exact (ih.preimage_comp Fin.succ).inter
      (((hf.comp (definableMap_tail m)).definable_lt (Set.DefinableFun.proj L (i := 0))).inter
        ((Set.DefinableFun.proj L (i := 0)).definable_lt (hg.comp (definableMap_tail m))))

/-- Every `L`-definable cell `C ⊆ M^n` in an ordered `L`-structure is definable over `M`. -/
theorem IsOMinimalCell.definable [L.IsOrdered] [L.OrderedStructure M]
    {n : ℕ} {C : Set (Fin n → M)} (hC : L.IsOMinimalCell n C) :
    (Set.univ : Set M).Definable L C :=
  let ⟨_, h⟩ := hC; h.definable

private lemma isOpen_subspace_cylinder_lt [OrderTopology M] {n : ℕ} {B : Set (Fin n → M)}
    {u v : (Fin (n + 1) → M) → M} (hu : ContinuousOn u (Fin.tail ⁻¹' B))
    (hv : ContinuousOn v (Fin.tail ⁻¹' B)) :
    IsOpen ((Subtype.val : (Fin.tail ⁻¹' B : Set (Fin (n + 1) → M)) → Fin (n + 1) → M) ⁻¹'
      {y | Fin.tail y ∈ B ∧ u y < v y}) := by
  convert isOpen_lt (hu.comp_continuous continuous_subtype_val fun z ↦ z.2)
    (hv.comp_continuous continuous_subtype_val fun z ↦ z.2) using 1
  ext z; exact ⟨fun h ↦ h.2, fun h ↦ ⟨z.2, h⟩⟩

private lemma isOpen_subspace_cylinder_Ioo [OrderTopology M] {n : ℕ} {B : Set (Fin n → M)}
    {f g : (Fin n → M) → M} (hf : ContinuousOn f B) (hg : ContinuousOn g B) :
    IsOpen ((Subtype.val : (Fin.tail ⁻¹' B : Set (Fin (n + 1) → M)) → Fin (n + 1) → M) ⁻¹'
      {y | Fin.tail y ∈ B ∧ f (Fin.tail y) < y 0 ∧ y 0 < g (Fin.tail y)}) := by
  convert (isOpen_subspace_cylinder_lt (hf.comp continuous_finTail.continuousOn fun _ h ↦ h)
      (continuous_apply 0).continuousOn).inter
    (isOpen_subspace_cylinder_lt (continuous_apply 0).continuousOn
      (hg.comp continuous_finTail.continuousOn fun _ h ↦ h)) using 1
  ext z; simp [and_left_comm, and_assoc]

/-- Every `L`-definable `ι`-cell `C ⊆ M^n` is locally closed in the product order topology. -/
theorem IsTypedOMinimalCell.isLocallyClosed [OrderTopology M] {n : ℕ} {ι : Fin n → Bool}
    {C : Set (Fin n → M)} (hC : L.IsTypedOMinimalCell ι C) : IsLocallyClosed C := by
  induction hC with
  | zero => exact isClosed_univ.isLocallyClosed
  | @sectionCell m _ B f _ _ hcont ih =>
    have hf' : Continuous (fun z : (Fin.tail ⁻¹' B : Set (Fin (m + 1) → M)) ↦ f (Fin.tail z.1)) :=
      hcont.comp_continuous (continuous_finTail.comp continuous_subtype_val) fun z ↦ z.2
    have hcl : IsClosed ((Subtype.val : (Fin.tail ⁻¹' B : Set (Fin (m + 1) → M)) → _) ⁻¹'
        {y | Fin.tail y ∈ B ∧ y 0 = f (Fin.tail y)}) := by
      convert isClosed_eq ((continuous_apply 0).comp continuous_subtype_val) hf' using 1
      ext z; exact ⟨fun h ↦ h.2, fun h ↦ ⟨z.2, h⟩⟩
    exact isLocallyClosed_of_subspace (fun _ h ↦ h.1) (ih.preimage continuous_finTail)
      hcl.isLocallyClosed
  | sectorUniv _ _ ih => exact ih.preimage continuous_finTail
  | sectorIio _ _ hcont _ ih =>
    exact isLocallyClosed_of_subspace (fun _ h ↦ h.1) (ih.preimage continuous_finTail)
      (isOpen_subspace_cylinder_lt (continuous_apply 0).continuousOn
        (hcont.comp continuous_finTail.continuousOn fun _ h ↦ h)).isLocallyClosed
  | sectorIoi _ _ hcont _ ih =>
    exact isLocallyClosed_of_subspace (fun _ h ↦ h.1) (ih.preimage continuous_finTail)
      (isOpen_subspace_cylinder_lt (hcont.comp continuous_finTail.continuousOn fun _ h ↦ h)
        (continuous_apply 0).continuousOn).isLocallyClosed
  | sectorIoo _ _ _ hcf hcg _ ih =>
    exact isLocallyClosed_of_subspace (fun _ h ↦ h.1) (ih.preimage continuous_finTail)
      (isOpen_subspace_cylinder_Ioo hcf hcg).isLocallyClosed

private lemma not_definable_open_partition_of_sector [DenselyOrdered M] [OrderTopology M]
    [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]
    {n : ℕ} {B : Set (Fin n → M)} {C : Set (Fin (n + 1) → M)} (hCB : C ⊆ Fin.tail ⁻¹' B)
    (hfib_ne : ∀ x ∈ B, {t : M | Fin.cons t x ∈ C}.Nonempty)
    (hfib_ord : ∀ x ∈ B, {t : M | Fin.cons t x ∈ C}.OrdConnected)
    (hCopen : IsOpen ((Subtype.val : (Fin.tail ⁻¹' B : Set (Fin (n + 1) → M)) → _) ⁻¹' C))
    (ih : ¬ ∃ U' V' : Set (Fin n → M),
      (Set.univ : Set M).Definable L U' ∧ (Set.univ : Set M).Definable L V' ∧
      U' ⊆ B ∧ V' ⊆ B ∧ U'.Nonempty ∧ V'.Nonempty ∧ Disjoint U' V' ∧ B = U' ∪ V' ∧
      IsOpen ((Subtype.val : B → Fin n → M) ⁻¹' U') ∧
      IsOpen ((Subtype.val : B → Fin n → M) ⁻¹' V')) :
    ¬ ∃ U V : Set (Fin (n + 1) → M),
      (Set.univ : Set M).Definable L U ∧ (Set.univ : Set M).Definable L V ∧
      U ⊆ C ∧ V ⊆ C ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧ C = U ∪ V ∧
      IsOpen ((Subtype.val : C → Fin (n + 1) → M) ⁻¹' U) ∧
      IsOpen ((Subtype.val : C → Fin (n + 1) → M) ⁻¹' V) := by
  rintro ⟨U, V, hUdef, hVdef, hUC, hVC, hUne, hVne, hdisj, hcov, hUopen, hVopen⟩
  refine ih ⟨Fin.tail '' U, Fin.tail '' V,
    image_comp_succ_eq_image_tail U ▸ hUdef.image_comp Fin.succ,
    image_comp_succ_eq_image_tail V ▸ hVdef.image_comp Fin.succ,
    by rintro _ ⟨y, hy, rfl⟩; exact hCB (hUC hy),
    by rintro _ ⟨y, hy, rfl⟩; exact hCB (hVC hy),
    hUne.image Fin.tail, hVne.image Fin.tail, Set.disjoint_left.mpr ?_, ?_,
    isOpen_subspace_image_tail_of_open_in_cylinder hCB hUC hCopen hUopen,
    isOpen_subspace_image_tail_of_open_in_cylinder hCB hVC hCopen hVopen⟩
  · rintro x ⟨y₁, hy₁U, rfl⟩ ⟨y₂, hy₂V, hy₂x⟩
    let x₀ := Fin.tail y₁
    have hx₀B : x₀ ∈ B := hCB (hUC hy₁U)
    have ht₁U : Fin.cons (y₁ 0) x₀ ∈ U := by
      change Fin.cons (y₁ 0) (Fin.tail y₁) ∈ U; rwa [Fin.cons_self_tail]
    have ht₂V : Fin.cons (y₂ 0) x₀ ∈ V := by
      have hy₂' : Fin.cons (y₂ 0) x₀ = y₂ := by
        change Fin.cons (y₂ 0) (Fin.tail y₁) = y₂; rw [← hy₂x, Fin.cons_self_tail]
      exact hy₂' ▸ hy₂V
    let a := min (y₁ 0) (y₂ 0)
    let b := max (y₁ 0) (y₂ 0)
    have hIsub : Set.Icc a b ⊆ {t : M | Fin.cons t x₀ ∈ C} := fun t ht ↦
      (le_total (y₁ 0) (y₂ 0)).elim
        (fun hle ↦ (hfib_ord x₀ hx₀B).out (hUC ht₁U) (hVC ht₂V)
          ⟨min_eq_left hle ▸ ht.1, max_eq_right hle ▸ ht.2⟩)
        (fun hle ↦ (hfib_ord x₀ hx₀B).out (hVC ht₂V) (hUC ht₁U)
          ⟨min_eq_right hle ▸ ht.1, max_eq_left hle ▸ ht.2⟩)
    have hmap : (Set.univ : Set M).DefinableMap L (fun w : Fin 1 → M ↦ Fin.cons (w 0) x₀) :=
      fun i ↦ Fin.cases (Set.DefinableFun.proj L (i := 0))
        (fun j ↦ L.definableFun_const _ (Set.mem_univ (x₀ j))) i
    have hU₁def : (Set.univ : Set M).Definable₁ L (Set.Icc a b ∩ {t | Fin.cons t x₀ ∈ U}) :=
      (L.definable₁_Icc_of_mem (mem_univ a) (mem_univ b)).inter (hUdef.preimage_map hmap)
    have hV₁def : (Set.univ : Set M).Definable₁ L (Set.Icc a b ∩ {t | Fin.cons t x₀ ∈ V}) :=
      (L.definable₁_Icc_of_mem (mem_univ a) (mem_univ b)).inter (hVdef.preimage_map hmap)
    have hsub_open : ∀ (W : Set (Fin (n + 1) → M)),
        IsOpen ((Subtype.val : C → Fin (n + 1) → M) ⁻¹' W) →
        IsOpen ((Subtype.val : Set.Icc a b → M) ⁻¹'
          (Set.Icc a b ∩ {t : M | Fin.cons t x₀ ∈ W})) := fun W hWopen ↦ by
      let emb : Set.Icc a b → C := fun z ↦ ⟨Fin.cons z.1 x₀, hIsub z.2⟩
      have hemb : Continuous emb :=
        (continuous_cons_map continuous_subtype_val continuous_const).subtype_mk _
      convert hWopen.preimage hemb using 1; ext z; simp [emb]
    exact not_exists_definable₁_open_partition_Icc (L := L) (min_le_max : a ≤ b)
      ⟨Set.Icc a b ∩ {t | Fin.cons t x₀ ∈ U}, Set.Icc a b ∩ {t | Fin.cons t x₀ ∈ V},
        hU₁def, hV₁def, inter_subset_left, inter_subset_left,
        ⟨y₁ 0, ⟨min_le_left _ _, le_max_left _ _⟩, ht₁U⟩,
        ⟨y₂ 0, ⟨min_le_right _ _, le_max_right _ _⟩, ht₂V⟩,
        Set.disjoint_left.mpr fun t htU htV ↦ hdisj.le_bot ⟨htU.2, htV.2⟩,
        Subset.antisymm (fun t ht ↦ (hcov ▸ hIsub ht : Fin.cons t x₀ ∈ U ∪ V).elim
          (fun h ↦ Or.inl ⟨ht, h⟩) fun h ↦ Or.inr ⟨ht, h⟩)
          (union_subset inter_subset_left inter_subset_left),
        hsub_open U hUopen, hsub_open V hVopen⟩
  · refine Subset.antisymm (fun x hx ↦ ?_) (union_subset
      (by rintro _ ⟨y, hy, rfl⟩; exact hCB (hUC hy))
      (by rintro _ ⟨y, hy, rfl⟩; exact hCB (hVC hy)))
    obtain ⟨t, ht⟩ := hfib_ne x hx
    exact (hcov ▸ ht : Fin.cons t x ∈ U ∪ V).elim (fun hU ↦ Or.inl ⟨Fin.cons t x, hU, rfl⟩)
      fun hV ↦ Or.inr ⟨Fin.cons t x, hV, rfl⟩

/-- **Definable connectedness of o-minimal cells.** In a densely ordered o-minimal structure with
its order topology, no `L`-definable `ι`-cell `C ⊆ M^n` admits a partition into two nonempty
disjoint `M`-definable subsets that are open in the subspace topology on `C`. -/
theorem IsTypedOMinimalCell.not_exists_definable_open_partition [DenselyOrdered M]
    [OrderTopology M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M]
    {n : ℕ} {ι : Fin n → Bool} {C : Set (Fin n → M)} (hC : L.IsTypedOMinimalCell ι C) :
    ¬ ∃ U V : Set (Fin n → M),
      (Set.univ : Set M).Definable L U ∧ (Set.univ : Set M).Definable L V ∧
      U ⊆ C ∧ V ⊆ C ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧ C = U ∪ V ∧
      IsOpen ((Subtype.val : C → Fin n → M) ⁻¹' U) ∧
      IsOpen ((Subtype.val : C → Fin n → M) ⁻¹' V) := by
  induction hC with
  | zero =>
    rintro ⟨U, V, _, _, _, _, ⟨u, hu⟩, ⟨v, hv⟩, hdisj, _, _, _⟩
    exact hdisj.le_bot ⟨hu, Subsingleton.elim v u ▸ hv⟩
  | @sectionCell m _ B f _ _ hcont ih =>
    rintro ⟨U, V, hUdef, hVdef, hUC, hVC, hUne, hVne, hdisj, hcov, hUopen, hVopen⟩
    let C₀ : Set (Fin (m + 1) → M) := {y | Fin.tail y ∈ B ∧ y 0 = f (Fin.tail y)}
    let s : B → C₀ := fun x ↦ ⟨Fin.cons (f x.1) x.1, x.2, rfl⟩
    have hs_cont : Continuous s :=
      (continuous_cons_map (hcont.comp_continuous continuous_subtype_val fun x ↦ x.2)
        continuous_subtype_val).subtype_mk _
    have hs_pre : ∀ (W : Set (Fin (m + 1) → M)), W ⊆ C₀ →
        ((Subtype.val : B → Fin m → M) ⁻¹' (Fin.tail '' W)) =
          s ⁻¹' ((Subtype.val : C₀ → Fin (m + 1) → M) ⁻¹' W) := fun W hWC ↦ by
      ext ⟨x, hxB⟩; simp only [mem_preimage, mem_image, s]
      refine ⟨fun ⟨y, hyW, hyx⟩ ↦ ?_, fun h ↦ ⟨Fin.cons (f x) x, h, rfl⟩⟩
      have hy_eq : Fin.cons (f x) x = y := by rw [← hyx, ← (hWC hyW).2, Fin.cons_self_tail]
      exact hy_eq ▸ hyW
    refine ih ⟨Fin.tail '' U, Fin.tail '' V,
      image_comp_succ_eq_image_tail U ▸ hUdef.image_comp Fin.succ,
      image_comp_succ_eq_image_tail V ▸ hVdef.image_comp Fin.succ,
      by rintro _ ⟨y, hy, rfl⟩; exact (hUC hy).1,
      by rintro _ ⟨y, hy, rfl⟩; exact (hVC hy).1,
      hUne.image Fin.tail, hVne.image Fin.tail, Set.disjoint_left.mpr ?_, ?_,
      (hs_pre U hUC).symm ▸ hUopen.preimage hs_cont,
      (hs_pre V hVC).symm ▸ hVopen.preimage hs_cont⟩
    · rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hy₂x⟩
      have heq : y₁ = y₂ := by
        rw [← Fin.cons_self_tail y₁, ← Fin.cons_self_tail y₂, (hUC hy₁).2, (hVC hy₂).2, hy₂x]
      exact hdisj.le_bot ⟨hy₁, heq ▸ hy₂⟩
    · refine Subset.antisymm (fun x hx ↦ ?_) (union_subset
        (by rintro _ ⟨y, hy, rfl⟩; exact (hUC hy).1)
        (by rintro _ ⟨y, hy, rfl⟩; exact (hVC hy).1))
      exact (hcov ▸ ⟨hx, rfl⟩ : Fin.cons (f x) x ∈ U ∪ V).elim
        (fun hU ↦ Or.inl ⟨Fin.cons (f x) x, hU, rfl⟩)
        fun hV ↦ Or.inr ⟨Fin.cons (f x) x, hV, rfl⟩
  | @sectorUniv m _ B _ hne ih =>
    have hopen : IsOpen ((Subtype.val : (Fin.tail ⁻¹' B : Set (Fin (m + 1) → M)) → _) ⁻¹'
        {y | Fin.tail y ∈ B}) := by
      convert (isOpen_univ : IsOpen (Set.univ : Set (Fin.tail ⁻¹' B : Set (Fin (m + 1) → M))))
        using 1
      ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ z.2⟩
    refine not_definable_open_partition_of_sector Subset.rfl
      (fun x hx ↦ let ⟨t⟩ := hne; ⟨t, hx⟩) (fun x hx ↦ ?_) hopen ih
    convert (ordConnected_univ : (Set.univ : Set M).OrdConnected) using 1; ext t; simp [hx]
  | @sectorIio m _ B g _ _ hcont hfib ih =>
    refine not_definable_open_partition_of_sector (fun _ h ↦ h.1)
      (fun x hx ↦ let ⟨t, ht⟩ := hfib x hx; ⟨t, hx, ht⟩) (fun x hx ↦ ?_)
      (isOpen_subspace_cylinder_lt (continuous_apply 0).continuousOn
        (hcont.comp continuous_finTail.continuousOn fun _ h ↦ h)) ih
    convert (ordConnected_Iio : (Set.Iio (g x)).OrdConnected) using 1; ext t; simp [hx]
  | @sectorIoi m _ B f _ _ hcont hfib ih =>
    refine not_definable_open_partition_of_sector (fun _ h ↦ h.1)
      (fun x hx ↦ let ⟨t, ht⟩ := hfib x hx; ⟨t, hx, ht⟩) (fun x hx ↦ ?_)
      (isOpen_subspace_cylinder_lt (hcont.comp continuous_finTail.continuousOn fun _ h ↦ h)
        (continuous_apply 0).continuousOn) ih
    convert (ordConnected_Ioi : (Set.Ioi (f x)).OrdConnected) using 1; ext t; simp [hx]
  | @sectorIoo m _ B f g _ _ _ hcf hcg hfib ih =>
    refine not_definable_open_partition_of_sector (fun _ h ↦ h.1)
      (fun x hx ↦ let ⟨t, ht⟩ := hfib x hx; ⟨t, hx, ht⟩) (fun x hx ↦ ?_)
      (isOpen_subspace_cylinder_Ioo hcf hcg) ih
    convert (ordConnected_Ioo : (Set.Ioo (f x) (g x)).OrdConnected) using 1; ext t; simp [hx]

end BasicCellProps

end CellGeometry

end FirstOrder.Language

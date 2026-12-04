/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.VectorLattice.Archimedean
public import PaperLib.Order.Lattice.MacNeilleCompletion

/-!
# Kantorovich–Dedekind–MacNeille Order Completion of an Archimedean Vector Lattice

Constructs the Kantorovich–Dedekind–MacNeille order completion `VectorLattice.OrderCompletion E`
as bounded normal Dedekind cuts of `E`, equips it with a Dedekind complete Archimedean real vector
lattice structure, proves the universal embedding, majorizing, order-density, and
supremum/infimum recovery properties of `VectorLattice.OrderCompletion.ofLinearMap`, and
establishes the canonical order and linear isomorphisms `OrderCompletion ℝ ≃o ℝ` and
`OrderCompletion ℝ ≃ₗ[ℝ] ℝ`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `VectorLattice.OrderCompletion`: bounded normal Dedekind cuts of a preordered type `E`.
* `VectorLattice.OrderCompletion.of`: principal cut embedding `x ↦ (Iic x, Ici x)`.
* `VectorLattice.OrderCompletion.instPartialOrder`,
  `VectorLattice.OrderCompletion.instLattice`,
  `VectorLattice.OrderCompletion.instConditionallyCompleteLattice`: Dedekind complete lattice
  structure on `OrderCompletion E`.
* `VectorLattice.OrderCompletion.instAddCommGroup`,
  `VectorLattice.OrderCompletion.instModuleReal`: real vector space structure on
  `OrderCompletion E`.
* `VectorLattice.OrderCompletion.ofLinearMap`: canonical `ℝ`-linear Riesz embedding
  `E →ₗ[ℝ] OrderCompletion E`.
* `VectorLattice.OrderCompletion.realOrderIso`,
  `VectorLattice.OrderCompletion.realLinearEquiv`: canonical order and `ℝ`-linear isomorphisms
  `OrderCompletion ℝ ≃o ℝ` and `OrderCompletion ℝ ≃ₗ[ℝ] ℝ`.

## Main results

* `VectorLattice.OrderCompletion.isGLB_sub_left_right_zero`: Archimedean gap property
  $\inf \{b - a \mid a \in A_{\mathrm{left}},\, b \in A_{\mathrm{right}}\} = 0$.
* `VectorLattice.OrderCompletion.instIsOrderedAddMonoid`,
  `VectorLattice.OrderCompletion.instPosSMulMonoReal`,
  `VectorLattice.OrderCompletion.instIsArchimedeanLatticeGroup`: ordered Archimedean vector lattice
  axioms on `OrderCompletion E`.
* `VectorLattice.OrderCompletion.of_injective`,
  `VectorLattice.OrderCompletion.exists_le_of`,
  `VectorLattice.OrderCompletion.exists_of_le`,
  `VectorLattice.OrderCompletion.exists_nonneg_le_of`,
  `VectorLattice.OrderCompletion.exists_pos_of_le`,
  `VectorLattice.OrderCompletion.isLUB_image_of_left`,
  `VectorLattice.OrderCompletion.isGLB_image_of_right`: injectivity, majorizing, order-density, and
  supremum/infimum recovery for the principal cut embedding.

## References

* H. M. MacNeille, *Partially Ordered Sets*, Trans. Amer. Math. Soc. **42** (1937), 416–460,
  `doi:10.1090/s0002-9947-1937-1501929-x`.
* F. Papangelou, *Order convergence and topological completion of commutative lattice-groups*,
  Math. Ann. **155** (1964), 81–107, `doi:10.1007/bf01344076`.
* C. D. Aliprantis and O. Burkinshaw, *Locally Solid Riesz Spaces with Applications to Economics*,
  2nd ed., Math. Surveys Monogr. **105**, Amer. Math. Soc., 2003, `doi:10.1090/surv/105`.
-/

public section

namespace VectorLattice

open scoped Pointwise

/-- The Kantorovich–Dedekind–MacNeille order completion of a preordered type `E`, consisting of
Dedekind cuts with nonempty lower and upper sets. -/
@[ext]
structure OrderCompletion (E : Type*) [Preorder E] where
  /-- The underlying Dedekind–MacNeille cut. -/
  cut : DedekindCut E
  /-- Nonemptiness of the lower set of the cut. -/
  left_nonempty : cut.left.Nonempty
  /-- Nonemptiness of the upper set of the cut. -/
  right_nonempty : cut.right.Nonempty

namespace OrderCompletion

section Preorder

variable {E : Type*} [Preorder E]

/-- The lower set `A.cut.left` of a bounded Dedekind cut `A`. -/
@[expose] def left (A : OrderCompletion E) : Set E := A.cut.left

/-- The upper set `A.cut.right` of a bounded Dedekind cut `A`. -/
@[expose] def right (A : OrderCompletion E) : Set E := A.cut.right

lemma left_def (A : OrderCompletion E) : A.left = A.cut.left := rfl

lemma right_def (A : OrderCompletion E) : A.right = A.cut.right := rfl

@[simp, grind =]
lemma upperBounds_left (A : OrderCompletion E) : upperBounds A.left = A.right :=
  A.cut.upperBounds_left

@[simp, grind =]
lemma lowerBounds_right (A : OrderCompletion E) : lowerBounds A.right = A.left :=
  A.cut.lowerBounds_right

lemma mem_left_iff {A : OrderCompletion E} {x : E} :
    x ∈ A.left ↔ ∀ b ∈ A.right, x ≤ b := by
  rw [← A.lowerBounds_right]; rfl

lemma mem_right_iff {A : OrderCompletion E} {y : E} :
    y ∈ A.right ↔ ∀ a ∈ A.left, a ≤ y := by
  rw [← A.upperBounds_left]; rfl

lemma le_of_mem_left_of_mem_right {A : OrderCompletion E} {a b : E}
    (ha : a ∈ A.left) (hb : b ∈ A.right) : a ≤ b :=
  mem_right_iff.mp hb a ha

lemma isLowerSet_left (A : OrderCompletion E) : IsLowerSet A.left :=
  A.cut.isLowerSet_left

lemma isUpperSet_right (A : OrderCompletion E) : IsUpperSet A.right :=
  A.cut.isUpperSet_right

/-- Extensionality for `OrderCompletion E` via `left` sets. -/
theorem ext_left {A B : OrderCompletion E} (h : A.left = B.left) : A = B :=
  OrderCompletion.ext (DedekindCut.ext h)

/-- Extensionality for `OrderCompletion E` via `right` sets. -/
theorem ext_right {A B : OrderCompletion E} (h : A.right = B.right) : A = B :=
  OrderCompletion.ext (DedekindCut.ext' h)

/-- Canonical `PartialOrder` instance on `OrderCompletion E` ordered by cut inclusion. -/
instance instPartialOrder : PartialOrder (OrderCompletion E) :=
  PartialOrder.lift (fun A : OrderCompletion E ↦ A.cut) (fun _ _ h ↦ OrderCompletion.ext h)

@[simp, grind =]
lemma cut_le_cut_iff {A B : OrderCompletion E} : A.cut ≤ B.cut ↔ A ≤ B := Iff.rfl

@[simp, grind =]
lemma cut_lt_cut_iff {A B : OrderCompletion E} : A.cut < B.cut ↔ A < B := Iff.rfl

/-- Inclusion of lower sets characterizes `≤` in `OrderCompletion E`. -/
theorem le_iff_left_subset {A B : OrderCompletion E} : A ≤ B ↔ A.left ⊆ B.left :=
  DedekindCut.left_subset_left_iff.symm

/-- Reverse inclusion of upper sets characterizes `≤` in `OrderCompletion E`. -/
theorem le_iff_right_subset {A B : OrderCompletion E} : A ≤ B ↔ B.right ⊆ A.right :=
  DedekindCut.right_subset_right_iff.symm

lemma lt_iff_left_ssubset {A B : OrderCompletion E} : A < B ↔ A.left ⊂ B.left :=
  DedekindCut.left_ssubset_left_iff.symm

lemma lt_iff_right_ssubset {A B : OrderCompletion E} : A < B ↔ B.right ⊂ A.right :=
  DedekindCut.right_ssubset_right_iff.symm

/-- Principal cut embedding `x ↦ (Iic x, Ici x)` into `OrderCompletion E`. -/
@[expose] def of (x : E) : OrderCompletion E where
  cut := DedekindCut.principal x
  left_nonempty := ⟨x, by simp⟩
  right_nonempty := ⟨x, by simp⟩

@[simp, grind =]
lemma cut_of (x : E) : (of x).cut = DedekindCut.principal x := rfl

@[simp, grind =]
lemma left_of (x : E) : (of x).left = Set.Iic x := DedekindCut.left_principal x

@[simp, grind =]
lemma right_of (x : E) : (of x).right = Set.Ici x := DedekindCut.right_principal x

/-- Canonical `Inhabited` instance on `OrderCompletion E` whenever `E` is inhabited. -/
instance instInhabited [Inhabited E] : Inhabited (OrderCompletion E) := ⟨of default⟩

/-- Canonical `Nonempty` instance on `OrderCompletion E` whenever `E` is nonempty. -/
instance instNonempty [Nonempty E] : Nonempty (OrderCompletion E) :=
  ⟨of (Classical.arbitrary E)⟩

@[grind =]
lemma of_le_of_iff {x y : E} : of x ≤ of y ↔ x ≤ y :=
  DedekindCut.principal_le_principal

@[simp, grind =]
lemma of_lt_of_iff {x y : E} : of x < of y ↔ x < y :=
  DedekindCut.principal_lt_principal

/-- Membership in `A.left` is equivalent to `of x ≤ A`. -/
@[simp, grind =]
lemma of_le_iff {x : E} {A : OrderCompletion E} : of x ≤ A ↔ x ∈ A.left :=
  DedekindCut.principal_le_iff

/-- Membership in `A.right` is equivalent to `A ≤ of y`. -/
@[simp, grind =]
lemma le_of_iff {A : OrderCompletion E} {y : E} : A ≤ of y ↔ y ∈ A.right :=
  DedekindCut.le_principal_iff

/-- Every element of `OrderCompletion E` is bounded above by some principal cut `of y`. -/
theorem exists_le_of (A : OrderCompletion E) : ∃ y : E, A ≤ of y := by
  obtain ⟨y, hy⟩ := A.right_nonempty
  exact ⟨y, le_of_iff.mpr hy⟩

/-- Every element of `OrderCompletion E` is bounded below by some principal cut `of x`. -/
theorem exists_of_le (A : OrderCompletion E) : ∃ x : E, of x ≤ A := by
  obtain ⟨x, hx⟩ := A.left_nonempty
  exact ⟨x, of_le_iff.mpr hx⟩

end Preorder

section PartialOrder

variable {E : Type*} [PartialOrder E]

/-- The principal cut embedding `OrderCompletion.of` is injective on partial orders. -/
theorem of_injective : Function.Injective (of : E → OrderCompletion E) :=
  fun _ _ h ↦ DedekindCut.principal_inj.mp (congrArg cut h)

@[simp, grind =]
lemma of_inj {x y : E} : of x = of y ↔ x = y := of_injective.eq_iff

/-- Supremum recovery in `OrderCompletion E`: every cut `A` is the LUB of `of '' A.left`. -/
theorem isLUB_image_of_left (A : OrderCompletion E) : IsLUB (of '' A.left) A := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact of_le_iff.mpr ha
  · intro B hB
    rw [le_iff_left_subset]
    intro a ha
    exact of_le_iff.mp (hB (Set.mem_image_of_mem of ha))

/-- Infimum recovery in `OrderCompletion E`: every cut `A` is the GLB of `of '' A.right`. -/
theorem isGLB_image_of_right (A : OrderCompletion E) : IsGLB (of '' A.right) A := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact le_of_iff.mpr hb
  · intro B hB
    rw [le_iff_right_subset]
    intro b hb
    exact le_of_iff.mp (hB (Set.mem_image_of_mem of hb))

end PartialOrder

section Lattice

variable {E : Type*} [Lattice E]

private lemma sup_left_nonempty (A B : OrderCompletion E) :
    (A.cut ⊔ B.cut).left.Nonempty := by
  obtain ⟨a, ha⟩ := A.left_nonempty
  exact ⟨a, (DedekindCut.left_subset_left_iff.mpr (le_sup_left : A.cut ≤ A.cut ⊔ B.cut)) ha⟩

private lemma sup_right_nonempty (A B : OrderCompletion E) :
    (A.cut ⊔ B.cut).right.Nonempty := by
  obtain ⟨b₁, hb₁⟩ := A.right_nonempty
  obtain ⟨b₂, hb₂⟩ := B.right_nonempty
  refine ⟨b₁ ⊔ b₂, ?_⟩
  exact DedekindCut.le_principal_iff.mp <| sup_le
    (DedekindCut.le_principal_iff.mpr (A.isUpperSet_right le_sup_left hb₁))
    (DedekindCut.le_principal_iff.mpr (B.isUpperSet_right le_sup_right hb₂))

private lemma inf_left_nonempty (A B : OrderCompletion E) :
    (A.cut ⊓ B.cut).left.Nonempty := by
  obtain ⟨a₁, ha₁⟩ := A.left_nonempty
  obtain ⟨a₂, ha₂⟩ := B.left_nonempty
  refine ⟨a₁ ⊓ a₂, ?_⟩
  exact DedekindCut.principal_le_iff.mp <| le_inf
    (DedekindCut.principal_le_iff.mpr (A.isLowerSet_left inf_le_left ha₁))
    (DedekindCut.principal_le_iff.mpr (B.isLowerSet_left inf_le_right ha₂))

private lemma inf_right_nonempty (A B : OrderCompletion E) :
    (A.cut ⊓ B.cut).right.Nonempty := by
  obtain ⟨b, hb⟩ := A.right_nonempty
  exact ⟨b, (DedekindCut.right_subset_right_iff.mpr (inf_le_left : A.cut ⊓ B.cut ≤ A.cut)) hb⟩

/-- Explicit `Max` instance on `OrderCompletion E` induced from `DedekindCut E`. -/
instance instMax : Max (OrderCompletion E) where
  max A B := ⟨A.cut ⊔ B.cut, by exact sup_left_nonempty A B, by exact sup_right_nonempty A B⟩

/-- Explicit `Min` instance on `OrderCompletion E` induced from `DedekindCut E`. -/
instance instMin : Min (OrderCompletion E) where
  min A B := ⟨A.cut ⊓ B.cut, by exact inf_left_nonempty A B, by exact inf_right_nonempty A B⟩

@[simp, grind =]
lemma cut_sup (A B : OrderCompletion E) : (A ⊔ B).cut = A.cut ⊔ B.cut := rfl

@[simp, grind =]
lemma cut_inf (A B : OrderCompletion E) : (A ⊓ B).cut = A.cut ⊓ B.cut := rfl

@[simp, grind =]
lemma right_sup (A B : OrderCompletion E) : (A ⊔ B).right = A.right ∩ B.right := rfl

@[simp, grind =]
lemma left_inf (A B : OrderCompletion E) : (A ⊓ B).left = A.left ∩ B.left := rfl

/-- Canonical `Lattice` instance on `OrderCompletion E`. -/
instance instLattice : Lattice (OrderCompletion E) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left _ _ := le_sup_left (α := DedekindCut E)
  le_sup_right _ _ := le_sup_right (α := DedekindCut E)
  sup_le _ _ _ hac hbc := sup_le (α := DedekindCut E) hac hbc
  inf_le_left _ _ := inf_le_left (α := DedekindCut E)
  inf_le_right _ _ := inf_le_right (α := DedekindCut E)
  le_inf _ _ _ hca hcb := le_inf (α := DedekindCut E) hca hcb

@[simp, grind =]
lemma of_sup (x y : E) : of (x ⊔ y) = of x ⊔ of y :=
  OrderCompletion.ext (DedekindCut.principal_sup x y)

@[simp, grind =]
lemma of_inf (x y : E) : of (x ⊓ y) = of x ⊓ of y :=
  OrderCompletion.ext (DedekindCut.principal_inf x y)

private lemma sSup_cut_left_nonempty {S : Set (OrderCompletion E)} (hne : S.Nonempty) :
    (sSup (cut '' S)).left.Nonempty := by
  obtain ⟨A₀, hA₀⟩ := hne
  obtain ⟨a₀, ha₀⟩ := A₀.left_nonempty
  have hle : A₀.cut ≤ sSup (cut '' S) := le_sSup (Set.mem_image_of_mem cut hA₀)
  exact ⟨a₀, DedekindCut.left_subset_left_iff.mpr hle ha₀⟩

private lemma sSup_cut_right_nonempty {S : Set (OrderCompletion E)} (hbdd : BddAbove S) :
    (sSup (cut '' S)).right.Nonempty := by
  obtain ⟨U, hU⟩ := hbdd
  obtain ⟨u, hu⟩ := U.right_nonempty
  have hle : sSup (cut '' S) ≤ U.cut := sSup_le fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ hU hA
  exact ⟨u, DedekindCut.right_subset_right_iff.mpr hle hu⟩

private lemma sInf_cut_left_nonempty {S : Set (OrderCompletion E)} (hbdd : BddBelow S) :
    (sInf (cut '' S)).left.Nonempty := by
  obtain ⟨L, hL⟩ := hbdd
  obtain ⟨l, hl⟩ := L.left_nonempty
  have hle : L.cut ≤ sInf (cut '' S) := le_sInf fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ hL hA
  exact ⟨l, DedekindCut.left_subset_left_iff.mpr hle hl⟩

private lemma sInf_cut_right_nonempty {S : Set (OrderCompletion E)} (hne : S.Nonempty) :
    (sInf (cut '' S)).right.Nonempty := by
  obtain ⟨A₀, hA₀⟩ := hne
  obtain ⟨b₀, hb₀⟩ := A₀.right_nonempty
  have hle : sInf (cut '' S) ≤ A₀.cut := sInf_le (Set.mem_image_of_mem cut hA₀)
  exact ⟨b₀, DedekindCut.right_subset_right_iff.mpr hle hb₀⟩

end Lattice

section ConditionallyComplete

variable {E : Type*} [Lattice E] [Nonempty E]

/-- Canonical `SupSet` instance on `OrderCompletion E`. -/
noncomputable instance instSupSet : SupSet (OrderCompletion E) where
  sSup S := by
    classical
    exact if h : S.Nonempty ∧ BddAbove S then
      ⟨sSup (cut '' S), by exact sSup_cut_left_nonempty h.1, by exact sSup_cut_right_nonempty h.2⟩
    else of (Classical.arbitrary E)

/-- Canonical `InfSet` instance on `OrderCompletion E`. -/
noncomputable instance instInfSet : InfSet (OrderCompletion E) where
  sInf S := by
    classical
    exact if h : S.Nonempty ∧ BddBelow S then
      ⟨sInf (cut '' S), by exact sInf_cut_left_nonempty h.2, by exact sInf_cut_right_nonempty h.1⟩
    else of (Classical.arbitrary E)

private lemma cut_sSup {S : Set (OrderCompletion E)} (hne : S.Nonempty) (hbdd : BddAbove S) :
    (sSup S).cut = sSup (cut '' S) := by
  classical
  change (if h : S.Nonempty ∧ BddAbove S then
      ⟨sSup (cut '' S), sSup_cut_left_nonempty h.1, sSup_cut_right_nonempty h.2⟩
    else of (Classical.arbitrary E)).cut = sSup (cut '' S)
  rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)]

private lemma cut_sInf {S : Set (OrderCompletion E)} (hne : S.Nonempty) (hbdd : BddBelow S) :
    (sInf S).cut = sInf (cut '' S) := by
  classical
  change (if h : S.Nonempty ∧ BddBelow S then
      ⟨sInf (cut '' S), sInf_cut_left_nonempty h.2, sInf_cut_right_nonempty h.1⟩
    else of (Classical.arbitrary E)).cut = sInf (cut '' S)
  rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)]

/-- Canonical `ConditionallyCompleteLattice` instance on `OrderCompletion E`. -/
noncomputable instance instConditionallyCompleteLattice :
    ConditionallyCompleteLattice (OrderCompletion E) where
  isLUB_csSup S hne hbdd := by
    refine ⟨fun A hA ↦ ?_, fun U hU ↦ ?_⟩
    · change A.cut ≤ (sSup S).cut
      rw [cut_sSup hne hbdd]
      exact le_sSup (Set.mem_image_of_mem cut hA)
    · change (sSup S).cut ≤ U.cut
      rw [cut_sSup hne hbdd]
      exact sSup_le fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ hU hA
  isGLB_csInf S hne hbdd := by
    refine ⟨fun A hA ↦ ?_, fun L hL ↦ ?_⟩
    · change (sInf S).cut ≤ A.cut
      rw [cut_sInf hne hbdd]
      exact sInf_le (Set.mem_image_of_mem cut hA)
    · change L.cut ≤ (sInf S).cut
      rw [cut_sInf hne hbdd]
      exact le_sInf fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ hL hA

end ConditionallyComplete

/-! ### Archimedean Gap Lemma, Group Structure, and Vector Lattice Structure -/

section ZeroDef

variable {E : Type*} [Zero E] [Preorder E]

/-- Zero element `0 = of 0` in `OrderCompletion E`. -/
instance instZero : Zero (OrderCompletion E) where
  zero := of 0

lemma zero_def : (0 : OrderCompletion E) = of 0 := rfl

@[simp, grind =]
lemma cut_zero : (0 : OrderCompletion E).cut = DedekindCut.principal 0 := rfl

@[simp, grind =]
lemma left_zero : (0 : OrderCompletion E).left = Set.Iic 0 := DedekindCut.left_principal 0

@[simp, grind =]
lemma right_zero : (0 : OrderCompletion E).right = Set.Ici 0 := DedekindCut.right_principal 0

@[simp, grind =]
lemma of_zero : of (0 : E) = 0 := rfl

end ZeroDef

section LatticeGroupOps

section BasicGroupOps

variable {E : Type*} [AddCommGroup E] [Lattice E]

private lemma addCut_left_nonempty (A B : OrderCompletion E) :
    (Order.dmClosure E (A.left + B.left)).Nonempty := by
  obtain ⟨a, ha⟩ := A.left_nonempty
  obtain ⟨b, hb⟩ := B.left_nonempty
  exact ⟨a + b, Order.subset_dmClosure _ (Set.add_mem_add ha hb)⟩

private lemma upperBounds_neg_eq (S : Set E) [IsOrderedAddMonoid E] :
    upperBounds (-S) = -lowerBounds S := by
  ext x
  simp only [mem_upperBounds, Set.mem_neg, mem_lowerBounds]
  exact ⟨fun h y hy ↦ neg_le.mp (h (-y) (by simpa using hy)),
    fun h y hy ↦ by simpa using le_neg.mp (h (-y) hy)⟩

private lemma lowerBounds_neg_eq (S : Set E) [IsOrderedAddMonoid E] :
    lowerBounds (-S) = -upperBounds S := by
  ext x
  simp only [mem_lowerBounds, Set.mem_neg, mem_upperBounds]
  exact ⟨fun h y hy ↦ le_neg.mp (h (-y) (by simpa using hy)),
    fun h y hy ↦ by simpa using neg_le.mp (h (-y) hy)⟩

private lemma negCut_upper [IsOrderedAddMonoid E] (A : OrderCompletion E) :
    upperBounds (-A.right) = -A.left := by
  rw [upperBounds_neg_eq, A.lowerBounds_right]

private lemma negCut_lower [IsOrderedAddMonoid E] (A : OrderCompletion E) :
    lowerBounds (-A.left) = -A.right := by
  rw [lowerBounds_neg_eq, A.upperBounds_left]

/-- Negation `-A` in `OrderCompletion E` defined by `(-A).left = -A.right` and
`(-A).right = -A.left`. -/
instance instNeg [IsOrderedAddMonoid E] : Neg (OrderCompletion E) where
  neg A :=
    { cut :=
        { extent := -A.right
          intent := -A.left
          upperPolar_extent := by exact negCut_upper A
          lowerPolar_intent := by exact negCut_lower A }
      left_nonempty := A.right_nonempty.neg
      right_nonempty := A.left_nonempty.neg }

lemma neg_def [IsOrderedAddMonoid E] (A : OrderCompletion E) :
    (-A).cut =
      { extent := -A.right
        intent := -A.left
        upperPolar_extent := by exact negCut_upper A
        lowerPolar_intent := by exact negCut_lower A } := rfl

@[simp, grind =]
lemma left_neg [IsOrderedAddMonoid E] (A : OrderCompletion E) : (-A).left = -A.right := rfl

@[simp, grind =]
lemma right_neg [IsOrderedAddMonoid E] (A : OrderCompletion E) : (-A).right = -A.left := rfl

@[simp, grind =]
lemma of_neg [IsOrderedAddMonoid E] (x : E) : of (-x) = -of x :=
  ext_left (by ext y; simp)

private lemma addCut_right_nonempty [IsOrderedAddMonoid E] (A B : OrderCompletion E) :
    (upperBounds (A.left + B.left)).Nonempty := by
  obtain ⟨b₁, hb₁⟩ := A.right_nonempty
  obtain ⟨b₂, hb₂⟩ := B.right_nonempty
  refine ⟨b₁ + b₂, ?_⟩
  rintro _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩
  exact add_le_add (le_of_mem_left_of_mem_right ha₁ hb₁) (le_of_mem_left_of_mem_right ha₂ hb₂)

/-- Addition `A + B` in `OrderCompletion E` defined via the Dedekind–MacNeille closure
`(A + B).left = Order.dmClosure E (A.left + B.left)`. -/
instance instAdd [IsOrderedAddMonoid E] : Add (OrderCompletion E) where
  add A B :=
    { cut :=
        { extent := Order.dmClosure E (A.left + B.left)
          intent := upperBounds (A.left + B.left)
          upperPolar_extent := Order.upperBounds_dmClosure (A.left + B.left)
          lowerPolar_intent := rfl }
      left_nonempty := by exact addCut_left_nonempty A B
      right_nonempty := by exact addCut_right_nonempty A B }

@[simp, grind =]
lemma left_add [IsOrderedAddMonoid E] (A B : OrderCompletion E) :
    (A + B).left = Order.dmClosure E (A.left + B.left) := rfl

@[simp, grind =]
lemma right_add [IsOrderedAddMonoid E] (A B : OrderCompletion E) :
    (A + B).right = upperBounds (A.left + B.left) := rfl

@[grind =]
lemma mem_right_add_iff [IsOrderedAddMonoid E] {A B : OrderCompletion E} {u : E} :
    u ∈ (A + B).right ↔ ∀ a ∈ A.left, ∀ b ∈ B.left, a + b ≤ u := by
  rw [right_add, mem_upperBounds]
  exact ⟨fun h a ha b hb ↦ h _ (Set.add_mem_add ha hb),
    fun h _ ⟨a, ha, b, hb, hEq⟩ ↦ hEq ▸ h a ha b hb⟩

private lemma add_subset_left_add [IsOrderedAddMonoid E] (A B : OrderCompletion E) :
    A.left + B.left ⊆ (A + B).left :=
  Order.subset_dmClosure (A.left + B.left)

@[simp, grind =]
lemma of_add [IsOrderedAddMonoid E] (x y : E) : of (x + y) = of x + of y := by
  refine ext_right ?_
  ext u
  rw [right_of, Set.mem_Ici, mem_right_add_iff]
  refine ⟨fun h a ha b hb ↦ (add_le_add ha hb).trans h, fun h ↦ h x (by simp) y (by simp)⟩

private lemma add_comm_cut [IsOrderedAddMonoid E] (A B : OrderCompletion E) : A + B = B + A :=
  ext_left (by simp only [left_add, add_comm A.left B.left])

private lemma add_zero_cut [IsOrderedAddMonoid E] (A : OrderCompletion E) : A + 0 = A := by
  refine ext_left ?_
  rw [left_add, left_zero]
  have hEq : A.left + Set.Iic (0 : E) = A.left := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨x, hx, 0, Set.mem_Iic.mpr le_rfl, add_zero x⟩⟩
    rintro ⟨a, ha, t, ht, rfl⟩
    exact A.isLowerSet_left (add_le_of_nonpos_right ht) ha
  rw [hEq]
  exact A.cut.isNormalCut_left

private lemma add_le_add_left_cut [IsOrderedAddMonoid E] {A B : OrderCompletion E} (h : A ≤ B)
    (C : OrderCompletion E) : C + A ≤ C + B := by
  rw [le_iff_left_subset, left_add, left_add]
  exact Order.dmClosure_mono (Set.add_subset_add_left (le_iff_left_subset.mp h))

private lemma upperBounds_add_add_left_eq [IsOrderedAddMonoid E]
    (A B C : OrderCompletion E) :
    upperBounds ((A + B).left + C.left) = upperBounds (A.left + B.left + C.left) := by
  ext u
  simp only [mem_upperBounds]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rcases hx with ⟨y, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact h _ (Set.add_mem_add (add_subset_left_add A B (Set.add_mem_add ha hb)) hc)
  · rcases hx with ⟨y, hy, c, hc, rfl⟩
    have hle : (A + B).left ⊆ Set.Iic (u - c) := by
      have hsub : A.left + B.left ⊆ Set.Iic (u - c) := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact Set.mem_Iic.mpr (le_sub_iff_add_le.mpr
          (h _ (Set.add_mem_add (Set.add_mem_add ha hb) hc)))
      calc (A + B).left = Order.dmClosure E (A.left + B.left) := rfl
        _ ⊆ Order.dmClosure E (Set.Iic (u - c)) := Order.dmClosure_mono hsub
        _ = Set.Iic (u - c) := Order.isNormalCut_Iic (u - c)
    exact le_sub_iff_add_le.mp (hle hy)

private lemma upperBounds_add_add_right_eq [IsOrderedAddMonoid E]
    (A B C : OrderCompletion E) :
    upperBounds (A.left + (B + C).left) = upperBounds (A.left + (B.left + C.left)) := by
  rw [add_comm A.left, upperBounds_add_add_left_eq B C A, add_comm _ A.left]

private lemma add_assoc_cut [IsOrderedAddMonoid E] (A B C : OrderCompletion E) :
    A + B + C = A + (B + C) := by
  refine ext_right ?_
  rw [right_add, right_add, upperBounds_add_add_left_eq, upperBounds_add_add_right_eq, add_assoc]

end BasicGroupOps

section ArchimedeanGroup

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [IsArchimedeanLatticeGroup E]

/-- **Archimedean gap property**: in any Archimedean lattice-ordered abelian group `E`, for any
bounded cut `A : OrderCompletion E`, `0` is the greatest lower bound of
`{b - a | a ∈ A.left, b ∈ A.right}`. -/
theorem isGLB_sub_left_right_zero (A : OrderCompletion E) :
    IsGLB {z : E | ∃ a ∈ A.left, ∃ b ∈ A.right, z = b - a} 0 := by
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact sub_nonneg.mpr (le_of_mem_left_of_mem_right ha hb)
  · obtain ⟨a₀, ha₀⟩ := A.left_nonempty
    obtain ⟨b₀, hb₀⟩ := A.right_nonempty
    have hw0 : w⁺ = 0 := by
      refine IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (posPart_nonneg w)
        (sub_nonneg.mpr (le_of_mem_left_of_mem_right ha₀ hb₀)) ?_
      have hstep : ∀ a ∈ A.left, a + w⁺ ∈ A.left := fun a ha ↦ by
        rw [← A.lowerBounds_right]
        intro b hb
        have hwb : w ≤ b - a := hw ⟨a, ha, b, hb, rfl⟩
        have h0b : 0 ≤ b - a := sub_nonneg.mpr (le_of_mem_left_of_mem_right ha hb)
        have hsup : w⁺ ≤ b - a := sup_le hwb h0b
        exact le_sub_iff_add_le'.mp hsup
      have hnsmul : ∀ n : ℕ, a₀ + n • w⁺ ∈ A.left := fun n ↦ by
        induction n with
        | zero =>
          rw [zero_nsmul, add_zero]
          exact ha₀
        | succ k ih =>
          simpa only [succ_nsmul, ← add_assoc] using hstep (a₀ + k • w⁺) ih
      intro n
      exact le_sub_iff_add_le'.mpr (le_of_mem_left_of_mem_right (hnsmul n) hb₀)
    exact (le_posPart w).trans_eq hw0

private lemma neg_add_cancel_cut (A : OrderCompletion E) : -A + A = 0 := by
  refine ext_right ?_
  ext u
  rw [right_zero, Set.mem_Ici, mem_right_add_iff]
  refine ⟨fun h ↦ ?_, fun hu b hb a ha ↦ ?_⟩
  · have hglb := isGLB_sub_left_right_zero A
    have hlb : -u ∈ lowerBounds {z : E | ∃ a ∈ A.left, ∃ b ∈ A.right, z = b - a} := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have hba : -b + a ≤ u := h (-b) (by simpa [left_neg] using hb) a ha
      have hneg : -u ≤ -(-b + a) := neg_le_neg hba
      simpa [sub_eq_add_neg, add_comm] using hneg
    exact neg_nonpos.mp (hglb.2 hlb)
  · rw [left_neg, Set.mem_neg] at hb
    calc b + a = a - (-b) := by abel
      _ ≤ 0 := sub_nonpos.mpr (le_of_mem_left_of_mem_right ha hb)
      _ ≤ u := hu

/-- Canonical `AddCommGroup` instance on `OrderCompletion E`. -/
instance instAddCommGroup : AddCommGroup (OrderCompletion E) where
  add := (· + ·)
  add_assoc A B C := by exact add_assoc_cut A B C
  zero := 0
  zero_add A := by exact (add_comm_cut 0 A).trans (add_zero_cut A)
  add_zero A := by exact add_zero_cut A
  neg := (- ·)
  neg_add_cancel A := by exact neg_add_cancel_cut A
  add_comm A B := by exact add_comm_cut A B
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp, grind =]
lemma of_sub (x y : E) : of (x - y) = of x - of y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, of_add, of_neg]

/-- Canonical `IsOrderedAddMonoid` instance on `OrderCompletion E`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (OrderCompletion E) where
  add_le_add_left a b h c := by
    rw [add_comm a c, add_comm b c]
    exact add_le_add_left_cut h c

private lemma of_nsmul (n : ℕ) (x : E) : of (n • x) = n • of x := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, of_add, ih]

/-- Canonical `IsArchimedeanLatticeGroup` instance on `OrderCompletion E`. -/
instance instIsArchimedeanLatticeGroup : IsArchimedeanLatticeGroup (OrderCompletion E) where
  eq_zero_of_forall_nsmul_le x y hx _ hb := by
    obtain ⟨b, hb_le⟩ := exists_le_of y
    refine le_antisymm ?_ hx
    rw [le_iff_left_subset, left_zero]
    intro a ha
    have hnsmul_le : ∀ n : ℕ, n • a ≤ b := fun n ↦ by
      have h2 : n • of a ≤ y := (nsmul_le_nsmul_right (of_le_iff.mpr ha) n).trans (hb n)
      exact of_le_of_iff.mp ((of_nsmul n a).symm ▸ h2.trans hb_le)
    have ha_pos : a⁺ = 0 := by
      refine IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (posPart_nonneg a)
        (posPart_nonneg b) fun n ↦ ?_
      rw [← nsmul_posPart]
      exact sup_le ((hnsmul_le n).trans (le_posPart b)) (posPart_nonneg b)
    exact posPart_eq_zero.mp ha_pos

@[simp, grind =]
lemma of_abs (x : E) : of |x| = |of x| := by
  rw [abs, abs, of_sup, of_neg]

@[simp, grind =]
lemma of_posPart (x : E) : of x⁺ = (of x)⁺ := by
  rw [posPart_def, posPart_def, of_sup, of_zero]

@[simp, grind =]
lemma of_negPart (x : E) : of x⁻ = (of x)⁻ := by
  rw [negPart_def, negPart_def, of_sup, of_neg, of_zero]

omit [IsOrderedAddMonoid E] [IsArchimedeanLatticeGroup E] in
/-- Nonnegative majorizing property: any `0 ≤ A` in `OrderCompletion E` is bounded above by
`of y` for some `0 ≤ y` in `E`. -/
theorem exists_nonneg_le_of {A : OrderCompletion E} (hA : 0 ≤ A) :
    ∃ y : E, 0 ≤ y ∧ A ≤ of y := by
  obtain ⟨y, hy⟩ := exists_le_of A
  exact ⟨y, of_le_of_iff.mp (hA.trans hy), hy⟩

omit [IsOrderedAddMonoid E] [IsArchimedeanLatticeGroup E] in
/-- Order-density of `of` in `OrderCompletion E`: any strictly positive `0 < A` dominates
`of x` for some `0 < x` in `E`. -/
theorem exists_pos_of_le {A : OrderCompletion E} (hA : 0 < A) :
    ∃ x : E, 0 < x ∧ of x ≤ A := by
  have hsub : ¬ A.left ⊆ (0 : OrderCompletion E).left := fun hsub ↦
    hA.not_ge (le_iff_left_subset.mpr hsub)
  rw [Set.not_subset] at hsub
  obtain ⟨a, ha, ha0⟩ := hsub
  rw [left_zero, Set.mem_Iic] at ha0
  have ha_pos : 0 < a⁺ := lt_of_le_of_ne (posPart_nonneg a) fun heq ↦
    ha0 (posPart_eq_zero.mp heq.symm)
  have ha_mem : a⁺ ∈ A.left := by
    rw [posPart_def]
    exact of_le_iff.mp (by rw [of_sup, of_zero]; exact sup_le (of_le_iff.mpr ha) hA.le)
  exact ⟨a⁺, ha_pos, of_le_iff.mpr ha_mem⟩

end ArchimedeanGroup

end LatticeGroupOps

/-! ### Real Scalar Multiplication and Vector Lattice Structure -/

section RealVectorLattice

section SMulDefs

variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E] [PosSMulMono ℝ E]

private lemma smulCut_upper {r : ℝ} (hr : 0 < r) (A : OrderCompletion E) :
    upperBounds (r • A.left) = r • A.right := by
  rw [upperBounds_smul_of_pos hr, A.upperBounds_left]

private lemma smulCut_lower {r : ℝ} (hr : 0 < r) (A : OrderCompletion E) :
    lowerBounds (r • A.right) = r • A.left := by
  rw [lowerBounds_smul_of_pos hr, A.lowerBounds_right]

/-- Positive scalar cut `r • A` for `0 < r`, defined directly via the order isomorphism
`x ↦ r • x`. -/
@[expose] def posSMulCut {r : ℝ} (hr : 0 < r) (A : OrderCompletion E) : OrderCompletion E where
  cut :=
    { extent := r • A.left
      intent := r • A.right
      upperPolar_extent := by exact smulCut_upper hr A
      lowerPolar_intent := by exact smulCut_lower hr A }
  left_nonempty := A.left_nonempty.smul_set
  right_nonempty := A.right_nonempty.smul_set

@[simp, grind =]
lemma left_posSMulCut {r : ℝ} (hr : 0 < r) (A : OrderCompletion E) :
    (posSMulCut hr A).left = r • A.left := rfl

@[simp, grind =]
lemma right_posSMulCut {r : ℝ} (hr : 0 < r) (A : OrderCompletion E) :
    (posSMulCut hr A).right = r • A.right := rfl

lemma posSMulCut_of {r : ℝ} (hr : 0 < r) (x : E) :
    posSMulCut hr (of x) = of (r • x) := by
  refine ext_left ?_
  ext y
  rw [left_posSMulCut, left_of, left_of, Set.mem_Iic,
    show r • Set.Iic x = (r • ·) '' Set.Iic x from rfl, Set.mem_image]
  refine ⟨?_, fun hy ↦ ⟨r⁻¹ • y, (inv_smul_le_iff_of_pos hr).mpr hy, smul_inv_smul₀ hr.ne' y⟩⟩
  rintro ⟨a, ha, rfl⟩
  exact smul_le_smul_of_nonneg_left ha hr.le

end SMulDefs

section SMulInstance

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- Real scalar multiplication on `OrderCompletion E`: positive scaling by `r • A.left` for
`r > 0`, `0` for `r = 0`, and `-((-r) • A)` for `r < 0`. -/
noncomputable instance instSMulReal : SMul ℝ (OrderCompletion E) where
  smul r A :=
    if hpos : 0 < r then posSMulCut hpos A
    else if hneg : r < 0 then -(posSMulCut (neg_pos.mpr hneg) A)
    else 0

lemma smul_pos_def {r : ℝ} (hr : 0 < r) (A : OrderCompletion E) :
    r • A = posSMulCut hr A := by
  change (if hpos : 0 < r then posSMulCut hpos A else _) = posSMulCut hr A
  rw [dite_eq_left_of_eq_true (eq_true hr)]

lemma smul_zero_def (A : OrderCompletion E) : (0 : ℝ) • A = 0 := by
  change (if hpos : (0 : ℝ) < 0 then posSMulCut hpos A
    else if hneg : (0 : ℝ) < 0 then -(posSMulCut (neg_pos.mpr hneg) A) else 0) = 0
  rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl (0 : ℝ))),
    dite_eq_right_of_eq_false (eq_false (lt_irrefl (0 : ℝ)))]

lemma smul_neg_def {r : ℝ} (hr : r < 0) (A : OrderCompletion E) :
    r • A = -(posSMulCut (neg_pos.mpr hr) A) := by
  change (if hpos : 0 < r then posSMulCut hpos A
    else if hneg : r < 0 then -(posSMulCut (neg_pos.mpr hneg) A) else 0) = _
  rw [dite_eq_right_of_eq_false (eq_false hr.not_gt), dite_eq_left_of_eq_true (eq_true hr)]

@[simp, grind =]
lemma left_smul_of_pos {r : ℝ} (hr : 0 < r) (A : OrderCompletion E) :
    (r • A).left = r • A.left := by
  rw [smul_pos_def hr A, left_posSMulCut]

@[simp, grind =]
lemma right_smul_of_pos {r : ℝ} (hr : 0 < r) (A : OrderCompletion E) :
    (r • A).right = r • A.right := by
  rw [smul_pos_def hr A, right_posSMulCut]

@[simp, grind =]
lemma of_smul (r : ℝ) (x : E) : of (r • x) = r • of x := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [smul_neg_def hr, posSMulCut_of (neg_pos.mpr hr), ← of_neg, neg_smul, neg_neg]
  · rw [zero_smul, of_zero, smul_zero_def]
  · rw [smul_pos_def hr, posSMulCut_of hr]

private lemma one_smul_cut (A : OrderCompletion E) : (1 : ℝ) • A = A := by
  rw [smul_pos_def zero_lt_one]
  exact ext_left (by simp [left_posSMulCut])

omit [IsOrderedAddMonoid E] in
private lemma posSMulCut_posSMulCut {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (A : OrderCompletion E) :
    posSMulCut hr (posSMulCut hs A) = posSMulCut (mul_pos hr hs) A :=
  ext_left (by simp [left_posSMulCut, mul_smul])

private lemma posSMulCut_neg {r : ℝ} (hr : 0 < r) (A : OrderCompletion E) :
    posSMulCut hr (-A) = -(posSMulCut hr A) :=
  ext_left (by simp [left_posSMulCut, left_neg, right_posSMulCut, Set.smul_set_neg])

section ArchimedeanVectorLattice

variable [IsArchimedeanLatticeGroup E]

private lemma neg_smul_cut (r : ℝ) (A : OrderCompletion E) : (-r) • A = -(r • A) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [smul_neg_def hr, neg_neg, smul_pos_def (neg_pos.mpr hr)]
  · rw [neg_zero, smul_zero_def, neg_zero]
  · have hnr : -r < 0 := neg_neg_of_pos hr
    rw [smul_neg_def hnr, smul_pos_def hr]
    exact congrArg Neg.neg (ext_left (by simp [left_posSMulCut]))

private lemma smul_zero_cut (r : ℝ) : r • (0 : OrderCompletion E) = 0 := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [smul_neg_def hr, zero_def, posSMulCut_of (neg_pos.mpr hr), smul_zero, of_zero, neg_zero]
  · exact smul_zero_def 0
  · rw [smul_pos_def hr, zero_def, posSMulCut_of hr, smul_zero, of_zero]

private lemma mul_smul_cut (r s : ℝ) (A : OrderCompletion E) :
    (r * s) • A = r • (s • A) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr <;> rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hrs : 0 < r * s := mul_pos_of_neg_of_neg hr hs
    rw [smul_pos_def hrs, smul_neg_def hr, smul_neg_def hs, posSMulCut_neg, neg_neg,
      posSMulCut_posSMulCut]
    exact ext_left (by simp [left_posSMulCut, neg_mul, mul_neg])
  · rw [mul_zero, smul_zero_def A, smul_zero_cut r]
  · have hrs : r * s < 0 := mul_neg_of_neg_of_pos hr hs
    rw [smul_neg_def hrs, smul_neg_def hr, smul_pos_def hs, posSMulCut_posSMulCut]
    exact congrArg Neg.neg (ext_left (by simp [left_posSMulCut, neg_mul]))
  · rw [zero_mul, smul_zero_def, smul_zero_def]
  · rw [zero_mul, smul_zero_def, smul_zero_def]
  · rw [zero_mul, smul_zero_def, smul_zero_def]
  · have hrs : r * s < 0 := mul_neg_of_pos_of_neg hr hs
    rw [smul_neg_def hrs, smul_pos_def hr, smul_neg_def hs, posSMulCut_neg, posSMulCut_posSMulCut]
    exact congrArg Neg.neg (ext_left (by simp [left_posSMulCut, mul_neg]))
  · rw [mul_zero, smul_zero_def A, smul_zero_cut r]
  · rw [smul_pos_def (mul_pos hr hs), smul_pos_def hr, smul_pos_def hs, posSMulCut_posSMulCut]

omit [IsArchimedeanLatticeGroup E] in
private lemma smul_add_cut_of_pos {r : ℝ} (hr : 0 < r) (A B : OrderCompletion E) :
    r • (A + B) = r • A + r • B := by
  refine ext_left ?_
  rw [left_smul_of_pos hr, left_add, left_add, left_smul_of_pos hr, left_smul_of_pos hr]
  have h1 : r • Order.dmClosure E (A.left + B.left) =
      Order.dmClosure E (r • (A.left + B.left)) := by
    rw [Order.dmClosure_apply, Order.dmClosure_apply, upperBounds_smul_of_pos hr,
      lowerBounds_smul_of_pos hr]
  have h2 : r • (A.left + B.left) = r • A.left + r • B.left := by
    ext z
    simp only [Set.mem_smul_set, Set.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨r • a, ⟨a, ha, rfl⟩, r • b, ⟨b, hb, rfl⟩, (smul_add r a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, smul_add r a b⟩
  rw [h1, h2]

private lemma smul_add_cut (r : ℝ) (A B : OrderCompletion E) :
    r • (A + B) = r • A + r • B := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [smul_neg_def hr, smul_neg_def hr, smul_neg_def hr,
      ← smul_pos_def (neg_pos.mpr hr), ← smul_pos_def (neg_pos.mpr hr),
      ← smul_pos_def (neg_pos.mpr hr), smul_add_cut_of_pos (neg_pos.mpr hr), neg_add]
  · rw [smul_zero_def, smul_zero_def, smul_zero_def, add_zero]
  · exact smul_add_cut_of_pos hr A B

omit [IsArchimedeanLatticeGroup E] in
private lemma add_smul_cut_of_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (A : OrderCompletion E) : (r + s) • A = r • A + s • A := by
  have hrs : 0 < r + s := add_pos hr hs
  refine le_antisymm ?_ ?_
  · rw [le_iff_left_subset, left_smul_of_pos hrs, left_add, left_smul_of_pos hr,
      left_smul_of_pos hs]
    rintro _ ⟨x, hx, rfl⟩
    change (r + s) • x ∈ Order.dmClosure E (r • A.left + s • A.left)
    rw [add_smul]
    exact Order.subset_dmClosure _ (Set.add_mem_add (Set.smul_mem_smul_set hx)
      (Set.smul_mem_smul_set hx))
  · refine le_iff_right_subset.mpr ?_
    intro u hu
    change u ∈ ((r + s) • A).right at hu
    rw [right_smul_of_pos hrs] at hu
    obtain ⟨w, hw, hwu⟩ := Set.mem_smul_set.mp hu
    rw [right_add, mem_upperBounds]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [left_smul_of_pos hr] at hx
    rw [left_smul_of_pos hs] at hy
    obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.mp hx
    obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.mp hy
    have hsup : a ⊔ b ∈ A.left :=
      of_le_iff.mp (by rw [of_sup]; exact sup_le (of_le_iff.mpr ha) (of_le_iff.mpr hb))
    have hle : a ⊔ b ≤ w := le_of_mem_left_of_mem_right hsup hw
    calc r • a + s • b ≤ r • (a ⊔ b) + s • (a ⊔ b) :=
          add_le_add (smul_le_smul_of_nonneg_left le_sup_left hr.le)
            (smul_le_smul_of_nonneg_left le_sup_right hs.le)
      _ = (r + s) • (a ⊔ b) := (add_smul r s _).symm
      _ ≤ (r + s) • w := smul_le_smul_of_nonneg_left hle hrs.le
      _ = u := hwu

private lemma add_smul_cut_of_neg_pos {r s : ℝ} (hr : r < 0) (hs : 0 < s)
    (A : OrderCompletion E) : (r + s) • A = r • A + s • A := by
  rcases lt_trichotomy (r + s) 0 with hrs | hrs | hrs
  · have h1 := add_smul_cut_of_pos (neg_pos.mpr hrs) hs A
    rw [show -(r + s) + s = -r by ring, neg_smul_cut, neg_smul_cut] at h1
    exact neg_inj.mp (by
      calc -((r + s) • A) = -(r • A) - s • A := eq_sub_of_add_eq h1.symm
        _ = -(r • A + s • A) := by abel)
  · have hs' : s = -r := eq_neg_of_add_eq_zero_right hrs
    rw [hrs, hs', smul_zero_def, neg_smul_cut, add_neg_cancel]
  · have h1 := add_smul_cut_of_pos hrs (neg_pos.mpr hr) A
    rw [show r + s + -r = s by ring, neg_smul_cut] at h1
    exact eq_add_of_sub_eq (by
      calc (r + s) • A - s • A = (r + s) • A - ((r + s) • A + -(r • A)) := by rw [h1]
        _ = r • A := by abel)

private lemma add_smul_cut (r s : ℝ) (A : OrderCompletion E) :
    (r + s) • A = r • A + s • A := by
  rcases lt_trichotomy r 0 with hr | rfl | hr <;> rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h1 := add_smul_cut_of_pos (neg_pos.mpr hr) (neg_pos.mpr hs) A
    rw [show -r + -s = -(r + s) by ring, neg_smul_cut, neg_smul_cut, neg_smul_cut] at h1
    exact neg_inj.mp (h1.trans (neg_add (r • A) (s • A)).symm)
  · rw [add_zero, smul_zero_def, add_zero]
  · exact add_smul_cut_of_neg_pos hr hs A
  · rw [zero_add, smul_zero_def, zero_add]
  · rw [zero_add, smul_zero_def, zero_add]
  · rw [zero_add, smul_zero_def, zero_add]
  · rw [add_comm r s, add_comm (r • A) (s • A)]
    exact add_smul_cut_of_neg_pos hs hr A
  · rw [add_zero, smul_zero_def, add_zero]
  · exact add_smul_cut_of_pos hr hs A

/-- Canonical `Module ℝ (OrderCompletion E)` instance. -/
noncomputable instance instModuleReal : Module ℝ (OrderCompletion E) where
  smul := (· • ·)
  one_smul A := by exact one_smul_cut A
  mul_smul r s A := by exact mul_smul_cut r s A
  smul_zero r := by exact smul_zero_cut r
  smul_add r A B := by exact smul_add_cut r A B
  add_smul r s A := by exact add_smul_cut r s A
  zero_smul A := by exact smul_zero_def A

/-- Canonical `PosSMulMono ℝ (OrderCompletion E)` instance. -/
instance instPosSMulMonoReal : PosSMulMono ℝ (OrderCompletion E) where
  smul_le_smul_of_nonneg_left r hr A B hAB := by
    rcases hr.eq_or_lt with rfl | hpos
    · simp only [zero_smul, le_rfl]
    · rw [le_iff_left_subset, left_smul_of_pos hpos, left_smul_of_pos hpos]
      exact Set.smul_set_mono (le_iff_left_subset.mp hAB)

variable (E) in
/-- The canonical embedding `E →ₗ[ℝ] OrderCompletion E` sending `x` to the principal cut
`(Iic x, Ici x)`. -/
@[expose] def ofLinearMap : E →ₗ[ℝ] OrderCompletion E where
  toFun := of
  map_add' := of_add
  map_smul' r x := by
    change of (r • x) = r • of x
    exact of_smul r x

@[simp, grind =]
lemma ofLinearMap_apply (x : E) : ofLinearMap E x = of x := rfl

end ArchimedeanVectorLattice

end SMulInstance

end RealVectorLattice

/-! ### Canonical Isomorphism for `ℝ` -/

section RealWitness

private lemma eq_of_sSup_real (A : OrderCompletion ℝ) : A = of (sSup A.left) := by
  obtain ⟨a, ha⟩ := A.left_nonempty
  obtain ⟨b, hb⟩ := A.right_nonempty
  have hbdd : BddAbove A.left := ⟨b, fun x hx ↦ le_of_mem_left_of_mem_right hx hb⟩
  have hlub : IsLUB A.left (sSup A.left) := isLUB_csSup ⟨a, ha⟩ hbdd
  refine ext_left ?_
  ext x
  rw [left_of, Set.mem_Iic]
  refine ⟨fun hx ↦ hlub.1 hx, fun hx ↦ ?_⟩
  rw [← A.lowerBounds_right]
  intro y hy
  exact hx.trans (hlub.2 fun z hz ↦ le_of_mem_left_of_mem_right hz hy)

/-- Canonical order isomorphism `OrderCompletion ℝ ≃o ℝ`. -/
@[expose] noncomputable def realOrderIso : OrderCompletion ℝ ≃o ℝ where
  toFun A := sSup A.left
  invFun x := of x
  left_inv A := by exact (eq_of_sSup_real A).symm
  right_inv x := by
    change sSup (of x).left = x
    rw [left_of]
    exact csSup_Iic
  map_rel_iff' {A B} := by
    change sSup A.left ≤ sSup B.left ↔ A ≤ B
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [eq_of_sSup_real A, eq_of_sSup_real B, of_le_of_iff]
      exact h
    · obtain ⟨b, hb⟩ := B.right_nonempty
      exact csSup_le A.left_nonempty fun x hx ↦
        le_csSup ⟨b, fun z hz ↦ le_of_mem_left_of_mem_right hz hb⟩ (le_iff_left_subset.mp h hx)

@[simp, grind =]
lemma realOrderIso_apply (A : OrderCompletion ℝ) : realOrderIso A = sSup A.left := rfl

@[simp, grind =]
lemma realOrderIso_symm_apply (x : ℝ) : realOrderIso.symm x = of x := rfl

/-- Canonical `ℝ`-linear equivalence `OrderCompletion ℝ ≃ₗ[ℝ] ℝ`. -/
@[expose] noncomputable def realLinearEquiv : OrderCompletion ℝ ≃ₗ[ℝ] ℝ where
  toFun := realOrderIso
  invFun := ofLinearMap ℝ
  left_inv A := by
    change of (realOrderIso A) = A
    exact (eq_of_sSup_real A).symm
  right_inv x := by
    change realOrderIso (of x) = x
    exact realOrderIso.apply_symm_apply x
  map_add' A B := by
    have hA : A = of (realOrderIso A) := eq_of_sSup_real A
    have hB : B = of (realOrderIso B) := eq_of_sSup_real B
    conv_lhs => rw [hA, hB, ← of_add]
    exact realOrderIso.apply_symm_apply (realOrderIso A + realOrderIso B)
  map_smul' r A := by
    have hA : A = of (realOrderIso A) := eq_of_sSup_real A
    conv_lhs => rw [hA, ← of_smul]
    exact realOrderIso.apply_symm_apply (r • realOrderIso A)

@[simp, grind =]
lemma realLinearEquiv_apply (A : OrderCompletion ℝ) : realLinearEquiv A = sSup A.left := rfl

@[simp, grind =]
lemma realLinearEquiv_symm_apply (x : ℝ) : realLinearEquiv.symm x = of x := rfl

end RealWitness

end OrderCompletion

end VectorLattice

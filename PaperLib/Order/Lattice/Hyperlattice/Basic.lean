module

public import Mathlib.Data.Set.Lattice.Order

/-!
# Morgado Hyperlattices and Sette Implicative Hyperlattices

Order-theoretic foundations of Morgado hyperlattices (Morgado 1962) and Sette implicative
hyperlattices (Sette 1971) on general preordered sets, bridged to classical lattices, bounded
orders, distributive lattices, generalized Heyting algebras, and Heyting algebras via
`Antisymmetrization`.

## Main declarations

- `PaperLib.Order.SetLE`, `PaperLib.Order.SetSimilar`, `PaperLib.Order.IsStableSet`,
  `PaperLib.Order.preorderMin`, `PaperLib.Order.preorderMax`, `PaperLib.Order.preorderUb`,
  `PaperLib.Order.preorderLb`, `PaperLib.Order.liftHyperOp1`, `PaperLib.Order.liftHyperOp2`.
- `PaperLib.Order.hyperSup`, `PaperLib.Order.hyperInf`, `PaperLib.Order.setHyperSup`,
  `PaperLib.Order.setHyperInf`, `PaperLib.Order.hyperTop`, `PaperLib.Order.hyperBot`,
  `PaperLib.Order.IsMorgadoHyperlattice`, `PaperLib.Order.IsBoundedHyperlattice`,
  `PaperLib.Order.IsDistributiveHyperlattice`, `PaperLib.Order.instLatticeAntisymmetrization`,
  `PaperLib.Order.instBoundedOrderAntisymmetrization`,
  `PaperLib.Order.instDistribLatticeAntisymmetrization`,
  `PaperLib.Order.isDistributiveHyperlattice_of_distribLattice_antisymmetrization`.
- `PaperLib.Order.hyperResidualSet`, `PaperLib.Order.IsSetteImplication`,
  `PaperLib.Order.SetteImplicativeHyperlattice`,
  `PaperLib.Order.isSetteImplication_iff_eq_preorderMax_residual`,
  `PaperLib.Order.hyperImp_eq_preorderMax_residual`,
  `PaperLib.Order.SetteImplicativeHyperlattice.antisymmetrizationGeneralizedHeytingAlgebra`,
  `PaperLib.Order.instHeytingAlgebraAntisymmetrization`,
  `PaperLib.Order.instIsDistributiveHyperlatticeOfSetteImplicativeHyperlattice`,
  `PaperLib.Order.setLE_iff_liftHyperOp2_hyperImp_eq_hyperTop`,
  `PaperLib.Order.setHyperInf_setLE_iff_setLE_liftHyperOp2_hyperImp`,
  `PaperLib.Order.ThreeElemPreorder` (`PaperLib.Order.ThreeElemPreorder.topA_ne_topB`,
  `PaperLib.Order.ThreeElemPreorder.zero_lt_topA`,
  `PaperLib.Order.ThreeElemPreorder.zero_lt_topB`,
  `PaperLib.Order.ThreeElemPreorder.topA_le_topB`,
  `PaperLib.Order.ThreeElemPreorder.topB_le_topA`).
-/

public section

namespace PaperLib.Order

section SetRelationsLE
variable {P : Type*} [LE P] {A B C B' C' : Set P} {x y : P}

/-- Elementwise dominance between subsets: `x ≤ y` for all `x ∈ B` and `y ∈ C`. -/
def SetLE (B C : Set P) : Prop := ∀ ⦃x⦄, x ∈ B → ∀ ⦃y⦄, y ∈ C → x ≤ y

/-- Elementwise order-similarity between subsets: `AntisymmRel (· ≤ ·) x y` for `x ∈ B, y ∈ C`. -/
def SetSimilar (B C : Set P) : Prop := ∀ ⦃x⦄, x ∈ B → ∀ ⦃y⦄, y ∈ C → AntisymmRel (· ≤ ·) x y

/-- A subset `A` is stable if it is nonempty and all of its elements are mutually order-similar. -/
def IsStableSet (A : Set P) : Prop := A.Nonempty ∧ SetSimilar A A

/-- The subset of least elements (minima) of `B`: `{x ∈ B | SetLE {x} B}`. -/
def preorderMin (B : Set P) : Set P := {x ∈ B | SetLE {x} B}

/-- The subset of greatest elements (maxima) of `B`: `{x ∈ B | SetLE B {x}}`. -/
def preorderMax (B : Set P) : Set P := {x ∈ B | SetLE B {x}}

/-- The subset of upper bounds of `B`: `{z : P | SetLE B {z}}`. -/
def preorderUb (B : Set P) : Set P := {z : P | SetLE B {z}}

/-- The subset of lower bounds of `B`: `{z : P | SetLE {z} B}`. -/
def preorderLb (B : Set P) : Set P := {z : P | SetLE {z} B}

theorem setLE_def : SetLE B C ↔ ∀ ⦃x⦄, x ∈ B → ∀ ⦃y⦄, y ∈ C → x ≤ y := Iff.rfl

theorem setSimilar_def :
    SetSimilar B C ↔ ∀ ⦃x⦄, x ∈ B → ∀ ⦃y⦄, y ∈ C → AntisymmRel (· ≤ ·) x y := Iff.rfl

theorem isStableSet_def : IsStableSet A ↔ A.Nonempty ∧ SetSimilar A A := Iff.rfl

theorem preorderMin_def (B : Set P) : preorderMin B = {x ∈ B | SetLE {x} B} := by rfl

theorem preorderMax_def (B : Set P) : preorderMax B = {x ∈ B | SetLE B {x}} := by rfl

theorem preorderUb_def (B : Set P) : preorderUb B = {z : P | SetLE B {z}} := by rfl

theorem preorderLb_def (B : Set P) : preorderLb B = {z : P | SetLE {z} B} := by rfl

@[simp, grind =] theorem setLE_singleton_left : SetLE {x} C ↔ ∀ ⦃y⦄, y ∈ C → x ≤ y := by
  simp [SetLE]

@[simp, grind =] theorem setLE_singleton_right : SetLE B {y} ↔ ∀ ⦃x⦄, x ∈ B → x ≤ y := by
  simp [SetLE]

@[grind =] theorem setLE_singleton_singleton : SetLE ({x} : Set P) {y} ↔ x ≤ y := by simp

@[grind =] theorem insert_setLE_iff :
    SetLE (insert x B) C ↔ (∀ ⦃y⦄, y ∈ C → x ≤ y) ∧ SetLE B C :=
  ⟨fun h ↦ ⟨fun _ hy ↦ h (.inl rfl) hy, fun _ hx _ hy ↦ h (.inr hx) hy⟩,
    fun ⟨h₁, h₂⟩ _ hx _ hy ↦ hx.elim (fun hxeq ↦ hxeq ▸ h₁ hy) (h₂ · hy)⟩

@[grind =] theorem setLE_insert_iff :
    SetLE B (insert y C) ↔ (∀ ⦃x⦄, x ∈ B → x ≤ y) ∧ SetLE B C :=
  ⟨fun h ↦ ⟨fun _ hx ↦ h hx (.inl rfl), fun _ hx _ hy ↦ h hx (.inr hy)⟩,
    fun ⟨h₁, h₂⟩ _ hx _ hy ↦ hy.elim (fun hyeq ↦ hyeq ▸ h₁ hx) (h₂ hx ·)⟩

theorem SetLE.mono (hB : B' ⊆ B) (hC : C' ⊆ C) (h : SetLE B C) : SetLE B' C' :=
  fun _ hx _ hy ↦ h (hB hx) (hC hy)

/-- Two subsets are order-similar if and only if each elementwise precedes the other. -/
@[grind =] theorem setSimilar_iff_setLE_and_setLE : SetSimilar B C ↔ SetLE B C ∧ SetLE C B :=
  ⟨fun h ↦ ⟨fun _ hx _ hy ↦ (h hx hy).1, fun _ hy _ hx ↦ (h hx hy).2⟩,
    fun ⟨h₁, h₂⟩ _ hx _ hy ↦ ⟨h₁ hx hy, h₂ hy hx⟩⟩

theorem SetSimilar.setLE (h : SetSimilar B C) : SetLE B C := (setSimilar_iff_setLE_and_setLE.mp h).1

theorem SetSimilar.setLE_symm (h : SetSimilar B C) : SetLE C B :=
  (setSimilar_iff_setLE_and_setLE.mp h).2

@[symm] theorem SetSimilar.symm (h : SetSimilar B C) : SetSimilar C B :=
  fun _ hy _ hx ↦ (h hx hy).symm

theorem IsStableSet.nonempty (hA : IsStableSet A) : A.Nonempty := hA.1

theorem IsStableSet.setSimilar_refl (hA : IsStableSet A) : SetSimilar A A := hA.2

theorem IsStableSet.antisymmRel (hA : IsStableSet A) (hx : x ∈ A) (hy : y ∈ A) :
    AntisymmRel (· ≤ ·) x y := hA.2 hx hy

/-- `PaperLib.Order.preorderUb` coincides with Mathlib's `upperBounds`. -/
@[simp, grind =] theorem preorderUb_eq_upperBounds (B : Set P) : preorderUb B = upperBounds B := by
  ext z; simp [preorderUb, upperBounds]

/-- `PaperLib.Order.preorderLb` coincides with Mathlib's `lowerBounds`. -/
@[simp, grind =] theorem preorderLb_eq_lowerBounds (B : Set P) : preorderLb B = lowerBounds B := by
  ext z; simp [preorderLb, lowerBounds]

@[grind =] theorem mem_preorderMin_iff :
    x ∈ preorderMin B ↔ x ∈ B ∧ ∀ ⦃y⦄, y ∈ B → x ≤ y := by simp [preorderMin]

@[grind =] theorem mem_preorderMax_iff :
    x ∈ preorderMax B ↔ x ∈ B ∧ ∀ ⦃y⦄, y ∈ B → y ≤ x := by simp [preorderMax]

theorem setSimilar_preorderMin (B : Set P) : SetSimilar (preorderMin B) (preorderMin B) :=
  fun _ hx _ hy ↦ ⟨(mem_preorderMin_iff.mp hx).2 hy.1, (mem_preorderMin_iff.mp hy).2 hx.1⟩

theorem setSimilar_preorderMax (B : Set P) : SetSimilar (preorderMax B) (preorderMax B) :=
  fun _ hx _ hy ↦ ⟨(mem_preorderMax_iff.mp hy).2 hx.1, (mem_preorderMax_iff.mp hx).2 hy.1⟩

theorem isStableSet_preorderMin (h : (preorderMin B).Nonempty) : IsStableSet (preorderMin B) :=
  ⟨h, setSimilar_preorderMin B⟩

theorem isStableSet_preorderMax (h : (preorderMax B).Nonempty) : IsStableSet (preorderMax B) :=
  ⟨h, setSimilar_preorderMax B⟩
end SetRelationsLE

section SetRelationsPreorder
variable {P : Type*} [Preorder P] {A B C : Set P} {a b : P}

/-- Transitivity of `PaperLib.Order.SetLE` across a nonempty intermediate set `B`. -/
theorem SetLE.trans (hB : B.Nonempty) (hAB : SetLE A B) (hBC : SetLE B C) : SetLE A C := by
  obtain ⟨_, hb⟩ := hB; exact fun _ hx _ hz ↦ (hAB hx hb).trans (hBC hb hz)

/-- Transitivity of `PaperLib.Order.SetSimilar` across a nonempty intermediate set `B`. -/
theorem SetSimilar.trans (hB : B.Nonempty) (hAB : SetSimilar A B) (hBC : SetSimilar B C) :
    SetSimilar A C :=
  setSimilar_iff_setLE_and_setLE.mpr
    ⟨hAB.setLE.trans hB hBC.setLE, hBC.setLE_symm.trans hB hAB.setLE_symm⟩

theorem SetSimilar.trans_setLE (hB : B.Nonempty) (hAB : SetSimilar A B) (hBC : SetLE B C) :
    SetLE A C := hAB.setLE.trans hB hBC

theorem SetLE.trans_setSimilar (hB : B.Nonempty) (hAB : SetLE A B) (hBC : SetSimilar B C) :
    SetLE A C := hAB.trans hB hBC.setLE

/-- Every singleton `{x}` in a preorder is a stable set. -/
@[simp] theorem IsStableSet.singleton (x : P) : IsStableSet ({x} : Set P) :=
  ⟨Set.singleton_nonempty x, fun _ hx _ hy ↦ by simp_all⟩

/-- Between stable sets, `SetLE A B` is equivalent to `a ≤ b` for any `a ∈ A` and `b ∈ B`. -/
theorem IsStableSet.setLE_iff_of_mem (hA : IsStableSet A) (hB : IsStableSet B) (ha : a ∈ A)
    (hb : b ∈ B) : SetLE A B ↔ a ≤ b :=
  ⟨fun h ↦ h ha hb, fun hab _ hx _ hy ↦ ((hA.antisymmRel hx ha).le.trans hab).trans
    (hB.antisymmRel hb hy).le⟩

theorem IsStableSet.setSimilar_iff_of_mem (hA : IsStableSet A) (hB : IsStableSet B) (ha : a ∈ A)
    (hb : b ∈ B) : SetSimilar A B ↔ AntisymmRel (· ≤ ·) a b := by
  rw [setSimilar_iff_setLE_and_setLE, hA.setLE_iff_of_mem hB ha hb,
    hB.setLE_iff_of_mem hA hb ha, AntisymmRel]

theorem IsStableSet.setSimilar_of_antisymmRel (hA : IsStableSet A) (hB : IsStableSet B)
    (ha : a ∈ A) (hb : b ∈ B) (hab : AntisymmRel (· ≤ ·) a b) : SetSimilar A B :=
  (hA.setSimilar_iff_of_mem hB ha hb).mpr hab

theorem IsStableSet.setSimilar_of_subset (hA : IsStableSet A) (hB : IsStableSet B) (h : A ⊆ B) :
    SetSimilar A B := by
  obtain ⟨_, ha⟩ := hA.nonempty; exact hA.setSimilar_of_antisymmRel hB ha (h ha) .rfl
end SetRelationsPreorder

section HyperOpLifts
variable {α β γ : Type*}

/-- Pointwise lift of a unary hyperoperation `op : α → Set β` to subsets `A : Set α`. -/
def liftHyperOp1 (op : α → Set β) (A : Set α) : Set β := ⋃ a ∈ A, op a

/-- Pointwise lift of a binary hyperoperation `op : α → β → Set γ` to `A : Set α`, `B : Set β`. -/
def liftHyperOp2 (op : α → β → Set γ) (A : Set α) (B : Set β) : Set γ := ⋃ a ∈ A, ⋃ b ∈ B, op a b

theorem liftHyperOp1_def (op : α → Set β) (A : Set α) : liftHyperOp1 op A = ⋃ a ∈ A, op a := by rfl

theorem liftHyperOp2_def (op : α → β → Set γ) (A : Set α) (B : Set β) :
    liftHyperOp2 op A B = ⋃ a ∈ A, ⋃ b ∈ B, op a b := by rfl

@[grind =] theorem mem_liftHyperOp1_iff {op : α → Set β} {A : Set α} {b : β} :
    b ∈ liftHyperOp1 op A ↔ ∃ a ∈ A, b ∈ op a := by simp [liftHyperOp1]

@[grind =] theorem mem_liftHyperOp2_iff {op : α → β → Set γ} {A : Set α} {B : Set β}
    {c : γ} : c ∈ liftHyperOp2 op A B ↔ ∃ a ∈ A, ∃ b ∈ B, c ∈ op a b := by simp [liftHyperOp2]

@[simp, grind =] theorem liftHyperOp1_singleton (op : α → Set β) (a : α) :
    liftHyperOp1 op {a} = op a := by simp [liftHyperOp1]

@[simp, grind =] theorem liftHyperOp2_singleton_singleton (op : α → β → Set γ) (a : α) (b : β) :
    liftHyperOp2 op {a} {b} = op a b := by simp [liftHyperOp2]

theorem subset_liftHyperOp2_of_mem {op : α → β → Set γ} {A : Set α} {B : Set β}
    {a : α} {b : β} (ha : a ∈ A) (hb : b ∈ B) : op a b ⊆ liftHyperOp2 op A B :=
  fun _ hc ↦ mem_liftHyperOp2_iff.mpr ⟨a, ha, b, hb, hc⟩

private theorem liftHyperOp2_assoc_of_singleton {op : α → α → Set α}
    (h : ∀ a b c, liftHyperOp2 op {a} (op b c) = liftHyperOp2 op (op a b) {c})
    (A B C : Set α) : liftHyperOp2 op A (liftHyperOp2 op B C) =
      liftHyperOp2 op (liftHyperOp2 op A B) C := by
  ext z; simp only [mem_liftHyperOp2_iff]; constructor
  · rintro ⟨a, ha, u, ⟨b, hb, c, hc, hubc⟩, hzu⟩
    obtain ⟨v, hvab, _, hc', hzv⟩ := mem_liftHyperOp2_iff.mp
      (h a b c ▸ mem_liftHyperOp2_iff.mpr ⟨a, rfl, u, hubc, hzu⟩)
    exact ⟨v, ⟨a, ha, b, hb, hvab⟩, c, hc, Set.mem_singleton_iff.mp hc' ▸ hzv⟩
  · rintro ⟨v, ⟨a, ha, b, hb, hvab⟩, c, hc, hzv⟩
    obtain ⟨_, ha', u, hubc, hzu⟩ := mem_liftHyperOp2_iff.mp
      ((h a b c).symm ▸ mem_liftHyperOp2_iff.mpr ⟨v, hvab, c, rfl, hzv⟩)
    exact ⟨a, ha, u, ⟨b, hb, c, hc, hubc⟩, Set.mem_singleton_iff.mp ha' ▸ hzu⟩
end HyperOpLifts

section MorgadoDefs
variable {P : Type*} [LE P]

/-- The Morgado hypersupremum (supremoid) of `x` and `y`: `preorderMin (upperBounds {x, y})`. -/
def hyperSup (x y : P) : Set P := preorderMin (upperBounds {x, y})

/-- The Morgado hyperinfimum (infimoid) of `x` and `y`: `preorderMax (lowerBounds {x, y})`. -/
def hyperInf (x y : P) : Set P := preorderMax (lowerBounds {x, y})

/-- Pointwise lift of `PaperLib.Order.hyperSup` to subsets `A, B : Set P`. -/
def setHyperSup (A B : Set P) : Set P := liftHyperOp2 hyperSup A B

/-- Pointwise lift of `PaperLib.Order.hyperInf` to subsets `A, B : Set P`. -/
def setHyperInf (A B : Set P) : Set P := liftHyperOp2 hyperInf A B

/-- Global greatest-element set `preorderMax Set.univ` of `P`. -/
def hyperTop (P : Type*) [LE P] : Set P := preorderMax Set.univ

/-- Global least-element set `preorderMin Set.univ` of `P`. -/
def hyperBot (P : Type*) [LE P] : Set P := preorderMin Set.univ

theorem hyperSup_def (x y : P) : hyperSup x y = preorderMin (upperBounds {x, y}) := by rfl

theorem hyperInf_def (x y : P) : hyperInf x y = preorderMax (lowerBounds {x, y}) := by rfl

theorem setHyperSup_def (A B : Set P) : setHyperSup A B = liftHyperOp2 hyperSup A B := by rfl

theorem setHyperInf_def (A B : Set P) : setHyperInf A B = liftHyperOp2 hyperInf A B := by rfl

theorem hyperTop_def (P : Type*) [LE P] : hyperTop P = preorderMax Set.univ := by rfl

theorem hyperBot_def (P : Type*) [LE P] : hyperBot P = preorderMin Set.univ := by rfl

@[grind =] theorem mem_hyperSup_iff {x y z : P} :
    z ∈ hyperSup x y ↔ (x ≤ z ∧ y ≤ z) ∧ ∀ ⦃w⦄, x ≤ w → y ≤ w → z ≤ w := by
  simp [hyperSup, mem_preorderMin_iff, upperBounds, and_imp]

@[grind =] theorem mem_hyperInf_iff {x y z : P} :
    z ∈ hyperInf x y ↔ (z ≤ x ∧ z ≤ y) ∧ ∀ ⦃w⦄, w ≤ x → w ≤ y → w ≤ z := by
  simp [hyperInf, mem_preorderMax_iff, lowerBounds, and_imp]

@[grind =] theorem mem_setHyperSup_iff {A B : Set P} {z : P} :
    z ∈ setHyperSup A B ↔ ∃ a ∈ A, ∃ b ∈ B, z ∈ hyperSup a b := mem_liftHyperOp2_iff

@[grind =] theorem mem_setHyperInf_iff {A B : Set P} {z : P} :
    z ∈ setHyperInf A B ↔ ∃ a ∈ A, ∃ b ∈ B, z ∈ hyperInf a b := mem_liftHyperOp2_iff

@[simp, grind =] theorem setHyperSup_singleton_singleton (x y : P) :
    setHyperSup {x} {y} = hyperSup x y := liftHyperOp2_singleton_singleton hyperSup x y

@[simp, grind =] theorem setHyperInf_singleton_singleton (x y : P) :
    setHyperInf {x} {y} = hyperInf x y := liftHyperOp2_singleton_singleton hyperInf x y

@[grind =] theorem mem_hyperTop_iff {z : P} : z ∈ hyperTop P ↔ ∀ x : P, x ≤ z := by
  simp [hyperTop, mem_preorderMax_iff]

@[grind =] theorem mem_hyperBot_iff {z : P} : z ∈ hyperBot P ↔ ∀ x : P, z ≤ x := by
  simp [hyperBot, mem_preorderMin_iff]

theorem hyperSup_comm (x y : P) : hyperSup x y = hyperSup y x := by
  rw [hyperSup, hyperSup, Set.pair_comm]

theorem hyperInf_comm (x y : P) : hyperInf x y = hyperInf y x := by
  rw [hyperInf, hyperInf, Set.pair_comm]

theorem setHyperSup_comm (A B : Set P) : setHyperSup A B = setHyperSup B A := by
  ext z; simp only [mem_setHyperSup_iff]
  exact ⟨fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨b, hb, a, ha, hyperSup_comm a b ▸ hz⟩,
    fun ⟨b, hb, a, ha, hz⟩ ↦ ⟨a, ha, b, hb, hyperSup_comm b a ▸ hz⟩⟩

theorem setHyperInf_comm (A B : Set P) : setHyperInf A B = setHyperInf B A := by
  ext z; simp only [mem_setHyperInf_iff]
  exact ⟨fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨b, hb, a, ha, hyperInf_comm a b ▸ hz⟩,
    fun ⟨b, hb, a, ha, hz⟩ ↦ ⟨a, ha, b, hb, hyperInf_comm b a ▸ hz⟩⟩
end MorgadoDefs

/-- A preorder `P` is a Morgado hyperlattice (Morgado 1962) if all binary hyperjoins and hypermeets
are nonempty. -/
class IsMorgadoHyperlattice (P : Type*) [Preorder P] : Prop where
  /-- Every pair of elements has at least one least upper bound. -/
  hyperSup_nonempty (x y : P) : (hyperSup x y).Nonempty
  /-- Every pair of elements has at least one greatest lower bound. -/
  hyperInf_nonempty (x y : P) : (hyperInf x y).Nonempty

/-- A Morgado hyperlattice `P` is bounded if both `hyperTop P` and `hyperBot P` are nonempty. -/
class IsBoundedHyperlattice (P : Type*) [Preorder P] : Prop extends IsMorgadoHyperlattice P where
  /-- Existence of at least one global greatest element. -/
  hyperTop_nonempty : (hyperTop P).Nonempty
  /-- Existence of at least one global least element. -/
  hyperBot_nonempty : (hyperBot P).Nonempty

/-- A Morgado hyperlattice `P` is distributive if `hyperInf` and `hyperSup` distribute over each
other. -/
class IsDistributiveHyperlattice (P : Type*) [Preorder P] : Prop
    extends IsMorgadoHyperlattice P where
  /-- Distributivity of `hyperInf` over `hyperSup`. -/
  setHyperInf_hyperSup (x y z : P) :
    setHyperInf {x} (hyperSup y z) = setHyperSup (hyperInf x y) (hyperInf x z)
  /-- Distributivity of `hyperSup` over `hyperInf`. -/
  setHyperSup_hyperInf (x y z : P) :
    setHyperSup {x} (hyperInf y z) = setHyperInf (hyperSup x y) (hyperSup x z)

section MorgadoPreorder
variable {P : Type*} [Preorder P] {A B C : Set P} {a b c : P}

/-- In a preorder, `x ≤ y` holds if and only if `x ∈ hyperInf x y`. -/
theorem le_iff_mem_hyperInf {x y : P} : x ≤ y ↔ x ∈ hyperInf x y :=
  ⟨fun hxy ↦ mem_hyperInf_iff.mpr ⟨⟨le_rfl, hxy⟩, fun _ hwx _ ↦ hwx⟩,
    fun h ↦ (mem_hyperInf_iff.mp h).1.2⟩

/-- In a preorder, `x ≤ y` holds if and only if `y ∈ hyperSup x y`. -/
theorem le_iff_mem_hyperSup {x y : P} : x ≤ y ↔ y ∈ hyperSup x y :=
  ⟨fun hxy ↦ mem_hyperSup_iff.mpr ⟨⟨hxy, le_rfl⟩, fun _ _ hyw ↦ hyw⟩,
    fun h ↦ (mem_hyperSup_iff.mp h).1.1⟩

theorem mem_hyperInf_self (x : P) : x ∈ hyperInf x x := le_iff_mem_hyperInf.mp le_rfl

theorem mem_hyperSup_self (x : P) : x ∈ hyperSup x x := le_iff_mem_hyperSup.mp le_rfl

theorem mem_hyperTop_iff_of_antisymmRel {z z' : P} (hz : AntisymmRel (· ≤ ·) z z') :
    z ∈ hyperTop P ↔ z' ∈ hyperTop P := by simp only [mem_hyperTop_iff, hz.le_congr_right]

theorem hyperSup_congr {x x' y y' : P} (hx : AntisymmRel (· ≤ ·) x x')
    (hy : AntisymmRel (· ≤ ·) y y') : hyperSup x y = hyperSup x' y' := by
  ext z; simp only [mem_hyperSup_iff, hx.le_congr_left, hy.le_congr_left]

theorem hyperInf_congr {x x' y y' : P} (hx : AntisymmRel (· ≤ ·) x x')
    (hy : AntisymmRel (· ≤ ·) y y') : hyperInf x y = hyperInf x' y' := by
  ext z; simp only [mem_hyperInf_iff, hx.le_congr_right, hy.le_congr_right]

private theorem pi_le {x y : P} :
    toAntisymmetrization (· ≤ ·) x ≤ toAntisymmetrization (· ≤ ·) y ↔ x ≤ y := Iff.rfl

private theorem mem_liftHyperOp2_of_fiber {op : P → P → Set P}
    {f : Antisymmetrization P (· ≤ ·) → Antisymmetrization P (· ≤ ·) →
      Antisymmetrization P (· ≤ ·)}
    (hop : ∀ x y z, z ∈ op x y ↔ toAntisymmetrization (· ≤ ·) z =
      f (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) y))
    {q₁ q₂ : Antisymmetrization P (· ≤ ·)}
    (hA : ∀ u, u ∈ A ↔ toAntisymmetrization (· ≤ ·) u = q₁)
    (hB : ∀ v, v ∈ B ↔ toAntisymmetrization (· ≤ ·) v = q₂) {z : P} :
    z ∈ liftHyperOp2 op A B ↔ toAntisymmetrization (· ≤ ·) z = f q₁ q₂ := by
  simp only [mem_liftHyperOp2_iff, hA, hB, hop]
  exact ⟨fun ⟨_, hu, _, hv, hz⟩ ↦ by rw [hz, hu, hv],
    fun hz ↦ ⟨ofAntisymmetrization (· ≤ ·) q₁, by simp,
      ofAntisymmetrization (· ≤ ·) q₂, by simp, by simp [hz]⟩⟩

private theorem mem_liftHyperOp2_singleton_fiber {op : P → P → Set P}
    {f : Antisymmetrization P (· ≤ ·) → Antisymmetrization P (· ≤ ·) →
      Antisymmetrization P (· ≤ ·)}
    (hop : ∀ x y z, z ∈ op x y ↔ toAntisymmetrization (· ≤ ·) z =
      f (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) y))
    {x : P} {q : Antisymmetrization P (· ≤ ·)}
    (hB : ∀ v, v ∈ B ↔ toAntisymmetrization (· ≤ ·) v = q) {z : P} :
    z ∈ liftHyperOp2 op {x} B ↔
      toAntisymmetrization (· ≤ ·) z = f (toAntisymmetrization (· ≤ ·) x) q := by
  simp only [mem_liftHyperOp2_iff, Set.mem_singleton_iff, exists_eq_left, hB, hop]
  exact ⟨fun ⟨_, hv, hz⟩ ↦ by rw [hz, hv],
    fun hz ↦ ⟨ofAntisymmetrization (· ≤ ·) q, by simp, by simp [hz]⟩⟩

theorem IsStableSet.setHyperInf_left (hA : IsStableSet A) (ha : a ∈ A) (D : Set P) :
    Order.setHyperInf A D = Order.setHyperInf {a} D := by
  ext z; simp only [mem_setHyperInf_iff, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨x, hx, d, hd, hz⟩ ↦ ⟨d, hd, hyperInf_congr (hA.antisymmRel hx ha) .rfl ▸ hz⟩,
    fun ⟨d, hd, hz⟩ ↦ ⟨a, ha, d, hd, hz⟩⟩

theorem IsStableSet.setHyperInf_right (D : Set P) (hB : IsStableSet B) (hb : b ∈ B) :
    Order.setHyperInf D B = Order.setHyperInf D {b} := by
  rw [setHyperInf_comm, hB.setHyperInf_left hb D, setHyperInf_comm]

theorem IsStableSet.setHyperSup_left (hA : IsStableSet A) (ha : a ∈ A) (D : Set P) :
    Order.setHyperSup A D = Order.setHyperSup {a} D := by
  ext z; simp only [mem_setHyperSup_iff, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨x, hx, d, hd, hz⟩ ↦ ⟨d, hd, hyperSup_congr (hA.antisymmRel hx ha) .rfl ▸ hz⟩,
    fun ⟨d, hd, hz⟩ ↦ ⟨a, ha, d, hd, hz⟩⟩

theorem IsStableSet.setHyperSup_right (D : Set P) (hB : IsStableSet B) (hb : b ∈ B) :
    Order.setHyperSup D B = Order.setHyperSup D {b} := by
  rw [setHyperSup_comm, hB.setHyperSup_left hb D, setHyperSup_comm]

/-- For stable sets `A, B` and `a ∈ A`, `b ∈ B`, `setHyperInf A B = hyperInf a b`. -/
theorem IsStableSet.setHyperInf_eq_hyperInf (hA : IsStableSet A) (hB : IsStableSet B)
    (ha : a ∈ A) (hb : b ∈ B) : Order.setHyperInf A B = hyperInf a b := by
  rw [hA.setHyperInf_left ha B, hB.setHyperInf_right {a} hb, setHyperInf_singleton_singleton]

/-- For stable sets `A, B` and `a ∈ A`, `b ∈ B`, `setHyperSup A B = hyperSup a b`. -/
theorem IsStableSet.setHyperSup_eq_hyperSup (hA : IsStableSet A) (hB : IsStableSet B)
    (ha : a ∈ A) (hb : b ∈ B) : Order.setHyperSup A B = hyperSup a b := by
  rw [hA.setHyperSup_left ha B, hB.setHyperSup_right {a} hb, setHyperSup_singleton_singleton]

theorem IsStableSet.setHyperInf_setHyperInf_eq (hA : IsStableSet A) (hB : IsStableSet B)
    (hC : IsStableSet C) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    Order.setHyperInf A (Order.setHyperInf B C) = Order.setHyperInf {a} (hyperInf b c) := by
  rw [hA.setHyperInf_left ha, hB.setHyperInf_eq_hyperInf hC hb hc]

theorem IsStableSet.setHyperInf_setHyperInf_eq_right (hA : IsStableSet A) (hB : IsStableSet B)
    (hC : IsStableSet C) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    Order.setHyperInf (Order.setHyperInf A B) C = Order.setHyperInf (hyperInf a b) {c} := by
  rw [hC.setHyperInf_right _ hc, hA.setHyperInf_eq_hyperInf hB ha hb]

theorem IsStableSet.setHyperInf_setHyperSup_eq (hA : IsStableSet A) (hB : IsStableSet B)
    (hC : IsStableSet C) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    Order.setHyperInf A (Order.setHyperSup B C) = Order.setHyperInf {a} (hyperSup b c) := by
  rw [hA.setHyperInf_left ha, hB.setHyperSup_eq_hyperSup hC hb hc]

theorem IsStableSet.setHyperInf_setHyperSup_eq_right (hA : IsStableSet A) (hB : IsStableSet B)
    (hC : IsStableSet C) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    Order.setHyperSup (Order.setHyperInf A B) C = Order.setHyperSup (hyperInf a b) {c} := by
  rw [hC.setHyperSup_right _ hc, hA.setHyperInf_eq_hyperInf hB ha hb]

theorem IsStableSet.setHyperSup_setHyperInf_eq (hA : IsStableSet A) (hB : IsStableSet B)
    (hC : IsStableSet C) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    Order.setHyperSup A (Order.setHyperInf B C) = Order.setHyperSup {a} (hyperInf b c) := by
  rw [hA.setHyperSup_left ha, hB.setHyperInf_eq_hyperInf hC hb hc]

theorem IsStableSet.setHyperSup_setHyperInf_eq_right (hA : IsStableSet A) (hB : IsStableSet B)
    (hC : IsStableSet C) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    Order.setHyperInf (Order.setHyperSup A B) C = Order.setHyperInf (hyperSup a b) {c} := by
  rw [hC.setHyperInf_right _ hc, hA.setHyperSup_eq_hyperSup hB ha hb]

theorem IsStableSet.setHyperSup_setHyperSup_eq (hA : IsStableSet A) (hB : IsStableSet B)
    (hC : IsStableSet C) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    Order.setHyperSup A (Order.setHyperSup B C) = Order.setHyperSup {a} (hyperSup b c) := by
  rw [hA.setHyperSup_left ha, hB.setHyperSup_eq_hyperSup hC hb hc]

theorem IsStableSet.setHyperSup_setHyperSup_eq_right (hA : IsStableSet A) (hB : IsStableSet B)
    (hC : IsStableSet C) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    Order.setHyperSup (Order.setHyperSup A B) C = Order.setHyperSup (hyperSup a b) {c} := by
  rw [hC.setHyperSup_right _ hc, hA.setHyperSup_eq_hyperSup hB ha hb]

private theorem liftHyperOp2_setLE_iff {op : P → P → Set P} (hA : IsStableSet A)
    (hB : IsStableSet B) (hC : IsStableSet C)
    (heq : ∀ ⦃a b⦄, a ∈ A → b ∈ B → liftHyperOp2 op A B = op a b) :
    SetLE (liftHyperOp2 op A B) C ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, SetLE (op a b) {c} := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha, b, hb, c, hc, h⟩ ↦ heq ha hb ▸ h.trans_setSimilar
    (Set.singleton_nonempty c)
    ((IsStableSet.singleton c).setSimilar_of_subset hC (Set.singleton_subset_iff.mpr hc))⟩
  obtain ⟨a, ha⟩ := hA.nonempty; obtain ⟨b, hb⟩ := hB.nonempty; obtain ⟨c, hc⟩ := hC.nonempty
  exact ⟨a, ha, b, hb, c, hc,
    h.mono (subset_liftHyperOp2_of_mem ha hb) (Set.singleton_subset_iff.mpr hc)⟩

private theorem setLE_liftHyperOp2_iff {op : P → P → Set P} (hA : IsStableSet A)
    (hB : IsStableSet B) (hC : IsStableSet C)
    (heq : ∀ ⦃a b⦄, a ∈ A → b ∈ B → liftHyperOp2 op A B = op a b) :
    SetLE C (liftHyperOp2 op A B) ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, SetLE {c} (op a b) := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha, b, hb, c, hc, h⟩ ↦ heq ha hb ▸
    ((IsStableSet.singleton c).setSimilar_of_subset hC
      (Set.singleton_subset_iff.mpr hc)).symm.trans_setLE (Set.singleton_nonempty c) h⟩
  obtain ⟨a, ha⟩ := hA.nonempty; obtain ⟨b, hb⟩ := hB.nonempty; obtain ⟨c, hc⟩ := hC.nonempty
  exact ⟨a, ha, b, hb, c, hc,
    h.mono (Set.singleton_subset_iff.mpr hc) (subset_liftHyperOp2_of_mem ha hb)⟩

/-- Representative criterion for `SetLE (setHyperInf A B) C` on stable sets. -/
theorem IsStableSet.setHyperInf_setLE_iff (hA : IsStableSet A) (hB : IsStableSet B)
    (hC : IsStableSet C) :
    SetLE (Order.setHyperInf A B) C ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, SetLE (hyperInf a b) {c} :=
  liftHyperOp2_setLE_iff hA hB hC fun _ _ ↦ hA.setHyperInf_eq_hyperInf hB

theorem IsStableSet.setHyperSup_setLE_iff (hA : IsStableSet A) (hB : IsStableSet B)
    (hC : IsStableSet C) :
    SetLE (Order.setHyperSup A B) C ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, SetLE (hyperSup a b) {c} :=
  liftHyperOp2_setLE_iff hA hB hC fun _ _ ↦ hA.setHyperSup_eq_hyperSup hB

/-- Representative criterion for `SetLE C (setHyperInf A B)` on stable sets. -/
theorem IsStableSet.setLE_setHyperInf_iff (hA : IsStableSet A) (hB : IsStableSet B)
    (hC : IsStableSet C) :
    SetLE C (Order.setHyperInf A B) ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, SetLE {c} (hyperInf a b) :=
  setLE_liftHyperOp2_iff hA hB hC fun _ _ ↦ hA.setHyperInf_eq_hyperInf hB

theorem IsStableSet.setLE_setHyperSup_iff (hA : IsStableSet A) (hB : IsStableSet B)
    (hC : IsStableSet C) :
    SetLE C (Order.setHyperSup A B) ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, SetLE {c} (hyperSup a b) :=
  setLE_liftHyperOp2_iff hA hB hC fun _ _ ↦ hA.setHyperSup_eq_hyperSup hB
end MorgadoPreorder

section MorgadoHyperlattice
variable {P : Type*} [Preorder P] [IsMorgadoHyperlattice P]

theorem isStableSet_hyperInf (x y : P) : IsStableSet (hyperInf x y) :=
  isStableSet_preorderMax (IsMorgadoHyperlattice.hyperInf_nonempty x y)

theorem isStableSet_hyperSup (x y : P) : IsStableSet (hyperSup x y) :=
  isStableSet_preorderMin (IsMorgadoHyperlattice.hyperSup_nonempty x y)

theorem IsStableSet.setHyperInf {A B : Set P} (hA : IsStableSet A) (hB : IsStableSet B) :
    IsStableSet (Order.setHyperInf A B) := by
  obtain ⟨a, ha⟩ := hA.nonempty; obtain ⟨b, hb⟩ := hB.nonempty
  exact hA.setHyperInf_eq_hyperInf hB ha hb ▸ isStableSet_hyperInf a b

theorem IsStableSet.setHyperSup {A B : Set P} (hA : IsStableSet A) (hB : IsStableSet B) :
    IsStableSet (Order.setHyperSup A B) := by
  obtain ⟨a, ha⟩ := hA.nonempty; obtain ⟨b, hb⟩ := hB.nonempty
  exact hA.setHyperSup_eq_hyperSup hB ha hb ▸ isStableSet_hyperSup a b

private theorem supRep_mem (q₁ q₂ : Antisymmetrization P (· ≤ ·)) :
    (IsMorgadoHyperlattice.hyperSup_nonempty
      (ofAntisymmetrization (· ≤ ·) q₁) (ofAntisymmetrization (· ≤ ·) q₂)).some ∈
      hyperSup (ofAntisymmetrization (· ≤ ·) q₁) (ofAntisymmetrization (· ≤ ·) q₂) :=
  (IsMorgadoHyperlattice.hyperSup_nonempty _ _).some_mem

private theorem infRep_mem (q₁ q₂ : Antisymmetrization P (· ≤ ·)) :
    (IsMorgadoHyperlattice.hyperInf_nonempty
      (ofAntisymmetrization (· ≤ ·) q₁) (ofAntisymmetrization (· ≤ ·) q₂)).some ∈
      hyperInf (ofAntisymmetrization (· ≤ ·) q₁) (ofAntisymmetrization (· ≤ ·) q₂) :=
  (IsMorgadoHyperlattice.hyperInf_nonempty _ _).some_mem

/-- Canonical `Lattice` structure on `Antisymmetrization P (· ≤ ·)`. -/
noncomputable instance instLatticeAntisymmetrization : Lattice (Antisymmetrization P (· ≤ ·)) where
  sup q₁ q₂ := toAntisymmetrization (· ≤ ·) (IsMorgadoHyperlattice.hyperSup_nonempty
    (ofAntisymmetrization (· ≤ ·) q₁) (ofAntisymmetrization (· ≤ ·) q₂)).some
  le_sup_left q₁ q₂ := by
    simpa [toAntisymmetrization_ofAntisymmetrization] using
      pi_le.mpr (mem_hyperSup_iff.mp (supRep_mem q₁ q₂)).1.1
  le_sup_right q₁ q₂ := by
    simpa [toAntisymmetrization_ofAntisymmetrization] using
      pi_le.mpr (mem_hyperSup_iff.mp (supRep_mem q₁ q₂)).1.2
  sup_le q₁ q₂ _ h₁ h₂ := by
    simpa [toAntisymmetrization_ofAntisymmetrization] using pi_le.mpr ((mem_hyperSup_iff.mp
      (supRep_mem q₁ q₂)).2 (ofAntisymmetrization_le_ofAntisymmetrization_iff.mpr h₁)
      (ofAntisymmetrization_le_ofAntisymmetrization_iff.mpr h₂))
  inf q₁ q₂ := toAntisymmetrization (· ≤ ·) (IsMorgadoHyperlattice.hyperInf_nonempty
    (ofAntisymmetrization (· ≤ ·) q₁) (ofAntisymmetrization (· ≤ ·) q₂)).some
  inf_le_left q₁ q₂ := by
    simpa [toAntisymmetrization_ofAntisymmetrization] using
      pi_le.mpr (mem_hyperInf_iff.mp (infRep_mem q₁ q₂)).1.1
  inf_le_right q₁ q₂ := by
    simpa [toAntisymmetrization_ofAntisymmetrization] using
      pi_le.mpr (mem_hyperInf_iff.mp (infRep_mem q₁ q₂)).1.2
  le_inf _ q₂ q₃ h₁ h₂ := by
    simpa [toAntisymmetrization_ofAntisymmetrization] using pi_le.mpr ((mem_hyperInf_iff.mp
      (infRep_mem q₂ q₃)).2 (ofAntisymmetrization_le_ofAntisymmetrization_iff.mpr h₁)
      (ofAntisymmetrization_le_ofAntisymmetrization_iff.mpr h₂))

/-- Membership in `hyperSup x y` characterizes the join in `Antisymmetrization P (· ≤ ·)`. -/
theorem mem_hyperSup_iff_toAntisymmetrization_eq {x y z : P} :
    z ∈ hyperSup x y ↔ toAntisymmetrization (· ≤ ·) z =
      toAntisymmetrization (· ≤ ·) x ⊔ toAntisymmetrization (· ≤ ·) y := by
  refine ⟨fun hz ↦ ?_, fun h ↦ mem_hyperSup_iff.mpr ⟨⟨pi_le.mp (h ▸ le_sup_left),
    pi_le.mp (h ▸ le_sup_right)⟩, fun _ hxw hyw ↦ pi_le.mp (h ▸ sup_le (pi_le.mpr hxw)
      (pi_le.mpr hyw))⟩⟩
  obtain ⟨⟨hxz, hyz⟩, hw⟩ := mem_hyperSup_iff.mp hz
  refine le_antisymm ?_ (sup_le (pi_le.mpr hxz) (pi_le.mpr hyz))
  let q := toAntisymmetrization (· ≤ ·) x ⊔ toAntisymmetrization (· ≤ ·) y
  have hq := (toAntisymmetrization_ofAntisymmetrization (· ≤ ·) q).symm
  exact (pi_le.mpr (hw (pi_le.mp ((le_sup_left : _ ≤ q).trans_eq hq))
    (pi_le.mp ((le_sup_right : _ ≤ q).trans_eq hq)))).trans_eq hq.symm

/-- Membership in `hyperInf x y` characterizes the meet in `Antisymmetrization P (· ≤ ·)`. -/
theorem mem_hyperInf_iff_toAntisymmetrization_eq {x y z : P} :
    z ∈ hyperInf x y ↔ toAntisymmetrization (· ≤ ·) z =
      toAntisymmetrization (· ≤ ·) x ⊓ toAntisymmetrization (· ≤ ·) y := by
  refine ⟨fun hz ↦ ?_, fun h ↦ mem_hyperInf_iff.mpr ⟨⟨pi_le.mp (h ▸ inf_le_left),
    pi_le.mp (h ▸ inf_le_right)⟩, fun _ hwx hwy ↦ pi_le.mp (h ▸ le_inf (pi_le.mpr hwx)
      (pi_le.mpr hwy))⟩⟩
  obtain ⟨⟨hzx, hzy⟩, hw⟩ := mem_hyperInf_iff.mp hz
  refine le_antisymm (le_inf (pi_le.mpr hzx) (pi_le.mpr hzy)) ?_
  let q := toAntisymmetrization (· ≤ ·) x ⊓ toAntisymmetrization (· ≤ ·) y
  have hq := toAntisymmetrization_ofAntisymmetrization (· ≤ ·) q
  exact hq.symm.trans_le (pi_le.mpr (hw (pi_le.mp (hq.trans_le (inf_le_left : q ≤ _)))
    (pi_le.mp (hq.trans_le (inf_le_right : q ≤ _)))))

theorem setHyperInf_hyperInf_assoc (a b c : P) :
    setHyperInf {a} (hyperInf b c) = setHyperInf (hyperInf a b) {c} := by
  ext z; rw [setHyperInf_comm (hyperInf a b) {c}, setHyperInf_def, setHyperInf_def,
    mem_liftHyperOp2_singleton_fiber (fun _ _ _ ↦ mem_hyperInf_iff_toAntisymmetrization_eq)
      (fun _ ↦ mem_hyperInf_iff_toAntisymmetrization_eq),
    mem_liftHyperOp2_singleton_fiber (fun _ _ _ ↦ mem_hyperInf_iff_toAntisymmetrization_eq)
      (fun _ ↦ mem_hyperInf_iff_toAntisymmetrization_eq),
    inf_comm _ (toAntisymmetrization (· ≤ ·) a ⊓ _), inf_assoc]

theorem setHyperSup_hyperSup_assoc (a b c : P) :
    setHyperSup {a} (hyperSup b c) = setHyperSup (hyperSup a b) {c} := by
  ext z; rw [setHyperSup_comm (hyperSup a b) {c}, setHyperSup_def, setHyperSup_def,
    mem_liftHyperOp2_singleton_fiber (fun _ _ _ ↦ mem_hyperSup_iff_toAntisymmetrization_eq)
      (fun _ ↦ mem_hyperSup_iff_toAntisymmetrization_eq),
    mem_liftHyperOp2_singleton_fiber (fun _ _ _ ↦ mem_hyperSup_iff_toAntisymmetrization_eq)
      (fun _ ↦ mem_hyperSup_iff_toAntisymmetrization_eq),
    sup_comm _ (toAntisymmetrization (· ≤ ·) a ⊔ _), sup_assoc]

/-- Full subset associativity `A ⊓ (B ⊓ C) = (A ⊓ B) ⊓ C` in a Morgado hyperlattice. -/
theorem setHyperInf_assoc (A B C : Set P) :
    setHyperInf A (setHyperInf B C) = setHyperInf (setHyperInf A B) C :=
  liftHyperOp2_assoc_of_singleton setHyperInf_hyperInf_assoc A B C

/-- Full subset associativity `A ⊔ (B ⊔ C) = (A ⊔ B) ⊔ C` in a Morgado hyperlattice. -/
theorem setHyperSup_assoc (A B C : Set P) :
    setHyperSup A (setHyperSup B C) = setHyperSup (setHyperSup A B) C :=
  liftHyperOp2_assoc_of_singleton setHyperSup_hyperSup_assoc A B C
end MorgadoHyperlattice

section AntisymmetrizationConversesAndBounds
/-- Converse lattice descent from `Antisymmetrization P (· ≤ ·)` to `IsMorgadoHyperlattice P`. -/
theorem isMorgadoHyperlattice_of_lattice_antisymmetrization {P : Type*} [Preorder P]
    (hL : Lattice (Antisymmetrization P (· ≤ ·)))
    (hpo : hL.toPartialOrder = instPartialOrderAntisymmetrization) :
    IsMorgadoHyperlattice P := by
  let π := toAntisymmetrization (α := P) (· ≤ ·)
  have hle (a b : Antisymmetrization P (· ≤ ·)) : @LE.le _ hL.toLE a b ↔ a ≤ b :=
    iff_of_eq (congrFun (congrFun (congrArg (fun p : PartialOrder _ ↦ p.toLE.le) hpo) a) b)
  refine { hyperSup_nonempty := fun x y ↦ ?_, hyperInf_nonempty := fun x y ↦ ?_ }
  · let q := @Max.max _ hL.toMax (π x) (π y)
    have hq := (toAntisymmetrization_ofAntisymmetrization (· ≤ ·) q).symm
    exact ⟨ofAntisymmetrization (· ≤ ·) q, mem_hyperSup_iff.mpr
      ⟨⟨pi_le.mp (((hle _ q).mp (@le_sup_left _ hL.toSemilatticeSup _ _)).trans_eq hq),
        pi_le.mp (((hle _ q).mp (@le_sup_right _ hL.toSemilatticeSup _ _)).trans_eq hq)⟩,
       fun _ hxw hyw ↦ pi_le.mp (hq.symm.trans_le ((hle q _).mp (@sup_le _ hL.toSemilatticeSup
         _ _ _ ((hle _ _).mpr (pi_le.mpr hxw)) ((hle _ _).mpr (pi_le.mpr hyw)))))⟩⟩
  · let q := @Min.min _ hL.toMin (π x) (π y)
    have hq := toAntisymmetrization_ofAntisymmetrization (· ≤ ·) q
    exact ⟨ofAntisymmetrization (· ≤ ·) q, mem_hyperInf_iff.mpr
      ⟨⟨pi_le.mp (hq.trans_le ((hle q _).mp (@inf_le_left _ hL.toSemilatticeInf _ _))),
        pi_le.mp (hq.trans_le ((hle q _).mp (@inf_le_right _ hL.toSemilatticeInf _ _)))⟩,
       fun _ hwx hwy ↦ pi_le.mp (((hle _ q).mp (@le_inf _ hL.toSemilatticeInf _ _ _
         ((hle _ _).mpr (pi_le.mpr hwx)) ((hle _ _).mpr (pi_le.mpr hwy)))).trans_eq hq.symm)⟩⟩

/-- Every bounded Morgado hyperlattice is nonempty. -/
theorem IsBoundedHyperlattice.nonempty {P : Type*} [Preorder P] [IsBoundedHyperlattice P] :
    Nonempty P := let ⟨t, _⟩ := IsBoundedHyperlattice.hyperTop_nonempty (P := P); ⟨t⟩

theorem isStableSet_hyperTop (P : Type*) [Preorder P] [IsBoundedHyperlattice P] :
    IsStableSet (hyperTop P) := isStableSet_preorderMax IsBoundedHyperlattice.hyperTop_nonempty

theorem isStableSet_hyperBot (P : Type*) [Preorder P] [IsBoundedHyperlattice P] :
    IsStableSet (hyperBot P) := isStableSet_preorderMin IsBoundedHyperlattice.hyperBot_nonempty

/-- Canonical `BoundedOrder` structure on `Antisymmetrization P (· ≤ ·)`. -/
noncomputable instance instBoundedOrderAntisymmetrization {P : Type*} [Preorder P]
    [IsBoundedHyperlattice P] : BoundedOrder (Antisymmetrization P (· ≤ ·)) where
  top := toAntisymmetrization (· ≤ ·) (IsBoundedHyperlattice.hyperTop_nonempty (P := P)).some
  le_top q := Antisymmetrization.induction_on (· ≤ ·) q fun x ↦
    toAntisymmetrization_le_toAntisymmetrization_iff.mpr
      (mem_hyperTop_iff.mp (IsBoundedHyperlattice.hyperTop_nonempty (P := P)).some_mem x)
  bot := toAntisymmetrization (· ≤ ·) (IsBoundedHyperlattice.hyperBot_nonempty (P := P)).some
  bot_le q := Antisymmetrization.induction_on (· ≤ ·) q fun x ↦
    toAntisymmetrization_le_toAntisymmetrization_iff.mpr
      (mem_hyperBot_iff.mp (IsBoundedHyperlattice.hyperBot_nonempty (P := P)).some_mem x)

theorem mem_hyperTop_iff_toAntisymmetrization_eq {P : Type*} [Preorder P]
    [IsBoundedHyperlattice P] {z : P} :
    z ∈ hyperTop P ↔ toAntisymmetrization (· ≤ ·) z = ⊤ :=
  ⟨fun hz ↦ top_unique (pi_le.mpr (mem_hyperTop_iff.mp hz
      (IsBoundedHyperlattice.hyperTop_nonempty (P := P)).some)),
    fun hz ↦ mem_hyperTop_iff.mpr fun _ ↦ pi_le.mp (hz ▸ le_top)⟩

theorem mem_hyperBot_iff_toAntisymmetrization_eq {P : Type*} [Preorder P]
    [IsBoundedHyperlattice P] {z : P} :
    z ∈ hyperBot P ↔ toAntisymmetrization (· ≤ ·) z = ⊥ :=
  ⟨fun hz ↦ bot_unique (pi_le.mpr (mem_hyperBot_iff.mp hz
      (IsBoundedHyperlattice.hyperBot_nonempty (P := P)).some)),
    fun hz ↦ mem_hyperBot_iff.mpr fun _ ↦ pi_le.mp (hz ▸ bot_le)⟩

/-- Canonical `DistribLattice` structure on `Antisymmetrization P (· ≤ ·)`. -/
noncomputable instance instDistribLatticeAntisymmetrization {P : Type*} [Preorder P]
    [IsDistributiveHyperlattice P] : DistribLattice (Antisymmetrization P (· ≤ ·)) where
  le_sup_inf q₁ q₂ q₃ :=
    Antisymmetrization.induction_on (· ≤ ·) q₁ fun x ↦
    Antisymmetrization.induction_on (· ≤ ·) q₂ fun y ↦
    Antisymmetrization.induction_on (· ≤ ·) q₃ fun z ↦ by
      let lhs := (toAntisymmetrization (· ≤ ·) x ⊔ toAntisymmetrization (· ≤ ·) y) ⊓
        (toAntisymmetrization (· ≤ ·) x ⊔ toAntisymmetrization (· ≤ ·) z)
      have hw : ofAntisymmetrization (· ≤ ·) lhs ∈ setHyperSup {x} (hyperInf y z) := by
        rw [IsDistributiveHyperlattice.setHyperSup_hyperInf, setHyperInf_def,
          mem_liftHyperOp2_of_fiber (fun _ _ _ ↦ mem_hyperInf_iff_toAntisymmetrization_eq)
            (fun _ ↦ mem_hyperSup_iff_toAntisymmetrization_eq)
            (fun _ ↦ mem_hyperSup_iff_toAntisymmetrization_eq)]
        exact toAntisymmetrization_ofAntisymmetrization _ lhs
      rw [setHyperSup_def, mem_liftHyperOp2_singleton_fiber
        (fun _ _ _ ↦ mem_hyperSup_iff_toAntisymmetrization_eq)
        (fun _ ↦ mem_hyperInf_iff_toAntisymmetrization_eq),
        toAntisymmetrization_ofAntisymmetrization] at hw
      exact le_of_eq hw

/-- Converse distributivity descent from `Antisymmetrization P (· ≤ ·)` to `P`. -/
theorem isDistributiveHyperlattice_of_distribLattice_antisymmetrization {P : Type*} [Preorder P]
    (hD : DistribLattice (Antisymmetrization P (· ≤ ·)))
    (hpo : hD.toPartialOrder = instPartialOrderAntisymmetrization) :
    IsDistributiveHyperlattice P := by
  have hM : IsMorgadoHyperlattice P :=
    isMorgadoHyperlattice_of_lattice_antisymmetrization hD.toLattice hpo
  have hL_eq : hD.toLattice = instLatticeAntisymmetrization := Lattice.ext fun a b ↦
    iff_of_eq (congrFun (congrFun (congrArg (fun p : PartialOrder _ ↦ p.toLE.le) hpo) a) b)
  let _ : DistribLattice (Antisymmetrization P (· ≤ ·)) :=
    { instLatticeAntisymmetrization with le_sup_inf := hL_eq ▸ @le_sup_inf _ hD }
  refine { toIsMorgadoHyperlattice := hM, setHyperInf_hyperSup := ?_, setHyperSup_hyperInf := ?_ }
  · intro x y z; ext w; rw [setHyperInf_def, setHyperSup_def,
      mem_liftHyperOp2_singleton_fiber (fun _ _ _ ↦ mem_hyperInf_iff_toAntisymmetrization_eq)
        (fun _ ↦ mem_hyperSup_iff_toAntisymmetrization_eq),
      mem_liftHyperOp2_of_fiber (fun _ _ _ ↦ mem_hyperSup_iff_toAntisymmetrization_eq)
        (fun _ ↦ mem_hyperInf_iff_toAntisymmetrization_eq)
        (fun _ ↦ mem_hyperInf_iff_toAntisymmetrization_eq), inf_sup_left]
  · intro x y z; ext w; rw [setHyperSup_def, setHyperInf_def,
      mem_liftHyperOp2_singleton_fiber (fun _ _ _ ↦ mem_hyperSup_iff_toAntisymmetrization_eq)
        (fun _ ↦ mem_hyperInf_iff_toAntisymmetrization_eq),
      mem_liftHyperOp2_of_fiber (fun _ _ _ ↦ mem_hyperInf_iff_toAntisymmetrization_eq)
        (fun _ ↦ mem_hyperSup_iff_toAntisymmetrization_eq)
        (fun _ ↦ mem_hyperSup_iff_toAntisymmetrization_eq), sup_inf_left]
end AntisymmetrizationConversesAndBounds

/-- The residual set `{z : P | SetLE (hyperInf x z) {y}}` of `x` relative to `y`. -/
def hyperResidualSet {P : Type*} [LE P] (x y : P) : Set P := {z : P | SetLE (hyperInf x z) {y}}

theorem hyperResidualSet_def {P : Type*} [LE P] (x y : P) :
    hyperResidualSet x y = {z : P | SetLE (hyperInf x z) {y}} := by rfl

@[grind =] theorem mem_hyperResidualSet_iff {P : Type*} [LE P] {x y z : P} :
    z ∈ hyperResidualSet x y ↔ ∀ ⦃w⦄, w ∈ hyperInf x z → w ≤ y := by simp [hyperResidualSet]

/-- Sette's axiomatization (Sette 1971) of a binary implication hyperoperation `himp` on `L`. -/
structure IsSetteImplication {L : Type*} [Preorder L] (himp : L → L → Set L) : Prop where
  /-- Every implication value `himp x y` is nonempty. -/
  nonempty (x y : L) : (himp x y).Nonempty
  /-- Elimination rule (modus ponens): `z ∈ himp x y` implies `SetLE (hyperInf x z) {y}`. -/
  hyperInf_setLE {x y z : L} : z ∈ himp x y → SetLE (hyperInf x z) {y}
  /-- Introduction rule (residuation): `SetLE (hyperInf x z) {y}` implies `SetLE {z} (himp x y)`. -/
  setLE_of_hyperInf_setLE {x y z : L} : SetLE (hyperInf x z) {y} → SetLE {z} (himp x y)
  /-- Saturation of `himp x y` under `AntisymmRel (· ≤ ·)`. -/
  mem_of_antisymmRel {x y z z' : L} : AntisymmRel (· ≤ ·) z z' → z ∈ himp x y → z' ∈ himp x y

/-- A Sette implicative hyperlattice (Sette 1971) is a Morgado hyperlattice equipped with a Sette
implication `hyperImp`. -/
class SetteImplicativeHyperlattice (L : Type*) [Preorder L] extends IsMorgadoHyperlattice L where
  /-- The binary Sette implication hyperoperation. -/
  hyperImp : L → L → Set L
  /-- Proof that `hyperImp` satisfies Sette's implication axioms. -/
  isSetteImplication_hyperImp : IsSetteImplication hyperImp

section SetteCharacterization
variable {L : Type*} [Preorder L]

theorem mem_hyperResidualSet_iff_of_antisymmRel {x y z z' : L} (hz : AntisymmRel (· ≤ ·) z z') :
    z ∈ hyperResidualSet x y ↔ z' ∈ hyperResidualSet x y := by
  simp only [mem_hyperResidualSet_iff, hyperInf_congr .rfl hz]

theorem hyperResidualSet_congr {x x' y y' : L} (hx : AntisymmRel (· ≤ ·) x x')
    (hy : AntisymmRel (· ≤ ·) y y') : hyperResidualSet x y = hyperResidualSet x' y' := by
  ext z; simp only [mem_hyperResidualSet_iff, hyperInf_congr hx .rfl, hy.le_congr_right]

/-- Maximal-residual characterization of Sette implication. -/
theorem isSetteImplication_iff_eq_preorderMax_residual {himp : L → L → Set L}
    (hne : ∀ x y, (himp x y).Nonempty) :
    IsSetteImplication himp ↔ ∀ x y, himp x y = preorderMax (hyperResidualSet x y) := by
  refine ⟨fun h x y ↦ ?_, fun heq ↦
    { nonempty := hne
      hyperInf_setLE := fun hz ↦ (heq _ _ ▸ hz : _ ∈ preorderMax _).1
      setLE_of_hyperInf_setLE := fun hz ↦
        setLE_singleton_left.mpr fun _ hw ↦ (mem_preorderMax_iff.mp (heq _ _ ▸ hw)).2 hz
      mem_of_antisymmRel := fun hzz' hz ↦ by
        rw [heq] at hz ⊢; obtain ⟨hz_res, hz_max⟩ := mem_preorderMax_iff.mp hz
        exact mem_preorderMax_iff.mpr ⟨(mem_hyperResidualSet_iff_of_antisymmRel hzz').mp hz_res,
          fun w hw ↦ (hz_max hw).trans hzz'.le⟩ }⟩
  have hsub : himp x y ⊆ preorderMax (hyperResidualSet x y) := fun z hz ↦
    mem_preorderMax_iff.mpr ⟨h.hyperInf_setLE hz,
      fun w hw ↦ setLE_singleton_left.mp (h.setLE_of_hyperInf_setLE hw) hz⟩
  obtain ⟨z₀, hz₀⟩ := h.nonempty x y
  exact Set.ext fun z ↦ ⟨fun hz ↦ hsub hz,
    fun hz ↦ h.mem_of_antisymmRel (setSimilar_preorderMax _ (hsub hz₀) hz) hz₀⟩
end SetteCharacterization

section SetteImplicativeHyperlatticeAPI
variable {L : Type*} [Preorder L] [SetteImplicativeHyperlattice L]

/-- In any Sette implicative hyperlattice, `hyperImp x y = preorderMax (hyperResidualSet x y)`. -/
theorem hyperImp_eq_preorderMax_residual (x y : L) :
    SetteImplicativeHyperlattice.hyperImp x y = preorderMax (hyperResidualSet x y) :=
  (isSetteImplication_iff_eq_preorderMax_residual
    SetteImplicativeHyperlattice.isSetteImplication_hyperImp.nonempty).mp
    SetteImplicativeHyperlattice.isSetteImplication_hyperImp x y

theorem isStableSet_hyperImp (x y : L) :
    IsStableSet (SetteImplicativeHyperlattice.hyperImp x y) := by
  rw [hyperImp_eq_preorderMax_residual]
  exact isStableSet_preorderMax (hyperImp_eq_preorderMax_residual x y ▸
    SetteImplicativeHyperlattice.isSetteImplication_hyperImp.nonempty x y)

theorem hyperImp_congr {x x' y y' : L} (hx : AntisymmRel (· ≤ ·) x x')
    (hy : AntisymmRel (· ≤ ·) y y') :
    SetteImplicativeHyperlattice.hyperImp x y = SetteImplicativeHyperlattice.hyperImp x' y' := by
  rw [hyperImp_eq_preorderMax_residual, hyperImp_eq_preorderMax_residual,
    hyperResidualSet_congr hx hy]

theorem mem_hyperResidualSet_iff_toAntisymmetrization_le {x y z : L} :
    z ∈ hyperResidualSet x y ↔
      toAntisymmetrization (· ≤ ·) x ⊓ toAntisymmetrization (· ≤ ·) z ≤
        toAntisymmetrization (· ≤ ·) y := by
  refine ⟨fun hz ↦ ?_, fun h ↦ mem_hyperResidualSet_iff.mpr fun m hm ↦
    pi_le.mp ((mem_hyperInf_iff_toAntisymmetrization_eq.mp hm).trans_le h)⟩
  obtain ⟨m, hm⟩ := IsMorgadoHyperlattice.hyperInf_nonempty x z
  exact (mem_hyperInf_iff_toAntisymmetrization_eq.mp hm).symm.trans_le
    (pi_le.mpr (mem_hyperResidualSet_iff.mp hz hm))

/-- Canonical Heyting implication `(· ⇨ ·)` on `Antisymmetrization L (· ≤ ·)`. -/
noncomputable instance instHImpAntisymmetrization : HImp (Antisymmetrization L (· ≤ ·)) where
  himp q₁ q₂ := toAntisymmetrization (· ≤ ·)
    (SetteImplicativeHyperlattice.isSetteImplication_hyperImp.nonempty
      (ofAntisymmetrization (· ≤ ·) q₁) (ofAntisymmetrization (· ≤ ·) q₂)).some

theorem mem_hyperImp_iff_toAntisymmetrization_eq {x y z : L} :
    z ∈ SetteImplicativeHyperlattice.hyperImp x y ↔ toAntisymmetrization (· ≤ ·) z =
      toAntisymmetrization (· ≤ ·) x ⇨ toAntisymmetrization (· ≤ ·) y := by
  let x' := ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) x)
  let y' := ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) y)
  have hx' :=
    (toAntisymmetrization_eq (· ≤ ·) x' x).mp (toAntisymmetrization_ofAntisymmetrization _ _)
  have hy' :=
    (toAntisymmetrization_eq (· ≤ ·) y' y).mp (toAntisymmetrization_ofAntisymmetrization _ _)
  let r := (SetteImplicativeHyperlattice.isSetteImplication_hyperImp.nonempty x' y').some
  have hr : r ∈ SetteImplicativeHyperlattice.hyperImp x y := hyperImp_congr hx' hy' ▸
    (SetteImplicativeHyperlattice.isSetteImplication_hyperImp.nonempty x' y').some_mem
  change z ∈ SetteImplicativeHyperlattice.hyperImp x y ↔
    toAntisymmetrization (· ≤ ·) z = toAntisymmetrization (· ≤ ·) r
  rw [toAntisymmetrization_eq]
  exact ⟨fun hz ↦ (isStableSet_hyperImp x y).antisymmRel hz hr,
    fun hzr ↦ SetteImplicativeHyperlattice.isSetteImplication_hyperImp.mem_of_antisymmRel
      hzr.symm hr⟩

theorem le_himp_antisymmetrization_iff (a b c : Antisymmetrization L (· ≤ ·)) :
    a ≤ b ⇨ c ↔ a ⊓ b ≤ c :=
  Antisymmetrization.induction_on (· ≤ ·) a fun x ↦
  Antisymmetrization.induction_on (· ≤ ·) b fun y ↦
  Antisymmetrization.induction_on (· ≤ ·) c fun z ↦ by
    obtain ⟨r, hr⟩ := SetteImplicativeHyperlattice.isSetteImplication_hyperImp.nonempty y z
    rw [← mem_hyperImp_iff_toAntisymmetrization_eq.mp hr, pi_le, inf_comm,
      ← mem_hyperResidualSet_iff_toAntisymmetrization_le]
    refine ⟨fun hxr ↦ ?_, fun hx_res ↦ setLE_singleton_left.mp
      (SetteImplicativeHyperlattice.isSetteImplication_hyperImp.setLE_of_hyperInf_setLE hx_res) hr⟩
    have hr_res : r ∈ hyperResidualSet y z :=
      SetteImplicativeHyperlattice.isSetteImplication_hyperImp.hyperInf_setLE hr
    rw [mem_hyperResidualSet_iff_toAntisymmetrization_le] at hr_res ⊢
    exact (inf_le_inf_left _ (pi_le.mpr hxr)).trans hr_res

@[simp, grind =] theorem hyperImp_self_eq_hyperTop (x : L) :
    SetteImplicativeHyperlattice.hyperImp x x = hyperTop L := by
  rw [hyperImp_eq_preorderMax_residual, hyperTop]; congr 1; ext z
  simp only [Set.mem_univ, iff_true, mem_hyperResidualSet_iff]
  exact fun _ hm ↦ (mem_hyperInf_iff.mp hm).1.1

/-- Chosen global greatest-element representative in a nonempty Sette implicative hyperlattice. -/
noncomputable def SetteImplicativeHyperlattice.topRep [h : Nonempty L] : L :=
  (SetteImplicativeHyperlattice.isSetteImplication_hyperImp.nonempty
    (Classical.choice h) (Classical.choice h)).some

theorem SetteImplicativeHyperlattice.topRep_mem_hyperTop [h : Nonempty L] :
    SetteImplicativeHyperlattice.topRep (L := L) ∈ hyperTop L :=
  hyperImp_self_eq_hyperTop (Classical.choice h) ▸
    (SetteImplicativeHyperlattice.isSetteImplication_hyperImp.nonempty
      (Classical.choice h) (Classical.choice h)).some_mem

/-- Canonical `GeneralizedHeytingAlgebra` structure on `Antisymmetrization L (· ≤ ·)`. -/
@[instance_reducible]
noncomputable def SetteImplicativeHyperlattice.antisymmetrizationGeneralizedHeytingAlgebra
    [Nonempty L] : GeneralizedHeytingAlgebra (Antisymmetrization L (· ≤ ·)) where
  top := toAntisymmetrization (· ≤ ·) (SetteImplicativeHyperlattice.topRep (L := L))
  le_top q := Antisymmetrization.induction_on (· ≤ ·) q fun w ↦
    toAntisymmetrization_le_toAntisymmetrization_iff.mpr
      (mem_hyperTop_iff.mp SetteImplicativeHyperlattice.topRep_mem_hyperTop w)
  le_himp_iff := le_himp_antisymmetrization_iff

/-- Every Sette implicative hyperlattice is automatically a distributive Morgado hyperlattice. -/
instance instIsDistributiveHyperlatticeOfSetteImplicativeHyperlattice :
    IsDistributiveHyperlattice L := by
  by_cases h : Nonempty L
  · let gha := @SetteImplicativeHyperlattice.antisymmetrizationGeneralizedHeytingAlgebra L _ _ h
    exact isDistributiveHyperlattice_of_distribLattice_antisymmetrization gha.toDistribLattice
      (PartialOrder.ext fun _ _ ↦ Iff.rfl)
  · exact { setHyperInf_hyperSup := fun x _ _ ↦ (h ⟨x⟩).elim
            setHyperSup_hyperInf := fun x _ _ ↦ (h ⟨x⟩).elim }

/-- Canonical `HeytingAlgebra` structure on `Antisymmetrization L (· ≤ ·)`. -/
noncomputable instance instHeytingAlgebraAntisymmetrization [IsBoundedHyperlattice L] :
    HeytingAlgebra (Antisymmetrization L (· ≤ ·)) :=
  HeytingAlgebra.ofHImp (· ⇨ ·) le_himp_antisymmetrization_iff

/-- Set-level deduction theorem in a Sette implicative hyperlattice. -/
theorem setLE_iff_liftHyperOp2_hyperImp_eq_hyperTop {A B : Set L} (hA : A.Nonempty)
    (hB : B.Nonempty) :
    SetLE A B ↔ liftHyperOp2 SetteImplicativeHyperlattice.hyperImp A B = hyperTop L := by
  obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨b₀, hb₀⟩ := hB
  have _ : Nonempty L := ⟨a₀⟩
  let _ : GeneralizedHeytingAlgebra (Antisymmetrization L (· ≤ ·)) :=
    SetteImplicativeHyperlattice.antisymmetrizationGeneralizedHeytingAlgebra (L := L)
  have htop {z : L} : z ∈ hyperTop L ↔ toAntisymmetrization (· ≤ ·) z = ⊤ :=
    ⟨fun hz ↦ top_unique (pi_le.mpr (mem_hyperTop_iff.mp hz
        (SetteImplicativeHyperlattice.topRep (L := L)))),
      fun hz ↦ mem_hyperTop_iff.mpr fun _ ↦ pi_le.mp (hz ▸ le_top)⟩
  refine ⟨fun hAB ↦ Set.ext fun z ↦ ?_, fun heq a ha b hb ↦ ?_⟩
  · simp only [mem_liftHyperOp2_iff, mem_hyperImp_iff_toAntisymmetrization_eq, htop]
    exact ⟨fun ⟨a, ha, b, hb, hz⟩ ↦ hz.trans (himp_eq_top_iff.mpr (pi_le.mpr (hAB ha hb))),
      fun hz ↦ ⟨a₀, ha₀, b₀, hb₀, hz.trans (himp_eq_top_iff.mpr (pi_le.mpr (hAB ha₀ hb₀))).symm⟩⟩
  · obtain ⟨r, hr⟩ := SetteImplicativeHyperlattice.isSetteImplication_hyperImp.nonempty a b
    have hr_top : r ∈ hyperTop L := heq ▸ mem_liftHyperOp2_iff.mpr ⟨a, ha, b, hb, hr⟩
    exact pi_le.mp (himp_eq_top_iff.mp
      ((mem_hyperImp_iff_toAntisymmetrization_eq.mp hr).symm.trans (htop.mp hr_top)))

/-- Set-level residuation adjunction in a Sette implicative hyperlattice. -/
theorem setHyperInf_setLE_iff_setLE_liftHyperOp2_hyperImp {A B C : Set L} :
    SetLE (setHyperInf A B) C ↔
      SetLE A (liftHyperOp2 SetteImplicativeHyperlattice.hyperImp B C) := by
  refine ⟨fun h a ha z hz ↦ ?_, fun h m hm c hc ↦ ?_⟩
  · obtain ⟨b, hb, c, hc, hzbc⟩ := mem_liftHyperOp2_iff.mp hz
    obtain ⟨m, hm⟩ := IsMorgadoHyperlattice.hyperInf_nonempty a b
    exact pi_le.mp ((mem_hyperImp_iff_toAntisymmetrization_eq.mp hzbc).symm ▸
      (le_himp_antisymmetrization_iff _ _ _).mpr ((mem_hyperInf_iff_toAntisymmetrization_eq.mp
        hm).symm.trans_le (pi_le.mpr (h (mem_setHyperInf_iff.mpr ⟨a, ha, b, hb, hm⟩) hc))))
  · obtain ⟨a, ha, b, hb, hmab⟩ := mem_setHyperInf_iff.mp hm
    obtain ⟨r, hrbc⟩ := SetteImplicativeHyperlattice.isSetteImplication_hyperImp.nonempty b c
    have har : a ≤ r := h ha (mem_liftHyperOp2_iff.mpr ⟨b, hb, c, hc, hrbc⟩)
    exact pi_le.mp ((mem_hyperInf_iff_toAntisymmetrization_eq.mp hmab).trans_le
      ((le_himp_antisymmetrization_iff _ _ _).mp ((pi_le.mpr har).trans_eq
        (mem_hyperImp_iff_toAntisymmetrization_eq.mp hrbc))))
end SetteImplicativeHyperlatticeAPI

section PosetBridges
@[simp, grind =] theorem hyperSup_eq_singleton {α : Type*} [SemilatticeSup α] (x y : α) :
    hyperSup x y = {x ⊔ y} := by
  ext z; simp only [mem_hyperSup_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨⟨hxz, hyz⟩, hw⟩ ↦ le_antisymm (hw le_sup_left le_sup_right) (sup_le hxz hyz),
    by rintro rfl; exact ⟨⟨le_sup_left, le_sup_right⟩, fun _ hxw hyw ↦ sup_le hxw hyw⟩⟩

@[simp, grind =] theorem hyperInf_eq_singleton {α : Type*} [SemilatticeInf α] (x y : α) :
    hyperInf x y = {x ⊓ y} := by
  ext z; simp only [mem_hyperInf_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨⟨hzx, hzy⟩, hw⟩ ↦ le_antisymm (le_inf hzx hzy) (hw inf_le_left inf_le_right),
    by rintro rfl; exact ⟨⟨inf_le_left, inf_le_right⟩, fun _ hwx hwy ↦ le_inf hwx hwy⟩⟩

/-- Every classical `Lattice` is canonically a Morgado hyperlattice. -/
instance instIsMorgadoHyperlatticeOfLattice {α : Type*} [Lattice α] : IsMorgadoHyperlattice α where
  hyperSup_nonempty _ _ := by simp
  hyperInf_nonempty _ _ := by simp

@[simp, grind =] theorem hyperTop_eq_singleton {α : Type*} [PartialOrder α] [OrderTop α] :
    hyperTop α = {⊤} := by
  ext z; simp only [mem_hyperTop_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ top_unique (h ⊤), by rintro rfl; exact fun _ ↦ le_top⟩

@[simp, grind =] theorem hyperBot_eq_singleton {α : Type*} [PartialOrder α] [OrderBot α] :
    hyperBot α = {⊥} := by
  ext z; simp only [mem_hyperBot_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ bot_unique (h ⊥), by rintro rfl; exact fun _ ↦ bot_le⟩

/-- Every bounded lattice is canonically a bounded Morgado hyperlattice. -/
instance instIsBoundedHyperlatticeOfBoundedOrder {α : Type*} [Lattice α] [BoundedOrder α] :
    IsBoundedHyperlattice α where
  hyperTop_nonempty := by simp
  hyperBot_nonempty := by simp

/-- Every classical `DistribLattice` is canonically a distributive Morgado hyperlattice. -/
instance instIsDistributiveHyperlatticeOfDistribLattice {α : Type*} [DistribLattice α] :
    IsDistributiveHyperlattice α where
  setHyperInf_hyperSup _ _ _ := by simp [inf_sup_left]
  setHyperSup_hyperInf _ _ _ := by simp [sup_inf_left]

@[simp, grind =] theorem preorderMax_hyperResidualSet_eq_singleton {α : Type*}
    [GeneralizedHeytingAlgebra α] (x y : α) : preorderMax (hyperResidualSet x y) = {x ⇨ y} := by
  ext z; simp only [mem_preorderMax_iff, mem_hyperResidualSet_iff, hyperInf_eq_singleton,
    Set.mem_singleton_iff, forall_eq, inf_comm x, ← le_himp_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ (h₂ le_rfl), by rintro rfl; exact ⟨le_rfl, fun _ hw ↦ hw⟩⟩

/-- Every `GeneralizedHeytingAlgebra` is canonically a Sette implicative hyperlattice. -/
instance instSetteImplicativeHyperlatticeOfGeneralizedHeytingAlgebra {α : Type*}
    [GeneralizedHeytingAlgebra α] : SetteImplicativeHyperlattice α where
  hyperImp x y := {x ⇨ y}
  isSetteImplication_hyperImp :=
    (isSetteImplication_iff_eq_preorderMax_residual fun _ _ ↦ Set.singleton_nonempty _).mpr
      fun x y ↦ (preorderMax_hyperResidualSet_eq_singleton x y).symm

@[simp, grind =] theorem hyperImp_eq_singleton {α : Type*} [GeneralizedHeytingAlgebra α]
    (x y : α) : SetteImplicativeHyperlattice.hyperImp x y = {x ⇨ y} := rfl
end PosetBridges

/-- Three-element non-poset Sette implicative hyperlattice `{zero, topA, topB}`. -/
inductive ThreeElemPreorder : Type
  /-- Strict least element. -/
  | zero
  /-- First top representative. -/
  | topA
  /-- Second top representative, distinct from `topA` yet mutually order-similar to `topA`. -/
  | topB
  deriving DecidableEq, Repr

namespace ThreeElemPreorder
/-- Preorder relation on `ThreeElemPreorder`: `zero` precedes all elements; `topA, topB` tie. -/
@[expose] def leRel (x y : ThreeElemPreorder) : Prop := x = zero ∨ y ≠ zero

/-- Decidability of `ThreeElemPreorder.leRel`. -/
instance instDecidableRelLeRel : DecidableRel leRel := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Canonical `Preorder` structure on `PaperLib.Order.ThreeElemPreorder`. -/
instance instPreorder : Preorder ThreeElemPreorder where
  le := leRel
  le_refl x := by cases x <;> simp [leRel]
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [leRel]

/-- Decidable `(· ≤ ·)` on `PaperLib.Order.ThreeElemPreorder`. -/
instance instDecidableLE : DecidableLE ThreeElemPreorder := instDecidableRelLeRel

@[simp] theorem le_iff {x y : ThreeElemPreorder} : x ≤ y ↔ x = zero ∨ y ≠ zero := Iff.rfl

@[simp] private theorem forall_iff {p : ThreeElemPreorder → Prop} :
    (∀ x, p x) ↔ p zero ∧ p topA ∧ p topB :=
  ⟨fun h ↦ ⟨h zero, h topA, h topB⟩, fun ⟨h₀, hA, hB⟩ x ↦ by cases x <;> assumption⟩

theorem topA_ne_topB : ThreeElemPreorder.topA ≠ ThreeElemPreorder.topB := by decide

theorem zero_lt_topA : ThreeElemPreorder.zero < ThreeElemPreorder.topA := by
  rw [lt_iff_le_not_ge]; decide

theorem zero_lt_topB : ThreeElemPreorder.zero < ThreeElemPreorder.topB := by
  rw [lt_iff_le_not_ge]; decide

theorem topA_le_topB : ThreeElemPreorder.topA ≤ ThreeElemPreorder.topB := by decide

theorem topB_le_topA : ThreeElemPreorder.topB ≤ ThreeElemPreorder.topA := by decide

theorem antisymmRel_topA_topB : AntisymmRel (· ≤ ·) topA topB := ⟨topA_le_topB, topB_le_topA⟩

theorem not_antisymm : ¬ Std.Antisymm (α := ThreeElemPreorder) (· ≤ ·) :=
  fun h ↦ topA_ne_topB (h.antisymm topA topB topA_le_topB topB_le_topA)

@[simp] theorem hyperBot_eq : hyperBot ThreeElemPreorder = {zero} := by
  ext z; cases z <;> simp [mem_hyperBot_iff]

@[simp] theorem hyperTop_eq : hyperTop ThreeElemPreorder = {topA, topB} := by
  ext z; cases z <;> simp [mem_hyperTop_iff]

theorem hyperSup_eq (x y : ThreeElemPreorder) :
    hyperSup x y = if x = zero ∧ y = zero then {zero} else {topA, topB} := by
  ext z; cases x <;> cases y <;> cases z <;> simp [mem_hyperSup_iff]

theorem hyperInf_eq (x y : ThreeElemPreorder) :
    hyperInf x y = if x ≠ zero ∧ y ≠ zero then {topA, topB} else {zero} := by
  ext z; cases x <;> cases y <;> cases z <;> simp [mem_hyperInf_iff]

@[simp] theorem hyperSup_zero_topA : hyperSup zero topA = {topA, topB} := by rw [hyperSup_eq]; simp

@[simp] theorem hyperInf_topA_topB : hyperInf topA topB = {topA, topB} := by rw [hyperInf_eq]; simp

theorem hyperSup_zero_topA_ne_singleton (x : ThreeElemPreorder) : hyperSup zero topA ≠ {x} := by
  intro h
  have hA : topA ∈ ({x} : Set ThreeElemPreorder) := h ▸ by simp
  have hB : topB ∈ ({x} : Set ThreeElemPreorder) := h ▸ by simp
  exact topA_ne_topB ((Set.mem_singleton_iff.mp hA).trans (Set.mem_singleton_iff.mp hB).symm)

/-- `ThreeElemPreorder` is a Morgado hyperlattice. -/
instance instIsMorgadoHyperlattice : IsMorgadoHyperlattice ThreeElemPreorder where
  hyperSup_nonempty x y := by rw [hyperSup_eq]; split_ifs <;> simp
  hyperInf_nonempty x y := by rw [hyperInf_eq]; split_ifs <;> simp

/-- `ThreeElemPreorder` is a bounded Morgado hyperlattice. -/
instance instIsBoundedHyperlattice : IsBoundedHyperlattice ThreeElemPreorder where
  hyperTop_nonempty := by simp
  hyperBot_nonempty := by simp

theorem preorderMax_hyperResidualSet_eq (x y : ThreeElemPreorder) :
    preorderMax (hyperResidualSet x y) =
      if x ≠ zero ∧ y = zero then {zero} else {topA, topB} := by
  ext z; cases x <;> cases y <;> cases z <;>
    simp [mem_preorderMax_iff, mem_hyperResidualSet_iff, hyperInf_eq]

/-- `ThreeElemPreorder` is a Sette implicative hyperlattice (and hence distributive). -/
instance instSetteImplicativeHyperlattice : SetteImplicativeHyperlattice ThreeElemPreorder where
  hyperImp x y := if x ≠ zero ∧ y = zero then {zero} else {topA, topB}
  isSetteImplication_hyperImp :=
    (isSetteImplication_iff_eq_preorderMax_residual fun x y ↦ by split_ifs <;> simp).mpr
      fun x y ↦ (preorderMax_hyperResidualSet_eq x y).symm

@[simp] theorem hyperImp_zero_zero :
    SetteImplicativeHyperlattice.hyperImp zero zero = {topA, topB} := rfl

@[simp] theorem hyperImp_topA_zero :
    SetteImplicativeHyperlattice.hyperImp topA zero = {zero} := rfl
end ThreeElemPreorder

end PaperLib.Order

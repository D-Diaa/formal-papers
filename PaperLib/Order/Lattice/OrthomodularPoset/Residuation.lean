module

public import PaperLib.Order.Lattice.OrthomodularPoset.Basic

/-!
# Chajda–Länger Operator Residuation on Orthomodular Posets

In an orthomodular poset `P`, binary lattice meets and joins need not exist globally, so Sasaki's
projection and hook cannot be defined as single-valued binary operations. Following Chajda and
Länger, one replaces binary suprema and infima by set-valued minimal upper bounds and maximal lower
bounds, defining the *inexact conjunction* `inexactConj x y = \mathrm{Min}\,U(x, yᶜ) ∧ y` and
*inexact implication* `inexactImp x y = xᶜ ∨ \mathrm{Max}\,L(x, y)` together with their setwise
extensions `setInexactConj` and `setInexactImp`.

This module develops the definitional and setwise calculus of these operators, proves their
well-definedness and nonemptiness under chain conditions or finiteness, establishes specialization
to `Ortholattice.sasakiProj` and `Ortholattice.sasakiHook` on orthomodular lattices, and proves
idempotence, top/bottom evaluations, divisibility, dual absorption, operator adjointness with
respect to `PaperLib.Order.SetWeakLe`, unit/counit inequalities under `PaperLib.Order.SetStrongLe`,
`IsCofinalFor`, and `IsCoinitialFor`, and directional monotonicity.

## Main declarations

- `PaperLib.OrthomodularPoset.inexactConj`, `PaperLib.OrthomodularPoset.inexactImp`,
  `PaperLib.OrthomodularPoset.setInexactConj`, `PaperLib.OrthomodularPoset.setInexactImp`:
  elementwise and setwise Chajda–Länger inexact conjunction and implication operators with
  membership, singleton, empty, union, indexed-union, De Morgan, and LUB/GLB evaluation APIs.
- `PaperLib.OrthomodularPoset.inexactConj_nonempty_of_wellFoundedLT`,
  `PaperLib.OrthomodularPoset.inexactConj_nonempty`,
  `PaperLib.OrthomodularPoset.inexactImp_nonempty_of_wellFoundedGT`,
  `PaperLib.OrthomodularPoset.inexactImp_nonempty`,
  `PaperLib.OrthomodularPoset.setInexactConj_nonempty_of_wellFoundedLT`,
  `PaperLib.OrthomodularPoset.setInexactConj_nonempty`,
  `PaperLib.OrthomodularPoset.setInexactImp_nonempty_of_wellFoundedGT`,
  `PaperLib.OrthomodularPoset.setInexactImp_nonempty`: nonemptiness under chain conditions and
  finiteness.
- `PaperLib.OrthomodularPoset.inexactConj_eq_singleton_sasakiProj`,
  `PaperLib.OrthomodularPoset.inexactImp_eq_singleton_sasakiHook`,
  `PaperLib.OrthomodularPoset.inexactConj_eq_singleton_inf_sup`,
  `PaperLib.OrthomodularPoset.inexactImp_eq_singleton_sup_inf`: specialization to Sasaki
  projection and Sasaki hook singletons on orthomodular lattices.
- `PaperLib.OrthomodularPoset.inexactConj_self`, `PaperLib.OrthomodularPoset.inexactConj_top`,
  `PaperLib.OrthomodularPoset.top_inexactConj`, `PaperLib.OrthomodularPoset.inexactConj_bot`,
  `PaperLib.OrthomodularPoset.bot_inexactConj`,
  `PaperLib.OrthomodularPoset.inexactConj_compl_self`,
  `PaperLib.OrthomodularPoset.inexactImp_self`, `PaperLib.OrthomodularPoset.inexactImp_top`,
  `PaperLib.OrthomodularPoset.top_inexactImp`, `PaperLib.OrthomodularPoset.bot_inexactImp`,
  `PaperLib.OrthomodularPoset.inexactImp_bot`,
  `PaperLib.OrthomodularPoset.setInexactConj_inexactImp_self`,
  `PaperLib.OrthomodularPoset.setInexactImp_inexactConj_self`,
  `PaperLib.OrthomodularPoset.setInexactImp_setInexactConj_right`,
  `PaperLib.OrthomodularPoset.setInexactConj_setInexactImp_left`: idempotence, unit/annihilation
  laws, divisibility, and dual absorption.
- `PaperLib.OrthomodularPoset.setWeakLe_inexactConj_singleton_iff_of_wellFounded`,
  `PaperLib.OrthomodularPoset.setWeakLe_inexactConj_singleton_iff`,
  `PaperLib.OrthomodularPoset.setWeakLe_setInexactConj_iff_of_wellFounded`,
  `PaperLib.OrthomodularPoset.setWeakLe_setInexactConj_iff`: Chajda–Länger operator adjointness
  with respect to `PaperLib.Order.SetWeakLe`.
- `PaperLib.OrthomodularPoset.setStrongLe_setInexactImp_inexactConj`,
  `PaperLib.OrthomodularPoset.setStrongLe_setInexactConj_inexactImp`,
  `PaperLib.OrthomodularPoset.isCoinitialFor_setInexactImp_setInexactConj`,
  `PaperLib.OrthomodularPoset.isCofinalFor_setInexactConj_setInexactImp`,
  `PaperLib.OrthomodularPoset.isCofinalFor_setInexactImp_setInexactConj_of_wellFoundedLT`,
  `PaperLib.OrthomodularPoset.isCofinalFor_setInexactImp_setInexactConj`,
  `PaperLib.OrthomodularPoset.isCoinitialFor_setInexactConj_setInexactImp_of_wellFoundedGT`,
  `PaperLib.OrthomodularPoset.isCoinitialFor_setInexactConj_setInexactImp`,
  `PaperLib.OrthomodularPoset.isCoinitialFor_inexactConj_left_of_wellFoundedLT`,
  `PaperLib.OrthomodularPoset.isCoinitialFor_inexactConj_left`,
  `PaperLib.OrthomodularPoset.isCofinalFor_inexactImp_right_of_wellFoundedGT`,
  `PaperLib.OrthomodularPoset.isCofinalFor_inexactImp_right`: unit, counit, and directional
  monotonicity laws.
-/

public section

namespace PaperLib

namespace OrthomodularPoset

section DefinitionsAndCalculus

variable {P : Type*} [OrthomodularPoset P]

/-- Chajda–Länger inexact conjunction `x ⊙ y = \mathrm{Min}\,U(x, yᶜ) ∧ y` in an orthomodular
poset `P`. -/
@[expose] def inexactConj (x y : P) : Set P :=
  Order.setInfElem (Order.minimalElements (upperBounds {x, yᶜ})) y

/-- Definitional unfolding of `PaperLib.OrthomodularPoset.inexactConj`. -/
theorem inexactConj_def (x y : P) :
    inexactConj x y = Order.setInfElem (Order.minimalElements (upperBounds {x, yᶜ})) y := rfl

@[grind =]
lemma mem_inexactConj_iff {x y w : P} :
    w ∈ inexactConj x y ↔
      ∃ u ∈ Order.minimalElements (upperBounds {x, yᶜ}), IsGLB {u, y} w := by
  rw [inexactConj_def, Order.mem_setInfElem_iff]

/-- Chajda–Länger inexact implication `x → y = xᶜ ∨ \mathrm{Max}\,L(x, y)` in an orthomodular
poset `P`. -/
@[expose] def inexactImp (x y : P) : Set P :=
  Order.elemSupSet xᶜ (_root_.Order.maximalElements (lowerBounds {x, y}))

/-- Definitional unfolding of `PaperLib.OrthomodularPoset.inexactImp`. -/
theorem inexactImp_def (x y : P) :
    inexactImp x y = Order.elemSupSet xᶜ (_root_.Order.maximalElements (lowerBounds {x, y})) :=
  rfl

@[grind =]
lemma mem_inexactImp_iff {x y w : P} :
    w ∈ inexactImp x y ↔
      ∃ l ∈ _root_.Order.maximalElements (lowerBounds {x, y}), IsLUB {xᶜ, l} w := by
  rw [inexactImp_def, Order.mem_elemSupSet_iff]

/-- Setwise Chajda–Länger inexact conjunction `B ⊙ C = ⋃_{b ∈ B, c ∈ C} (b ⊙ c)`. -/
@[expose] def setInexactConj (B C : Set P) : Set P := ⋃ b ∈ B, ⋃ c ∈ C, inexactConj b c

/-- Definitional unfolding of `PaperLib.OrthomodularPoset.setInexactConj`. -/
theorem setInexactConj_def (B C : Set P) :
    setInexactConj B C = ⋃ b ∈ B, ⋃ c ∈ C, inexactConj b c := rfl

@[grind =]
lemma mem_setInexactConj_iff {B C : Set P} {w : P} :
    w ∈ setInexactConj B C ↔ ∃ b ∈ B, ∃ c ∈ C, w ∈ inexactConj b c := by
  simp only [setInexactConj_def, Set.mem_iUnion, exists_prop]

@[simp] theorem setInexactConj_empty_left (C : Set P) : setInexactConj (∅ : Set P) C = ∅ := by
  simp [setInexactConj_def]

@[simp] theorem setInexactConj_empty_right (B : Set P) : setInexactConj B (∅ : Set P) = ∅ := by
  simp [setInexactConj_def]

@[simp] theorem setInexactConj_singleton (x y : P) :
    setInexactConj ({x} : Set P) {y} = inexactConj x y := by
  simp [setInexactConj_def]

/-- Left-singleton expansion `setInexactConj {x} C = ⋃ c ∈ C, inexactConj x c` (kept untagged to
avoid a `simpNF` overlap with `setInexactConj_singleton`). -/
theorem setInexactConj_singleton_left (x : P) (C : Set P) :
    setInexactConj ({x} : Set P) C = ⋃ c ∈ C, inexactConj x c := by
  simp [setInexactConj_def]

/-- Right-singleton expansion `setInexactConj B {y} = ⋃ b ∈ B, inexactConj b y` (kept untagged to
avoid a `simpNF` overlap with `setInexactConj_singleton`). -/
theorem setInexactConj_singleton_right (B : Set P) (y : P) :
    setInexactConj B ({y} : Set P) = ⋃ b ∈ B, inexactConj b y := by
  simp [setInexactConj_def]

/-- Setwise inexact conjunction distributes over binary unions in its first argument. -/
theorem setInexactConj_union_left (B₁ B₂ C : Set P) :
    setInexactConj (B₁ ∪ B₂) C = setInexactConj B₁ C ∪ setInexactConj B₂ C := by
  ext w; simp only [mem_setInexactConj_iff, Set.mem_union]
  exact ⟨fun ⟨b, hb, c, hc, hw⟩ ↦
      hb.elim (fun h ↦ Or.inl ⟨b, h, c, hc, hw⟩) (fun h ↦ Or.inr ⟨b, h, c, hc, hw⟩),
    fun h ↦ h.elim (fun ⟨b, hb, c, hc, hw⟩ ↦ ⟨b, Or.inl hb, c, hc, hw⟩)
      (fun ⟨b, hb, c, hc, hw⟩ ↦ ⟨b, Or.inr hb, c, hc, hw⟩)⟩

/-- Setwise inexact conjunction distributes over binary unions in its second argument. -/
theorem setInexactConj_union_right (B C₁ C₂ : Set P) :
    setInexactConj B (C₁ ∪ C₂) = setInexactConj B C₁ ∪ setInexactConj B C₂ := by
  ext w; simp only [mem_setInexactConj_iff, Set.mem_union]
  exact ⟨fun ⟨b, hb, c, hc, hw⟩ ↦
      hc.elim (fun h ↦ Or.inl ⟨b, hb, c, h, hw⟩) (fun h ↦ Or.inr ⟨b, hb, c, h, hw⟩),
    fun h ↦ h.elim (fun ⟨b, hb, c, hc, hw⟩ ↦ ⟨b, hb, c, Or.inl hc, hw⟩)
      (fun ⟨b, hb, c, hc, hw⟩ ↦ ⟨b, hb, c, Or.inr hc, hw⟩)⟩

/-- Setwise inexact conjunction distributes over arbitrary indexed unions in its first argument. -/
theorem setInexactConj_iUnion_left {ι : Sort*} (f : ι → Set P) (C : Set P) :
    setInexactConj (⋃ i, f i) C = ⋃ i, setInexactConj (f i) C := by
  ext w; simp only [mem_setInexactConj_iff, Set.mem_iUnion]
  exact ⟨fun ⟨b, ⟨i, hi⟩, c, hc, hw⟩ ↦ ⟨i, b, hi, c, hc, hw⟩,
    fun ⟨i, b, hi, c, hc, hw⟩ ↦ ⟨b, ⟨i, hi⟩, c, hc, hw⟩⟩

/-- Setwise inexact conjunction distributes over arbitrary indexed unions in its second argument. -/
theorem setInexactConj_iUnion_right {ι : Sort*} (B : Set P) (g : ι → Set P) :
    setInexactConj B (⋃ i, g i) = ⋃ i, setInexactConj B (g i) := by
  ext w; simp only [mem_setInexactConj_iff, Set.mem_iUnion]
  exact ⟨fun ⟨b, hb, c, ⟨i, hi⟩, hw⟩ ↦ ⟨i, b, hb, c, hi, hw⟩,
    fun ⟨i, b, hb, c, hi, hw⟩ ↦ ⟨b, hb, c, ⟨i, hi⟩, hw⟩⟩

/-- Setwise inexact conjunction is monotone with respect to subset inclusion in both arguments. -/
theorem setInexactConj_mono {B₁ B₂ C₁ C₂ : Set P} (hB : B₁ ⊆ B₂) (hC : C₁ ⊆ C₂) :
    setInexactConj B₁ C₁ ⊆ setInexactConj B₂ C₂ := fun _ hw ↦
  let ⟨b, hb, c, hc, hw⟩ := mem_setInexactConj_iff.mp hw
  mem_setInexactConj_iff.mpr ⟨b, hB hb, c, hC hc, hw⟩

/-- Setwise Chajda–Länger inexact implication `B → C = ⋃_{b ∈ B, c ∈ C} (b → c)`. -/
@[expose] def setInexactImp (B C : Set P) : Set P := ⋃ b ∈ B, ⋃ c ∈ C, inexactImp b c

/-- Definitional unfolding of `PaperLib.OrthomodularPoset.setInexactImp`. -/
theorem setInexactImp_def (B C : Set P) :
    setInexactImp B C = ⋃ b ∈ B, ⋃ c ∈ C, inexactImp b c := rfl

@[grind =]
lemma mem_setInexactImp_iff {B C : Set P} {w : P} :
    w ∈ setInexactImp B C ↔ ∃ b ∈ B, ∃ c ∈ C, w ∈ inexactImp b c := by
  simp only [setInexactImp_def, Set.mem_iUnion, exists_prop]

@[simp] theorem setInexactImp_empty_left (C : Set P) : setInexactImp (∅ : Set P) C = ∅ := by
  simp [setInexactImp_def]

@[simp] theorem setInexactImp_empty_right (B : Set P) : setInexactImp B (∅ : Set P) = ∅ := by
  simp [setInexactImp_def]

@[simp] theorem setInexactImp_singleton (x y : P) :
    setInexactImp ({x} : Set P) {y} = inexactImp x y := by
  simp [setInexactImp_def]

/-- Left-singleton expansion `setInexactImp {x} C = ⋃ c ∈ C, inexactImp x c` (kept untagged to
avoid a `simpNF` overlap with `setInexactImp_singleton`). -/
theorem setInexactImp_singleton_left (x : P) (C : Set P) :
    setInexactImp ({x} : Set P) C = ⋃ c ∈ C, inexactImp x c := by
  simp [setInexactImp_def]

/-- Right-singleton expansion `setInexactImp B {y} = ⋃ b ∈ B, inexactImp b y` (kept untagged to
avoid a `simpNF` overlap with `setInexactImp_singleton`). -/
theorem setInexactImp_singleton_right (B : Set P) (y : P) :
    setInexactImp B ({y} : Set P) = ⋃ b ∈ B, inexactImp b y := by
  simp [setInexactImp_def]

/-- Setwise inexact implication distributes over binary unions in its first argument. -/
theorem setInexactImp_union_left (B₁ B₂ C : Set P) :
    setInexactImp (B₁ ∪ B₂) C = setInexactImp B₁ C ∪ setInexactImp B₂ C := by
  ext w; simp only [mem_setInexactImp_iff, Set.mem_union]
  exact ⟨fun ⟨b, hb, c, hc, hw⟩ ↦
      hb.elim (fun h ↦ Or.inl ⟨b, h, c, hc, hw⟩) (fun h ↦ Or.inr ⟨b, h, c, hc, hw⟩),
    fun h ↦ h.elim (fun ⟨b, hb, c, hc, hw⟩ ↦ ⟨b, Or.inl hb, c, hc, hw⟩)
      (fun ⟨b, hb, c, hc, hw⟩ ↦ ⟨b, Or.inr hb, c, hc, hw⟩)⟩

/-- Setwise inexact implication distributes over binary unions in its second argument. -/
theorem setInexactImp_union_right (B C₁ C₂ : Set P) :
    setInexactImp B (C₁ ∪ C₂) = setInexactImp B C₁ ∪ setInexactImp B C₂ := by
  ext w; simp only [mem_setInexactImp_iff, Set.mem_union]
  exact ⟨fun ⟨b, hb, c, hc, hw⟩ ↦
      hc.elim (fun h ↦ Or.inl ⟨b, hb, c, h, hw⟩) (fun h ↦ Or.inr ⟨b, hb, c, h, hw⟩),
    fun h ↦ h.elim (fun ⟨b, hb, c, hc, hw⟩ ↦ ⟨b, hb, c, Or.inl hc, hw⟩)
      (fun ⟨b, hb, c, hc, hw⟩ ↦ ⟨b, hb, c, Or.inr hc, hw⟩)⟩

/-- Setwise inexact implication distributes over arbitrary indexed unions in its first argument. -/
theorem setInexactImp_iUnion_left {ι : Sort*} (f : ι → Set P) (C : Set P) :
    setInexactImp (⋃ i, f i) C = ⋃ i, setInexactImp (f i) C := by
  ext w; simp only [mem_setInexactImp_iff, Set.mem_iUnion]
  exact ⟨fun ⟨b, ⟨i, hi⟩, c, hc, hw⟩ ↦ ⟨i, b, hi, c, hc, hw⟩,
    fun ⟨i, b, hi, c, hc, hw⟩ ↦ ⟨b, ⟨i, hi⟩, c, hc, hw⟩⟩

/-- Setwise inexact implication distributes over arbitrary indexed unions in its second argument. -/
theorem setInexactImp_iUnion_right {ι : Sort*} (B : Set P) (g : ι → Set P) :
    setInexactImp B (⋃ i, g i) = ⋃ i, setInexactImp B (g i) := by
  ext w; simp only [mem_setInexactImp_iff, Set.mem_iUnion]
  exact ⟨fun ⟨b, hb, c, ⟨i, hi⟩, hw⟩ ↦ ⟨i, b, hb, c, hi, hw⟩,
    fun ⟨i, b, hb, c, hi, hw⟩ ↦ ⟨b, hb, c, ⟨i, hi⟩, hw⟩⟩

/-- Setwise inexact implication is monotone with respect to subset inclusion in both arguments. -/
theorem setInexactImp_mono {B₁ B₂ C₁ C₂ : Set P} (hB : B₁ ⊆ B₂) (hC : C₁ ⊆ C₂) :
    setInexactImp B₁ C₁ ⊆ setInexactImp B₂ C₂ := fun _ hw ↦
  let ⟨b, hb, c, hc, hw⟩ := mem_setInexactImp_iff.mp hw
  mem_setInexactImp_iff.mpr ⟨b, hB hb, c, hC hc, hw⟩

/-- When `{x, yᶜ}` has least upper bound `u` and `{u, y}` has greatest lower bound `w`, the inexact
conjunction `inexactConj x y` reduces to `{w}`. -/
theorem inexactConj_eq_singleton_of_isLUB_of_isGLB {x y u w : P}
    (hu : IsLUB {x, yᶜ} u) (hw : IsGLB {u, y} w) :
    inexactConj x y = {w} := by
  rw [inexactConj_def, Order.minimalElements_upperBounds_eq_singleton_of_isLUB hu,
    Order.setInfElem_eq_elemInfSet]
  exact Order.elemInfSet_singleton_of_isGLB (by simpa only [Set.pair_comm] using hw)

/-- Rewriting helper reducing `inexactConj x y` once `Order.minimalElements (upperBounds {x, yᶜ})`
has been evaluated to `S`. -/
theorem inexactConj_eq_setInfElem_of_minimalElements_upperBounds {x y : P} {S : Set P}
    (hS : Order.minimalElements (upperBounds {x, yᶜ}) = S) :
    inexactConj x y = Order.setInfElem S y := by
  rw [inexactConj_def, hS]

/-- When `{x, y}` has greatest lower bound `l` and `{xᶜ, l}` has least upper bound `w`, the inexact
implication `inexactImp x y` reduces to `{w}`. -/
theorem inexactImp_eq_singleton_of_isGLB_of_isLUB {x y l w : P}
    (hl : IsGLB {x, y} l) (hw : IsLUB {xᶜ, l} w) :
    inexactImp x y = {w} := by
  rw [inexactImp_def, Order.maximalElements_lowerBounds_eq_singleton_of_isGLB hl]
  exact Order.elemSupSet_singleton_of_isLUB hw

/-- Rewriting helper reducing `inexactImp x y` once `Order.maximalElements (lowerBounds {x, y})`
has been evaluated to `S`. -/
theorem inexactImp_eq_elemSupSet_of_maximalElements_lowerBounds {x y : P} {S : Set P}
    (hS : Order.maximalElements (lowerBounds {x, y}) = S) :
    inexactImp x y = Order.elemSupSet xᶜ S := by
  rw [inexactImp_def, hS]

/-- De Morgan duality relating elementwise inexact conjunction and inexact implication:
`(x ⊙ y)ᶜ = y → xᶜ`. -/
theorem compl_image_inexactConj (x y : P) :
    Compl.compl '' inexactConj x y = inexactImp y xᶜ := by
  have himg : Compl.compl '' ({x, yᶜ} : Set P) = {y, xᶜ} := by
    rw [Set.image_pair, Orthoposet.compl_compl, Set.pair_comm]
  rw [inexactConj_def, Order.setInfElem_eq_elemInfSet, Orthoposet.compl_image_elemInfSet,
    ← Orthoposet.maximalElements_lowerBounds_image_compl, himg, inexactImp_def]

/-- Dual De Morgan identity recovering inexact conjunction from inexact implication:
`(x → y)ᶜ = yᶜ ⊙ x`. -/
theorem compl_image_inexactImp (x y : P) :
    Compl.compl '' inexactImp x y = inexactConj yᶜ x := by
  have h := congrArg (Set.image (Compl.compl : P → P)) (compl_image_inexactConj yᶜ x)
  simpa only [← Set.image_comp, Function.comp_def, Orthoposet.compl_compl, Set.image_id']
    using h.symm

end DefinitionsAndCalculus

section Nonemptiness

variable {P : Type*} [OrthomodularPoset P]

/-- Under `[WellFoundedLT P]`, `inexactConj x y` is nonempty for all `x, y : P`. -/
theorem inexactConj_nonempty_of_wellFoundedLT [WellFoundedLT P] (x y : P) :
    (inexactConj x y).Nonempty := by
  have htop : (⊤ : P) ∈ upperBounds {x, yᶜ} := fun _ _ ↦ le_top
  obtain ⟨u, hu, _⟩ := Order.exists_mem_minimalElements_le_of_wellFoundedLT htop
  obtain ⟨w, hw⟩ := exists_isGLB_of_mem_minimalElements_upperBounds_compl hu
  exact ⟨w, mem_inexactConj_iff.mpr ⟨u, hu, hw⟩⟩

/-- On any finite orthomodular poset `P`, `inexactConj x y` is nonempty for all `x, y : P`. -/
theorem inexactConj_nonempty [Finite P] (x y : P) : (inexactConj x y).Nonempty :=
  inexactConj_nonempty_of_wellFoundedLT x y

/-- Under `[WellFoundedGT P]`, `inexactImp x y` is nonempty for all `x, y : P`. -/
theorem inexactImp_nonempty_of_wellFoundedGT [WellFoundedGT P] (x y : P) :
    (inexactImp x y).Nonempty := by
  have hbot : (⊥ : P) ∈ lowerBounds {x, y} := fun _ _ ↦ bot_le
  obtain ⟨l, hl, _⟩ := _root_.Order.exists_le_mem_maximalElements_of_wellFoundedGT hbot
  obtain ⟨w, hw⟩ := exists_isLUB_of_mem_maximalElements_lowerBounds hl
  exact ⟨w, mem_inexactImp_iff.mpr ⟨l, hl, hw⟩⟩

/-- On any finite orthomodular poset `P`, `inexactImp x y` is nonempty for all `x, y : P`. -/
theorem inexactImp_nonempty [Finite P] (x y : P) : (inexactImp x y).Nonempty :=
  inexactImp_nonempty_of_wellFoundedGT x y

/-- Under `[WellFoundedLT P]`, `setInexactConj B C` is nonempty whenever `B` and `C` are
nonempty. -/
theorem setInexactConj_nonempty_of_wellFoundedLT [WellFoundedLT P] {B C : Set P}
    (hB : B.Nonempty) (hC : C.Nonempty) :
    (setInexactConj B C).Nonempty :=
  let ⟨b, hb⟩ := hB
  let ⟨c, hc⟩ := hC
  let ⟨w, hw⟩ := inexactConj_nonempty_of_wellFoundedLT b c
  ⟨w, mem_setInexactConj_iff.mpr ⟨b, hb, c, hc, hw⟩⟩

/-- On any finite orthomodular poset, `setInexactConj B C` is nonempty whenever `B` and `C` are
nonempty. -/
theorem setInexactConj_nonempty [Finite P] {B C : Set P}
    (hB : B.Nonempty) (hC : C.Nonempty) :
    (setInexactConj B C).Nonempty :=
  setInexactConj_nonempty_of_wellFoundedLT hB hC

/-- Under `[WellFoundedGT P]`, `setInexactImp B C` is nonempty whenever `B` and `C` are
nonempty. -/
theorem setInexactImp_nonempty_of_wellFoundedGT [WellFoundedGT P] {B C : Set P}
    (hB : B.Nonempty) (hC : C.Nonempty) :
    (setInexactImp B C).Nonempty :=
  let ⟨b, hb⟩ := hB
  let ⟨c, hc⟩ := hC
  let ⟨w, hw⟩ := inexactImp_nonempty_of_wellFoundedGT b c
  ⟨w, mem_setInexactImp_iff.mpr ⟨b, hb, c, hc, hw⟩⟩

/-- On any finite orthomodular poset, `setInexactImp B C` is nonempty whenever `B` and `C` are
nonempty. -/
theorem setInexactImp_nonempty [Finite P] {B C : Set P}
    (hB : B.Nonempty) (hC : C.Nonempty) :
    (setInexactImp B C).Nonempty :=
  setInexactImp_nonempty_of_wellFoundedGT hB hC

end Nonemptiness

section OrthomodularLattice

variable {L : Type*} [ComplOrthomodularLattice L]

/-- On an orthomodular lattice, `inexactConj x y` equals the singleton `{y ⊓ (yᶜ ⊔ x)}`. -/
theorem inexactConj_eq_singleton_inf_sup (x y : L) :
    inexactConj x y = {y ⊓ (yᶜ ⊔ x)} := by
  have hu : IsLUB {x, yᶜ} (yᶜ ⊔ x) := by
    simpa only [Set.pair_comm] using (isLUB_pair : IsLUB {yᶜ, x} (yᶜ ⊔ x))
  have hw : IsGLB {yᶜ ⊔ x, y} (y ⊓ (yᶜ ⊔ x)) := by
    simpa only [Set.pair_comm] using (isGLB_pair : IsGLB {y, yᶜ ⊔ x} (y ⊓ (yᶜ ⊔ x)))
  exact inexactConj_eq_singleton_of_isLUB_of_isGLB hu hw

/-- On an orthomodular lattice, `inexactImp x y` equals the singleton `{xᶜ ⊔ (x ⊓ y)}`. -/
theorem inexactImp_eq_singleton_sup_inf (x y : L) :
    inexactImp x y = {xᶜ ⊔ (x ⊓ y)} :=
  inexactImp_eq_singleton_of_isGLB_of_isLUB isGLB_pair isLUB_pair

/-- On an orthomodular lattice, `inexactConj x y` specializes to the singleton of the Sasaki
projection `Ortholattice.sasakiProj y x`. -/
theorem inexactConj_eq_singleton_sasakiProj (x y : L) :
    inexactConj x y = {Ortholattice.sasakiProj y x} := by
  rw [Ortholattice.sasakiProj_def]
  exact inexactConj_eq_singleton_inf_sup x y

/-- On an orthomodular lattice, `inexactImp x y` specializes to the singleton of the Sasaki hook
`Ortholattice.sasakiHook x y`. -/
theorem inexactImp_eq_singleton_sasakiHook (x y : L) :
    inexactImp x y = {Ortholattice.sasakiHook x y} := by
  rw [Ortholattice.sasakiHook_def]
  exact inexactImp_eq_singleton_sup_inf x y

end OrthomodularLattice

section AlgebraicIdentities

variable {P : Type*} [OrthomodularPoset P]

private lemma mem_upperBounds_pair {a b u : P} : u ∈ upperBounds {a, b} ↔ a ≤ u ∧ b ≤ u := by
  simp [upperBounds]

private lemma mem_lowerBounds_pair {a b l : P} : l ∈ lowerBounds {a, b} ↔ l ≤ a ∧ l ≤ b := by
  simp [lowerBounds]

private lemma isLUB_pair_of_le {a b : P} (h : a ≤ b) : IsLUB {a, b} b :=
  ⟨mem_upperBounds_pair.mpr ⟨h, le_rfl⟩, fun _ hu ↦ (mem_upperBounds_pair.mp hu).2⟩

private lemma isLUB_pair_left_of_le {a b : P} (h : b ≤ a) : IsLUB {a, b} a := by
  simpa only [Set.pair_comm] using isLUB_pair_of_le h

private lemma isGLB_pair_of_le {a b : P} (h : a ≤ b) : IsGLB {a, b} a :=
  ⟨mem_lowerBounds_pair.mpr ⟨le_rfl, h⟩, fun _ hl ↦ (mem_lowerBounds_pair.mp hl).1⟩

private lemma isGLB_pair_right_of_le {a b : P} (h : b ≤ a) : IsGLB {a, b} b := by
  simpa only [Set.pair_comm] using isGLB_pair_of_le h

/-- Idempotence of inexact conjunction: `x ⊙ x = {x}`. -/
@[simp] theorem inexactConj_self (x : P) : inexactConj x x = {x} :=
  inexactConj_eq_singleton_of_isLUB_of_isGLB (Orthoposet.isLUB_compl x)
    (isGLB_pair_right_of_le le_top)

/-- Right unit law for inexact conjunction: `x ⊙ ⊤ = {x}`. -/
@[simp] theorem inexactConj_top (x : P) : inexactConj x ⊤ = {x} :=
  inexactConj_eq_singleton_of_isLUB_of_isGLB
    (by simpa only [Orthoposet.compl_top] using isLUB_pair_left_of_le (bot_le : ⊥ ≤ x))
    (isGLB_pair_of_le le_top)

/-- Left unit law for inexact conjunction: `⊤ ⊙ x = {x}`. -/
@[simp] theorem top_inexactConj (x : P) : inexactConj ⊤ x = {x} :=
  inexactConj_eq_singleton_of_isLUB_of_isGLB (isLUB_pair_left_of_le le_top)
    (isGLB_pair_right_of_le le_top)

/-- Right annihilation law for inexact conjunction: `x ⊙ ⊥ = {⊥}`. -/
@[simp] theorem inexactConj_bot (x : P) : inexactConj x ⊥ = {⊥} :=
  inexactConj_eq_singleton_of_isLUB_of_isGLB
    (by simpa only [Orthoposet.compl_bot] using isLUB_pair_of_le (le_top : x ≤ ⊤))
    (isGLB_pair_right_of_le bot_le)

/-- Left annihilation law for inexact conjunction: `⊥ ⊙ x = {⊥}`. -/
@[simp] theorem bot_inexactConj (x : P) : inexactConj ⊥ x = {⊥} :=
  inexactConj_eq_singleton_of_isLUB_of_isGLB (isLUB_pair_of_le bot_le)
    (by simpa only [Set.pair_comm] using Orthoposet.isGLB_compl x)

/-- Orthocomplement annihilation for inexact conjunction: `x ⊙ xᶜ = {⊥}`. -/
@[simp] theorem inexactConj_compl_self (x : P) : inexactConj x xᶜ = {⊥} :=
  inexactConj_eq_singleton_of_isLUB_of_isGLB
    (by simpa only [Orthoposet.compl_compl] using isLUB_pair_of_le (le_rfl : x ≤ x))
    (Orthoposet.isGLB_compl x)

/-- Reflexivity of inexact implication: `x → x = {⊤}`. -/
@[simp] theorem inexactImp_self (x : P) : inexactImp x x = {⊤} :=
  inexactImp_eq_singleton_of_isGLB_of_isLUB (isGLB_pair_of_le le_rfl)
    (by simpa only [Set.pair_comm] using Orthoposet.isLUB_compl x)

/-- Right top law for inexact implication: `x → ⊤ = {⊤}`. -/
@[simp] theorem inexactImp_top (x : P) : inexactImp x ⊤ = {⊤} :=
  inexactImp_eq_singleton_of_isGLB_of_isLUB (isGLB_pair_of_le le_top)
    (by simpa only [Set.pair_comm] using Orthoposet.isLUB_compl x)

/-- Left unit law for inexact implication: `⊤ → x = {x}`. -/
@[simp] theorem top_inexactImp (x : P) : inexactImp ⊤ x = {x} :=
  inexactImp_eq_singleton_of_isGLB_of_isLUB (isGLB_pair_right_of_le le_top)
    (by simpa only [Orthoposet.compl_top] using isLUB_pair_of_le (bot_le : ⊥ ≤ x))

/-- Ex falso law for inexact implication: `⊥ → x = {⊤}`. -/
@[simp] theorem bot_inexactImp (x : P) : inexactImp ⊥ x = {⊤} :=
  inexactImp_eq_singleton_of_isGLB_of_isLUB (isGLB_pair_of_le bot_le)
    (by simpa only [Orthoposet.compl_bot] using isLUB_pair_left_of_le (le_top : (⊥ : P) ≤ ⊤))

/-- Negation recovery via inexact implication into `⊥`: `x → ⊥ = {xᶜ}`. -/
@[simp] theorem inexactImp_bot (x : P) : inexactImp x ⊥ = {xᶜ} :=
  inexactImp_eq_singleton_of_isGLB_of_isLUB (isGLB_pair_right_of_le bot_le)
    (isLUB_pair_left_of_le bot_le)

/-- Inexact implication from `x` to `xᶜ` evaluates to `{xᶜ}`. -/
@[simp] theorem inexactImp_compl_self (x : P) : inexactImp x xᶜ = {xᶜ} :=
  inexactImp_eq_singleton_of_isGLB_of_isLUB (Orthoposet.isGLB_compl x)
    (isLUB_pair_left_of_le bot_le)

private lemma inexactConj_eq_singleton_of_le_of_isLUB_compl {l x r : P}
    (hlx : l ≤ x) (hr : IsLUB {xᶜ, l} r) :
    inexactConj r x = {l} := by
  have hlub : IsLUB {r, xᶜ} r := isLUB_pair_left_of_le (mem_upperBounds_pair.mp hr.1).1
  have hglb : IsGLB {r, x} l := by
    rw [Set.pair_comm]
    exact isGLB_of_le_of_isLUB hlx (by simpa only [Set.pair_comm] using hr)
  exact inexactConj_eq_singleton_of_isLUB_of_isGLB hlub hglb

private lemma inexactImp_eq_singleton_of_compl_le_of_isGLB {q u r : P}
    (hqcu : qᶜ ≤ u) (hr : IsGLB {u, q} r) :
    inexactImp q r = {u} := by
  have hglb : IsGLB {q, r} r := isGLB_pair_right_of_le (mem_lowerBounds_pair.mp hr.1).2
  have hlub : IsLUB {qᶜ, r} u :=
    isLUB_of_le_of_isGLB hqcu (by simpa only [Orthoposet.compl_compl] using hr)
  exact inexactImp_eq_singleton_of_isGLB_of_isLUB hglb hlub

/-- Chajda–Länger divisibility identity: `(x → y) ⊙ x = \mathrm{Max}\,L(x, y)`. -/
theorem setInexactConj_inexactImp_self (x y : P) :
    setInexactConj (inexactImp x y) {x} = _root_.Order.maximalElements (lowerBounds {x, y}) := by
  ext w; rw [setInexactConj_singleton_right, Set.mem_iUnion₂]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨r, hr, hw⟩
    obtain ⟨l, hl, hrl⟩ := mem_inexactImp_iff.mp hr
    have hlx : l ≤ x := (mem_lowerBounds_pair.mp (Order.maximalElements_subset _ hl)).1
    rw [inexactConj_eq_singleton_of_le_of_isLUB_compl hlx hrl, Set.mem_singleton_iff] at hw
    exact hw ▸ hl
  · obtain ⟨r, hrl⟩ := exists_isLUB_of_mem_maximalElements_lowerBounds hw
    have hwx : w ≤ x := (mem_lowerBounds_pair.mp (Order.maximalElements_subset _ hw)).1
    refine ⟨r, mem_inexactImp_iff.mpr ⟨w, hw, hrl⟩, ?_⟩
    rw [inexactConj_eq_singleton_of_le_of_isLUB_compl hwx hrl]
    exact Set.mem_singleton w

/-- Dual absorption identity: `q → (p ⊙ q) = \mathrm{Min}\,U(p, qᶜ)`. -/
theorem setInexactImp_inexactConj_self (p q : P) :
    setInexactImp {q} (inexactConj p q) = Order.minimalElements (upperBounds {p, qᶜ}) := by
  ext u; rw [setInexactImp_singleton_left, Set.mem_iUnion₂]
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨r, hr, hu⟩
    obtain ⟨v, hv, hrv⟩ := mem_inexactConj_iff.mp hr
    have hqcv : qᶜ ≤ v := (mem_upperBounds_pair.mp (Order.minimalElements_subset _ hv)).2
    rw [inexactImp_eq_singleton_of_compl_le_of_isGLB hqcv hrv, Set.mem_singleton_iff] at hu
    exact hu ▸ hv
  · obtain ⟨r, hru⟩ := exists_isGLB_of_mem_minimalElements_upperBounds_compl hu
    have hqcu : qᶜ ≤ u := (mem_upperBounds_pair.mp (Order.minimalElements_subset _ hu)).2
    refine ⟨r, mem_inexactConj_iff.mpr ⟨u, hu, hru⟩, ?_⟩
    rw [inexactImp_eq_singleton_of_compl_le_of_isGLB hqcu hru]
    exact Set.mem_singleton u

/-- Setwise dual absorption expansion: `p → (B ⊙ p) = ⋃_{b ∈ B} \mathrm{Min}\,U(b, pᶜ)`. -/
theorem setInexactImp_setInexactConj_right (p : P) (B : Set P) :
    setInexactImp {p} (setInexactConj B {p}) =
      ⋃ b ∈ B, Order.minimalElements (upperBounds {b, pᶜ}) := by
  simp_rw [setInexactConj_singleton_right, setInexactImp_iUnion_right,
    setInexactImp_inexactConj_self]

/-- Setwise divisibility expansion: `(p → B) ⊙ p = ⋃_{b ∈ B} \mathrm{Max}\,L(p, b)`. -/
theorem setInexactConj_setInexactImp_left (p : P) (B : Set P) :
    setInexactConj (setInexactImp {p} B) {p} =
      ⋃ b ∈ B, _root_.Order.maximalElements (lowerBounds {p, b}) := by
  simp_rw [setInexactImp_singleton_left, setInexactConj_iUnion_left,
    setInexactConj_inexactImp_self]

private lemma setWeakLe_inexactImp_of_setWeakLe_inexactConj [WellFoundedGT P] {x y z : P}
    (h : Order.SetWeakLe (inexactConj x y) {z}) :
    Order.SetWeakLe {x} (inexactImp y z) := by
  obtain ⟨w, hw, z', hz', hwz'⟩ := (Order.setWeakLe_iff _ _).mp h
  have hwz : w ≤ z := (Set.mem_singleton_iff.mp hz') ▸ hwz'
  obtain ⟨u, hu, hglb⟩ := mem_inexactConj_iff.mp hw
  have hw_lo : w ∈ lowerBounds {y, z} :=
    mem_lowerBounds_pair.mpr ⟨(mem_lowerBounds_pair.mp hglb.1).2, hwz⟩
  obtain ⟨l, hl, hwl⟩ := _root_.Order.exists_le_mem_maximalElements_of_wellFoundedGT hw_lo
  obtain ⟨v, hv⟩ := exists_isLUB_of_mem_maximalElements_lowerBounds hl
  have hu_up := mem_upperBounds_pair.mp (Order.minimalElements_subset _ hu)
  have hu_lub : IsLUB {yᶜ, w} u :=
    isLUB_of_le_of_isGLB hu_up.2 (by simpa only [Orthoposet.compl_compl] using hglb)
  have hv_up := mem_upperBounds_pair.mp hv.1
  have huv : u ≤ v := hu_lub.2 (mem_upperBounds_pair.mpr ⟨hv_up.1, hwl.trans hv_up.2⟩)
  exact (Order.setWeakLe_iff _ _).mpr
    ⟨x, Set.mem_singleton x, v, mem_inexactImp_iff.mpr ⟨l, hl, hv⟩, hu_up.1.trans huv⟩

private lemma setWeakLe_inexactConj_of_setWeakLe_inexactImp [WellFoundedLT P] {x y z : P}
    (h : Order.SetWeakLe {x} (inexactImp y z)) :
    Order.SetWeakLe (inexactConj x y) {z} := by
  obtain ⟨x', hx', v, hv, hx'v⟩ := (Order.setWeakLe_iff _ _).mp h
  have hxv : x ≤ v := (Set.mem_singleton_iff.mp hx') ▸ hx'v
  obtain ⟨l, hl, hlub⟩ := mem_inexactImp_iff.mp hv
  have hv_up : v ∈ upperBounds {x, yᶜ} :=
    mem_upperBounds_pair.mpr ⟨hxv, (mem_upperBounds_pair.mp hlub.1).1⟩
  obtain ⟨u, hu, huv⟩ := Order.exists_mem_minimalElements_le_of_wellFoundedLT hv_up
  obtain ⟨w, hw⟩ := exists_isGLB_of_mem_minimalElements_upperBounds_compl hu
  have hl_lo := mem_lowerBounds_pair.mp (Order.maximalElements_subset _ hl)
  have hl_glb : IsGLB {y, v} l :=
    isGLB_of_le_of_isLUB hl_lo.1 (by simpa only [Set.pair_comm] using hlub)
  have hw_lo := mem_lowerBounds_pair.mp hw.1
  have hwl : w ≤ l := hl_glb.2 (mem_lowerBounds_pair.mpr ⟨hw_lo.2, hw_lo.1.trans huv⟩)
  exact (Order.setWeakLe_iff _ _).mpr
    ⟨w, mem_inexactConj_iff.mpr ⟨u, hu, hw⟩, z, Set.mem_singleton z, hwl.trans hl_lo.2⟩

/-- Elementwise Chajda–Länger operator adjointness under well-founded `<` and `>`:
`x ⊙ y ⊑ {z} ↔ {x} ⊑ y → z`. -/
theorem setWeakLe_inexactConj_singleton_iff_of_wellFounded [WellFoundedLT P] [WellFoundedGT P]
    {x y z : P} :
    Order.SetWeakLe (inexactConj x y) {z} ↔ Order.SetWeakLe {x} (inexactImp y z) :=
  ⟨setWeakLe_inexactImp_of_setWeakLe_inexactConj, setWeakLe_inexactConj_of_setWeakLe_inexactImp⟩

/-- Elementwise Chajda–Länger operator adjointness on a finite orthomodular poset:
`x ⊙ y ⊑ {z} ↔ {x} ⊑ y → z`. -/
theorem setWeakLe_inexactConj_singleton_iff [Finite P] {x y z : P} :
    Order.SetWeakLe (inexactConj x y) {z} ↔ Order.SetWeakLe {x} (inexactImp y z) :=
  setWeakLe_inexactConj_singleton_iff_of_wellFounded

/-- Setwise Chajda–Länger operator adjointness under well-founded `<` and `>`:
`B ⊙ C ⊑ D ↔ B ⊑ C → D`. -/
theorem setWeakLe_setInexactConj_iff_of_wellFounded [WellFoundedLT P] [WellFoundedGT P]
    {B C D : Set P} :
    Order.SetWeakLe (setInexactConj B C) D ↔ Order.SetWeakLe B (setInexactImp C D) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨w, hw, d, hd, hwd⟩ := (Order.setWeakLe_iff _ _).mp h
    obtain ⟨b, hb, c, hc, hw⟩ := mem_setInexactConj_iff.mp hw
    have hadj : Order.SetWeakLe {b} (inexactImp c d) :=
      setWeakLe_inexactConj_singleton_iff_of_wellFounded.mp
        ((Order.setWeakLe_iff _ _).mpr ⟨w, hw, d, Set.mem_singleton d, hwd⟩)
    obtain ⟨b', hb', v, hv, hb'v⟩ := (Order.setWeakLe_iff _ _).mp hadj
    exact (Order.setWeakLe_iff _ _).mpr
      ⟨b, hb, v, mem_setInexactImp_iff.mpr ⟨c, hc, d, hd, hv⟩,
        (Set.mem_singleton_iff.mp hb') ▸ hb'v⟩
  · obtain ⟨b, hb, v, hv, hbv⟩ := (Order.setWeakLe_iff _ _).mp h
    obtain ⟨c, hc, d, hd, hv⟩ := mem_setInexactImp_iff.mp hv
    have hadj : Order.SetWeakLe (inexactConj b c) {d} :=
      setWeakLe_inexactConj_singleton_iff_of_wellFounded.mpr
        ((Order.setWeakLe_iff _ _).mpr ⟨b, Set.mem_singleton b, v, hv, hbv⟩)
    obtain ⟨w, hw, d', hd', hwd'⟩ := (Order.setWeakLe_iff _ _).mp hadj
    exact (Order.setWeakLe_iff _ _).mpr
      ⟨w, mem_setInexactConj_iff.mpr ⟨b, hb, c, hc, hw⟩, d, hd,
        (Set.mem_singleton_iff.mp hd') ▸ hwd'⟩

/-- Setwise Chajda–Länger operator adjointness on a finite orthomodular poset:
`B ⊙ C ⊑ D ↔ B ⊑ C → D`. -/
theorem setWeakLe_setInexactConj_iff [Finite P] {B C D : Set P} :
    Order.SetWeakLe (setInexactConj B C) D ↔ Order.SetWeakLe B (setInexactImp C D) :=
  setWeakLe_setInexactConj_iff_of_wellFounded

/-- Elementwise strong unit inequality: `{p} ≤ q → (p ⊙ q)`. -/
theorem setStrongLe_setInexactImp_inexactConj (p q : P) :
    Order.SetStrongLe {p} (setInexactImp {q} (inexactConj p q)) := by
  rw [setInexactImp_inexactConj_self, Order.setStrongLe_singleton_left]
  exact fun _ hu ↦ (mem_upperBounds_pair.mp (Order.minimalElements_subset _ hu)).1

/-- Elementwise strong counit inequality: `(p → q) ⊙ p ≤ {q}`. -/
theorem setStrongLe_setInexactConj_inexactImp (p q : P) :
    Order.SetStrongLe (setInexactConj (inexactImp p q) {p}) {q} := by
  rw [setInexactConj_inexactImp_self, Order.setStrongLe_singleton_right]
  exact fun _ hl ↦ (mem_lowerBounds_pair.mp (Order.maximalElements_subset _ hl)).2

/-- Unconditional coinitial unit law: `B ≤₂ p → (B ⊙ p)` (`B` is coinitial for `p → (B ⊙ p)`). -/
theorem isCoinitialFor_setInexactImp_setInexactConj (p : P) (B : Set P) :
    IsCoinitialFor (setInexactImp {p} (setInexactConj B {p})) B := by
  rw [setInexactImp_setInexactConj_right]
  intro u hu
  obtain ⟨b, hb, hbu⟩ := Set.mem_iUnion₂.mp hu
  exact ⟨b, hb, (mem_upperBounds_pair.mp (Order.minimalElements_subset _ hbu)).1⟩

/-- Unconditional cofinal counit law: `(p → B) ⊙ p ≤₁ B` (`B` is cofinal for `(p → B) ⊙ p`). -/
theorem isCofinalFor_setInexactConj_setInexactImp (p : P) (B : Set P) :
    IsCofinalFor (setInexactConj (setInexactImp {p} B) {p}) B := by
  rw [setInexactConj_setInexactImp_left]
  intro l hl
  obtain ⟨b, hb, hlb⟩ := Set.mem_iUnion₂.mp hl
  exact ⟨b, hb, (mem_lowerBounds_pair.mp (Order.maximalElements_subset _ hlb)).2⟩

/-- Cofinal unit law under `[WellFoundedLT P]`: `B ≤₁ p → (B ⊙ p)`. -/
theorem isCofinalFor_setInexactImp_setInexactConj_of_wellFoundedLT [WellFoundedLT P]
    (p : P) (B : Set P) :
    IsCofinalFor B (setInexactImp {p} (setInexactConj B {p})) := by
  rw [setInexactImp_setInexactConj_right]
  intro b hb
  have htop : (⊤ : P) ∈ upperBounds {b, pᶜ} := fun _ _ ↦ le_top
  obtain ⟨u, hu, _⟩ := Order.exists_mem_minimalElements_le_of_wellFoundedLT htop
  exact ⟨u, Set.mem_biUnion hb hu, (mem_upperBounds_pair.mp (Order.minimalElements_subset _ hu)).1⟩

/-- Cofinal unit law on a finite orthomodular poset: `B ≤₁ p → (B ⊙ p)`. -/
theorem isCofinalFor_setInexactImp_setInexactConj [Finite P] (p : P) (B : Set P) :
    IsCofinalFor B (setInexactImp {p} (setInexactConj B {p})) :=
  isCofinalFor_setInexactImp_setInexactConj_of_wellFoundedLT p B

/-- Coinitial counit law under `[WellFoundedGT P]`: `(p → B) ⊙ p ≤₂ B`. -/
theorem isCoinitialFor_setInexactConj_setInexactImp_of_wellFoundedGT [WellFoundedGT P]
    (p : P) (B : Set P) :
    IsCoinitialFor B (setInexactConj (setInexactImp {p} B) {p}) := by
  rw [setInexactConj_setInexactImp_left]
  intro b hb
  have hbot : (⊥ : P) ∈ lowerBounds {p, b} := fun _ _ ↦ bot_le
  obtain ⟨l, hl, _⟩ := _root_.Order.exists_le_mem_maximalElements_of_wellFoundedGT hbot
  exact ⟨l, Set.mem_biUnion hb hl, (mem_lowerBounds_pair.mp (Order.maximalElements_subset _ hl)).2⟩

/-- Coinitial counit law on a finite orthomodular poset: `(p → B) ⊙ p ≤₂ B`. -/
theorem isCoinitialFor_setInexactConj_setInexactImp [Finite P] (p : P) (B : Set P) :
    IsCoinitialFor B (setInexactConj (setInexactImp {p} B) {p}) :=
  isCoinitialFor_setInexactConj_setInexactImp_of_wellFoundedGT p B

/-- Left directional monotonicity of `inexactConj` under `[WellFoundedLT P]`: if `x₁ ≤ x₂`, then
`x₁ ⊙ y ≤₂ x₂ ⊙ y` (`inexactConj x₁ y` is coinitial for `inexactConj x₂ y`). -/
theorem isCoinitialFor_inexactConj_left_of_wellFoundedLT [WellFoundedLT P]
    {x₁ x₂ : P} (h : x₁ ≤ x₂) (y : P) :
    IsCoinitialFor (inexactConj x₂ y) (inexactConj x₁ y) := by
  intro w₂ hw₂
  obtain ⟨u₂, hu₂, hglb₂⟩ := mem_inexactConj_iff.mp hw₂
  have hu₂_up := mem_upperBounds_pair.mp (Order.minimalElements_subset _ hu₂)
  have hu₂_up₁ : u₂ ∈ upperBounds {x₁, yᶜ} := mem_upperBounds_pair.mpr ⟨h.trans hu₂_up.1, hu₂_up.2⟩
  obtain ⟨u₁, hu₁, hu₁₂⟩ := Order.exists_mem_minimalElements_le_of_wellFoundedLT hu₂_up₁
  obtain ⟨w₁, hglb₁⟩ := exists_isGLB_of_mem_minimalElements_upperBounds_compl hu₁
  have hw₁_lo := mem_lowerBounds_pair.mp hglb₁.1
  exact ⟨w₁, mem_inexactConj_iff.mpr ⟨u₁, hu₁, hglb₁⟩,
    hglb₂.2 (mem_lowerBounds_pair.mpr ⟨hw₁_lo.1.trans hu₁₂, hw₁_lo.2⟩)⟩

/-- Left directional monotonicity of `inexactConj` on a finite orthomodular poset: if `x₁ ≤ x₂`,
then `x₁ ⊙ y ≤₂ x₂ ⊙ y`. -/
theorem isCoinitialFor_inexactConj_left [Finite P] {x₁ x₂ : P} (h : x₁ ≤ x₂) (y : P) :
    IsCoinitialFor (inexactConj x₂ y) (inexactConj x₁ y) :=
  isCoinitialFor_inexactConj_left_of_wellFoundedLT h y

/-- Right directional monotonicity of `inexactImp` under `[WellFoundedGT P]`: if `y₁ ≤ y₂`, then
`x → y₁ ≤₁ x → y₂` (`inexactImp x y₂` is cofinal for `inexactImp x y₁`). -/
theorem isCofinalFor_inexactImp_right_of_wellFoundedGT [WellFoundedGT P]
    (x : P) {y₁ y₂ : P} (h : y₁ ≤ y₂) :
    IsCofinalFor (inexactImp x y₁) (inexactImp x y₂) := by
  intro v₁ hv₁
  obtain ⟨l₁, hl₁, hlub₁⟩ := mem_inexactImp_iff.mp hv₁
  have hl₁_lo := mem_lowerBounds_pair.mp (Order.maximalElements_subset _ hl₁)
  have hl₁_lo₂ : l₁ ∈ lowerBounds {x, y₂} := mem_lowerBounds_pair.mpr ⟨hl₁_lo.1, hl₁_lo.2.trans h⟩
  obtain ⟨l₂, hl₂, hl₁₂⟩ := _root_.Order.exists_le_mem_maximalElements_of_wellFoundedGT hl₁_lo₂
  obtain ⟨v₂, hlub₂⟩ := exists_isLUB_of_mem_maximalElements_lowerBounds hl₂
  have hv₂_up := mem_upperBounds_pair.mp hlub₂.1
  exact ⟨v₂, mem_inexactImp_iff.mpr ⟨l₂, hl₂, hlub₂⟩,
    hlub₁.2 (mem_upperBounds_pair.mpr ⟨hv₂_up.1, hl₁₂.trans hv₂_up.2⟩)⟩

/-- Right directional monotonicity of `inexactImp` on a finite orthomodular poset: if `y₁ ≤ y₂`,
then `x → y₁ ≤₁ x → y₂`. -/
theorem isCofinalFor_inexactImp_right [Finite P] (x : P) {y₁ y₂ : P} (h : y₁ ≤ y₂) :
    IsCofinalFor (inexactImp x y₁) (inexactImp x y₂) :=
  isCofinalFor_inexactImp_right_of_wellFoundedGT x h

/-- Setwise left directional monotonicity of `setInexactConj` under `[WellFoundedLT P]`: if
`B₁ ≤₂ B₂`, then `B₁ ⊙ C ≤₂ B₂ ⊙ C`. -/
theorem isCoinitialFor_setInexactConj_left_of_wellFoundedLT [WellFoundedLT P]
    {B₁ B₂ : Set P} (hB : IsCoinitialFor B₂ B₁) (C : Set P) :
    IsCoinitialFor (setInexactConj B₂ C) (setInexactConj B₁ C) := by
  intro w₂ hw₂
  obtain ⟨b₂, hb₂, c, hc, hw₂⟩ := mem_setInexactConj_iff.mp hw₂
  obtain ⟨b₁, hb₁, hb₁₂⟩ := hB hb₂
  obtain ⟨w₁, hw₁, hw₁₂⟩ := isCoinitialFor_inexactConj_left_of_wellFoundedLT hb₁₂ c hw₂
  exact ⟨w₁, mem_setInexactConj_iff.mpr ⟨b₁, hb₁, c, hc, hw₁⟩, hw₁₂⟩

/-- Setwise left directional monotonicity of `setInexactConj` on a finite orthomodular poset: if
`B₁ ≤₂ B₂`, then `B₁ ⊙ C ≤₂ B₂ ⊙ C`. -/
theorem isCoinitialFor_setInexactConj_left [Finite P]
    {B₁ B₂ : Set P} (hB : IsCoinitialFor B₂ B₁) (C : Set P) :
    IsCoinitialFor (setInexactConj B₂ C) (setInexactConj B₁ C) :=
  isCoinitialFor_setInexactConj_left_of_wellFoundedLT hB C

/-- Setwise right directional monotonicity of `setInexactImp` under `[WellFoundedGT P]`: if
`C₁ ≤₁ C₂`, then `(B → C₁) ≤₁ (B → C₂)`. -/
theorem isCofinalFor_setInexactImp_right_of_wellFoundedGT [WellFoundedGT P]
    (B : Set P) {C₁ C₂ : Set P} (hC : IsCofinalFor C₁ C₂) :
    IsCofinalFor (setInexactImp B C₁) (setInexactImp B C₂) := by
  intro v₁ hv₁
  obtain ⟨b, hb, c₁, hc₁, hv₁⟩ := mem_setInexactImp_iff.mp hv₁
  obtain ⟨c₂, hc₂, hc₁₂⟩ := hC hc₁
  obtain ⟨v₂, hv₂, hv₁₂⟩ := isCofinalFor_inexactImp_right_of_wellFoundedGT b hc₁₂ hv₁
  exact ⟨v₂, mem_setInexactImp_iff.mpr ⟨b, hb, c₂, hc₂, hv₂⟩, hv₁₂⟩

/-- Setwise right directional monotonicity of `setInexactImp` on a finite orthomodular poset: if
`C₁ ≤₁ C₂`, then `(B → C₁) ≤₁ (B → C₂)`. -/
theorem isCofinalFor_setInexactImp_right [Finite P]
    (B : Set P) {C₁ C₂ : Set P} (hC : IsCofinalFor C₁ C₂) :
    IsCofinalFor (setInexactImp B C₁) (setInexactImp B C₂) :=
  isCofinalFor_setInexactImp_right_of_wellFoundedGT B hC

end AlgebraicIdentities

end OrthomodularPoset

end PaperLib

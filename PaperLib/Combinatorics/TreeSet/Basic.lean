module

public import Mathlib.Data.ZMod.Basic

/-!
# Cut Algebra, Tree Sets, and the Dicks–Dunwoody Vertex Space

This module develops the foundational algebra of $\mathbb{Z}/2\mathbb{Z}$-valued cuts on an
arbitrary vertex type $V$, the nesting and crossing relations on cuts (including the six-case
dichotomy for non-constant nested cuts and Dunwoody's opposite-corner crossing-number reduction),
abstract tree sets in the sense of Dicks and Dunwoody, the associated vertex space $V(E)$ of
almost-principal nesting-respecting orientations, equivariance under bijections and group actions,
and domain-authentic positive and negative witnesses.

## Main declarations

- **Cut algebra and set correspondence**: `TreeSet.zmod_two_eq_zero_or_one`, `TreeSet.cutCompl`,
  `TreeSet.cutSupport`, `TreeSet.cutOfSet`, `TreeSet.cutEquivSet`, `TreeSet.IsConstantCut`,
  `TreeSet.isConstantCut_iff_forall_eq`.
- **Cut order, nesting, crossing, and almost equality**: `TreeSet.CutLe`, `TreeSet.CutLt`,
  `TreeSet.IsNested`, `TreeSet.Crosses`, `TreeSet.not_isNested_iff_crosses`,
  `TreeSet.not_crosses_iff_isNested`, `TreeSet.exists_unique_six_cases_of_isNested`,
  `TreeSet.not_crosses_inter_of_not_cross`, `TreeSet.crosses_of_crosses_inter_of_isNested`,
  `TreeSet.ncard_crosses_opposite_corners_lt`, `TreeSet.AlmostEq`,
  `TreeSet.almostEq_equivalence`, `TreeSet.almostEqSetoid`.
- **Tree sets, vertex space, and equivariance**: `TreeSet.IsTreeSet`, `TreeSet.IsUndirected`,
  `TreeSet.IsUndirectedTreeSet`, `TreeSet.IsOriented`, `TreeSet.symmClosure`,
  `TreeSet.IsTreeSet.symmClosure`, `TreeSet.principal`, `TreeSet.RespectsNesting`,
  `TreeSet.respectsNesting_iff_of_isUndirected`, `TreeSet.Vertex`, `TreeSet.principalVertex`,
  `TreeSet.mapCut`, `TreeSet.mapCutEquiv`, `TreeSet.IsTreeSet.image_mapCut`, `TreeSet.mapVertex`,
  `TreeSet.mapVertexEquiv`, `TreeSet.smulCut`, `TreeSet.IsTreeSet.image_smulCut`,
  `TreeSet.smulVertex`.
- **Domain-authentic witnesses**: `TreeSet.intRayCut`, `TreeSet.intRayTreeSet`,
  `TreeSet.isUndirectedTreeSet_intRayTreeSet`, `TreeSet.principalVertex_intRayTreeSet_injective`,
  `TreeSet.isUndirectedTreeSet_empty_fin3`, `TreeSet.fin4Cut01`, `TreeSet.fin4Cut12`,
  `TreeSet.crosses_fin4Cut01_fin4Cut12`, `TreeSet.optionNatRayCut`, `TreeSet.optionNatInfSepSet`,
  `TreeSet.not_isTreeSet_optionNatInfSepSet`.
-/

@[expose] public section

namespace TreeSet

/-! ### 1. Cut Algebra on `V → ZMod 2` -/

section CutAlgebra
variable {V : Type*}

/-- Every element of `ZMod 2` is equal to `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  match x with | 0 => exact Or.inl rfl | 1 => exact Or.inr rfl

private lemma zmod_two_eq_zero_iff_ne_one {x : ZMod 2} : x = 0 ↔ x ≠ 1 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> decide

private lemma zmod_two_mul_eq_one_iff {x y : ZMod 2} : x * y = 1 ↔ x = 1 ∧ y = 1 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;> decide

private lemma zmod_two_add_eq_one_iff {x y : ZMod 2} : x + y = 1 ↔ x ≠ y := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;> decide

/-- Pointwise complement `1 - a` of a cut `a : V → ZMod 2`. -/
def cutCompl (a : V → ZMod 2) : V → ZMod 2 := fun v ↦ 1 - a v

/-- Definitional unfolding of `TreeSet.cutCompl`. -/
lemma cutCompl_def (a : V → ZMod 2) : cutCompl a = fun v ↦ 1 - a v := rfl
@[simp, grind =] lemma cutCompl_apply (a : V → ZMod 2) (v : V) : cutCompl a v = 1 - a v := rfl

/-- Complementing a cut twice recovers the original cut. -/
@[simp, grind =] theorem cutCompl_cutCompl (a : V → ZMod 2) : cutCompl (cutCompl a) = a := by
  ext v; rcases zmod_two_eq_zero_or_one (a v) with h | h <;> simp [h]

/-- `TreeSet.cutCompl` is an involution on `V → ZMod 2`. -/
lemma cutCompl_involutive : Function.Involutive (cutCompl (V := V)) := cutCompl_cutCompl

/-- `TreeSet.cutCompl` is injective on `V → ZMod 2`. -/
theorem cutCompl_injective : Function.Injective (cutCompl (V := V)) :=
  cutCompl_involutive.injective

@[simp, grind =] lemma cutCompl_inj {a b : V → ZMod 2} : cutCompl a = cutCompl b ↔ a = b :=
  cutCompl_injective.eq_iff

/-- `cutCompl a = b` holds if and only if `a = cutCompl b`. -/
theorem cutCompl_eq_iff {a b : V → ZMod 2} : cutCompl a = b ↔ a = cutCompl b :=
  ⟨fun h ↦ by rw [← h, cutCompl_cutCompl], fun h ↦ by rw [h, cutCompl_cutCompl]⟩

@[simp, grind =] lemma cutCompl_zero : cutCompl (0 : V → ZMod 2) = 1 := by ext v; simp
@[simp, grind =] lemma cutCompl_one : cutCompl (1 : V → ZMod 2) = 0 := by ext v; simp
@[simp, grind =] lemma cutCompl_eq_zero_iff {a : V → ZMod 2} : cutCompl a = 0 ↔ a = 1 := by
  rw [cutCompl_eq_iff, cutCompl_zero]
@[simp, grind =] lemma cutCompl_eq_one_iff {a : V → ZMod 2} : cutCompl a = 1 ↔ a = 0 := by
  rw [cutCompl_eq_iff, cutCompl_one]

/-- On a nonempty vertex type, no cut equals its own complement. -/
lemma cutCompl_ne_self [Nonempty V] (a : V → ZMod 2) : cutCompl a ≠ a := by
  obtain ⟨v⟩ := ‹Nonempty V›
  intro h
  have hv := congr_fun h v
  rw [cutCompl_apply] at hv
  rcases zmod_two_eq_zero_or_one (a v) with hav | hav <;> rw [hav] at hv <;>
    exact absurd hv (by decide)

/-- The pointwise product of any cut with its complement is `0`. -/
@[simp, grind =] theorem mul_cutCompl_self (a : V → ZMod 2) : a * cutCompl a = 0 := by
  ext v; rcases zmod_two_eq_zero_or_one (a v) with h | h <;> simp [h]

@[simp, grind =] lemma cutCompl_mul_self (a : V → ZMod 2) : cutCompl a * a = 0 := by
  rw [mul_comm, mul_cutCompl_self]

/-- Every cut `a : V → ZMod 2` is idempotent under pointwise multiplication. -/
lemma cut_mul_self (a : V → ZMod 2) : a * a = a := by
  ext v; rcases zmod_two_eq_zero_or_one (a v) with h | h <;> simp [h]

/-- The support `{v : V | a v = 1}` of a cut `a : V → ZMod 2`. -/
def cutSupport (a : V → ZMod 2) : Set V := {v | a v = 1}

/-- Definitional unfolding of `TreeSet.cutSupport`. -/
lemma cutSupport_def (a : V → ZMod 2) : cutSupport a = {v | a v = 1} := rfl
@[simp, grind =]
lemma mem_cutSupport_iff {a : V → ZMod 2} {v : V} : v ∈ cutSupport a ↔ a v = 1 := Iff.rfl
lemma notMem_cutSupport_iff {a : V → ZMod 2} {v : V} : v ∉ cutSupport a ↔ a v = 0 := by
  rw [mem_cutSupport_iff, zmod_two_eq_zero_iff_ne_one]

/-- Characteristic cut `V → ZMod 2` of a subset `A : Set V`, taking value `1` on `A` and `0` on
`Aᶜ`. -/
noncomputable def cutOfSet (A : Set V) : V → ZMod 2 :=
  fun v ↦ @ite _ (v ∈ A) (Classical.propDecidable (v ∈ A)) 1 0

/-- Definitional unfolding of `TreeSet.cutOfSet`. -/
lemma cutOfSet_def (A : Set V) :
    cutOfSet A = fun v ↦ @ite _ (v ∈ A) (Classical.propDecidable (v ∈ A)) 1 0 := rfl

@[simp, grind =]
lemma cutOfSet_apply_of_mem {A : Set V} {v : V} (hv : v ∈ A) : cutOfSet A v = 1 := by
  simp [cutOfSet_def, hv]
@[simp, grind =]
lemma cutOfSet_apply_of_notMem {A : Set V} {v : V} (hv : v ∉ A) : cutOfSet A v = 0 := by
  simp [cutOfSet_def, hv]
@[simp, grind =]
lemma cutOfSet_apply_eq_one_iff {A : Set V} {v : V} : cutOfSet A v = 1 ↔ v ∈ A := by
  by_cases hv : v ∈ A <;> simp [hv]
@[simp, grind =]
lemma cutOfSet_apply_eq_zero_iff {A : Set V} {v : V} : cutOfSet A v = 0 ↔ v ∉ A := by
  by_cases hv : v ∈ A <;> simp [hv]
@[simp, grind =] lemma cutSupport_cutOfSet (A : Set V) : cutSupport (cutOfSet A) = A := by
  ext v; simp
@[simp, grind =] lemma cutOfSet_cutSupport (a : V → ZMod 2) : cutOfSet (cutSupport a) = a := by
  ext v; rcases zmod_two_eq_zero_or_one (a v) with h | h <;> simp [h]

/-- Equivalence `(V → ZMod 2) ≃ Set V` identifying cuts with their `1`-supports. -/
noncomputable def cutEquivSet : (V → ZMod 2) ≃ Set V where
  toFun := cutSupport
  invFun := cutOfSet
  left_inv := cutOfSet_cutSupport
  right_inv := cutSupport_cutOfSet

/-- Definitional unfolding of `TreeSet.cutEquivSet`. -/
lemma cutEquivSet_def :
    (cutEquivSet (V := V)) = ⟨cutSupport, cutOfSet, cutOfSet_cutSupport, cutSupport_cutOfSet⟩ :=
  rfl
@[simp, grind =] lemma cutEquivSet_apply (a : V → ZMod 2) : cutEquivSet a = cutSupport a := rfl
@[simp, grind =]
lemma cutEquivSet_symm_apply (A : Set V) : cutEquivSet.symm A = cutOfSet A := rfl

/-- `TreeSet.cutSupport` is injective on `V → ZMod 2`. -/
lemma cutSupport_injective : Function.Injective (cutSupport (V := V)) := cutEquivSet.injective
@[simp, grind =] lemma cutSupport_inj {a b : V → ZMod 2} : cutSupport a = cutSupport b ↔ a = b :=
  cutSupport_injective.eq_iff
@[simp, grind =] lemma cutOfSet_inj {A B : Set V} : cutOfSet A = cutOfSet B ↔ A = B :=
  cutEquivSet.symm.injective.eq_iff

@[simp, grind =]
lemma cutSupport_cutCompl (a : V → ZMod 2) : cutSupport (cutCompl a) = (cutSupport a)ᶜ := by
  ext v; rcases zmod_two_eq_zero_or_one (a v) with h | h <;> simp [h]
@[simp, grind =]
lemma cutSupport_mul (a b : V → ZMod 2) : cutSupport (a * b) = cutSupport a ∩ cutSupport b := by
  ext v
  rcases zmod_two_eq_zero_or_one (a v) with ha | ha <;>
    rcases zmod_two_eq_zero_or_one (b v) with hb | hb <;> simp [ha, hb]
@[simp, grind =] lemma cutSupport_zero : cutSupport (0 : V → ZMod 2) = ∅ := by ext v; simp
@[simp, grind =] lemma cutSupport_one : cutSupport (1 : V → ZMod 2) = Set.univ := by ext v; simp
@[simp, grind =]
lemma cutSupport_add (a b : V → ZMod 2) :
    cutSupport (a + b) = symmDiff (cutSupport a) (cutSupport b) := by
  ext v
  simp only [mem_cutSupport_iff, Pi.add_apply, zmod_two_add_eq_one_iff, Set.mem_symmDiff]
  rcases zmod_two_eq_zero_or_one (a v) with ha | ha <;>
    rcases zmod_two_eq_zero_or_one (b v) with hb | hb <;> simp [ha, hb]

@[simp, grind =] lemma cutOfSet_empty : cutOfSet (∅ : Set V) = 0 := by
  rw [← cutSupport_inj, cutSupport_cutOfSet, cutSupport_zero]
@[simp, grind =] lemma cutOfSet_univ : cutOfSet (Set.univ : Set V) = 1 := by
  rw [← cutSupport_inj, cutSupport_cutOfSet, cutSupport_one]
@[simp, grind =] lemma cutOfSet_compl (A : Set V) : cutOfSet Aᶜ = cutCompl (cutOfSet A) := by
  rw [← cutSupport_inj, cutSupport_cutCompl, cutSupport_cutOfSet, cutSupport_cutOfSet]
@[simp, grind =]
lemma cutOfSet_inter (A B : Set V) : cutOfSet (A ∩ B) = cutOfSet A * cutOfSet B := by
  rw [← cutSupport_inj, cutSupport_mul, cutSupport_cutOfSet, cutSupport_cutOfSet,
    cutSupport_cutOfSet]
@[simp, grind =] lemma cutOfSet_eq_zero_iff {A : Set V} : cutOfSet A = 0 ↔ A = ∅ := by
  rw [← cutOfSet_empty, cutOfSet_inj]
@[simp, grind =] lemma cutOfSet_eq_one_iff {A : Set V} : cutOfSet A = 1 ↔ A = Set.univ := by
  rw [← cutOfSet_univ, cutOfSet_inj]
@[simp, grind =] lemma cutSupport_eq_empty_iff {a : V → ZMod 2} : cutSupport a = ∅ ↔ a = 0 := by
  rw [← cutSupport_zero, cutSupport_inj]
@[simp, grind =]
lemma cutSupport_eq_univ_iff {a : V → ZMod 2} : cutSupport a = Set.univ ↔ a = 1 := by
  rw [← cutSupport_one, cutSupport_inj]
@[simp, grind =]
lemma cutSupport_nonempty_iff {a : V → ZMod 2} : (cutSupport a).Nonempty ↔ a ≠ 0 := by
  rw [Set.nonempty_iff_ne_empty, Ne, cutSupport_eq_empty_iff]

/-- A cut `a : V → ZMod 2` is constant if it is identically `0` or identically `1`. -/
def IsConstantCut (a : V → ZMod 2) : Prop := a = 0 ∨ a = 1

/-- Definitional unfolding of `TreeSet.IsConstantCut`. -/
lemma isConstantCut_def (a : V → ZMod 2) : IsConstantCut a = (a = 0 ∨ a = 1) := rfl
lemma isConstantCut_iff {a : V → ZMod 2} : IsConstantCut a ↔ a = 0 ∨ a = 1 := Iff.rfl
@[simp] lemma isConstantCut_zero : IsConstantCut (0 : V → ZMod 2) := Or.inl rfl
@[simp] lemma isConstantCut_one : IsConstantCut (1 : V → ZMod 2) := Or.inr rfl
@[simp, grind =] lemma isConstantCut_cutCompl_iff {a : V → ZMod 2} :
    IsConstantCut (cutCompl a) ↔ IsConstantCut a := by
  simp only [isConstantCut_iff, cutCompl_eq_zero_iff, cutCompl_eq_one_iff, or_comm]

/-- A cut `a : V → ZMod 2` is constant if and only if it takes the same value at all vertices. -/
theorem isConstantCut_iff_forall_eq {a : V → ZMod 2} :
    IsConstantCut a ↔ ∀ u v : V, a u = a v := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (rfl | rfl) u v <;> rfl
  · by_cases hV : Nonempty V
    · obtain ⟨u₀⟩ := hV
      rcases zmod_two_eq_zero_or_one (a u₀) with hu₀ | hu₀
      · exact Or.inl (funext fun v ↦ (h v u₀).trans hu₀)
      · exact Or.inr (funext fun v ↦ (h v u₀).trans hu₀)
    · rw [not_nonempty_iff] at hV
      exact Or.inl (funext fun v ↦ hV.elim v)

lemma not_isConstantCut_iff {a : V → ZMod 2} : ¬ IsConstantCut a ↔ a ≠ 0 ∧ a ≠ 1 := by
  rw [isConstantCut_iff, not_or]
lemma not_isConstantCut_iff_exists_ne {a : V → ZMod 2} :
    ¬ IsConstantCut a ↔ ∃ u v : V, a u ≠ a v := by
  rw [isConstantCut_iff_forall_eq]; push Not; rfl

end CutAlgebra

/-! ### 2. Cut Order, Corners, Nesting, Crossing, and Almost Equality -/

section CutOrderAndCrossing
variable {V : Type*}

/-- Cut inclusion order `a ≤ b` on `V → ZMod 2`, defined algebraically by `a * cutCompl b = 0`
(equivalently `cutSupport a ⊆ cutSupport b`). -/
def CutLe (a b : V → ZMod 2) : Prop := a * cutCompl b = 0

/-- Definitional unfolding of `TreeSet.CutLe`. -/
lemma cutLe_def (a b : V → ZMod 2) : CutLe a b = (a * cutCompl b = 0) := rfl
lemma cutLe_iff {a b : V → ZMod 2} : CutLe a b ↔ a * cutCompl b = 0 := Iff.rfl

/-- Strict cut inclusion `a < b` on `V → ZMod 2`. -/
def CutLt (a b : V → ZMod 2) : Prop := CutLe a b ∧ a ≠ b

/-- Definitional unfolding of `TreeSet.CutLt`. -/
lemma cutLt_def (a b : V → ZMod 2) : CutLt a b = (CutLe a b ∧ a ≠ b) := rfl
lemma cutLt_iff {a b : V → ZMod 2} : CutLt a b ↔ CutLe a b ∧ a ≠ b := Iff.rfl

/-- Pointwise characterization of `TreeSet.CutLe`. -/
lemma cutLe_iff_forall {a b : V → ZMod 2} : CutLe a b ↔ ∀ v : V, a v = 1 → b v = 1 := by
  refine ⟨fun h v hav ↦ ?_, fun h ↦ funext fun v ↦ ?_⟩
  · have hv : a v * (1 - b v) = 0 := congr_fun h v
    rw [hav, one_mul] at hv
    rcases zmod_two_eq_zero_or_one (b v) with hbv | hbv
    · rw [hbv] at hv; exact absurd hv (by decide)
    · exact hbv
  · change a v * (1 - b v) = 0
    rcases zmod_two_eq_zero_or_one (a v) with hav | hav
    · simp [hav]
    · simp [hav, h v hav]

/-- `CutLe a b` holds if and only if `cutSupport a ⊆ cutSupport b`. -/
theorem cutLe_iff_cutSupport_subset {a b : V → ZMod 2} :
    CutLe a b ↔ cutSupport a ⊆ cutSupport b := cutLe_iff_forall

/-- `CutLt a b` holds if and only if `cutSupport a ⊂ cutSupport b`. -/
theorem cutLt_iff_cutSupport_ssubset {a b : V → ZMod 2} :
    CutLt a b ↔ cutSupport a ⊂ cutSupport b := by
  rw [cutLt_iff, Set.ssubset_iff_subset_ne, cutLe_iff_cutSupport_subset, ne_eq, ne_eq,
    cutSupport_inj]

/-- Reflexivity of `TreeSet.CutLe`. -/
@[refl] theorem CutLe.refl (a : V → ZMod 2) : CutLe a a := mul_cutCompl_self a
@[simp] lemma cutLe_self (a : V → ZMod 2) : CutLe a a := CutLe.refl a

/-- Transitivity of `TreeSet.CutLe`. -/
theorem CutLe.trans {a b c : V → ZMod 2} (hab : CutLe a b) (hbc : CutLe b c) : CutLe a c :=
  cutLe_iff_cutSupport_subset.mpr
    ((cutLe_iff_cutSupport_subset.mp hab).trans (cutLe_iff_cutSupport_subset.mp hbc))

/-- Antisymmetry of `TreeSet.CutLe`. -/
theorem CutLe.antisymm {a b : V → ZMod 2} (hab : CutLe a b) (hba : CutLe b a) : a = b :=
  cutSupport_injective
    (Set.Subset.antisymm (cutLe_iff_cutSupport_subset.mp hab)
      (cutLe_iff_cutSupport_subset.mp hba))

/-- Order-reversing compatibility of `TreeSet.CutLe` with `TreeSet.cutCompl`. -/
theorem CutLe.cutCompl {a b : V → ZMod 2} (h : CutLe a b) : CutLe (cutCompl b) (cutCompl a) := by
  rw [cutLe_iff, cutCompl_cutCompl, mul_comm]; exact h

@[simp, grind =] lemma cutLe_cutCompl_cutCompl {a b : V → ZMod 2} :
    CutLe (cutCompl a) (cutCompl b) ↔ CutLe b a :=
  ⟨fun h ↦ by simpa only [cutCompl_cutCompl] using h.cutCompl, CutLe.cutCompl⟩
lemma cutLe_cutCompl_right_iff {a b : V → ZMod 2} : CutLe a (cutCompl b) ↔ a * b = 0 := by
  rw [cutLe_iff, cutCompl_cutCompl]
lemma cutLe_cutCompl_left_iff {a b : V → ZMod 2} :
    CutLe (cutCompl a) b ↔ cutCompl a * cutCompl b = 0 := Iff.rfl

@[simp] lemma zero_cutLe (a : V → ZMod 2) : CutLe 0 a := by rw [cutLe_iff]; ext v; simp
@[simp] lemma cutLe_one (a : V → ZMod 2) : CutLe a 1 := by rw [cutLe_iff]; ext v; simp
@[simp, grind =] lemma cutLe_zero_iff {a : V → ZMod 2} : CutLe a 0 ↔ a = 0 := by
  rw [cutLe_iff, cutCompl_zero, mul_one]
@[simp, grind =] lemma one_cutLe_iff {a : V → ZMod 2} : CutLe 1 a ↔ a = 1 := by
  rw [cutLe_iff, one_mul, cutCompl_eq_zero_iff]
lemma cutLe_mul_left (a b : V → ZMod 2) : CutLe (a * b) a := by
  rw [cutLe_iff]; ext v; rcases zmod_two_eq_zero_or_one (a v) with h | h <;> simp [h]
lemma cutLe_mul_right (a b : V → ZMod 2) : CutLe (a * b) b := by
  rw [cutLe_iff]; ext v; rcases zmod_two_eq_zero_or_one (b v) with h | h <;> simp [h]

lemma CutLt.cutLe {a b : V → ZMod 2} (h : CutLt a b) : CutLe a b := h.1
lemma CutLt.ne {a b : V → ZMod 2} (h : CutLt a b) : a ≠ b := h.2
lemma CutLt.irrefl (a : V → ZMod 2) : ¬ CutLt a a := fun h ↦ h.2 rfl
@[simp] lemma not_cutLt_self (a : V → ZMod 2) : ¬ CutLt a a := CutLt.irrefl a
lemma CutLt.asymm {a b : V → ZMod 2} (h : CutLt a b) : ¬ CutLt b a :=
  fun h' ↦ h.2 (h.1.antisymm h'.1)
lemma CutLt.trans {a b c : V → ZMod 2} (hab : CutLt a b) (hbc : CutLt b c) : CutLt a c :=
  ⟨hab.1.trans hbc.1, fun hac ↦ hab.asymm (hac ▸ hbc)⟩
lemma CutLt.cutCompl {a b : V → ZMod 2} (h : CutLt a b) : CutLt (cutCompl b) (cutCompl a) :=
  ⟨h.1.cutCompl, fun hc ↦ h.2 (cutCompl_injective hc.symm)⟩
@[simp, grind =] lemma cutLt_cutCompl_cutCompl {a b : V → ZMod 2} :
    CutLt (cutCompl a) (cutCompl b) ↔ CutLt b a :=
  ⟨fun h ↦ by simpa only [cutCompl_cutCompl] using h.cutCompl, CutLt.cutCompl⟩

/-- Two cuts `a, b : V → ZMod 2` are nested if at least one of the four inclusion relations
`a ≤ cutCompl b`, `b ≤ a`, `a ≤ b`, or `cutCompl a ≤ b` holds (equivalently, at least one of the
four corners `a * b`, `cutCompl a * b`, `a * cutCompl b`, `cutCompl a * cutCompl b` vanishes). -/
def IsNested (a b : V → ZMod 2) : Prop :=
  CutLe a (cutCompl b) ∨ CutLe b a ∨ CutLe a b ∨ CutLe (cutCompl a) b

/-- Definitional unfolding of `TreeSet.IsNested`. -/
lemma isNested_def (a b : V → ZMod 2) :
    IsNested a b = (CutLe a (cutCompl b) ∨ CutLe b a ∨ CutLe a b ∨ CutLe (cutCompl a) b) := rfl
lemma isNested_iff {a b : V → ZMod 2} :
    IsNested a b ↔ CutLe a (cutCompl b) ∨ CutLe b a ∨ CutLe a b ∨ CutLe (cutCompl a) b := Iff.rfl

/-- Two cuts `a, b : V → ZMod 2` cross if all four corners `a * b`, `cutCompl a * b`,
`a * cutCompl b`, and `cutCompl a * cutCompl b` are nonzero. -/
def Crosses (a b : V → ZMod 2) : Prop :=
  a * b ≠ 0 ∧ cutCompl a * b ≠ 0 ∧ a * cutCompl b ≠ 0 ∧ cutCompl a * cutCompl b ≠ 0

/-- Definitional unfolding of `TreeSet.Crosses`. -/
lemma crosses_def (a b : V → ZMod 2) :
    Crosses a b =
      (a * b ≠ 0 ∧ cutCompl a * b ≠ 0 ∧ a * cutCompl b ≠ 0 ∧ cutCompl a * cutCompl b ≠ 0) := rfl
lemma crosses_iff {a b : V → ZMod 2} :
    Crosses a b ↔
      a * b ≠ 0 ∧ cutCompl a * b ≠ 0 ∧ a * cutCompl b ≠ 0 ∧ cutCompl a * cutCompl b ≠ 0 := Iff.rfl

/-- Corner-vanishing characterization of `TreeSet.IsNested`. -/
lemma isNested_iff_corner_eq_zero {a b : V → ZMod 2} :
    IsNested a b ↔
      a * b = 0 ∨ cutCompl a * b = 0 ∨ a * cutCompl b = 0 ∨ cutCompl a * cutCompl b = 0 := by
  simp only [isNested_iff, cutLe_iff, cutCompl_cutCompl, mul_comm b (cutCompl a)]

/-- Two cuts fail to be nested if and only if they cross. -/
theorem not_isNested_iff_crosses {a b : V → ZMod 2} : ¬ IsNested a b ↔ Crosses a b := by
  rw [isNested_iff_corner_eq_zero, crosses_iff]; push Not; rfl

/-- Two cuts fail to cross if and only if they are nested. -/
theorem not_crosses_iff_isNested {a b : V → ZMod 2} : ¬ Crosses a b ↔ IsNested a b := by
  rw [← not_isNested_iff_crosses, Classical.not_not]

/-- Symmetry of `TreeSet.IsNested`. -/
@[symm] theorem IsNested.symm {a b : V → ZMod 2} (h : IsNested a b) : IsNested b a := by
  rw [isNested_iff_corner_eq_zero] at h ⊢
  rcases h with h | h | h | h
  · exact Or.inl (by rw [mul_comm, h])
  · exact Or.inr (Or.inr (Or.inl (by rw [mul_comm, h])))
  · exact Or.inr (Or.inl (by rw [mul_comm, h]))
  · exact Or.inr (Or.inr (Or.inr (by rw [mul_comm, h])))

lemma isNested_comm {a b : V → ZMod 2} : IsNested a b ↔ IsNested b a :=
  ⟨IsNested.symm, IsNested.symm⟩

/-- Symmetry of `TreeSet.Crosses`. -/
@[symm] theorem Crosses.symm {a b : V → ZMod 2} (h : Crosses a b) : Crosses b a := by
  rw [← not_isNested_iff_crosses] at h ⊢; exact fun h' ↦ h h'.symm

lemma crosses_comm {a b : V → ZMod 2} : Crosses a b ↔ Crosses b a := ⟨Crosses.symm, Crosses.symm⟩

@[simp, grind =]
lemma isNested_cutCompl_left {a b : V → ZMod 2} : IsNested (cutCompl a) b ↔ IsNested a b := by
  simp only [isNested_iff_corner_eq_zero, cutCompl_cutCompl]; tauto
@[simp, grind =]
lemma isNested_cutCompl_right {a b : V → ZMod 2} : IsNested a (cutCompl b) ↔ IsNested a b := by
  rw [isNested_comm, isNested_cutCompl_left, isNested_comm]
@[simp, grind =]
lemma crosses_cutCompl_left {a b : V → ZMod 2} : Crosses (cutCompl a) b ↔ Crosses a b := by
  rw [← not_isNested_iff_crosses, isNested_cutCompl_left, not_isNested_iff_crosses]
@[simp, grind =]
lemma crosses_cutCompl_right {a b : V → ZMod 2} : Crosses a (cutCompl b) ↔ Crosses a b := by
  rw [← not_isNested_iff_crosses, isNested_cutCompl_right, not_isNested_iff_crosses]

@[simp] lemma isNested_self (a : V → ZMod 2) : IsNested a a := Or.inr (Or.inl (CutLe.refl a))
lemma isNested_cutCompl_self (a : V → ZMod 2) : IsNested (cutCompl a) a := by
  rw [isNested_cutCompl_left]; exact isNested_self a
lemma isNested_self_cutCompl (a : V → ZMod 2) : IsNested a (cutCompl a) := by
  rw [isNested_cutCompl_right]; exact isNested_self a
@[simp] lemma not_crosses_self (a : V → ZMod 2) : ¬ Crosses a a :=
  not_crosses_iff_isNested.mpr (isNested_self a)
lemma not_crosses_cutCompl_self (a : V → ZMod 2) : ¬ Crosses (cutCompl a) a := by
  rw [crosses_cutCompl_left]; exact not_crosses_self a
lemma not_crosses_self_cutCompl (a : V → ZMod 2) : ¬ Crosses a (cutCompl a) := by
  rw [crosses_cutCompl_right]; exact not_crosses_self a

@[simp] lemma isNested_zero_left (b : V → ZMod 2) : IsNested 0 b :=
  Or.inr (Or.inr (Or.inl (zero_cutLe b)))
@[simp] lemma isNested_zero_right (a : V → ZMod 2) : IsNested a 0 := (isNested_zero_left a).symm
@[simp] lemma isNested_one_left (b : V → ZMod 2) : IsNested 1 b := Or.inr (Or.inl (cutLe_one b))
@[simp] lemma isNested_one_right (a : V → ZMod 2) : IsNested a 1 := (isNested_one_left a).symm
@[simp] lemma not_crosses_zero_left (b : V → ZMod 2) : ¬ Crosses 0 b :=
  not_crosses_iff_isNested.mpr (isNested_zero_left b)
@[simp] lemma not_crosses_zero_right (a : V → ZMod 2) : ¬ Crosses a 0 :=
  not_crosses_iff_isNested.mpr (isNested_zero_right a)
@[simp] lemma not_crosses_one_left (b : V → ZMod 2) : ¬ Crosses 1 b :=
  not_crosses_iff_isNested.mpr (isNested_one_left b)
@[simp] lemma not_crosses_one_right (a : V → ZMod 2) : ¬ Crosses a 1 :=
  not_crosses_iff_isNested.mpr (isNested_one_right a)

lemma Crosses.not_isConstantCut_left {a b : V → ZMod 2} (h : Crosses a b) : ¬ IsConstantCut a := by
  rintro (rfl | rfl)
  · exact not_crosses_zero_left b h
  · exact not_crosses_one_left b h
lemma Crosses.not_isConstantCut_right {a b : V → ZMod 2} (h : Crosses a b) : ¬ IsConstantCut b :=
  h.symm.not_isConstantCut_left
lemma not_crosses_mul_left_self (a b : V → ZMod 2) : ¬ Crosses (a * b) a :=
  not_crosses_iff_isNested.mpr (Or.inr (Or.inr (Or.inl (cutLe_mul_left a b))))
lemma not_crosses_mul_right_self (a b : V → ZMod 2) : ¬ Crosses (a * b) b :=
  not_crosses_iff_isNested.mpr (Or.inr (Or.inr (Or.inl (cutLe_mul_right a b))))

private lemma not_cutLe_cutCompl_self {a : V → ZMod 2} (ha : ¬ IsConstantCut a) :
    ¬ CutLe a (cutCompl a) := by
  rw [cutLe_cutCompl_right_iff, cut_mul_self]; exact (not_isConstantCut_iff.mp ha).1

private lemma not_cutCompl_cutLe_self {a : V → ZMod 2} (ha : ¬ IsConstantCut a) :
    ¬ CutLe (cutCompl a) a := by
  have hc : ¬ IsConstantCut (cutCompl a) := isConstantCut_cutCompl_iff.not.mpr ha
  simpa only [cutCompl_cutCompl] using not_cutLe_cutCompl_self hc

/-- Any two nested cuts satisfy at least one of the six order or equality relations `a = b`,
`a = cutCompl b`, `CutLt a b`, `CutLt b a`, `CutLt (cutCompl a) b`, or `CutLt a (cutCompl b)`. -/
theorem IsNested.six_cases {a b : V → ZMod 2} (h : IsNested a b) :
    a = b ∨ a = cutCompl b ∨ CutLt a b ∨ CutLt b a ∨ CutLt (cutCompl a) b ∨
      CutLt a (cutCompl b) := by
  rcases h with h | h | h | h
  · by_cases heq : a = cutCompl b
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, heq⟩))))
  · by_cases heq : b = a
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, heq⟩)))
  · by_cases heq : a = b
    · exact Or.inl heq
    · exact Or.inr (Or.inr (Or.inl ⟨h, heq⟩))
  · by_cases heq : cutCompl a = b
    · exact Or.inr (Or.inl (cutCompl_eq_iff.mp heq))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, heq⟩))))

/-- **Six-case dichotomy for non-constant nested cuts**: if `a` and `b` are non-constant nested
cuts on `V`, then exactly one of the six cases `a = b`, `a = cutCompl b`, `CutLt a b`,
`CutLt b a`, `CutLt (cutCompl a) b`, or `CutLt a (cutCompl b)` holds. -/
theorem exists_unique_six_cases_of_isNested {a b : V → ZMod 2}
    (ha : ¬ IsConstantCut a) (hb : ¬ IsConstantCut b) (h : IsNested a b) :
    ∃! i : Fin 6, match i with
      | 0 => a = b
      | 1 => a = cutCompl b
      | 2 => CutLt a b
      | 3 => CutLt b a
      | 4 => CutLt (cutCompl a) b
      | 5 => CutLt a (cutCompl b) := by
  have hV : Nonempty V := by
    obtain ⟨u, _, _⟩ := not_isConstantCut_iff_exists_ne.mp ha; exact ⟨u⟩
  have hex : ∃ i : Fin 6, match i with
      | 0 => a = b | 1 => a = cutCompl b | 2 => CutLt a b
      | 3 => CutLt b a | 4 => CutLt (cutCompl a) b | 5 => CutLt a (cutCompl b) := by
    rcases h.six_cases with h0 | h1 | h2 | h3 | h4 | h5
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  have huniq : ∀ (x y : Fin 6),
      (match x with
        | 0 => a = b | 1 => a = cutCompl b | 2 => CutLt a b
        | 3 => CutLt b a | 4 => CutLt (cutCompl a) b | 5 => CutLt a (cutCompl b)) →
      (match y with
        | 0 => a = b | 1 => a = cutCompl b | 2 => CutLt a b
        | 3 => CutLt b a | 4 => CutLt (cutCompl a) b | 5 => CutLt a (cutCompl b)) →
      x.val < y.val → False := by
    intro x y hx hy hlt
    fin_cases x <;> fin_cases y <;> simp at hlt
    · exact cutCompl_ne_self b (hy.symm.trans hx)
    · exact hy.ne hx
    · exact hy.ne hx.symm
    · exact not_cutCompl_cutLe_self ha (hx ▸ hy.cutLe)
    · exact not_cutLe_cutCompl_self ha (hx ▸ hy.cutLe)
    · exact not_cutCompl_cutLe_self hb (hx ▸ hy.cutLe)
    · exact not_cutLe_cutCompl_self hb (hx ▸ hy.cutLe)
    · exact hy.ne (cutCompl_eq_iff.mpr hx)
    · exact hy.ne hx
    · exact hx.asymm hy
    · have hc : CutLe (cutCompl b) a := by simpa only [cutCompl_cutCompl] using hy.cutLe.cutCompl
      exact not_cutCompl_cutLe_self hb (hc.trans hx.cutLe)
    · exact not_cutLe_cutCompl_self ha (hy.cutLe.trans hx.cutLe.cutCompl)
    · exact not_cutCompl_cutLe_self ha (hy.cutLe.trans hx.cutLe)
    · exact not_cutLe_cutCompl_self hb (hx.cutLe.trans hy.cutLe)
    · have hc : CutLt b (cutCompl a) := by simpa only [cutCompl_cutCompl] using hy.cutCompl
      exact hx.asymm hc
  rcases lt_trichotomy j.val i.val with hji | hji | hij
  · exact False.elim (huniq j i hj hi hji)
  · exact Fin.ext hji
  · exact False.elim (huniq i j hi hj hij)

private lemma exists_one_of_ne_zero {a : V → ZMod 2} (ha : a ≠ 0) : ∃ v : V, a v = 1 :=
  cutSupport_nonempty_iff.mpr ha

private lemma mul_ne_zero_of_point {a b : V → ZMod 2} (v : V) (ha : a v = 1) (hb : b v = 1) :
    a * b ≠ 0 :=
  cutSupport_nonempty_iff.mp ⟨v, by simp [ha, hb]⟩

private lemma second_zero_of_mul_compl_one {a b : V → ZMod 2} {v : V}
    (hab : cutCompl (a * b) v = 1) (ha : a v = 1) : cutCompl b v = 1 := by
  rw [cutCompl_apply, Pi.mul_apply, ha, one_mul] at hab; exact hab

/-- If `a` and `b` cross, the corner `a * b` crosses `c`, and `a` is nested with `c`, then `b`
crosses `c`. -/
theorem crosses_of_crosses_inter_of_isNested {a b c : V → ZMod 2}
    (hab : Crosses a b) (hc : Crosses (a * b) c) (hac : IsNested a c) :
    Crosses b c := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  obtain ⟨v1, hv1⟩ := exists_one_of_ne_zero h1
  obtain ⟨v3, hv3⟩ := exists_one_of_ne_zero h3
  simp only [Pi.mul_apply, zmod_two_mul_eq_one_iff] at hv1 hv3
  have hac1 : a * c ≠ 0 := mul_ne_zero_of_point v1 hv1.1.1 hv1.2
  have hbc1 : b * c ≠ 0 := mul_ne_zero_of_point v1 hv1.1.2 hv1.2
  have hac3 : a * cutCompl c ≠ 0 := mul_ne_zero_of_point v3 hv3.1.1 hv3.2
  have hbc3 : b * cutCompl c ≠ 0 := mul_ne_zero_of_point v3 hv3.1.2 hv3.2
  obtain ⟨w, hw⟩ := exists_one_of_ne_zero hab.2.2.2
  simp only [Pi.mul_apply, zmod_two_mul_eq_one_iff] at hw
  rcases isNested_iff_corner_eq_zero.mp hac with h0 | h0 | h0 | h0
  · exact False.elim (hac1 h0)
  · obtain ⟨v2, hv2⟩ := exists_one_of_ne_zero h2
    simp only [Pi.mul_apply, zmod_two_mul_eq_one_iff] at hv2
    have h0v : cutCompl a v2 = 0 := by
      simpa only [Pi.mul_apply, Pi.zero_apply, hv2.2, mul_one] using congr_fun h0 v2
    have hav2 : a v2 = 1 := by
      simpa only [cutCompl_apply, sub_sub_cancel, sub_zero] using
        congr_arg (fun x : ZMod 2 ↦ 1 - x) h0v
    have h0w : cutCompl c w = 1 := by
      have hcw : c w = 0 := by
        simpa only [Pi.mul_apply, Pi.zero_apply, hw.1, one_mul] using congr_fun h0 w
      simp [hcw]
    exact ⟨hbc1, mul_ne_zero_of_point v2 (second_zero_of_mul_compl_one hv2.1 hav2) hv2.2,
      hbc3, mul_ne_zero_of_point w hw.2 h0w⟩
  · exact False.elim (hac3 h0)
  · obtain ⟨v4, hv4⟩ := exists_one_of_ne_zero h4
    simp only [Pi.mul_apply, zmod_two_mul_eq_one_iff] at hv4
    have h0v : cutCompl a v4 = 0 := by
      simpa only [Pi.mul_apply, Pi.zero_apply, hv4.2, mul_one] using congr_fun h0 v4
    have hav4 : a v4 = 1 := by
      simpa only [cutCompl_apply, sub_sub_cancel, sub_zero] using
        congr_arg (fun x : ZMod 2 ↦ 1 - x) h0v
    have hcw : c w = 1 := by
      have hccw : cutCompl c w = 0 := by
        simpa only [Pi.mul_apply, Pi.zero_apply, hw.1, one_mul] using congr_fun h0 w
      simpa only [cutCompl_apply, sub_sub_cancel, sub_zero] using
        congr_arg (fun x : ZMod 2 ↦ 1 - x) hccw
    exact ⟨hbc1, mul_ne_zero_of_point w hw.2 hcw, hbc3,
      mul_ne_zero_of_point v4 (second_zero_of_mul_compl_one hv4.1 hav4) hv4.2⟩

/-- **Corner nesting**: if `a` and `b` cross and `c` crosses neither `a` nor `b`, then `c` does not
cross the corner `a * b`. -/
theorem not_crosses_inter_of_not_cross {a b c : V → ZMod 2}
    (hab : Crosses a b) (hac : ¬ Crosses a c) (hbc : ¬ Crosses b c) :
    ¬ Crosses (a * b) c :=
  fun hc ↦ hbc (crosses_of_crosses_inter_of_isNested hab hc (not_crosses_iff_isNested.mp hac))

/-- If both opposite corners `a * b` and `cutCompl a * cutCompl b` cross `c`, then both `a` and `b`
cross `c`. -/
lemma crosses_and_crosses_of_crosses_opposite_corners {a b c : V → ZMod 2}
    (h₁ : Crosses (a * b) c) (h₂ : Crosses (cutCompl a * cutCompl b) c) :
    Crosses a c ∧ Crosses b c := by
  obtain ⟨v1, hv1⟩ := exists_one_of_ne_zero h₁.1
  obtain ⟨v3, hv3⟩ := exists_one_of_ne_zero h₁.2.2.1
  obtain ⟨w1, hw1⟩ := exists_one_of_ne_zero h₂.1
  obtain ⟨w3, hw3⟩ := exists_one_of_ne_zero h₂.2.2.1
  simp only [Pi.mul_apply, zmod_two_mul_eq_one_iff] at hv1 hv3 hw1 hw3
  exact ⟨⟨mul_ne_zero_of_point v1 hv1.1.1 hv1.2, mul_ne_zero_of_point w1 hw1.1.1 hw1.2,
      mul_ne_zero_of_point v3 hv3.1.1 hv3.2, mul_ne_zero_of_point w3 hw3.1.1 hw3.2⟩,
    ⟨mul_ne_zero_of_point v1 hv1.1.2 hv1.2, mul_ne_zero_of_point w1 hw1.1.2 hw1.2,
      mul_ne_zero_of_point v3 hv3.1.2 hv3.2, mul_ne_zero_of_point w3 hw3.1.2 hw3.2⟩⟩

/-- A set of cuts `E` is undirected if it is closed under `TreeSet.cutCompl`. -/
def IsUndirected (E : Set (V → ZMod 2)) : Prop := ∀ a ∈ E, cutCompl a ∈ E

/-- Definitional unfolding of `TreeSet.IsUndirected`. -/
lemma isUndirected_def (E : Set (V → ZMod 2)) :
    IsUndirected E = (∀ a ∈ E, cutCompl a ∈ E) := rfl
lemma isUndirected_iff {E : Set (V → ZMod 2)} :
    IsUndirected E ↔ ∀ a ∈ E, cutCompl a ∈ E := Iff.rfl
lemma IsUndirected.cutCompl_mem {E : Set (V → ZMod 2)} (hE : IsUndirected E)
    {a : V → ZMod 2} (ha : a ∈ E) : cutCompl a ∈ E := hE a ha
lemma IsUndirected.cutCompl_mem_iff {E : Set (V → ZMod 2)} (hE : IsUndirected E)
    {a : V → ZMod 2} : cutCompl a ∈ E ↔ a ∈ E :=
  ⟨fun h ↦ by simpa only [cutCompl_cutCompl] using hE (cutCompl a) h, fun h ↦ hE a h⟩
@[simp] lemma isUndirected_empty : IsUndirected (∅ : Set (V → ZMod 2)) := fun _ h ↦ h.elim

/-- **Opposite-corner crossing drop**: for a complement-closed cut family `E` and crossing cuts
`a, b ∈ E` with finite crossing sets in `E`, replacing `a` and `b` by the opposite corners `a * b`
and `cutCompl a * cutCompl b` decreases the total crossing count in `E` by at least `4`. -/
theorem ncard_crosses_opposite_corners_lt {E : Set (V → ZMod 2)}
    (hE : IsUndirected E) {a b : V → ZMod 2} (ha : a ∈ E) (hb : b ∈ E) (hab : Crosses a b)
    (hfa : {c ∈ E | Crosses a c}.Finite) (hfb : {c ∈ E | Crosses b c}.Finite) :
    {c ∈ E | Crosses (a * b) c}.ncard +
      {c ∈ E | Crosses (cutCompl a * cutCompl b) c}.ncard + 4 ≤
      {c ∈ E | Crosses a c}.ncard + {c ∈ E | Crosses b c}.ncard := by
  set X₁ : Set (V → ZMod 2) := {c ∈ E | Crosses (a * b) c}
  set X₂ : Set (V → ZMod 2) := {c ∈ E | Crosses (cutCompl a * cutCompl b) c}
  set Yₐ : Set (V → ZMod 2) := {c ∈ E | Crosses a c}
  set Yb : Set (V → ZMod 2) := {c ∈ E | Crosses b c}
  let F : Set (V → ZMod 2) := {a, cutCompl a, b, cutCompl b}
  have hV : Nonempty V := by obtain ⟨v, _⟩ := exists_one_of_ne_zero hab.1; exact ⟨v⟩
  have hX₁_sub : X₁ ⊆ Yₐ ∪ Yb := by
    rintro c ⟨hcE, hc⟩
    by_contra hnot
    exact not_crosses_inter_of_not_cross hab
      (fun hca ↦ hnot (Or.inl ⟨hcE, hca⟩)) (fun hcb ↦ hnot (Or.inr ⟨hcE, hcb⟩)) hc
  have hcab : Crosses (cutCompl a) (cutCompl b) := by
    rwa [crosses_cutCompl_left, crosses_cutCompl_right]
  have hX₂_sub : X₂ ⊆ Yₐ ∪ Yb := by
    rintro c ⟨hcE, hc⟩
    by_contra hnot
    have hna : ¬ Crosses (cutCompl a) c := by
      rw [crosses_cutCompl_left]; exact fun hca ↦ hnot (Or.inl ⟨hcE, hca⟩)
    have hnb : ¬ Crosses (cutCompl b) c := by
      rw [crosses_cutCompl_left]; exact fun hcb ↦ hnot (Or.inr ⟨hcE, hcb⟩)
    exact not_crosses_inter_of_not_cross hcab hna hnb hc
  have hinter_sub : X₁ ∩ X₂ ⊆ Yₐ ∩ Yb := by
    rintro c ⟨⟨hcE, hc₁⟩, ⟨_, hc₂⟩⟩
    obtain ⟨hca, hcb⟩ := crosses_and_crosses_of_crosses_opposite_corners hc₁ hc₂
    exact ⟨⟨hcE, hca⟩, ⟨hcE, hcb⟩⟩
  have hF_sub : F ⊆ Yₐ ∪ Yb := by
    intro c hcF
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hcF
    rcases hcF with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨ha, hab.symm⟩
    · exact Or.inr ⟨hE.cutCompl_mem ha, crosses_cutCompl_right.mpr hab.symm⟩
    · exact Or.inl ⟨hb, hab⟩
    · exact Or.inl ⟨hE.cutCompl_mem hb, crosses_cutCompl_right.mpr hab⟩
  have hDisj : Disjoint (X₁ ∪ X₂) F := by
    rw [Set.disjoint_left]
    intro c hcX hcF
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hcF
    rcases hcX with ⟨_, hc⟩ | ⟨_, hc⟩ <;> rcases hcF with hEq | hEq | hEq | hEq <;> rw [hEq] at hc
    · exact not_crosses_mul_left_self a b hc
    · exact not_crosses_mul_left_self a b (crosses_cutCompl_right.mp hc)
    · exact not_crosses_mul_right_self a b hc
    · exact not_crosses_mul_right_self a b (crosses_cutCompl_right.mp hc)
    · exact not_crosses_mul_left_self (cutCompl a) (cutCompl b) (crosses_cutCompl_right.mpr hc)
    · exact not_crosses_mul_left_self (cutCompl a) (cutCompl b) hc
    · exact not_crosses_mul_right_self (cutCompl a) (cutCompl b) (crosses_cutCompl_right.mpr hc)
    · exact not_crosses_mul_right_self (cutCompl a) (cutCompl b) hc
  have ha_ne_ca : a ≠ cutCompl a := (cutCompl_ne_self a).symm
  have ha_ne_b : a ≠ b := fun h ↦ not_crosses_self a (h ▸ hab)
  have ha_ne_cb : a ≠ cutCompl b := fun h ↦ not_crosses_cutCompl_self b (h ▸ hab)
  have hca_ne_b : cutCompl a ≠ b := fun h ↦ not_crosses_self_cutCompl a (h ▸ hab)
  have hca_ne_cb : cutCompl a ≠ cutCompl b := fun h ↦ ha_ne_b (cutCompl_injective h)
  have hb_ne_cb : b ≠ cutCompl b := (cutCompl_ne_self b).symm
  have hF_fin : F.Finite := by simp [F]
  have hF_card : F.ncard = 4 := by
    have h1 : a ∉ ({cutCompl a, b, cutCompl b} : Set (V → ZMod 2)) := by
      simp [ha_ne_ca, ha_ne_b, ha_ne_cb]
    have h2 : cutCompl a ∉ ({b, cutCompl b} : Set (V → ZMod 2)) := by simp [hca_ne_b, hca_ne_cb]
    have h3 : b ∉ ({cutCompl b} : Set (V → ZMod 2)) := by simp [hb_ne_cb]
    rw [show F = insert a (insert (cutCompl a) (insert b {cutCompl b})) from rfl,
      Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
      Set.ncard_insert_of_notMem h3, Set.ncard_singleton]
  have hY_fin : (Yₐ ∪ Yb).Finite := hfa.union hfb
  have hX₁_fin : X₁.Finite := hY_fin.subset hX₁_sub
  have hX₂_fin : X₂.Finite := hY_fin.subset hX₂_sub
  have hXU_fin : (X₁ ∪ X₂).Finite := hX₁_fin.union hX₂_fin
  have h_union_le : (X₁ ∪ X₂).ncard + 4 ≤ (Yₐ ∪ Yb).ncard := by
    rw [← hF_card, ← Set.ncard_union_eq hDisj hXU_fin hF_fin]
    exact Set.ncard_le_ncard (Set.union_subset (Set.union_subset hX₁_sub hX₂_sub) hF_sub) hY_fin
  have h_inter_le : (X₁ ∩ X₂).ncard ≤ (Yₐ ∩ Yb).ncard :=
    Set.ncard_le_ncard hinter_sub (hfa.subset Set.inter_subset_left)
  have hX_mod := Set.ncard_union_add_ncard_inter X₁ X₂ hX₁_fin hX₂_fin
  have hY_mod := Set.ncard_union_add_ncard_inter Yₐ Yb hfa hfb
  omega

end CutOrderAndCrossing

section AlmostEq
variable {E : Type*}

/-- Two orientations `u, v : E → ZMod 2` are almost equal if they differ on only finitely many
elements of `E`. -/
def AlmostEq (u v : E → ZMod 2) : Prop := {e : E | u e ≠ v e}.Finite

/-- Definitional unfolding of `TreeSet.AlmostEq`. -/
lemma almostEq_def (u v : E → ZMod 2) : AlmostEq u v = {e : E | u e ≠ v e}.Finite := rfl
lemma almostEq_iff {u v : E → ZMod 2} : AlmostEq u v ↔ {e : E | u e ≠ v e}.Finite := Iff.rfl
@[refl] lemma AlmostEq.refl (u : E → ZMod 2) : AlmostEq u u := by simp [AlmostEq]
@[simp] lemma almostEq_self (u : E → ZMod 2) : AlmostEq u u := AlmostEq.refl u
@[symm] lemma AlmostEq.symm {u v : E → ZMod 2} (h : AlmostEq u v) : AlmostEq v u := by
  simpa only [AlmostEq, ne_comm] using h
lemma almostEq_comm {u v : E → ZMod 2} : AlmostEq u v ↔ AlmostEq v u :=
  ⟨AlmostEq.symm, AlmostEq.symm⟩

@[trans]
lemma AlmostEq.trans {u v w : E → ZMod 2} (huv : AlmostEq u v) (hvw : AlmostEq v w) :
    AlmostEq u w := by
  refine (huv.union hvw).subset (fun e he ↦ ?_)
  by_cases hev : u e = v e
  · exact Or.inr (fun hvw' ↦ he (hev.trans hvw'))
  · exact Or.inl hev

/-- `TreeSet.AlmostEq` is an equivalence relation on `E → ZMod 2`. -/
theorem almostEq_equivalence : Equivalence (@AlmostEq E) :=
  ⟨AlmostEq.refl, AlmostEq.symm, AlmostEq.trans⟩

/-- The setoid on `E → ZMod 2` induced by `TreeSet.AlmostEq`. -/
def almostEqSetoid (E : Type*) : Setoid (E → ZMod 2) where
  r := AlmostEq
  iseqv := almostEq_equivalence

/-- Definitional unfolding of `TreeSet.almostEqSetoid`. -/
lemma almostEqSetoid_def (E : Type*) : almostEqSetoid E = ⟨AlmostEq, almostEq_equivalence⟩ := rfl
@[simp, grind =]
lemma almostEqSetoid_r {u v : E → ZMod 2} : (almostEqSetoid E).r u v ↔ AlmostEq u v := Iff.rfl
@[simp] lemma almostEq_of_finite [Finite E] (u v : E → ZMod 2) : AlmostEq u v := Set.toFinite _

end AlmostEq

/-! ### 3. Tree Sets, Vertex Space `V(E)`, and Equivariance -/

section TreeSetsAndVertices
variable {V : Type*}

/-- A set of cuts `E : Set (V → ZMod 2)` is a Dicks–Dunwoody tree set on `V` if every pair of cuts
in `E` is nested, no cut in `E` is constant, and any two vertices of `V` are separated by only
finitely many cuts in `E`. -/
def IsTreeSet (E : Set (V → ZMod 2)) : Prop :=
  (∀ a ∈ E, ∀ b ∈ E, IsNested a b) ∧
    (∀ a ∈ E, ¬ IsConstantCut a) ∧
    ∀ u v : V, {e : E | e.1 u ≠ e.1 v}.Finite

/-- Definitional unfolding of `TreeSet.IsTreeSet`. -/
lemma isTreeSet_def (E : Set (V → ZMod 2)) :
    IsTreeSet E =
      ((∀ a ∈ E, ∀ b ∈ E, IsNested a b) ∧
        (∀ a ∈ E, ¬ IsConstantCut a) ∧
        ∀ u v : V, {e : E | e.1 u ≠ e.1 v}.Finite) := rfl
lemma isTreeSet_iff {E : Set (V → ZMod 2)} :
    IsTreeSet E ↔
      (∀ a ∈ E, ∀ b ∈ E, IsNested a b) ∧
        (∀ a ∈ E, ¬ IsConstantCut a) ∧
        ∀ u v : V, {e : E | e.1 u ≠ e.1 v}.Finite := Iff.rfl

lemma IsTreeSet.isNested {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    {a b : V → ZMod 2} (ha : a ∈ E) (hb : b ∈ E) : IsNested a b := hE.1 a ha b hb
lemma IsTreeSet.not_crosses {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    {a b : V → ZMod 2} (ha : a ∈ E) (hb : b ∈ E) : ¬ Crosses a b :=
  not_crosses_iff_isNested.mpr (hE.isNested ha hb)
lemma IsTreeSet.not_isConstantCut {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    {a : V → ZMod 2} (ha : a ∈ E) : ¬ IsConstantCut a := hE.2.1 a ha
lemma IsTreeSet.finite_sep {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (u v : V) :
    {e : E | e.1 u ≠ e.1 v}.Finite := hE.2.2 u v

/-- Any subset of a tree set is a tree set. -/
theorem IsTreeSet.subset {E F : Set (V → ZMod 2)} (hE : IsTreeSet E) (hFE : F ⊆ E) :
    IsTreeSet F := by
  refine ⟨fun a ha b hb ↦ hE.isNested (hFE ha) (hFE hb),
    fun a ha ↦ hE.not_isConstantCut (hFE ha), fun u v ↦ ?_⟩
  let ι : F → E := fun e ↦ ⟨e.1, hFE e.2⟩
  have hι : Function.Injective ι := fun e₁ e₂ h ↦
    Subtype.ext (congr_arg Subtype.val h : (ι e₁).1 = (ι e₂).1)
  exact (hE.finite_sep u v).preimage hι.injOn

@[simp] lemma isTreeSet_empty : IsTreeSet (∅ : Set (V → ZMod 2)) :=
  ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ _ ↦ Set.toFinite _⟩

/-- An undirected tree set on `V` is a tree set closed under `TreeSet.cutCompl`. -/
def IsUndirectedTreeSet (E : Set (V → ZMod 2)) : Prop := IsTreeSet E ∧ IsUndirected E

/-- Definitional unfolding of `TreeSet.IsUndirectedTreeSet`. -/
lemma isUndirectedTreeSet_def (E : Set (V → ZMod 2)) :
    IsUndirectedTreeSet E = (IsTreeSet E ∧ IsUndirected E) := rfl
lemma isUndirectedTreeSet_iff {E : Set (V → ZMod 2)} :
    IsUndirectedTreeSet E ↔ IsTreeSet E ∧ IsUndirected E := Iff.rfl
lemma IsUndirectedTreeSet.isTreeSet {E : Set (V → ZMod 2)} (hE : IsUndirectedTreeSet E) :
    IsTreeSet E := hE.1
lemma IsUndirectedTreeSet.isUndirected {E : Set (V → ZMod 2)} (hE : IsUndirectedTreeSet E) :
    IsUndirected E := hE.2
@[simp] lemma isUndirectedTreeSet_empty : IsUndirectedTreeSet (∅ : Set (V → ZMod 2)) :=
  ⟨isTreeSet_empty, isUndirected_empty⟩

/-- A cut set `E` is oriented if it is disjoint from its image under `TreeSet.cutCompl`. -/
def IsOriented (E : Set (V → ZMod 2)) : Prop := Disjoint E (cutCompl '' E)

/-- Definitional unfolding of `TreeSet.IsOriented`. -/
lemma isOriented_def (E : Set (V → ZMod 2)) : IsOriented E = Disjoint E (cutCompl '' E) := rfl
lemma isOriented_iff {E : Set (V → ZMod 2)} : IsOriented E ↔ Disjoint E (cutCompl '' E) := Iff.rfl

/-- `IsOriented E` holds if and only if `cutCompl a ∉ E` for every `a ∈ E`. -/
theorem isOriented_iff_forall_cutCompl_notMem {E : Set (V → ZMod 2)} :
    IsOriented E ↔ ∀ a ∈ E, cutCompl a ∉ E := by
  rw [isOriented_iff, Set.disjoint_left]
  exact ⟨fun h a ha hca ↦ h hca ⟨a, ha, rfl⟩, fun h a ha ⟨b, hb, hba⟩ ↦ h b hb (hba ▸ ha)⟩

@[simp] lemma isOriented_empty : IsOriented (∅ : Set (V → ZMod 2)) := by simp [IsOriented]

/-- Symmetric (undirected) closure `E ∪ cutCompl '' E` of a set of cuts `E`. -/
def symmClosure (E : Set (V → ZMod 2)) : Set (V → ZMod 2) := E ∪ cutCompl '' E

/-- Definitional unfolding of `TreeSet.symmClosure`. -/
lemma symmClosure_def (E : Set (V → ZMod 2)) : symmClosure E = E ∪ cutCompl '' E := rfl
@[simp, grind =] lemma mem_symmClosure_iff {E : Set (V → ZMod 2)} {a : V → ZMod 2} :
    a ∈ symmClosure E ↔ a ∈ E ∨ cutCompl a ∈ E := by
  rw [symmClosure_def, Set.mem_union, Set.mem_image]
  refine or_congr_right ⟨?_, fun h ↦ ⟨cutCompl a, h, cutCompl_cutCompl a⟩⟩
  rintro ⟨b, hb, rfl⟩; rwa [cutCompl_cutCompl]

lemma subset_symmClosure (E : Set (V → ZMod 2)) : E ⊆ symmClosure E := Set.subset_union_left
@[simp] lemma isUndirected_symmClosure (E : Set (V → ZMod 2)) : IsUndirected (symmClosure E) := by
  intro a ha; rw [mem_symmClosure_iff, cutCompl_cutCompl]; exact (mem_symmClosure_iff.mp ha).symm
@[simp, grind =] lemma symmClosure_empty : symmClosure (∅ : Set (V → ZMod 2)) = ∅ := by ext a; simp
@[simp, grind =] lemma symmClosure_symmClosure (E : Set (V → ZMod 2)) :
    symmClosure (symmClosure E) = symmClosure E := by
  ext a; simp only [mem_symmClosure_iff, cutCompl_cutCompl]; tauto

/-- The symmetric closure of a tree set is again a tree set. -/
theorem IsTreeSet.symmClosure {E : Set (V → ZMod 2)} (hE : IsTreeSet E) :
    IsTreeSet (TreeSet.symmClosure E) := by
  refine ⟨?_, ?_, fun u v ↦ ?_⟩
  · intro a ha b hb
    rcases mem_symmClosure_iff.mp ha with haE | haE <;>
      rcases mem_symmClosure_iff.mp hb with hbE | hbE
    · exact hE.isNested haE hbE
    · rw [← isNested_cutCompl_right]; exact hE.isNested haE hbE
    · rw [← isNested_cutCompl_left]; exact hE.isNested haE hbE
    · rw [← isNested_cutCompl_left, ← isNested_cutCompl_right]; exact hE.isNested haE hbE
  · intro a ha
    rcases mem_symmClosure_iff.mp ha with haE | haE
    · exact hE.not_isConstantCut haE
    · exact isConstantCut_cutCompl_iff.not.mp (hE.not_isConstantCut haE)
  · have hS : {a ∈ E | a u ≠ a v}.Finite :=
      ((hE.finite_sep u v).image Subtype.val).subset (fun a ⟨haE, hauv⟩ ↦ ⟨⟨a, haE⟩, hauv, rfl⟩)
    have hT : {a ∈ TreeSet.symmClosure E | a u ≠ a v}.Finite := by
      refine (hS.union (hS.image cutCompl)).subset (fun a ⟨ha, hauv⟩ ↦ ?_)
      rcases mem_symmClosure_iff.mp ha with haE | haE
      · exact Or.inl ⟨haE, hauv⟩
      · refine Or.inr ⟨cutCompl a, ⟨haE, ?_⟩, cutCompl_cutCompl a⟩
        intro hc; apply hauv
        simpa only [cutCompl_apply, sub_sub_cancel] using congr_arg (fun x : ZMod 2 ↦ 1 - x) hc
    exact (hT.preimage Subtype.val_injective.injOn).subset (fun e he ↦ ⟨e.2, he⟩)

/-- The symmetric closure of any tree set is an undirected tree set. -/
theorem IsTreeSet.isUndirectedTreeSet_symmClosure {E : Set (V → ZMod 2)} (hE : IsTreeSet E) :
    IsUndirectedTreeSet (TreeSet.symmClosure E) :=
  ⟨hE.symmClosure, isUndirected_symmClosure E⟩

/-- Principal orientation `u ∣ E` induced on `E` by evaluating cuts at a base vertex `u : V`. -/
def principal (E : Set (V → ZMod 2)) (u : V) : E → ZMod 2 := fun e ↦ e.1 u

/-- Definitional unfolding of `TreeSet.principal`. -/
lemma principal_def (E : Set (V → ZMod 2)) (u : V) : principal E u = fun e ↦ e.1 u := rfl
@[simp, grind =]
lemma principal_apply (E : Set (V → ZMod 2)) (u : V) (e : E) : principal E u e = e.1 u := rfl
lemma IsTreeSet.almostEq_principal {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (u v : V) :
    AlmostEq (principal E u) (principal E v) := hE.finite_sep u v

/-- An orientation `v : E → ZMod 2` respects nesting on `E` if it never assigns `1` to two
disjoint cuts in `E` (`e.1 * f.1 = 0 → v e * v f = 0`) and flips values under `TreeSet.cutCompl`
whenever `cutCompl e.1 ∈ E`. -/
def RespectsNesting (E : Set (V → ZMod 2)) (v : E → ZMod 2) : Prop :=
  (∀ e f : E, e.1 * f.1 = 0 → v e * v f = 0) ∧
    ∀ (e : E) (he : cutCompl e.1 ∈ E), v ⟨cutCompl e.1, he⟩ = 1 - v e

/-- Definitional unfolding of `TreeSet.RespectsNesting`. -/
lemma respectsNesting_def (E : Set (V → ZMod 2)) (v : E → ZMod 2) :
    RespectsNesting E v =
      ((∀ e f : E, e.1 * f.1 = 0 → v e * v f = 0) ∧
        ∀ (e : E) (he : cutCompl e.1 ∈ E), v ⟨cutCompl e.1, he⟩ = 1 - v e) := rfl
lemma respectsNesting_iff {E : Set (V → ZMod 2)} {v : E → ZMod 2} :
    RespectsNesting E v ↔
      (∀ e f : E, e.1 * f.1 = 0 → v e * v f = 0) ∧
        ∀ (e : E) (he : cutCompl e.1 ∈ E), v ⟨cutCompl e.1, he⟩ = 1 - v e := Iff.rfl

/-- Every principal orientation `principal E u` respects nesting on `E`. -/
theorem respectsNesting_principal (E : Set (V → ZMod 2)) (u : V) :
    RespectsNesting E (principal E u) :=
  ⟨fun _ _ hef ↦ congr_fun hef u, fun _ _ ↦ rfl⟩

/-- On an undirected cut set `E`, `RespectsNesting E v` is equivalent to upward closure
(`CutLe e.1 f.1 → v e = 1 → v f = 1`) together with complementation
(`v ⟨cutCompl e.1, he⟩ = 1 - v e`). -/
theorem respectsNesting_iff_of_isUndirected {E : Set (V → ZMod 2)} (hE : IsUndirected E)
    {v : E → ZMod 2} :
    RespectsNesting E v ↔
      (∀ e f : E, CutLe e.1 f.1 → v e = 1 → v f = 1) ∧
        ∀ (e : E) (he : cutCompl e.1 ∈ E), v ⟨cutCompl e.1, he⟩ = 1 - v e := by
  refine and_congr_left (fun hcompl ↦ ⟨fun hdisj e f hle hve ↦ ?_, fun hup e f hef ↦ ?_⟩)
  · have hfc : cutCompl f.1 ∈ E := hE f.1 f.2
    have hmul : v e * v ⟨cutCompl f.1, hfc⟩ = 0 := hdisj e ⟨cutCompl f.1, hfc⟩ hle
    rw [hve, one_mul, hcompl f hfc] at hmul
    rcases zmod_two_eq_zero_or_one (v f) with hvf | hvf
    · rw [hvf] at hmul; exact absurd hmul (by decide)
    · exact hvf
  · rcases zmod_two_eq_zero_or_one (v e) with hve | hve
    · simp [hve]
    · have hfc : cutCompl f.1 ∈ E := hE f.1 f.2
      have hle : CutLe e.1 (cutCompl f.1) := cutLe_cutCompl_right_iff.mpr hef
      have hvfc : v ⟨cutCompl f.1, hfc⟩ = 1 := hup e ⟨cutCompl f.1, hfc⟩ hle hve
      rw [hcompl f hfc] at hvfc
      have hvf : v f = 0 := by
        rcases zmod_two_eq_zero_or_one (v f) with h0 | h1
        · exact h0
        · rw [h1] at hvfc; exact absurd hvfc (by decide)
      simp [hvf]

/-- A vertex in the Dicks–Dunwoody vertex space `Vertex E` of a cut set `E : Set (V → ZMod 2)`:
an orientation `E → ZMod 2` that respects nesting and is almost equal to every principal
orientation `principal E u`. -/
@[ext]
structure Vertex (E : Set (V → ZMod 2)) where
  /-- Underlying `ZMod 2`-valued orientation on `E`. -/
  toFun : E → ZMod 2
  /-- Compatibility of `toFun` with disjoint cuts and complementation. -/
  respectsNesting : RespectsNesting E toFun
  /-- Finite symmetric difference from `principal E u` for every `u : V`. -/
  almostEq : ∀ u : V, AlmostEq toFun (principal E u)

/-- Function-like coercion from `TreeSet.Vertex E` to `E → ZMod 2`. -/
instance instFunLikeVertex (E : Set (V → ZMod 2)) : FunLike (Vertex E) E (ZMod 2) where
  coe := Vertex.toFun
  coe_injective _ _ h := Vertex.ext h

@[simp, grind =]
lemma Vertex.toFun_eq_coe {E : Set (V → ZMod 2)} (x : Vertex E) : x.toFun = x := rfl
@[simp, grind =]
lemma Vertex.coe_mk {E : Set (V → ZMod 2)} (f : E → ZMod 2) (hr : RespectsNesting E f)
    (ha : ∀ u : V, AlmostEq f (principal E u)) : ⇑(Vertex.mk f hr ha) = f := rfl

/-- Any two vertices in `Vertex E` over a tree set `E` are almost equal (even when `V` is empty). -/
theorem IsTreeSet.almostEq_vertex {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (x y : Vertex E) :
    AlmostEq x y := by
  by_cases hV : Nonempty V
  · obtain ⟨u⟩ := hV
    exact (x.almostEq u).trans (y.almostEq u).symm
  · rw [not_nonempty_iff] at hV
    have hEmpty : IsEmpty E :=
      ⟨fun e ↦ hE.not_isConstantCut e.2 (Or.inl (funext fun v ↦ hV.elim v))⟩
    exact almostEq_of_finite x y

/-- The canonical unique vertex over the empty cut set `(∅ : Set (V → ZMod 2))`. -/
def emptyVertex : Vertex (∅ : Set (V → ZMod 2)) where
  toFun e := e.2.elim
  respectsNesting := ⟨fun e ↦ e.2.elim, fun e ↦ e.2.elim⟩
  almostEq _ := almostEq_of_finite _ _

/-- The vertex space `Vertex ∅` over the empty cut set has a unique element. -/
instance instUniqueVertexEmpty : Unique (Vertex (∅ : Set (V → ZMod 2))) where
  default := emptyVertex
  uniq x := by ext e; exact e.2.elim

/-- Principal vertex `principalVertex hE u : Vertex E` associated to `u : V` for a tree set `E`. -/
def principalVertex {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (u : V) : Vertex E where
  toFun := principal E u
  respectsNesting := respectsNesting_principal E u
  almostEq v := hE.almostEq_principal u v

/-- Definitional unfolding of `TreeSet.principalVertex`. -/
lemma principalVertex_def {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (u : V) :
    principalVertex hE u =
      ⟨principal E u, respectsNesting_principal E u, fun v ↦ hE.almostEq_principal u v⟩ := rfl
@[simp, grind =] lemma coe_principalVertex {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (u : V) :
    ⇑(principalVertex hE u) = principal E u := rfl
@[simp, grind =]
lemma principalVertex_apply {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (u : V) (e : E) :
    principalVertex hE u e = e.1 u := rfl

/-- Two base vertices induce distinct principal vertices in `Vertex E` if and only if some cut in
`E` separates them. -/
lemma principalVertex_ne_iff {E : Set (V → ZMod 2)} {hE : IsTreeSet E} {u v : V} :
    principalVertex hE u ≠ principalVertex hE v ↔ ∃ a ∈ E, a u ≠ a v := by
  refine ⟨fun hne ↦ ?_, fun ⟨a, ha, hauv⟩ heq ↦ hauv (DFunLike.congr_fun heq ⟨a, ha⟩)⟩
  by_contra h; push Not at h
  exact hne (Vertex.ext (funext fun e ↦ h e.1 e.2))

end TreeSetsAndVertices

section Equivariance
variable {V V' V'' : Type*}

/-- Pushforward `mapCut φ a : V' → ZMod 2` of a cut `a : V → ZMod 2` along an equivalence
`φ : V ≃ V'`, defined by `v' ↦ a (φ.symm v')`. -/
def mapCut (φ : V ≃ V') (a : V → ZMod 2) : V' → ZMod 2 := fun v' ↦ a (φ.symm v')

/-- Definitional unfolding of `TreeSet.mapCut`. -/
lemma mapCut_def (φ : V ≃ V') (a : V → ZMod 2) : mapCut φ a = fun v' ↦ a (φ.symm v') := rfl
@[simp, grind =]
lemma mapCut_apply (φ : V ≃ V') (a : V → ZMod 2) (v' : V') : mapCut φ a v' = a (φ.symm v') := rfl
@[grind =]
lemma mapCut_equiv_apply (φ : V ≃ V') (a : V → ZMod 2) (v : V) : mapCut φ a (φ v) = a v := by
  simp [mapCut]
@[simp, grind =] lemma mapCut_refl (a : V → ZMod 2) : mapCut (Equiv.refl V) a = a := rfl
lemma mapCut_trans (φ : V ≃ V') (ψ : V' ≃ V'') (a : V → ZMod 2) :
    mapCut (φ.trans ψ) a = mapCut ψ (mapCut φ a) := rfl
@[simp, grind =]
lemma mapCut_symm_mapCut (φ : V ≃ V') (a : V → ZMod 2) : mapCut φ.symm (mapCut φ a) = a := by
  ext v; simp

@[simp, grind =]
lemma mapCut_mapCut_symm (φ : V ≃ V') (b : V' → ZMod 2) : mapCut φ (mapCut φ.symm b) = b :=
  mapCut_symm_mapCut φ.symm b

/-- Equivalence `(V → ZMod 2) ≃ (V' → ZMod 2)` induced on cuts by `φ : V ≃ V'`. -/
def mapCutEquiv (φ : V ≃ V') : (V → ZMod 2) ≃ (V' → ZMod 2) where
  toFun := mapCut φ
  invFun := mapCut φ.symm
  left_inv := mapCut_symm_mapCut φ
  right_inv := mapCut_mapCut_symm φ

/-- Definitional unfolding of `TreeSet.mapCutEquiv`. -/
lemma mapCutEquiv_def (φ : V ≃ V') :
    mapCutEquiv φ =
      ⟨mapCut φ, mapCut φ.symm, mapCut_symm_mapCut φ, mapCut_symm_mapCut φ.symm⟩ := rfl
@[simp, grind =]
lemma mapCutEquiv_apply (φ : V ≃ V') (a : V → ZMod 2) : mapCutEquiv φ a = mapCut φ a := rfl
@[simp, grind =] lemma mapCutEquiv_symm_apply (φ : V ≃ V') (b : V' → ZMod 2) :
    (mapCutEquiv φ).symm b = mapCut φ.symm b := rfl
lemma mapCut_injective (φ : V ≃ V') : Function.Injective (mapCut φ) := (mapCutEquiv φ).injective
@[simp, grind =] lemma mapCut_inj {φ : V ≃ V'} {a b : V → ZMod 2} :
    mapCut φ a = mapCut φ b ↔ a = b := (mapCut_injective φ).eq_iff

@[simp, grind =] lemma mapCut_zero (φ : V ≃ V') : mapCut φ 0 = 0 := rfl
@[simp, grind =] lemma mapCut_one (φ : V ≃ V') : mapCut φ 1 = 1 := rfl
@[simp, grind =]
lemma mapCut_mul (φ : V ≃ V') (a b : V → ZMod 2) : mapCut φ (a * b) = mapCut φ a * mapCut φ b := rfl
@[simp, grind =]
lemma mapCut_add (φ : V ≃ V') (a b : V → ZMod 2) : mapCut φ (a + b) = mapCut φ a + mapCut φ b := rfl
@[simp, grind =] lemma mapCut_cutCompl (φ : V ≃ V') (a : V → ZMod 2) :
    mapCut φ (cutCompl a) = cutCompl (mapCut φ a) := rfl

@[simp, grind =] lemma cutSupport_mapCut (φ : V ≃ V') (a : V → ZMod 2) :
    cutSupport (mapCut φ a) = φ '' cutSupport a := by
  ext v'
  simp only [mem_cutSupport_iff, mapCut_apply, Set.mem_image]
  exact ⟨fun h ↦ ⟨φ.symm v', h, φ.apply_symm_apply v'⟩,
    fun ⟨v, hv, hv'⟩ ↦ by rwa [← hv', φ.symm_apply_apply]⟩

@[simp, grind =] lemma cutLe_mapCut_iff {φ : V ≃ V'} {a b : V → ZMod 2} :
    CutLe (mapCut φ a) (mapCut φ b) ↔ CutLe a b := by
  rw [cutLe_iff, cutLe_iff, ← mapCut_cutCompl, ← mapCut_mul, ← mapCut_zero φ, mapCut_inj]
@[simp, grind =] lemma isNested_mapCut_iff {φ : V ≃ V'} {a b : V → ZMod 2} :
    IsNested (mapCut φ a) (mapCut φ b) ↔ IsNested a b := by
  simp only [isNested_iff, ← mapCut_cutCompl, cutLe_mapCut_iff]
@[simp, grind =] lemma crosses_mapCut_iff {φ : V ≃ V'} {a b : V → ZMod 2} :
    Crosses (mapCut φ a) (mapCut φ b) ↔ Crosses a b := by
  rw [← not_isNested_iff_crosses, isNested_mapCut_iff, not_isNested_iff_crosses]
@[simp, grind =] lemma isConstantCut_mapCut_iff {φ : V ≃ V'} {a : V → ZMod 2} :
    IsConstantCut (mapCut φ a) ↔ IsConstantCut a := by
  simp only [isConstantCut_iff, ← mapCut_zero φ, ← mapCut_one φ, mapCut_inj]

lemma mem_of_mem_image_mapCut {φ : V ≃ V'} {E : Set (V → ZMod 2)} {b : V' → ZMod 2}
    (hb : b ∈ mapCut φ '' E) : mapCut φ.symm b ∈ E := by
  obtain ⟨a, ha, rfl⟩ := hb
  rwa [mapCut_symm_mapCut]

/-- Tree sets are preserved under pushforward along any equivalence `φ : V ≃ V'`. -/
theorem IsTreeSet.image_mapCut {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (φ : V ≃ V') :
    IsTreeSet (mapCut φ '' E) := by
  refine ⟨?_, ?_, fun u' v' ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact isNested_mapCut_iff.mpr (hE.isNested ha hb)
  · rintro _ ⟨a, ha, rfl⟩
    exact isConstantCut_mapCut_iff.not.mpr (hE.not_isConstantCut ha)
  · let f : (mapCut φ '' E) → E := fun e' ↦ ⟨mapCut φ.symm e'.1, mem_of_mem_image_mapCut e'.2⟩
    have hf : Function.Injective f := fun e₁ e₂ h ↦
      Subtype.ext (mapCut_injective φ.symm (congr_arg Subtype.val h))
    refine ((hE.finite_sep (φ.symm u') (φ.symm v')).preimage hf.injOn).subset ?_
    intro e' (he' : e'.1 u' ≠ e'.1 v')
    change (f e').1 (φ.symm u') ≠ (f e').1 (φ.symm v')
    simpa only [f, mapCut_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using he'

/-- Undirectedness is preserved under pushforward along `φ : V ≃ V'`. -/
lemma IsUndirected.image_mapCut {E : Set (V → ZMod 2)} (hE : IsUndirected E) (φ : V ≃ V') :
    IsUndirected (mapCut φ '' E) := by
  rintro _ ⟨a, ha, rfl⟩; exact ⟨cutCompl a, hE a ha, mapCut_cutCompl φ a⟩

/-- Undirected tree sets are preserved under pushforward along `φ : V ≃ V'`. -/
theorem IsUndirectedTreeSet.image_mapCut {E : Set (V → ZMod 2)} (hE : IsUndirectedTreeSet E)
    (φ : V ≃ V') : IsUndirectedTreeSet (mapCut φ '' E) :=
  ⟨hE.isTreeSet.image_mapCut φ, hE.isUndirected.image_mapCut φ⟩

/-- Pushforward of a vertex `x : Vertex E` along `φ : V ≃ V'` to `Vertex (mapCut φ '' E)`. -/
def mapVertex (φ : V ≃ V') {E : Set (V → ZMod 2)} (x : Vertex E) :
    Vertex (mapCut φ '' E) where
  toFun e' := x ⟨mapCut φ.symm e'.1, mem_of_mem_image_mapCut e'.2⟩
  respectsNesting := by
    refine ⟨fun e₁ e₂ h12 ↦ ?_, fun e' he' ↦ ?_⟩
    · apply x.respectsNesting.1
      change mapCut φ.symm e₁.1 * mapCut φ.symm e₂.1 = 0
      rw [← mapCut_mul, h12, mapCut_zero]
    · have hc : cutCompl (mapCut φ.symm e'.1) ∈ E := by
        simpa only [mapCut_cutCompl] using mem_of_mem_image_mapCut he'
      exact x.respectsNesting.2 ⟨mapCut φ.symm e'.1, mem_of_mem_image_mapCut e'.2⟩ hc
  almostEq u' := by
    let f : (mapCut φ '' E) → E := fun e' ↦ ⟨mapCut φ.symm e'.1, mem_of_mem_image_mapCut e'.2⟩
    have hf : Function.Injective f := fun e₁ e₂ h ↦
      Subtype.ext (mapCut_injective φ.symm (congr_arg Subtype.val h))
    refine ((x.almostEq (φ.symm u')).preimage hf.injOn).subset ?_
    intro e' (he' : x ⟨mapCut φ.symm e'.1, mem_of_mem_image_mapCut e'.2⟩ ≠ e'.1 u')
    change x.toFun (f e') ≠ (f e').1 (φ.symm u')
    simpa only [f, Vertex.toFun_eq_coe, mapCut_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply] using he'

/-- Equivalence `Vertex E ≃ Vertex (mapCut φ '' E)` induced on vertex spaces by `φ : V ≃ V'`. -/
def mapVertexEquiv (φ : V ≃ V') (E : Set (V → ZMod 2)) :
    Vertex E ≃ Vertex (mapCut φ '' E) where
  toFun := mapVertex φ
  invFun y :=
    { toFun := fun e ↦ y ⟨mapCut φ e.1, ⟨e.1, e.2, rfl⟩⟩
      respectsNesting := by
        refine ⟨fun e₁ e₂ h12 ↦ ?_, fun e he ↦ ?_⟩
        · apply y.respectsNesting.1 ⟨mapCut φ e₁.1, ⟨e₁.1, e₁.2, rfl⟩⟩
            ⟨mapCut φ e₂.1, ⟨e₂.1, e₂.2, rfl⟩⟩
          change mapCut φ e₁.1 * mapCut φ e₂.1 = 0
          rw [← mapCut_mul, h12, mapCut_zero]
        · have hc : cutCompl (mapCut φ e.1) ∈ mapCut φ '' E :=
            ⟨cutCompl e.1, he, mapCut_cutCompl φ e.1⟩
          exact y.respectsNesting.2 ⟨mapCut φ e.1, ⟨e.1, e.2, rfl⟩⟩ hc
      almostEq := fun u ↦ by
        let g : E → (mapCut φ '' E) := fun e ↦ ⟨mapCut φ e.1, ⟨e.1, e.2, rfl⟩⟩
        have hg : Function.Injective g := fun e₁ e₂ h ↦
          Subtype.ext (mapCut_injective φ (congr_arg Subtype.val h))
        refine ((y.almostEq (φ u)).preimage hg.injOn).subset ?_
        intro e (he : y ⟨mapCut φ e.1, ⟨e.1, e.2, rfl⟩⟩ ≠ e.1 u)
        change y.toFun (g e) ≠ (g e).1 (φ u)
        simpa only [g, Vertex.toFun_eq_coe, mapCut_equiv_apply] using he }
  left_inv x := by ext e; simp [mapVertex]
  right_inv y := by ext e'; simp [mapVertex]

@[simp, grind =]
lemma mapVertexEquiv_principalVertex (φ : V ≃ V') {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    (u : V) :
    mapVertexEquiv φ E (principalVertex hE u) =
      principalVertex (hE.image_mapCut φ) (φ u) := by
  ext e'; simp [mapVertexEquiv, mapVertex]

end Equivariance

section GroupAction
open scoped Pointwise
variable {Γ V : Type*} [Group Γ] [MulAction Γ V]

/-- Left group action of `γ : Γ` on a cut `a : V → ZMod 2`, defined via `MulAction.toPerm γ` by
`(smulCut γ a) v = a (γ⁻¹ • v)`. -/
def smulCut (γ : Γ) (a : V → ZMod 2) : V → ZMod 2 := mapCut (MulAction.toPerm γ) a

/-- Definitional unfolding of `TreeSet.smulCut`. -/
lemma smulCut_def (γ : Γ) (a : V → ZMod 2) : smulCut γ a = mapCut (MulAction.toPerm γ) a := rfl
@[simp, grind =]
lemma smulCut_apply (γ : Γ) (a : V → ZMod 2) (v : V) : smulCut γ a v = a (γ⁻¹ • v) := rfl
@[simp, grind =] lemma smulCut_one (a : V → ZMod 2) : smulCut (1 : Γ) a = a := by ext v; simp
lemma smulCut_mul (γ₁ γ₂ : Γ) (a : V → ZMod 2) :
    smulCut (γ₁ * γ₂) a = smulCut γ₁ (smulCut γ₂ a) := by ext v; simp [mul_smul]
@[simp, grind =] lemma smulCut_cutCompl (γ : Γ) (a : V → ZMod 2) :
    smulCut γ (cutCompl a) = cutCompl (smulCut γ a) := rfl

/-- Compatibility of `TreeSet.smulCut` with the pointwise set action on `TreeSet.cutSupport`. -/
@[simp, grind =] theorem cutSupport_smulCut (γ : Γ) (a : V → ZMod 2) :
    cutSupport (smulCut γ a) = γ • cutSupport a := by
  rw [smulCut_def, cutSupport_mapCut]; rfl

/-- Tree sets are preserved under `TreeSet.smulCut` for any group element `γ : Γ`. -/
theorem IsTreeSet.image_smulCut {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (γ : Γ) :
    IsTreeSet (smulCut γ '' E) :=
  hE.image_mapCut (MulAction.toPerm γ)

/-- Action of `γ : Γ` on `Vertex E` when `E` is invariant under `TreeSet.smulCut`. -/
def smulVertex {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E)
    (γ : Γ) (x : Vertex E) : Vertex E where
  toFun e := x ⟨smulCut γ⁻¹ e.1, hE_inv γ⁻¹ e.2⟩
  respectsNesting := by
    refine ⟨fun e₁ e₂ h12 ↦ ?_, fun e he ↦ ?_⟩
    · apply x.respectsNesting.1
      change smulCut γ⁻¹ e₁.1 * smulCut γ⁻¹ e₂.1 = 0
      rw [smulCut_def, smulCut_def, ← mapCut_mul, h12, mapCut_zero]
    · exact x.respectsNesting.2 ⟨smulCut γ⁻¹ e.1, hE_inv γ⁻¹ e.2⟩ (hE_inv γ⁻¹ he)
  almostEq u := by
    let f : E → E := fun e ↦ ⟨smulCut γ⁻¹ e.1, hE_inv γ⁻¹ e.2⟩
    have hf : Function.Injective f := fun e₁ e₂ h ↦
      Subtype.ext (mapCut_injective (MulAction.toPerm γ⁻¹) (congr_arg Subtype.val h))
    refine ((x.almostEq (γ⁻¹ • u)).preimage hf.injOn).subset ?_
    intro e (he : x ⟨smulCut γ⁻¹ e.1, hE_inv γ⁻¹ e.2⟩ ≠ e.1 u)
    change x.toFun (f e) ≠ (f e).1 (γ⁻¹ • u)
    simpa only [f, Vertex.toFun_eq_coe, smulCut_apply, inv_inv, smul_inv_smul] using he

@[simp, grind =] lemma smulVertex_apply {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E)
    (γ : Γ) (x : Vertex E) (e : E) :
    smulVertex hE_inv γ x e = x ⟨smulCut γ⁻¹ e.1, hE_inv γ⁻¹ e.2⟩ := rfl

@[simp, grind =] lemma smulVertex_one {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E) (x : Vertex E) :
    smulVertex hE_inv (1 : Γ) x = x := by ext e; simp

lemma smulVertex_mul {E : Set (V → ZMod 2)}
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E)
    (γ₁ γ₂ : Γ) (x : Vertex E) :
    smulVertex hE_inv (γ₁ * γ₂) x = smulVertex hE_inv γ₁ (smulVertex hE_inv γ₂ x) := by
  ext e; simp [mul_inv_rev, smulCut_mul]

/-- `TreeSet.principalVertex` is `Γ`-equivariant with respect to `TreeSet.smulVertex`. -/
@[simp, grind =] theorem smulVertex_principalVertex {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    (hE_inv : ∀ (γ : Γ) ⦃a : V → ZMod 2⦄, a ∈ E → smulCut γ a ∈ E) (γ : Γ) (u : V) :
    smulVertex hE_inv γ (principalVertex hE u) = principalVertex hE (γ • u) := by
  ext e; simp

end GroupAction

/-! ### 4. Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

/-- Positive integer ray cut `{x : ℤ | n ≤ x}` on `ℤ`. -/
def intRayCut (n : ℤ) : ℤ → ZMod 2 := fun x ↦ if n ≤ x then 1 else 0

/-- Definitional unfolding of `TreeSet.intRayCut`. -/
lemma intRayCut_def (n : ℤ) : intRayCut n = fun x ↦ if n ≤ x then 1 else 0 := rfl
@[simp, grind =] lemma cutSupport_intRayCut (n : ℤ) : cutSupport (intRayCut n) = Set.Ici n := by
  ext x; by_cases h : n ≤ x <;> simp [intRayCut, h]

private lemma intRayCut_ne_of_lt {m n : ℤ} (hlt : m < n) : intRayCut m ≠ intRayCut n := by
  intro h; have hm := congr_fun h m
  simp only [intRayCut, le_refl, ↓reduceIte, not_le.mpr hlt] at hm
  exact absurd hm (by decide)

lemma intRayCut_injective : Function.Injective intRayCut := fun m n h ↦ by
  by_contra hne
  exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ intRayCut_ne_of_lt hlt h)
    (fun hgt ↦ intRayCut_ne_of_lt hgt h.symm)

/-- Oriented tree-set property for the positive ray cuts `{intRayCut n | n : ℤ}` on `ℤ`. -/
theorem isTreeSet_range_intRayCut : IsTreeSet (Set.range intRayCut) := by
  refine ⟨?_, ?_, fun u v ↦ ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rcases le_total m n with hmn | hnm
    · refine Or.inr (Or.inl (cutLe_iff_cutSupport_subset.mpr ?_))
      rw [cutSupport_intRayCut, cutSupport_intRayCut]
      exact fun x hx ↦ le_trans hmn hx
    · refine Or.inr (Or.inr (Or.inl (cutLe_iff_cutSupport_subset.mpr ?_)))
      rw [cutSupport_intRayCut, cutSupport_intRayCut]
      exact fun x hx ↦ le_trans hnm hx
  · rintro _ ⟨n, rfl⟩
    rw [not_isConstantCut_iff_exists_ne]
    exact ⟨n, n - 1, by simp [intRayCut]⟩
  · let B : Set ℤ := (fun k : ℕ ↦ min u v + 1 + (k : ℤ)) ''
      (Finset.range (max u v - min u v).toNat : Set ℕ)
    have hB : B.Finite := (Finset.finite_toSet _).image _
    have hI : {n : ℤ | min u v < n ∧ n ≤ max u v}.Finite := by
      refine hB.subset (fun n ⟨h1, h2⟩ ↦ ?_)
      let k : ℕ := (n - (min u v + 1)).toNat
      have hk : (k : ℤ) = n - (min u v + 1) := Int.toNat_of_nonneg (by omega)
      have hmem : k ∈ (Finset.range (max u v - min u v).toNat : Set ℕ) := by
        simp only [Finset.mem_coe, Finset.mem_range]
        have hmax : ((max u v - min u v).toNat : ℤ) = max u v - min u v :=
          Int.toNat_of_nonneg (by omega)
        omega
      have heq : min u v + 1 + (k : ℤ) = n := by omega
      exact ⟨k, hmem, heq⟩
    have hImg : (intRayCut '' {n : ℤ | min u v < n ∧ n ≤ max u v}).Finite := hI.image intRayCut
    refine ((hImg.preimage Subtype.val_injective.injOn).subset ?_)
    rintro ⟨_, ⟨n, rfl⟩⟩ (hne : intRayCut n u ≠ intRayCut n v)
    refine ⟨n, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq]
    by_cases hnu : n ≤ u <;> by_cases hnv : n ≤ v
    · simp [intRayCut, hnu, hnv] at hne
    · exact ⟨lt_of_le_of_lt (min_le_right u v) (lt_of_not_ge hnv), le_trans hnu (le_max_left u v)⟩
    · exact ⟨lt_of_le_of_lt (min_le_left u v) (lt_of_not_ge hnu), le_trans hnv (le_max_right u v)⟩
    · simp [intRayCut, hnu, hnv] at hne

/-- The bi-infinite undirected tree set on `ℤ` generated by all integer half-line cuts. -/
def intRayTreeSet : Set (ℤ → ZMod 2) := symmClosure (Set.range intRayCut)

/-- Definitional unfolding of `TreeSet.intRayTreeSet`. -/
lemma intRayTreeSet_def : intRayTreeSet = symmClosure (Set.range intRayCut) := rfl

/-- `TreeSet.intRayTreeSet` is an undirected tree set on `ℤ`. -/
theorem isUndirectedTreeSet_intRayTreeSet : IsUndirectedTreeSet intRayTreeSet :=
  isTreeSet_range_intRayCut.isUndirectedTreeSet_symmClosure

/-- `TreeSet.intRayTreeSet` is a tree set on `ℤ`. -/
theorem isTreeSet_intRayTreeSet : IsTreeSet intRayTreeSet :=
  isUndirectedTreeSet_intRayTreeSet.isTreeSet

/-- Every integer embeds as a distinct vertex in `Vertex intRayTreeSet`. -/
theorem principalVertex_intRayTreeSet_injective :
    Function.Injective (principalVertex isTreeSet_intRayTreeSet) := by
  intro u v huv
  by_contra hne
  apply principalVertex_ne_iff.mpr _ huv
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨intRayCut v, subset_symmClosure _ ⟨v, rfl⟩, by simp [intRayCut, not_le.mpr hlt]⟩
  · exact ⟨intRayCut u, subset_symmClosure _ ⟨u, rfl⟩, by simp [intRayCut, not_le.mpr hgt]⟩

/-- Principal vertices `0` and `1` in `Vertex intRayTreeSet` are distinct. -/
theorem principalVertex_intRayTreeSet_zero_ne_one :
    principalVertex isTreeSet_intRayTreeSet 0 ≠ principalVertex isTreeSet_intRayTreeSet 1 :=
  fun h ↦ absurd (principalVertex_intRayTreeSet_injective h) (by decide)

/-- The vertex space `Vertex intRayTreeSet` has at least two distinct elements. -/
instance instNontrivialVertexIntRayTreeSet : Nontrivial (Vertex intRayTreeSet) :=
  ⟨principalVertex isTreeSet_intRayTreeSet 0, principalVertex isTreeSet_intRayTreeSet 1,
    principalVertex_intRayTreeSet_zero_ne_one⟩

/-- Positive degenerate witness: the empty cut set on `Fin 3` is an undirected tree set whose
vertex space `Vertex ∅` is inhabited by a unique vertex (`instUniqueVertexEmpty`). -/
theorem isUndirectedTreeSet_empty_fin3 : IsUndirectedTreeSet (∅ : Set (Fin 3 → ZMod 2)) :=
  isUndirectedTreeSet_empty

/-- Characteristic cut of `{0, 1}` on `Fin 4`. -/
def fin4Cut01 : Fin 4 → ZMod 2 := fun i ↦ if i = 0 ∨ i = 1 then 1 else 0

/-- Characteristic cut of `{1, 2}` on `Fin 4`. -/
def fin4Cut12 : Fin 4 → ZMod 2 := fun i ↦ if i = 1 ∨ i = 2 then 1 else 0

@[simp, grind =] lemma cutSupport_fin4Cut01 : cutSupport fin4Cut01 = ({0, 1} : Set (Fin 4)) := by
  ext i; fin_cases i <;> simp [fin4Cut01]
@[simp, grind =] lemma cutSupport_fin4Cut12 : cutSupport fin4Cut12 = ({1, 2} : Set (Fin 4)) := by
  ext i; fin_cases i <;> simp [fin4Cut12]

/-- Negative crossing witness on `Fin 4`: the cuts `{0, 1}` and `{1, 2}` cross. -/
theorem crosses_fin4Cut01_fin4Cut12 : Crosses fin4Cut01 fin4Cut12 :=
  ⟨mul_ne_zero_of_point 1 rfl rfl,
    mul_ne_zero_of_point 2 rfl rfl,
    mul_ne_zero_of_point 0 rfl rfl,
    mul_ne_zero_of_point 3 rfl rfl⟩

/-- The cuts `fin4Cut01` and `fin4Cut12` on `Fin 4` are not nested. -/
theorem not_isNested_fin4Cut01_fin4Cut12 : ¬ IsNested fin4Cut01 fin4Cut12 :=
  not_isNested_iff_crosses.mpr crosses_fin4Cut01_fin4Cut12

/-- The pair `{fin4Cut01, fin4Cut12}` on `Fin 4` is not a tree set because its two cuts cross. -/
theorem not_isTreeSet_fin4CrossingSet :
    ¬ IsTreeSet ({fin4Cut01, fin4Cut12} : Set (Fin 4 → ZMod 2)) :=
  fun hE ↦ not_isNested_fin4Cut01_fin4Cut12 (hE.isNested (Or.inl rfl) (Or.inr rfl))

/-- Ray cut `{some j | k ≤ j} ∪ {none}` on `Option ℕ`. -/
def optionNatRayCut (k : ℕ) : Option ℕ → ZMod 2
  | none => 1
  | some j => if k ≤ j then 1 else 0

@[simp, grind =] lemma optionNatRayCut_none (k : ℕ) : optionNatRayCut k none = 1 := rfl
@[simp, grind =] lemma optionNatRayCut_some (k j : ℕ) :
    optionNatRayCut k (some j) = if k ≤ j then 1 else 0 := rfl

/-- Support of `optionNatRayCut k` equals `{some j | k ≤ j} ∪ {none}`. -/
lemma cutSupport_optionNatRayCut (k : ℕ) :
    cutSupport (optionNatRayCut k) = (some '' Set.Ici k) ∪ {none} := by
  ext x; cases x with
  | none => simp
  | some j => by_cases h : k ≤ j <;> simp [h]

/-- Infinite family `{optionNatRayCut (k + 1) | k : ℕ}` on `Option ℕ` of pairwise nested,
non-constant cuts failing finite separation between `some 0` and `none`. -/
def optionNatInfSepSet : Set (Option ℕ → ZMod 2) :=
  Set.range (fun k : ℕ ↦ optionNatRayCut (k + 1))

private lemma cutLe_optionNatRayCut {m n : ℕ} (hmn : m ≤ n) :
    CutLe (optionNatRayCut n) (optionNatRayCut m) := by
  refine cutLe_iff_forall.mpr ?_
  rintro (_ | j) hj
  · rfl
  · by_cases hnj : n ≤ j
    · simp [le_trans hmn hnj]
    · simp [hnj] at hj

private lemma optionNatRayCut_ne_of_lt {m n : ℕ} (hlt : m < n) :
    optionNatRayCut m ≠ optionNatRayCut n := by
  intro h; have hm := congr_fun h (some m)
  simp only [optionNatRayCut_some, le_refl, not_le.mpr hlt, ↓reduceIte] at hm
  exact absurd hm (by decide)

/-- Every pair of cuts in `TreeSet.optionNatInfSepSet` is nested. -/
theorem isNested_optionNatInfSepSet :
    ∀ a ∈ optionNatInfSepSet, ∀ b ∈ optionNatInfSepSet, IsNested a b := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  rcases le_total m n with hmn | hnm
  · exact Or.inr (Or.inl (cutLe_optionNatRayCut (Nat.succ_le_succ hmn)))
  · exact Or.inr (Or.inr (Or.inl (cutLe_optionNatRayCut (Nat.succ_le_succ hnm))))

/-- Every cut in `TreeSet.optionNatInfSepSet` is non-constant. -/
theorem not_isConstantCut_optionNatInfSepSet :
    ∀ a ∈ optionNatInfSepSet, ¬ IsConstantCut a := by
  rintro _ ⟨k, rfl⟩
  exact not_isConstantCut_iff_exists_ne.mpr ⟨some 0, none, by simp⟩

/-- Infinitely many cuts in `TreeSet.optionNatInfSepSet` separate `some 0` from `none`. -/
theorem not_finite_sep_optionNatInfSepSet :
    ¬ {e : optionNatInfSepSet | e.1 (some 0) ≠ e.1 none}.Finite := by
  intro hfin
  let ι : ℕ → {e : optionNatInfSepSet | e.1 (some 0) ≠ e.1 none} := fun k ↦
    ⟨⟨optionNatRayCut (k + 1), ⟨k, rfl⟩⟩, by simp⟩
  have hι : Function.Injective ι := fun m n h ↦ by
    have hfun : optionNatRayCut (m + 1) = optionNatRayCut (n + 1) := congr_arg (fun z ↦ z.1.1) h
    by_contra hne
    exact (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ optionNatRayCut_ne_of_lt (Nat.succ_lt_succ hlt) hfun)
      (fun hgt ↦ optionNatRayCut_ne_of_lt (Nat.succ_lt_succ hgt) hfun.symm)
  have hFinType : Finite {e : optionNatInfSepSet | e.1 (some 0) ≠ e.1 none} := hfin
  have hNatFin : Finite ℕ := Finite.of_injective ι hι
  exact not_finite ℕ

/-- Negative finite-interval witness on `Option ℕ`: `TreeSet.optionNatInfSepSet` is pairwise nested
and non-constant, yet is not a tree set because infinitely many cuts separate `some 0` and
`none`. -/
theorem not_isTreeSet_optionNatInfSepSet : ¬ IsTreeSet optionNatInfSepSet :=
  fun hE ↦ not_finite_sep_optionNatInfSepSet (hE.finite_sep (some 0) none)

end Witnesses

end TreeSet

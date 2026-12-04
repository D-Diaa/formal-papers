module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.Defs

import PaperLib.CategoryTheory.Triangulated.CoefficientLocalization
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.ObjectProperty.ClosureShift
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.Opposite.Subcategory
import Mathlib.RingTheory.LocalRing.Basic
import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Inductive Thickenings, Triangulated Level, Opposite Invariance, and Local Endomorphism Rigidity

This module develops the Bondal–Van den Bergh and Avramov–Buchweitz–Iyengar–Miller theory of
inductive thickenings $\langle \mathcal{P} \rangle_n$ ($n \in \mathbb{N}$) and triangulated level
$\mathrm{level}_{\mathcal{C}}^{\mathcal{P}}(E) \in \mathbb{N} \cup \{\infty\}$ on pretriangulated
and triangulated categories, building directly on `ObjectProperty.triangEnvelopeIter` and
`ObjectProperty.triangEnvelope` from `Mathlib.CategoryTheory.Triangulated.Generators`.

1. **Inductive thickenings (`ObjectProperty.thickening`)**: `P.thickening 0 = IsZero` and
   `P.thickening (n + 1) = P.triangEnvelopeIter n`, with closure under retracts, isomorphisms,
   `ℤ`-shifts, and binary products, `1`-thickening idempotence, unconditional extension-product
   additivity `thickening_add`, and iterated multiplicativity `thickening_thickening_le`.
2. **Triangulated level (`ObjectProperty.triangLevel` and `Triangulated.objLevel`)**: threshold
   equivalences at `0`, `1`, `(n : ℕ)`, and `⊤`, biproduct maximum formulas, shift/isomorphism and
   mutual `1`-thickening invariance, triangle subadditivity, and submultiplicativity
   `objLevel_le_mul` (characterized under `0 * ⊤ = 0` in `ℕ∞` by `IsZero H → IsZero E`).
3. **Functoriality, equivalence invariance, and full thick subcategory invariance**:
   `thickening_map_le`, `triangLevel_map_le`, `objLevel_map_le`, `triangLevel_equiv_eq`,
   `objLevel_equiv_eq`, `thickening_fullSubcategory_iff`, and `objLevel_fullSubcategory_eq`.
4. **Opposite category and contravariant equivalence invariance**: `thickening_op_iff`,
   `triangLevel_op_eq`, `objLevel_op_eq`, and `objLevel_contraEquiv_eq`.
5. **Local endomorphism ring direct-summand rigidity (Lank–Venkatesh)**:
   `exists_retract_shift_of_isLocalRing_end` and
   `exists_retract_shift_singleton_of_isLocalRing_end`.
6. **Domain-authentic `[Nontrivial]` witnesses in `DerivedCategory (ModuleCat.{0} ℤ)`**:
   `objLevel_single_int_self`, `objLevel_single_zmod2_zmod4`, and `objLevel_single_zmod2_zmod3`.

## Main declarations

- `CategoryTheory.ObjectProperty.thickening`, `CategoryTheory.ObjectProperty.thickening_zero`,
  `CategoryTheory.ObjectProperty.thickening_one`, `CategoryTheory.ObjectProperty.thickening_succ`,
  `CategoryTheory.ObjectProperty.thickening_succ_succ`,
  `CategoryTheory.ObjectProperty.thickening_add`,
  `CategoryTheory.ObjectProperty.thickening_one_thickening`,
  `CategoryTheory.ObjectProperty.thickening_thickening_le`,
  `CategoryTheory.ObjectProperty.prop_triangEnvelope_iff_exists_pos_thickening`,
  `CategoryTheory.ObjectProperty.prop_triangEnvelope_iff_exists_thickening`.
- `CategoryTheory.ObjectProperty.triangLevel`,
  `CategoryTheory.ObjectProperty.triangLevel_eq_zero_iff`,
  `CategoryTheory.ObjectProperty.triangLevel_le_coe_iff`,
  `CategoryTheory.ObjectProperty.triangLevel_eq_one_iff`,
  `CategoryTheory.ObjectProperty.triangLevel_lt_top_iff`,
  `CategoryTheory.ObjectProperty.triangLevel_eq_top_iff`,
  `CategoryTheory.ObjectProperty.triangLevel_biprod`,
  `CategoryTheory.ObjectProperty.triangLevel_obj₂_le_add`.
- `CategoryTheory.Triangulated.objLevel`, `CategoryTheory.Triangulated.objLevel_eq_zero_iff`,
  `CategoryTheory.Triangulated.objLevel_le_coe_iff`,
  `CategoryTheory.Triangulated.objLevel_eq_one_iff`,
  `CategoryTheory.Triangulated.objLevel_lt_top_iff`,
  `CategoryTheory.Triangulated.objLevel_eq_top_iff`,
  `CategoryTheory.Triangulated.objLevel_self_le_one`,
  `CategoryTheory.Triangulated.objLevel_self_eq_one`,
  `CategoryTheory.Triangulated.objLevel_iso_left`, `CategoryTheory.Triangulated.objLevel_iso_right`,
  `CategoryTheory.Triangulated.objLevel_shift_left`,
  `CategoryTheory.Triangulated.objLevel_shift_right`,
  `CategoryTheory.Triangulated.objLevel_eq_left_of_thickening_one`,
  `CategoryTheory.Triangulated.objLevel_eq_right_of_thickening_one`,
  `CategoryTheory.Triangulated.mem_thickening_one_of_retract_biproduct`,
  `CategoryTheory.Triangulated.mem_thickening_one_of_retract_biprod`,
  `CategoryTheory.Triangulated.objLevel_biprod_self_eq`,
  `CategoryTheory.Triangulated.objLevel_le_mul`, `CategoryTheory.Triangulated.objLevel_le_mul_iff`.
- `CategoryTheory.ObjectProperty.thickening_map_le`,
  `CategoryTheory.ObjectProperty.triangLevel_map_le`,
  `CategoryTheory.ObjectProperty.triangLevel_equiv_eq`,
  `CategoryTheory.ObjectProperty.thickening_fullSubcategory_iff`,
  `CategoryTheory.Triangulated.objLevel_map_le`, `CategoryTheory.Triangulated.objLevel_equiv_eq`,
  `CategoryTheory.Triangulated.objLevel_fullSubcategory_eq`.
- `CategoryTheory.ObjectProperty.thickening_op_iff`,
  `CategoryTheory.ObjectProperty.triangLevel_op_eq`,
  `CategoryTheory.Triangulated.objLevel_op_eq`,
  `CategoryTheory.Triangulated.objLevel_contraEquiv_eq`.
- `CategoryTheory.Triangulated.exists_retract_shift_of_isLocalRing_end`,
  `CategoryTheory.Triangulated.exists_retract_shift_singleton_of_isLocalRing_end`.
- `CategoryTheory.Triangulated.objLevel_single_int_self`,
  `CategoryTheory.Triangulated.objLevel_single_zmod2_zmod4`,
  `CategoryTheory.Triangulated.objLevel_single_zmod2_zmod3`.
-/

public section

universe w v v' u u'

namespace CategoryTheory

open Category Limits Preadditive ZeroObject Pretriangulated Triangulated

/-! ### 1. Inductive thickenings (`ObjectProperty.thickening`) -/

namespace ObjectProperty

section Thickening

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The `$n$-th inductive thickening` $\langle \mathcal{P} \rangle_n$ of `P : ObjectProperty C` in
a pretriangulated category `C`: `P.thickening 0 = IsZero` and
`P.thickening (n + 1) = P.triangEnvelopeIter n`. -/
def thickening (P : ObjectProperty C) : ℕ → ObjectProperty C
  | 0 => IsZero
  | n + 1 => P.triangEnvelopeIter n

/-- Definitional case split for `ObjectProperty.thickening`. -/
theorem thickening_def (P : ObjectProperty C) (n : ℕ) :
    P.thickening n = match n with | 0 => IsZero | k + 1 => P.triangEnvelopeIter k := by
  cases n <;> rfl

/-- The `0`-th thickening of `P` is `Limits.IsZero`. -/
@[simp, grind =]
theorem thickening_zero (P : ObjectProperty C) : P.thickening 0 = IsZero := by rfl

/-- For `n : ℕ`, `P.thickening (n + 1) = P.triangEnvelopeIter n`. -/
theorem thickening_succ (P : ObjectProperty C) (n : ℕ) :
    P.thickening (n + 1) = P.triangEnvelopeIter n := by rfl

/-- The `1`-st thickening of `P` is the shift, binary-product, and retract closure of `P`. -/
theorem thickening_one (P : ObjectProperty C) :
    P.thickening 1 = (P.shiftClosure ℤ).binaryProductsClosure.retractClosure :=
  P.triangEnvelopeIter_zero

/-- Step recursion for `P.thickening (n + 2)` via `extensionProduct`. -/
theorem thickening_succ_succ (P : ObjectProperty C) (n : ℕ) :
    P.thickening (n + 2) =
      (extensionProduct (P.thickening 1) (P.thickening (n + 1))).retractClosure := by
  rw [thickening_succ, triangEnvelopeIter_succ, ← thickening_one, ← thickening_succ]

/-- Right-handed step recursion for `P.thickening (n + 2)` in a triangulated category. -/
theorem thickening_succ_succ' [IsTriangulated C] (P : ObjectProperty C) (n : ℕ) :
    P.thickening (n + 2) =
      (extensionProduct (P.thickening (n + 1)) (P.thickening 1)).retractClosure := by
  rw [thickening_succ, triangEnvelopeIter_succ', ← thickening_one, ← thickening_succ]

/-- At `⊥ : ObjectProperty C`, every positive thickening is `⊥`. -/
@[simp, grind =]
theorem thickening_bot_succ (n : ℕ) : (⊥ : ObjectProperty C).thickening (n + 1) = ⊥ := by
  simp [thickening_succ, triangEnvelopeIter]

/-- Every thickening `P.thickening n` is stable under retracts. -/
instance instIsStableUnderRetractsThickening (P : ObjectProperty C) (n : ℕ) :
    (P.thickening n).IsStableUnderRetracts := by
  cases n with
  | zero => exact (inferInstance : IsStableUnderRetracts (IsZero : ObjectProperty C))
  | succ n => exact (inferInstance : (P.triangEnvelopeIter n).IsStableUnderRetracts)

/-- Every thickening `P.thickening n` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsThickening (P : ObjectProperty C) (n : ℕ) :
    (P.thickening n).IsClosedUnderIsomorphisms := inferInstance

private instance instIsStableUnderShiftIsZero :
    IsStableUnderShift (IsZero : ObjectProperty C) ℤ where
  isStableUnderShiftBy a := ⟨fun _ hX ↦ (shiftFunctor C a).map_isZero hX⟩

/-- Every thickening `P.thickening n` is stable under `ℤ`-shifts. -/
instance instIsStableUnderShiftThickening (P : ObjectProperty C) (n : ℕ) :
    (P.thickening n).IsStableUnderShift ℤ := by
  cases n with
  | zero => exact instIsStableUnderShiftIsZero
  | succ n => exact (inferInstance : (P.triangEnvelopeIter n).IsStableUnderShift ℤ)

private lemma isClosedUnderBinaryProducts_retractClosure {Q : ObjectProperty C}
    [Q.IsClosedUnderBinaryProducts] : Q.retractClosure.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    obtain ⟨Y₁, hY₁, ⟨r₁⟩⟩ := p.prop_diag_obj ⟨.left⟩
    obtain ⟨Y₂, hY₂, ⟨r₂⟩⟩ := p.prop_diag_obj ⟨.right⟩
    let eX : p.diag.obj ⟨.left⟩ ⨯ p.diag.obj ⟨.right⟩ ≅ X :=
      limit.isoLimitCone ⟨_, (IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).symm p.isLimit⟩
    exact ⟨Y₁ ⨯ Y₂, Q.prop_prod Y₁ Y₂ hY₁ hY₂,
      ⟨eX.symm.retract.trans ⟨prod.map r₁.i r₂.i, prod.map r₁.r r₂.r, by ext <;> simp⟩⟩⟩

private lemma isClosedUnderBinaryProducts_extensionProduct {P₁ P₂ : ObjectProperty C}
    [P₁.IsClosedUnderBinaryProducts] [P₂.IsClosedUnderBinaryProducts] :
    (extensionProduct P₁ P₂).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    choose Y Z f g h hT hY hZ using fun j : WalkingPair ↦ p.prop_diag_obj ⟨j⟩
    let T : WalkingPair → Triangle C := fun j ↦ Triangle.mk (f j) (g j) (h j)
    let eDiag : p.diag ≅ Discrete.functor (fun j : WalkingPair ↦ p.diag.obj ⟨j⟩) :=
      NatIso.ofComponents (fun ⟨_⟩ ↦ Iso.refl _) (by rintro ⟨_⟩ ⟨_⟩ ⟨⟨rfl⟩⟩; simp)
    let eX : (∏ᶜ fun j : WalkingPair ↦ p.diag.obj ⟨j⟩) ≅ X :=
      limit.isoLimitCone ⟨_, (IsLimit.postcomposeHomEquiv eDiag _).symm p.isLimit⟩
    exact (extensionProduct P₁ P₂).prop_of_iso eX
      ⟨_, _, _, _, _, productTriangle_distinguished T hT,
        P₁.prop_of_isLimit (limit.isLimit _) (by rintro ⟨j⟩; exact hY j),
        P₂.prop_of_isLimit (limit.isLimit _) (by rintro ⟨j⟩; exact hZ j)⟩

private lemma isClosedUnderBinaryProducts_extensionProductIter {Q : ObjectProperty C}
    [Q.IsClosedUnderBinaryProducts] (n : ℕ) :
    (Q.extensionProductIter n).IsClosedUnderBinaryProducts := by
  induction n with
  | zero => simpa only [extensionProductIter_zero] using ‹Q.IsClosedUnderBinaryProducts›
  | succ n ih =>
    rw [extensionProductIter_succ]
    exact @isClosedUnderBinaryProducts_extensionProduct C _ _ _ _ _ _ Q _ _ ih

/-- Every thickening `P.thickening n` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsThickening (P : ObjectProperty C) (n : ℕ) :
    (P.thickening n).IsClosedUnderBinaryProducts := by
  cases n with
  | zero => exact (inferInstance : IsClosedUnderBinaryProducts (IsZero : ObjectProperty C))
  | succ n =>
    have : (P.shiftClosure ℤ).binaryProductsClosure.retractClosure.IsClosedUnderBinaryProducts :=
      isClosedUnderBinaryProducts_retractClosure
    have : ((P.shiftClosure ℤ).binaryProductsClosure.retractClosure.extensionProductIter
        n).IsClosedUnderBinaryProducts := isClosedUnderBinaryProducts_extensionProductIter n
    exact isClosedUnderBinaryProducts_retractClosure

/-- Binary biproduct membership in `P.thickening n`. -/
@[simp, grind =]
theorem prop_thickening_biprod_iff (P : ObjectProperty C) (n : ℕ) (X Y : C) :
    P.thickening n (X ⊞ Y) ↔ P.thickening n X ∧ P.thickening n Y :=
  ⟨fun h ↦ ⟨IsStableUnderRetracts.of_biprod_left (P.thickening n) h,
      IsStableUnderRetracts.of_biprod_right (P.thickening n) h⟩,
    fun ⟨hX, hY⟩ ↦ (P.thickening n).prop_of_iso (biprod.isoProd X Y).symm
      ((P.thickening n).prop_prod X Y hX hY)⟩

/-- Taking the `1`-st thickening of `P.thickening m` is idempotent for every `m : ℕ`. -/
@[simp, grind =]
theorem thickening_one_thickening (P : ObjectProperty C) (m : ℕ) :
    (P.thickening m).thickening 1 = P.thickening m := by
  rw [thickening_one, shiftClosure_eq_self, binaryProductsClosure, limitClosure,
    limitsClosure_eq_self, retractClosure_eq_self]

/-- Taking the `k`-th thickening of `P.thickening 1` recovers `P.thickening k` for every `k : ℕ`. -/
@[simp, grind =]
theorem thickening_thickening_one (P : ObjectProperty C) (k : ℕ) :
    (P.thickening 1).thickening k = P.thickening k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [thickening_succ, triangEnvelopeIter, ← thickening_one (P.thickening 1),
      thickening_one_thickening, thickening_one]
    rfl

/-- Replacing `P` by `P.isoClosure` leaves every thickening unchanged. -/
@[simp, grind =]
theorem thickening_isoClosure (P : ObjectProperty C) (n : ℕ) :
    P.isoClosure.thickening n = P.thickening n := by
  have hshift : P.isoClosure.shiftClosure ℤ = P.shiftClosure ℤ :=
    le_antisymm ((shiftClosure_le_iff _ _).2 ((isoClosure_le_iff _ _).2 P.le_shiftClosure))
      (monotone_shiftClosure P.le_isoClosure)
  cases n with
  | zero => rfl
  | succ n => simp only [thickening_succ, triangEnvelopeIter, hshift]

/-- Monotonicity of `ObjectProperty.thickening` in `P`. -/
theorem monotone_thickening {P Q : ObjectProperty C} (hPQ : P ≤ Q) (n : ℕ) :
    P.thickening n ≤ Q.thickening n := by
  cases n with | zero => exact le_rfl | succ n => exact monotone_triangEnvelopeIter hPQ n

/-- When `P` is nonempty, every thickening `P.thickening n` is nonempty. -/
instance instNonemptyThickening (P : ObjectProperty C) [P.Nonempty] (n : ℕ) :
    (P.thickening n).Nonempty := by
  cases n with
  | zero => exact ⟨0, isZero_zero C⟩
  | succ n => dsimp only [thickening, triangEnvelopeIter]; infer_instance

/-- When `P` is nonempty, every zero object belongs to `P.thickening n` for all `n : ℕ`. -/
theorem isZero_le_thickening (P : ObjectProperty C) [P.Nonempty] (n : ℕ) :
    (IsZero : ObjectProperty C) ≤ P.thickening n :=
  fun _ hZ ↦ (P.thickening n).prop_of_isZero hZ

/-- When `P` is nonempty, `P.thickening n` is closed under arbitrary finite products. -/
instance instIsClosedUnderFiniteProductsThickening (P : ObjectProperty C) [P.Nonempty] (n : ℕ) :
    (P.thickening n).IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

/-- Unconditional monotonicity of `P.thickening` across positive indices `0 < m ≤ n`. -/
theorem thickening_le_thickening_of_pos (P : ObjectProperty C) {m n : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) : P.thickening m ≤ P.thickening n := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hm.trans_le hmn).ne'
  exact P.monotone'_triangEnvelopeIter (Nat.succ_le_succ_iff.mp hmn)

/-- When `P` is nonempty, `P.thickening` is monotone over all indices `m ≤ n` in `ℕ`. -/
theorem monotone'_thickening (P : ObjectProperty C) [P.Nonempty] {m n : ℕ}
    (h : m ≤ n := by lia) : P.thickening m ≤ P.thickening n := by
  cases m with
  | zero => exact P.isZero_le_thickening n
  | succ m' => exact P.thickening_le_thickening_of_pos (Nat.succ_pos m') h

/-- Every `P` is contained in `P.thickening n` for all `0 < n`. -/
theorem le_thickening_of_pos (P : ObjectProperty C) {n : ℕ} (hn : 0 < n) : P ≤ P.thickening n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact P.le_triangEnvelopeIter k

/-- For `0 < n`, `P.thickening n` is unconditionally contained in `P.triangEnvelope`. -/
theorem thickening_le_triangEnvelope_of_pos (P : ObjectProperty C) {n : ℕ} (hn : 0 < n) :
    P.thickening n ≤ P.triangEnvelope := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact P.triangEnvelopeIter_le_triangEnvelope k

/-- When `P` is nonempty, `P.thickening n` is contained in `P.triangEnvelope` for all `n : ℕ`. -/
theorem thickening_le_triangEnvelope (P : ObjectProperty C) [P.Nonempty] (n : ℕ) :
    P.thickening n ≤ P.triangEnvelope := by
  cases n with
  | zero => exact (P.isZero_le_thickening 1).trans (P.thickening_le_triangEnvelope_of_pos one_pos)
  | succ k => exact P.triangEnvelopeIter_le_triangEnvelope k

/-- Unconditional characterization of `P.triangEnvelope` via positive thickenings. -/
theorem prop_triangEnvelope_iff_exists_pos_thickening (P : ObjectProperty C) (X : C) :
    P.triangEnvelope X ↔ ∃ n : ℕ, 0 < n ∧ P.thickening n X := by
  rw [prop_triangEnvelope_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, Nat.succ_pos k, hk⟩, fun ⟨n, hn, hX⟩ ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact ⟨k, hX⟩⟩

/-- When `P` is nonempty, `P.triangEnvelope X` holds iff `P.thickening n X` holds for some `n`. -/
theorem prop_triangEnvelope_iff_exists_thickening (P : ObjectProperty C) [P.Nonempty] (X : C) :
    P.triangEnvelope X ↔ ∃ n : ℕ, P.thickening n X :=
  ⟨fun h ↦ let ⟨n, _, hn⟩ := (P.prop_triangEnvelope_iff_exists_pos_thickening X).mp h; ⟨n, hn⟩,
    fun ⟨n, hn⟩ ↦ P.thickening_le_triangEnvelope n X hn⟩

private lemma extensionProduct_isZero_left (Q : ObjectProperty C) [Q.IsClosedUnderIsomorphisms] :
    extensionProduct (IsZero : ObjectProperty C) Q = Q := by
  refine le_antisymm ?_ (le_extensionProduct_right _)
  rintro X ⟨Y, Z, f, g, h, hT, hY, hZ⟩
  have : IsIso g := ((Triangle.mk f g h).isZero₁_iff_isIso₂ hT).mp hY
  exact Q.prop_of_iso (asIso g).symm hZ

private lemma extensionProduct_isZero_right (Q : ObjectProperty C) [Q.IsClosedUnderIsomorphisms] :
    extensionProduct Q (IsZero : ObjectProperty C) = Q := by
  refine le_antisymm ?_ (le_extensionProduct_left _)
  rintro X ⟨Y, Z, f, g, h, hT, hY, hZ⟩
  have : IsIso f := ((Triangle.mk f g h).isZero₃_iff_isIso₁ hT).mp hZ
  exact Q.prop_of_iso (asIso f) hY

/-- **Unconditional extension-product additivity of thickenings** in a triangulated category. -/
theorem thickening_add [IsTriangulated C] (P : ObjectProperty C) (m n : ℕ) :
    P.thickening (m + n) =
      (extensionProduct (P.thickening m) (P.thickening n)).retractClosure := by
  cases m with
  | zero => rw [zero_add, thickening_zero, extensionProduct_isZero_left, retractClosure_eq_self]
  | succ m' =>
    cases n with
    | zero => rw [add_zero, thickening_zero, extensionProduct_isZero_right, retractClosure_eq_self]
    | succ n' =>
      have hmn : m' + 1 + (n' + 1) = (m' + 1 + n') + 1 := by lia
      rw [hmn, thickening_succ, P.triangEnvelopeIter_add rfl, ← thickening_succ, ← thickening_succ]

/-- **Iterated multiplicativity of thickenings**: `(P.thickening m).thickening n ≤
P.thickening (m * n)` in a triangulated category. -/
theorem thickening_thickening_le [IsTriangulated C] (P : ObjectProperty C) (m n : ℕ) :
    (P.thickening m).thickening n ≤ P.thickening (m * n) := by
  induction n with
  | zero => rw [Nat.mul_zero, thickening_zero, thickening_zero]
  | succ n ih =>
    cases n with
    | zero => rw [Nat.mul_one, thickening_one_thickening]
    | succ k =>
      have hmul : m * (k + 2) = m + m * (k + 1) := by ring
      rw [hmul, P.thickening_add m (m * (k + 1)), thickening_succ_succ, thickening_one_thickening]
      exact monotone_retractClosure (monotone_extensionProduct_right _ ih)

end Thickening

/-! ### 2. Triangulated level (`ObjectProperty.triangLevel`) -/

section TriangLevel

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The **triangulated level** $\mathrm{level}_{\mathcal{C}}^{\mathcal{P}}(E) \in \mathbb{N}\cup
\{\infty\}$ of `E : C` with respect to `P : ObjectProperty C`. -/
noncomputable def triangLevel (P : ObjectProperty C) (E : C) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : P.thickening k E), (k : ℕ∞)

/-- Definitional unfolding of `ObjectProperty.triangLevel`. -/
theorem triangLevel_def (P : ObjectProperty C) (E : C) :
    P.triangLevel E = ⨅ (k : ℕ) (_ : P.thickening k E), (k : ℕ∞) := by rfl

/-- If `E` lies in `P.thickening n`, then `P.triangLevel E ≤ n`. -/
theorem triangLevel_le_of_thickening {P : ObjectProperty C} {E : C} {n : ℕ}
    (h : P.thickening n E) : P.triangLevel E ≤ n := iInf₂_le n h

/-- If `P.triangLevel E ≤ n`, there exists `k ≤ n` with `P.thickening k E`. -/
theorem exists_thickening_of_triangLevel_le_coe {P : ObjectProperty C} {E : C} {n : ℕ}
    (h : P.triangLevel E ≤ n) : ∃ k ≤ n, P.thickening k E := by
  have hlt : P.triangLevel E < ((n + 1 : ℕ) : ℕ∞) :=
    h.trans_lt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n))
  rw [triangLevel_def] at hlt
  simp only [iInf_lt_iff, ENat.natCast_lt_natCast, Nat.lt_succ_iff] at hlt
  obtain ⟨k, hk, hkn⟩ := hlt
  exact ⟨k, hkn, hk⟩

/-- `P.triangLevel E = 0` holds unconditionally if and only if `IsZero E`. -/
@[simp, grind =]
theorem triangLevel_eq_zero_iff (P : ObjectProperty C) (E : C) :
    P.triangLevel E = 0 ↔ IsZero E := by
  refine ⟨fun h ↦ ?_, fun hE ↦ nonpos_iff_eq_zero.mp (triangLevel_le_of_thickening (n := 0) hE)⟩
  obtain ⟨k, hk0, hk⟩ := exists_thickening_of_triangLevel_le_coe (le_of_eq h)
  obtain rfl := Nat.eq_zero_of_le_zero hk0
  exact hk

/-- When `P` is nonempty, `P.triangLevel E ≤ n` iff `P.thickening n E`. -/
theorem triangLevel_le_coe_iff (P : ObjectProperty C) [P.Nonempty] {E : C} (n : ℕ) :
    P.triangLevel E ≤ n ↔ P.thickening n E :=
  ⟨fun h ↦ let ⟨_, hkn, hk⟩ := exists_thickening_of_triangLevel_le_coe h
      P.monotone'_thickening hkn E hk, triangLevel_le_of_thickening⟩

/-- When `P` is nonempty, `P.triangLevel E = n + 1` iff `E` lies in `P.thickening (n + 1)` and not
in `P.thickening n`. -/
theorem triangLevel_eq_natCast_succ_iff (P : ObjectProperty C) [P.Nonempty] {E : C} (n : ℕ) :
    P.triangLevel E = ((n + 1 : ℕ) : ℕ∞) ↔ P.thickening (n + 1) E ∧ ¬ P.thickening n E := by
  rw [← P.triangLevel_le_coe_iff (n + 1), ← P.triangLevel_le_coe_iff n]
  rcases eq_top_or_lt_top (P.triangLevel E) with htop | hlt
  · rw [htop]
    exact ⟨fun h ↦ absurd h.symm (ENat.natCast_ne_top (n + 1)),
      fun h ↦ absurd (top_unique h.1) (ENat.natCast_ne_top (n + 1))⟩
  · lift P.triangLevel E to ℕ using hlt.ne with k
    simp only [ENat.natCast_inj, ENat.natCast_le_natCast]; lia

/-- When `P` is nonempty, `P.triangLevel E = 1` iff `¬ IsZero E` and `P.thickening 1 E`. -/
theorem triangLevel_eq_one_iff (P : ObjectProperty C) [P.Nonempty] {E : C} :
    P.triangLevel E = 1 ↔ ¬ IsZero E ∧ P.thickening 1 E := by
  simpa only [Nat.zero_add, Nat.cast_one, thickening_zero, and_comm] using
    P.triangLevel_eq_natCast_succ_iff (E := E) 0

/-- When `P` is nonempty, `P.triangLevel E < ⊤` iff `P.triangEnvelope E`. -/
theorem triangLevel_lt_top_iff (P : ObjectProperty C) [P.Nonempty] {E : C} :
    P.triangLevel E < ⊤ ↔ P.triangEnvelope E := by
  rw [triangLevel_def, P.prop_triangEnvelope_iff_exists_thickening E]
  simp only [iInf_lt_iff, ENat.natCast_lt_top, and_true, exists_prop]

/-- When `P` is nonempty, `P.triangLevel E = ⊤` iff `¬ P.triangEnvelope E`. -/
theorem triangLevel_eq_top_iff (P : ObjectProperty C) [P.Nonempty] {E : C} :
    P.triangLevel E = ⊤ ↔ ¬ P.triangEnvelope E := by
  rw [← not_iff_not, ← ne_eq, ← lt_top_iff_ne_top, P.triangLevel_lt_top_iff, Classical.not_not]

/-- Antitonicity of `triangLevel` in `P`. -/
theorem triangLevel_anti {P Q : ObjectProperty C} (hPQ : P ≤ Q) (E : C) :
    Q.triangLevel E ≤ P.triangLevel E :=
  le_iInf₂ fun k hk ↦ triangLevel_le_of_thickening (monotone_thickening hPQ k E hk)

/-- Replacing `P` by `P.isoClosure` leaves `triangLevel` unchanged. -/
@[simp, grind =]
theorem triangLevel_isoClosure (P : ObjectProperty C) (E : C) :
    P.isoClosure.triangLevel E = P.triangLevel E := by
  simp only [triangLevel_def, thickening_isoClosure]

/-- Retract monotonicity of `triangLevel`. -/
theorem triangLevel_le_of_retract (P : ObjectProperty C) {E₁ E₂ : C} (r : Retract E₁ E₂) :
    P.triangLevel E₁ ≤ P.triangLevel E₂ :=
  le_iInf₂ fun k hk ↦ triangLevel_le_of_thickening ((P.thickening k).prop_of_retract r hk)

/-- Isomorphism invariance of `triangLevel` in the target object. -/
theorem triangLevel_iso_right (P : ObjectProperty C) {E₁ E₂ : C} (e : E₁ ≅ E₂) :
    P.triangLevel E₁ = P.triangLevel E₂ :=
  le_antisymm (P.triangLevel_le_of_retract e.retract) (P.triangLevel_le_of_retract e.symm.retract)

/-- Shift invariance of `triangLevel` in the target object. -/
@[simp, grind =]
theorem triangLevel_shift_right (P : ObjectProperty C) (E : C) (a : ℤ) :
    P.triangLevel (E⟦a⟧) = P.triangLevel E := by
  simp only [triangLevel_def, (P.thickening _).prop_shift_iff_of_isStableUnderShift]

/-- Binary biproduct maximum formula for `triangLevel`. -/
@[simp, grind =]
theorem triangLevel_biprod (P : ObjectProperty C) (E₁ E₂ : C) :
    P.triangLevel (E₁ ⊞ E₂) = max (P.triangLevel E₁) (P.triangLevel E₂) := by
  refine le_antisymm ?_ (max_le
    (P.triangLevel_le_of_retract (BinaryBiproduct.bicone E₁ E₂).retract_left)
    (P.triangLevel_le_of_retract (BinaryBiproduct.bicone E₁ E₂).retract_right))
  rcases eq_top_or_lt_top (max (P.triangLevel E₁) (P.triangLevel E₂)) with htop | hlt
  · rw [htop]; exact le_top
  lift max (P.triangLevel E₁) (P.triangLevel E₂) to ℕ using hlt.ne with k hk
  obtain ⟨k₁, hk₁k, hk₁⟩ := exists_thickening_of_triangLevel_le_coe (hk ▸ le_max_left _ _)
  obtain ⟨k₂, hk₂k, hk₂⟩ := exists_thickening_of_triangLevel_le_coe (hk ▸ le_max_right _ _)
  by_cases hP : P.Nonempty
  · have : P.Nonempty := hP
    exact triangLevel_le_of_thickening ((P.prop_thickening_biprod_iff k E₁ E₂).mpr
      ⟨P.monotone'_thickening hk₁k E₁ hk₁, P.monotone'_thickening hk₂k E₂ hk₂⟩)
  · have hbot : P = ⊥ := eq_bot_iff.mpr fun X hX ↦ hP ⟨X, hX⟩
    subst hbot
    have hk₁0 : k₁ = 0 := by cases k₁ with | zero => rfl | succ m => simp at hk₁
    have hk₂0 : k₂ = 0 := by cases k₂ with | zero => rfl | succ m => simp at hk₂
    subst hk₁0; subst hk₂0
    exact (triangLevel_le_of_thickening (n := 0)
      ((prop_thickening_biprod_iff ⊥ 0 E₁ E₂).mpr ⟨hk₁, hk₂⟩)).trans zero_le

/-- **Triangle subadditivity of `triangLevel`** in a triangulated category. -/
theorem triangLevel_obj₂_le_add [IsTriangulated C] (P : ObjectProperty C) {T : Triangle C}
    (hT : T ∈ distTriang C) :
    P.triangLevel T.obj₂ ≤ P.triangLevel T.obj₁ + P.triangLevel T.obj₃ := by
  rcases eq_top_or_lt_top (P.triangLevel T.obj₁) with h₁ | h₁
  · simp [h₁]
  rcases eq_top_or_lt_top (P.triangLevel T.obj₃) with h₃ | h₃
  · simp [h₃]
  lift P.triangLevel T.obj₁ to ℕ using h₁.ne with m hm
  lift P.triangLevel T.obj₃ to ℕ using h₃.ne with n hn
  obtain ⟨m', hm'm, hm'⟩ := exists_thickening_of_triangLevel_le_coe (le_of_eq hm.symm)
  obtain ⟨n', hn'n, hn'⟩ := exists_thickening_of_triangLevel_le_coe (le_of_eq hn.symm)
  have hmem : P.thickening (m' + n') T.obj₂ := by
    rw [P.thickening_add m' n']
    exact le_retractClosure _ _ ⟨T.obj₁, T.obj₃, T.mor₁, T.mor₂, T.mor₃, hT, hm', hn'⟩
  exact (triangLevel_le_of_thickening hmem).trans
    (ENat.natCast_le_natCast.mpr (Nat.add_le_add hm'm hn'n))

end TriangLevel

end ObjectProperty

/-! ### 3. Single-generator object level (`Triangulated.objLevel`) -/

namespace Triangulated

section ObjLevel

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Single-generator **object level** $\mathrm{level}_{\mathcal{C}}^{G}(E) \in \mathbb{N} \cup
\{\infty\}$ of `E : C` relative to `G : C`. -/
noncomputable def objLevel (G E : C) : ℕ∞ := (ObjectProperty.singleton G).triangLevel E

/-- Definitional unfolding of `Triangulated.objLevel`. -/
theorem objLevel_def (G E : C) : objLevel G E = (ObjectProperty.singleton G).triangLevel E := by
  rfl

/-- `objLevel G E = 0` holds if and only if `IsZero E`. -/
@[simp, grind =]
theorem objLevel_eq_zero_iff (G E : C) : objLevel G E = 0 ↔ IsZero E :=
  (ObjectProperty.singleton G).triangLevel_eq_zero_iff E

/-- `objLevel G E ≤ n` holds if and only if `(ObjectProperty.singleton G).thickening n E`. -/
theorem objLevel_le_coe_iff (G E : C) (n : ℕ) :
    objLevel G E ≤ n ↔ (ObjectProperty.singleton G).thickening n E :=
  (ObjectProperty.singleton G).triangLevel_le_coe_iff n

/-- `objLevel G E = n + 1` iff `E` lies in `(singleton G).thickening (n + 1)` and not in
`(singleton G).thickening n`. -/
theorem objLevel_eq_natCast_succ_iff (G E : C) (n : ℕ) :
    objLevel G E = ((n + 1 : ℕ) : ℕ∞) ↔
      (ObjectProperty.singleton G).thickening (n + 1) E ∧
        ¬ (ObjectProperty.singleton G).thickening n E :=
  (ObjectProperty.singleton G).triangLevel_eq_natCast_succ_iff n

/-- `objLevel G E = 1` holds if and only if `¬ IsZero E` and `(singleton G).thickening 1 E`. -/
theorem objLevel_eq_one_iff (G E : C) :
    objLevel G E = 1 ↔ ¬ IsZero E ∧ (ObjectProperty.singleton G).thickening 1 E :=
  (ObjectProperty.singleton G).triangLevel_eq_one_iff

/-- `objLevel G E < ⊤` holds if and only if `(ObjectProperty.singleton G).triangEnvelope E`. -/
theorem objLevel_lt_top_iff (G E : C) :
    objLevel G E < ⊤ ↔ (ObjectProperty.singleton G).triangEnvelope E :=
  (ObjectProperty.singleton G).triangLevel_lt_top_iff

/-- `objLevel G E = ⊤` holds if and only if `¬ (ObjectProperty.singleton G).triangEnvelope E`. -/
theorem objLevel_eq_top_iff (G E : C) :
    objLevel G E = ⊤ ↔ ¬ (ObjectProperty.singleton G).triangEnvelope E :=
  (ObjectProperty.singleton G).triangLevel_eq_top_iff

/-- Every object `G` belongs to `(ObjectProperty.singleton G).thickening 1`. -/
theorem self_mem_thickening_one (G : C) : (ObjectProperty.singleton G).thickening 1 G :=
  (ObjectProperty.singleton G).le_thickening_of_pos one_pos G
    ((ObjectProperty.singleton_iff G G).mpr rfl)

/-- For every `G : C`, `objLevel G G ≤ 1`. -/
theorem objLevel_self_le_one (G : C) : objLevel G G ≤ 1 := by
  simpa only [Nat.cast_one] using (objLevel_le_coe_iff G G 1).mpr (self_mem_thickening_one G)

/-- For every nonzero object `G : C`, `objLevel G G = 1`. -/
theorem objLevel_self_eq_one {G : C} (hG : ¬ IsZero G) : objLevel G G = 1 :=
  (objLevel_eq_one_iff G G).mpr ⟨hG, self_mem_thickening_one G⟩

/-- Monotonicity of `objLevel` on the left under `1`-thickening containment. -/
theorem objLevel_le_left_of_thickening_one {E₁ E₂ : C}
    (h₁₂ : (ObjectProperty.singleton E₂).thickening 1 E₁) (X : C) :
    objLevel E₂ X ≤ objLevel E₁ X :=
  le_iInf₂ fun k hk ↦ ObjectProperty.triangLevel_le_of_thickening <|
    ((ObjectProperty.monotone_thickening (ObjectProperty.singleton_le_iff.mpr h₁₂) k).trans_eq
      ((ObjectProperty.singleton E₂).thickening_thickening_one k)) X hk

/-- Monotonicity of `triangLevel` on the right under `1`-thickening containment. -/
theorem triangLevel_le_of_thickening_one (P : ObjectProperty C) {E₁ E₂ : C}
    (h₁₂ : (ObjectProperty.singleton E₂).thickening 1 E₁) :
    P.triangLevel E₁ ≤ P.triangLevel E₂ :=
  le_iInf₂ fun k hk ↦ ObjectProperty.triangLevel_le_of_thickening <|
    ((ObjectProperty.monotone_thickening (ObjectProperty.singleton_le_iff.mpr hk) 1).trans_eq
      (P.thickening_one_thickening k)) E₁ h₁₂

/-- Left `1`-thickening equivalence invariance of `objLevel`. -/
theorem objLevel_eq_left_of_thickening_one {E₁ E₂ : C}
    (h₁₂ : (ObjectProperty.singleton E₂).thickening 1 E₁)
    (h₂₁ : (ObjectProperty.singleton E₁).thickening 1 E₂) (X : C) :
    objLevel E₁ X = objLevel E₂ X :=
  le_antisymm (objLevel_le_left_of_thickening_one h₂₁ X) (objLevel_le_left_of_thickening_one h₁₂ X)

/-- Right `1`-thickening equivalence invariance of `objLevel`. -/
theorem objLevel_eq_right_of_thickening_one (G : C) {E₁ E₂ : C}
    (h₁₂ : (ObjectProperty.singleton E₂).thickening 1 E₁)
    (h₂₁ : (ObjectProperty.singleton E₁).thickening 1 E₂) :
    objLevel G E₁ = objLevel G E₂ :=
  le_antisymm (triangLevel_le_of_thickening_one _ h₁₂) (triangLevel_le_of_thickening_one _ h₂₁)

/-- Isomorphism invariance of `objLevel` in the left (generator) argument. -/
theorem objLevel_iso_left {G₁ G₂ : C} (e : G₁ ≅ G₂) (E : C) : objLevel G₁ E = objLevel G₂ E :=
  objLevel_eq_left_of_thickening_one
    (((ObjectProperty.singleton G₂).thickening 1).prop_of_iso e.symm (self_mem_thickening_one G₂))
    (((ObjectProperty.singleton G₁).thickening 1).prop_of_iso e (self_mem_thickening_one G₁)) E

/-- Isomorphism invariance of `objLevel` in the right (target) argument. -/
theorem objLevel_iso_right (G : C) {E₁ E₂ : C} (e : E₁ ≅ E₂) : objLevel G E₁ = objLevel G E₂ :=
  (ObjectProperty.singleton G).triangLevel_iso_right e

/-- Shift invariance of `objLevel` in the left (generator) argument. -/
@[simp, grind =]
theorem objLevel_shift_left (G E : C) (a : ℤ) : objLevel (G⟦a⟧) E = objLevel G E := by
  refine objLevel_eq_left_of_thickening_one
    (((ObjectProperty.singleton G).thickening 1).le_shift a G (self_mem_thickening_one G)) ?_ E
  exact ((ObjectProperty.singleton (G⟦a⟧)).thickening 1).prop_of_iso (shiftShiftNeg G a)
    (((ObjectProperty.singleton (G⟦a⟧)).thickening 1).le_shift (-a) (G⟦a⟧)
      (self_mem_thickening_one (G⟦a⟧)))

/-- Shift invariance of `objLevel` in the right (target) argument. -/
@[simp, grind =]
theorem objLevel_shift_right (G E : C) (a : ℤ) : objLevel G (E⟦a⟧) = objLevel G E :=
  (ObjectProperty.singleton G).triangLevel_shift_right E a

/-- Any retract of `⨁ fun _ : Fin n ↦ G` lies in `(ObjectProperty.singleton G).thickening 1`. -/
theorem mem_thickening_one_of_retract_biproduct {G E : C} {n : ℕ}
    (r : Retract E (⨁ fun _ : Fin n ↦ G)) : (ObjectProperty.singleton G).thickening 1 E :=
  ((ObjectProperty.singleton G).thickening 1).prop_of_retract r <|
    ((ObjectProperty.singleton G).thickening 1).prop_of_isLimit_fan
      (biproduct.isLimit (fun _ : Fin n ↦ G)) fun _ ↦ self_mem_thickening_one G

/-- Any retract of `G ⊞ G` lies in `(ObjectProperty.singleton G).thickening 1`. -/
theorem mem_thickening_one_of_retract_biprod {G E : C} (r : Retract E (G ⊞ G)) :
    (ObjectProperty.singleton G).thickening 1 E :=
  ((ObjectProperty.singleton G).thickening 1).prop_of_retract r
    (((ObjectProperty.singleton G).prop_thickening_biprod_iff 1 G G).mpr
      ⟨self_mem_thickening_one G, self_mem_thickening_one G⟩)

/-- Binary biproduct maximum formula for `objLevel` in the right variable. -/
@[simp, grind =]
theorem objLevel_biprod_right (G E₁ E₂ : C) :
    objLevel G (E₁ ⊞ E₂) = max (objLevel G E₁) (objLevel G E₂) :=
  (ObjectProperty.singleton G).triangLevel_biprod E₁ E₂

/-- Self-biproduct invariance of `objLevel` in the generator. -/
@[simp, grind =]
theorem objLevel_biprod_self_eq (G E : C) : objLevel (G ⊞ G) E = objLevel G E :=
  objLevel_eq_left_of_thickening_one (mem_thickening_one_of_retract_biprod (Retract.refl _))
    (((ObjectProperty.singleton (G ⊞ G)).thickening 1).prop_of_retract
      (BinaryBiproduct.bicone G G).retract_left (self_mem_thickening_one (G ⊞ G))) E

/-- Triangle subadditivity of `objLevel` in a triangulated category. -/
theorem objLevel_obj₂_le_add [IsTriangulated C] (G : C) {T : Triangle C} (hT : T ∈ distTriang C) :
    objLevel G T.obj₂ ≤ objLevel G T.obj₁ + objLevel G T.obj₃ :=
  (ObjectProperty.singleton G).triangLevel_obj₂_le_add hT

/-- **Submultiplicativity of `objLevel`**: in a triangulated category, whenever
`IsZero H → IsZero E` (guarding `0 * ⊤ = 0` in `ℕ∞`), `objLevel G E ≤ objLevel G H * objLevel H E`.
-/
theorem objLevel_le_mul [IsTriangulated C] (G : C) {H E : C} (h : IsZero H → IsZero E) :
    objLevel G E ≤ objLevel G H * objLevel H E := by
  by_cases hZE : IsZero E
  · rw [(objLevel_eq_zero_iff G E).mpr hZE]; exact zero_le
  have hZH : ¬ IsZero H := fun h0 ↦ hZE (h h0)
  have hGH0 : objLevel G H ≠ 0 := by rwa [ne_eq, objLevel_eq_zero_iff]
  have hHE0 : objLevel H E ≠ 0 := by rwa [ne_eq, objLevel_eq_zero_iff]
  rcases eq_top_or_lt_top (objLevel G H) with hGH | hGH
  · rw [hGH, ENat.top_mul hHE0]; exact le_top
  rcases eq_top_or_lt_top (objLevel H E) with hHE | hHE
  · rw [hHE, ENat.mul_top hGH0]; exact le_top
  lift objLevel G H to ℕ using hGH.ne with m hm
  lift objLevel H E to ℕ using hHE.ne with n hn
  have hmH := (objLevel_le_coe_iff G H m).mp (le_of_eq hm.symm)
  have hnE := (objLevel_le_coe_iff H E n).mp (le_of_eq hn.symm)
  have hstep := ObjectProperty.monotone_thickening (ObjectProperty.singleton_le_iff.mpr hmH) n
  exact (objLevel_le_coe_iff G E (m * n)).mpr
    (((ObjectProperty.singleton G).thickening_thickening_le m n) E (hstep E hnE))

/-- Exact characterization of submultiplicativity `objLevel G E ≤ objLevel G H * objLevel H E` in
`ℕ∞` (where `0 * ⊤ = 0`). -/
theorem objLevel_le_mul_iff [IsTriangulated C] (G H E : C) :
    objLevel G E ≤ objLevel G H * objLevel H E ↔ (IsZero H → IsZero E) :=
  ⟨fun hle hZH ↦ by
      rw [(objLevel_eq_zero_iff G H).mpr hZH, zero_mul, nonpos_iff_eq_zero,
        objLevel_eq_zero_iff] at hle
      exact hle, objLevel_le_mul G⟩

/-- Submultiplicativity of `objLevel` for any nonzero intermediate object `H`. -/
theorem objLevel_le_mul_of_not_isZero [IsTriangulated C] (G : C) {H : C} (E : C)
    (hH : ¬ IsZero H) : objLevel G E ≤ objLevel G H * objLevel H E :=
  objLevel_le_mul G fun h0 ↦ absurd h0 hH

/-- Submultiplicativity of `objLevel` whenever `objLevel H E ≠ ⊤`. -/
theorem objLevel_le_mul_of_ne_top [IsTriangulated C] (G H : C) {E : C}
    (hHE : objLevel H E ≠ ⊤) : objLevel G E ≤ objLevel G H * objLevel H E :=
  objLevel_le_mul G fun hZH ↦
    ((ObjectProperty.singleton H).triangEnvelope_le_iff.mpr
      (ObjectProperty.singleton_le_iff.mpr hZH)) E
      ((objLevel_lt_top_iff H E).mp (lt_top_iff_ne_top.mpr hHE))

end ObjLevel

end Triangulated

/-! ### 4. Functoriality, equivalence invariance, and full thick subcategory invariance -/

namespace ObjectProperty

section Functoriality

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A shift-commuting triangulated functor `F : C ⥤ D` maps `P.thickening n` into
`(P.map F).thickening n`. -/
theorem thickening_map_le (P : ObjectProperty C) (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (n : ℕ) : (P.thickening n).map F ≤ (P.map F).thickening n := by
  suffices h : P.thickening n ≤ ((P.map F).thickening n).inverseImage F by
    rintro Y ⟨X, hX, ⟨e⟩⟩; exact ((P.map F).thickening n).prop_of_iso e (h X hX)
  have h1 : P.thickening 1 ≤ ((P.map F).thickening 1).inverseImage F := by
    rw [thickening_one, retractClosure_le_iff]
    exact limitsClosure_le ((shiftClosure_le_iff _ _).2 fun X hX ↦
      (P.map F).le_thickening_of_pos one_pos (F.obj X) (P.prop_map_obj F hX))
  induction n with
  | zero => exact fun _ hX ↦ F.map_isZero hX
  | succ n ih =>
    cases n with
    | zero => exact h1
    | succ k =>
      rw [thickening_succ_succ, retractClosure_le_iff]
      rintro X ⟨Y, Z, f, g, h, hT, hY, hZ⟩
      rw [prop_inverseImage_iff, thickening_succ_succ]
      exact le_retractClosure _ _ ⟨F.obj Y, F.obj Z, F.map f, F.map g,
        F.map h ≫ (F.commShiftIso (1 : ℤ)).hom.app Y, F.map_distinguished _ hT, h1 Y hY, ih Z hZ⟩

/-- Objectwise thickening transport along a shift-commuting triangulated functor. -/
theorem prop_thickening_map_obj {P : ObjectProperty C} (F : C ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated] {n : ℕ} {E : C} (hE : P.thickening n E) :
    (P.map F).thickening n (F.obj E) :=
  P.thickening_map_le F n (F.obj E) ((P.thickening n).prop_map_obj F hE)

/-- Non-expansion of `triangLevel` along a shift-commuting triangulated functor `F : C ⥤ D`. -/
theorem triangLevel_map_le (P : ObjectProperty C) (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (E : C) : (P.map F).triangLevel (F.obj E) ≤ P.triangLevel E :=
  le_iInf₂ fun _ hk ↦ triangLevel_le_of_thickening (prop_thickening_map_obj F hk)

/-- Equivalence invariance of `triangLevel` along a triangulated equivalence `e : C ≌ D`. -/
theorem triangLevel_equiv_eq (P : ObjectProperty C) (e : C ≌ D) [e.functor.CommShift ℤ]
    [e.functor.IsTriangulated] (E : C) :
    (P.map e.functor).triangLevel (e.functor.obj E) = P.triangLevel E := by
  let _ := e.commShiftInverse ℤ
  have := e.commShift_of_functor ℤ
  have := e.toAdjunction.isTriangulated_rightAdjoint
  refine le_antisymm (P.triangLevel_map_le e.functor E) ?_
  have hinv := (P.map e.functor).triangLevel_map_le e.inverse (e.functor.obj E)
  have hiso : (P.map e.functor).map e.inverse = P.isoClosure := by
    ext X; simp only [prop_map_iff, prop_isoClosure_iff]
    exact ⟨fun ⟨_, ⟨Z, hZ, ⟨eZY⟩⟩, ⟨eYX⟩⟩ ↦
        ⟨Z, hZ, ⟨eYX.symm ≪≫ e.inverse.mapIso eZY.symm ≪≫ (e.unitIso.app Z).symm⟩⟩,
      fun ⟨Z, hZ, ⟨eXZ⟩⟩ ↦
        ⟨e.functor.obj Z, ⟨Z, hZ, ⟨Iso.refl _⟩⟩, ⟨(e.unitIso.app Z).symm ≪≫ eXZ.symm⟩⟩⟩
  rw [hiso, triangLevel_isoClosure] at hinv
  exact (P.triangLevel_iso_right (e.unitIso.app E)).trans_le hinv

end Functoriality

section FullSubcategory

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsStableUnderRetracts]

/-- Exact commutation of `thickening` with essential image along `Q.ι` for a thick triangulated
subcategory `Q`. -/
theorem map_thickening_ι_eq (S : ObjectProperty Q.FullSubcategory) (n : ℕ) :
    (S.thickening n).map Q.ι = (S.map Q.ι).thickening n := by
  refine le_antisymm (S.thickening_map_le Q.ι n) ?_
  have hRetr : ∀ m : ℕ, ((S.thickening m).map Q.ι).IsStableUnderRetracts := fun m ↦
    { of_retract := fun {X _} r ⟨B, hB, ⟨eBY⟩⟩ ↦
        let rB : Retract X B.obj := r.trans eBY.symm.retract
        let A : Q.FullSubcategory := ⟨X, Q.prop_of_retract rB B.property⟩
        ⟨A, (S.thickening m).prop_of_retract
          ⟨Q.fullyFaithfulι.preimage rB.i, Q.fullyFaithfulι.preimage rB.r,
            Q.ι.map_injective (by simp [A])⟩ hB, ⟨Iso.refl X⟩⟩ }
  have h1 : (S.map Q.ι).thickening 1 ≤ (S.thickening 1).map Q.ι := by
    have := hRetr 1
    have : ((S.thickening 1).map Q.ι).IsStableUnderShift ℤ :=
      { isStableUnderShiftBy a := ⟨fun _ ⟨B, hB, ⟨eBX⟩⟩ ↦
          ⟨B⟦a⟧, (S.thickening 1).le_shift a B hB,
            ⟨(Q.ι.commShiftIso a).app B ≪≫ (shiftFunctor C a).mapIso eBX⟩⟩⟩ }
    have : ((S.thickening 1).map Q.ι).IsClosedUnderBinaryProducts :=
      { limitsOfShape_le := by
          rintro X ⟨p⟩
          obtain ⟨B₁, hB₁, ⟨e₁⟩⟩ := p.prop_diag_obj ⟨.left⟩
          obtain ⟨B₂, hB₂, ⟨e₂⟩⟩ := p.prop_diag_obj ⟨.right⟩
          let eX : p.diag.obj ⟨.left⟩ ⨯ p.diag.obj ⟨.right⟩ ≅ X := limit.isoLimitCone
            ⟨_, (IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).symm p.isLimit⟩
          let eBip : Q.ι.obj (B₁ ⊞ B₂) ≅ Q.ι.obj B₁ ⊞ Q.ι.obj B₂ :=
            { hom := biprod.lift (Q.ι.map biprod.fst) (Q.ι.map biprod.snd)
              inv := biprod.desc (Q.ι.map biprod.inl) (Q.ι.map biprod.inr)
              hom_inv_id := by
                rw [biprod.lift_desc, ← Q.ι.map_comp, ← Q.ι.map_comp, ← Q.ι.map_add, biprod.total,
                  Q.ι.map_id]
              inv_hom_id := by
                ext <;> simp only [assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
                  biprod.lift_fst, biprod.lift_snd, ← Q.ι.map_comp, biprod.inl_fst, biprod.inl_snd,
                  biprod.inr_fst, biprod.inr_snd, Q.ι.map_id, Q.ι.map_zero, comp_id] }
          let eQ := Q.ι.mapIso (biprod.isoProd B₁ B₂).symm ≪≫ eBip ≪≫
            biprod.isoProd (Q.ι.obj B₁) (Q.ι.obj B₂)
          exact ⟨B₁ ⨯ B₂, (S.thickening 1).prop_prod B₁ B₂ hB₁ hB₂,
            ⟨eQ ≪≫ prod.mapIso e₁ e₂ ≪≫ eX⟩⟩ }
    rw [thickening_one, retractClosure_le_iff]
    exact limitsClosure_le ((shiftClosure_le_iff _ _).2
      (map_monotone (S.le_thickening_of_pos one_pos) Q.ι))
  induction n with
  | zero =>
    exact fun X hX ↦
      ⟨0, isZero_zero Q.FullSubcategory, ⟨Q.ι.mapZeroObject ≪≫ (isZero_zero C).iso hX⟩⟩
  | succ n ih =>
    cases n with
    | zero => exact h1
    | succ k =>
      have := hRetr (k + 2)
      rw [thickening_succ_succ, retractClosure_le_iff]
      rintro X ⟨Y, Z, f, g, h, hT, hY, hZ⟩
      obtain ⟨B₁, hB₁, ⟨e₁⟩⟩ := h1 Y hY
      obtain ⟨B₃, hB₃, ⟨e₃⟩⟩ := ih Z hZ
      let w : B₃ ⟶ B₁⟦(1 : ℤ)⟧ := Q.fullyFaithfulι.preimage
        (e₃.hom ≫ h ≫ e₁.inv⟦(1 : ℤ)⟧' ≫ (Q.ι.commShiftIso (1 : ℤ)).inv.app B₁)
      obtain ⟨B₂, u, v, hTB⟩ := Pretriangulated.distinguished_cocone_triangle₂ w
      have hB₂ : S.thickening (k + 2) B₂ := by
        rw [thickening_succ_succ]; exact le_retractClosure _ _ ⟨B₁, B₃, u, v, w, hTB, hB₁, hB₃⟩
      have hcomm : (Q.ι.mapTriangle.obj (Triangle.mk u v w)).mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧' =
          e₃.hom ≫ (Triangle.mk f g h).mor₃ := by
        dsimp [w]
        simp only [assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
          Functor.map_id, comp_id]
      exact ⟨B₂, hB₂, ⟨Triangle.π₂.mapIso
        (isoTriangleOfIso₁₃ _ _ (Q.ι.map_distinguished _ hTB) hT e₁ e₃ hcomm)⟩⟩

/-- **Full thick subcategory invariance of `thickening`**. -/
@[simp, grind =]
theorem thickening_fullSubcategory_iff (S : ObjectProperty Q.FullSubcategory) (n : ℕ)
    (E : Q.FullSubcategory) : S.thickening n E ↔ (S.map Q.ι).thickening n E.obj := by
  rw [← map_thickening_ι_eq Q S n]
  exact ⟨fun hE ↦ (S.thickening n).prop_map_obj Q.ι hE,
    fun ⟨A, hA, ⟨e⟩⟩ ↦ (S.thickening n).prop_of_iso (Q.fullyFaithfulι.preimageIso e) hA⟩

/-- **Full thick subcategory invariance of `triangLevel`**. -/
@[simp, grind =]
theorem triangLevel_fullSubcategory_eq (S : ObjectProperty Q.FullSubcategory)
    (E : Q.FullSubcategory) : S.triangLevel E = (S.map Q.ι).triangLevel E.obj := by
  simp only [triangLevel_def, thickening_fullSubcategory_iff]

end FullSubcategory

end ObjectProperty

namespace Triangulated

section FunctorialityAndSubcategory

private lemma map_singleton_eq_isoClosure {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] (F : C ⥤ D) (G : C) :
    (ObjectProperty.singleton G).map F = (ObjectProperty.singleton (F.obj G)).isoClosure := by
  ext Y
  simpa [ObjectProperty.prop_map_iff, ObjectProperty.prop_isoClosure_iff] using
    ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Non-expansion of `objLevel` along a shift-commuting triangulated functor `F : C ⥤ D`. -/
theorem objLevel_map_le (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (G E : C) :
    objLevel (F.obj G) (F.obj E) ≤ objLevel G E := by
  simpa only [objLevel_def, map_singleton_eq_isoClosure, ObjectProperty.triangLevel_isoClosure]
    using (ObjectProperty.singleton G).triangLevel_map_le F E

/-- Invariance of `objLevel` under a triangulated equivalence `e : C ≌ D`. -/
theorem objLevel_equiv_eq (e : C ≌ D) [e.functor.CommShift ℤ] [e.functor.IsTriangulated]
    (G E : C) : objLevel (e.functor.obj G) (e.functor.obj E) = objLevel G E := by
  simpa only [objLevel_def, map_singleton_eq_isoClosure, ObjectProperty.triangLevel_isoClosure]
    using (ObjectProperty.singleton G).triangLevel_equiv_eq e E

/-- **Full thick subcategory invariance of `objLevel`**. -/
@[simp, grind =]
theorem objLevel_fullSubcategory_eq (Q : ObjectProperty C) [Q.IsTriangulated]
    [Q.IsStableUnderRetracts] (G E : Q.FullSubcategory) : objLevel G E = objLevel G.obj E.obj := by
  simpa only [objLevel_def, map_singleton_eq_isoClosure, ObjectProperty.triangLevel_isoClosure,
    ObjectProperty.ι_obj] using
    ObjectProperty.triangLevel_fullSubcategory_eq Q (ObjectProperty.singleton G) E

end FunctorialityAndSubcategory

end Triangulated

/-! ### 5. Opposite category and contravariant equivalence invariance -/

section OppositeInvariance

open Pretriangulated.Opposite

namespace ObjectProperty

private lemma op_retractClosure {C : Type u} [Category.{v} C] (R : ObjectProperty C) :
    R.retractClosure.op = R.op.retractClosure := by
  ext ⟨X⟩
  exact ⟨fun ⟨Y, hY, ⟨r⟩⟩ ↦ ⟨Opposite.op Y, hY, ⟨r.op⟩⟩,
    fun ⟨⟨Y⟩, hY, ⟨r⟩⟩ ↦ ⟨Y, hY, ⟨⟨r.r.unop, r.i.unop, Quiver.Hom.op_inj (by simp)⟩⟩⟩⟩

private lemma op_shiftClosure {C : Type u} [Category.{v} C] [HasShift C ℤ] (R : ObjectProperty C) :
    (R.shiftClosure ℤ).op = R.op.shiftClosure ℤ := by
  refine le_antisymm ?_ ((shiftClosure_le_iff _ _).2 (op_monotone R.le_shiftClosure))
  rw [← unop_monotone_iff, unop_op]
  exact (shiftClosure_le_iff _ _).2 (unop_monotone R.op.le_shiftClosure)

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

private lemma isClosedUnderBinaryProducts_op (Q : ObjectProperty C)
    [Q.IsClosedUnderIsomorphisms] [Q.IsClosedUnderBinaryProducts] :
    Q.op.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro ⟨X⟩ ⟨p⟩
    let X₁ := (p.diag.obj ⟨.left⟩).unop; let X₂ := (p.diag.obj ⟨.right⟩).unop
    have hBiprod : Q (X₁ ⊞ X₂) := Q.prop_of_iso (biprod.isoProd X₁ X₂).symm
      (Q.prop_prod X₁ X₂ (p.prop_diag_obj ⟨.left⟩) (p.prop_diag_obj ⟨.right⟩))
    let eLim : Opposite.op X₁ ⨯ Opposite.op X₂ ≅ Opposite.op X :=
      limit.isoLimitCone ⟨_, (IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).symm p.isLimit⟩
    exact Q.op.prop_of_iso
      (biprod.opIso X₁ X₂ ≪≫ biprod.isoProd (Opposite.op X₁) (Opposite.op X₂) ≪≫ eLim) hBiprod

private lemma isClosedUnderBinaryProducts_unop (Q : ObjectProperty Cᵒᵖ)
    [Q.IsClosedUnderIsomorphisms] [Q.IsClosedUnderBinaryProducts] :
    Q.unop.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    let X₁ := p.diag.obj ⟨.left⟩; let X₂ := p.diag.obj ⟨.right⟩
    have hBiprod : Q (Opposite.op (X₁ ⊞ X₂)) :=
      Q.prop_of_iso (biprod.opIso X₁ X₂ ≪≫ biprod.isoProd (Opposite.op X₁) (Opposite.op X₂)).symm
        (Q.prop_prod _ _ (p.prop_diag_obj ⟨.left⟩) (p.prop_diag_obj ⟨.right⟩))
    let eX : X₁ ⨯ X₂ ≅ X :=
      limit.isoLimitCone ⟨_, (IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).symm p.isLimit⟩
    exact Q.unop.prop_of_iso (biprod.isoProd X₁ X₂ ≪≫ eX) hBiprod

private lemma op_binaryProductsClosure (R : ObjectProperty C) :
    R.binaryProductsClosure.op = R.op.binaryProductsClosure := by
  have := isClosedUnderBinaryProducts_op R.binaryProductsClosure
  have := isClosedUnderBinaryProducts_unop R.op.binaryProductsClosure
  refine le_antisymm ?_ (limitsClosure_le (op_monotone (R.le_limitsClosure _)))
  rw [← unop_monotone_iff, unop_op]
  exact limitsClosure_le (unop_monotone (R.op.le_limitsClosure _))

private lemma extensionProduct_op (P₁ P₂ : ObjectProperty C) :
    extensionProduct P₁.op P₂.op = (extensionProduct P₂ P₁).op := by
  ext ⟨X⟩
  exact ⟨fun ⟨Y', Z', _, _, _, hT, hY, hZ⟩ ↦
      ⟨Z'.unop, Y'.unop, _, _, _, unop_distinguished _ hT, hZ, hY⟩,
    fun ⟨Z, Y, _, _, _, hT, hZ, hY⟩ ↦
      ⟨Opposite.op Y, Opposite.op Z, _, _, _, op_distinguished _ hT, hY, hZ⟩⟩

/-- **Opposite duality of thickenings**: `(P.op).thickening n = (P.thickening n).op` in a
triangulated category. -/
theorem thickening_op_eq [IsTriangulated C] (P : ObjectProperty C) (n : ℕ) :
    (P.op).thickening n = (P.thickening n).op := by
  induction n with
  | zero => ext ⟨X⟩; exact ⟨IsZero.unop, IsZero.op⟩
  | succ n ih =>
    have h1 : (P.op).thickening 1 = (P.thickening 1).op := by
      rw [thickening_one, thickening_one, op_retractClosure, op_binaryProductsClosure,
        op_shiftClosure]
    cases n with
    | zero => exact h1
    | succ k =>
      rw [thickening_succ_succ, h1, ih, extensionProduct_op, ← op_retractClosure,
        ← thickening_succ_succ']

/-- Membership equivalence `(P.op).thickening n (Opposite.op X) ↔ P.thickening n X`. -/
@[simp, grind =]
theorem thickening_op_iff [IsTriangulated C] (P : ObjectProperty C) (n : ℕ) (X : C) :
    (P.op).thickening n (Opposite.op X) ↔ P.thickening n X := by rw [thickening_op_eq]; rfl

/-- **Avramov–Buchweitz–Iyengar–Miller opposite invariance of `triangLevel`**. -/
@[simp, grind =]
theorem triangLevel_op_eq [IsTriangulated C] (P : ObjectProperty C) (E : C) :
    (P.op).triangLevel (Opposite.op E) = P.triangLevel E := by
  simp only [triangLevel_def, thickening_op_iff]

end ObjectProperty

namespace Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Avramov–Buchweitz–Iyengar–Miller opposite invariance of `objLevel`**. -/
@[simp, grind =]
theorem objLevel_op_eq [IsTriangulated C] (G E : C) :
    objLevel (Opposite.op G) (Opposite.op E) = objLevel G E := by
  rw [objLevel_def, ← ObjectProperty.op_singleton, ObjectProperty.triangLevel_op_eq, objLevel_def]

/-- **Contravariant equivalence invariance of `objLevel`** along `e : C ≌ Dᵒᵖ`. -/
theorem objLevel_contraEquiv_eq {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
    (e : C ≌ Dᵒᵖ) [e.functor.CommShift ℤ] [e.functor.IsTriangulated] (G E : C) :
    objLevel (e.functor.obj G).unop (e.functor.obj E).unop = objLevel G E := by
  rw [← objLevel_op_eq (e.functor.obj G).unop (e.functor.obj E).unop, Opposite.op_unop,
    Opposite.op_unop, objLevel_equiv_eq e G E]

end Triangulated

end OppositeInvariance

/-! ### 6. Local endomorphism ring direct-summand rigidity (Lank–Venkatesh) -/

namespace Triangulated

section LocalEndomorphismRigidity

/-- In a preadditive category, if `End A` is a local ring and `A` is a retract of `Y₁ ⊞ Y₂`, then
`A` is a retract of `Y₁` or a retract of `Y₂`. -/
theorem retract_left_or_right_of_retract_biprod {C : Type u} [Category.{v} C] [Preadditive C]
    {A Y₁ Y₂ : C} [HasBinaryBiproduct Y₁ Y₂] [IsLocalRing (End A)] (r : Retract A (Y₁ ⊞ Y₂)) :
    Nonempty (Retract A Y₁) ∨ Nonempty (Retract A Y₂) := by
  let u₁ : End A := End.of (r.i ≫ biprod.fst ≫ biprod.inl ≫ r.r)
  let u₂ : End A := End.of (r.i ≫ biprod.snd ≫ biprod.inr ≫ r.r)
  have hsum : u₁ + u₂ = 1 := by
    ext; dsimp [u₁, u₂]
    calc
      r.i ≫ biprod.fst ≫ biprod.inl ≫ r.r + r.i ≫ biprod.snd ≫ biprod.inr ≫ r.r
        = r.i ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ r.r := by
            simp only [comp_add, add_comp, assoc]
      _ = 𝟙 A := by rw [biprod.total, id_comp, r.retract]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hu₁ | hu₂
  · have : IsIso u₁.asHom := (isUnit_iff_isIso u₁).mp hu₁
    have hinv := IsIso.hom_inv_id u₁.asHom
    exact Or.inl ⟨⟨r.i ≫ biprod.fst, biprod.inl ≫ r.r ≫ inv u₁.asHom,
      by dsimp [u₁] at hinv ⊢; simpa only [assoc] using hinv⟩⟩
  · have : IsIso u₂.asHom := (isUnit_iff_isIso u₂).mp hu₂
    have hinv := IsIso.hom_inv_id u₂.asHom
    exact Or.inr ⟨⟨r.i ≫ biprod.snd, biprod.inr ≫ r.r ≫ inv u₂.asHom,
      by dsimp [u₂] at hinv ⊢; simpa only [assoc] using hinv⟩⟩

private lemma exists_retract_of_binaryProductsClosure_of_isLocalRing_end {C : Type u}
    [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] {A : C} [IsLocalRing (End A)]
    {Q : ObjectProperty C} {Y : C} (hY : Q.binaryProductsClosure Y) (r : Retract A Y) :
    ∃ Z : C, Q Z ∧ Nonempty (Retract A Z) := by
  induction hY generalizing A with
  | of_mem Y hQY => exact ⟨Y, hQY, ⟨r⟩⟩
  | of_isoClosure e _ ih => exact ih (r.trans e.symm.retract)
  | of_limitPresentation pres _ ih =>
    let eLim : pres.diag.obj ⟨.left⟩ ⨯ pres.diag.obj ⟨.right⟩ ≅ _ := limit.isoLimitCone
      ⟨_, (IsLimit.postcomposeHomEquiv (diagramIsoPair pres.diag) _).symm pres.isLimit⟩
    rcases retract_left_or_right_of_retract_biprod
        (r.trans (eLim.symm ≪≫ (biprod.isoProd _ _).symm).retract) with hr₁ | hr₂
    · obtain ⟨r₁⟩ := hr₁; exact ih ⟨.left⟩ r₁
    · obtain ⟨r₂⟩ := hr₂; exact ih ⟨.right⟩ r₂

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lank–Venkatesh local endomorphism ring direct-summand rigidity**: if `End A` is a local ring
and `A` belongs to `P.thickening 1`, then `A` is a retract of `B⟦n⟧` for some `B` satisfying `P B`
and `n : ℤ`. -/
theorem exists_retract_shift_of_isLocalRing_end {A : C} [IsLocalRing (End A)]
    {P : ObjectProperty C} (hA : P.thickening 1 A) :
    ∃ (B : C) (_ : P B) (n : ℤ), Nonempty (Retract A (B⟦n⟧)) := by
  rw [ObjectProperty.thickening_one] at hA
  obtain ⟨Y, hY, ⟨r⟩⟩ := hA
  obtain ⟨Z, ⟨B, n, eZ, hPB⟩, ⟨rZ⟩⟩ :=
    exists_retract_of_binaryProductsClosure_of_isLocalRing_end hY r
  exact ⟨B, hPB, n, ⟨rZ.trans eZ.retract⟩⟩

/-- Single-generator specialization of `exists_retract_shift_of_isLocalRing_end`. -/
theorem exists_retract_shift_singleton_of_isLocalRing_end {A B : C} [IsLocalRing (End A)]
    (hA : (ObjectProperty.singleton B).thickening 1 A) :
    ∃ n : ℤ, Nonempty (Retract A (B⟦n⟧)) := by
  obtain ⟨B', hB', n, hr⟩ := exists_retract_shift_of_isLocalRing_end hA
  obtain rfl := (ObjectProperty.singleton_iff B B').mp hB'
  exact ⟨n, hr⟩

end LocalEndomorphismRigidity

/-! ### 7. Domain-authentic `[Nontrivial]` witnesses in `DerivedCategory (ModuleCat.{0} ℤ)` -/

section DerivedIntWitnesses

open DerivedCategory

private abbrev zmod2ToZmod4Linear : ZMod 2 →ₗ[ℤ] ZMod 4 :=
  (AddMonoidHom.mk' (fun x : ZMod 2 ↦ (2 : ZMod 4) * (x.val : ZMod 4)) fun a b ↦ by
    fin_cases a <;> fin_cases b <;> decide).toIntLinearMap

private abbrev zmod4ToZmod2Linear : ZMod 4 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toIntLinearMap

private lemma shortExact_zmod2_zmod4_zmod2 :
    (ModuleCat.shortComplexOfCompEqZero zmod2ToZmod4Linear zmod4ToZmod2Linear
      (by ext x; fin_cases x <;> decide)).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro y; fin_cases y
    · exact iff_of_true rfl ⟨0, rfl⟩
    · refine iff_of_false (by decide) fun ⟨x, hx⟩ ↦ ?_
      change zmod2ToZmod4Linear x = 1 at hx; fin_cases x <;> exact absurd hx (by decide)
    · exact iff_of_true rfl ⟨1, rfl⟩
    · refine iff_of_false (by decide) fun ⟨x, hx⟩ ↦ ?_
      change zmod2ToZmod4Linear x = 3 at hx; fin_cases x <;> exact absurd hx (by decide)
  · intro a b hab
    change zmod2ToZmod4Linear a = zmod2ToZmod4Linear b at hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  · intro y; fin_cases y
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)]

/-- In `DerivedCategory (ModuleCat.{0} ℤ)`, `ℤ[0]` has self-level `1`. -/
theorem objLevel_single_int_self :
    objLevel ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ))
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) = 1 := by
  refine objLevel_self_eq_one fun h0 ↦ ?_
  have hZ := IsZero.of_full_of_faithful_of_isZero (singleFunctor (ModuleCat.{0} ℤ) 0) _ h0
  exact one_ne_zero (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (hZ.eq_of_src (𝟙 _) 0)) 1)

private def twoAnnihilated : ObjectProperty (DerivedCategory (ModuleCat.{0} ℤ)) :=
  fun X ↦ (2 : ℤ) • (𝟙 X : X ⟶ X) = 0

private instance : twoAnnihilated.IsStableUnderRetracts where
  of_retract r hY := by
    change (2 : ℤ) • 𝟙 _ = 0
    rw [← r.retract, ← comp_zsmul, ← id_comp r.r, ← zsmul_comp, hY, zero_comp, comp_zero]

private instance : twoAnnihilated.IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun X hX ↦ by
    change (2 : ℤ) • 𝟙 (X⟦a⟧) = 0
    rw [← (shiftFunctor _ a).map_id, ← Functor.map_zsmul, hX, Functor.map_zero]⟩

private instance : twoAnnihilated.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩; change (2 : ℤ) • 𝟙 X = 0
    refine p.isLimit.hom_ext fun j ↦ ?_
    have hj : (2 : ℤ) • 𝟙 (p.diag.obj j) = 0 := p.prop_diag_obj j
    rw [zero_comp, zsmul_comp, id_comp, ← comp_id (p.π.app j), ← comp_zsmul, hj, comp_zero]

/-- In `DerivedCategory (ModuleCat.{0} ℤ)`, `(ZMod 4)[0]` has level `2` relative to `(ZMod 2)[0]`.
-/
theorem objLevel_single_zmod2_zmod4 :
    objLevel ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2)))
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 4))) = 2 := by
  let S := singleFunctor (ModuleCat.{0} ℤ) 0
  let G := S.obj (ModuleCat.of ℤ (ZMod 2)); let E := S.obj (ModuleCat.of ℤ (ZMod 4))
  change objLevel G E = ((1 + 1 : ℕ) : ℕ∞)
  rw [objLevel_eq_natCast_succ_iff G E 1]
  refine ⟨?_, fun h1 ↦ ?_⟩
  · rw [(ObjectProperty.singleton G).thickening_succ_succ 0]
    exact ObjectProperty.le_retractClosure _ _ ⟨G, G, _, _, _,
      shortExact_zmod2_zmod4_zmod2.singleTriangle_distinguished, self_mem_thickening_one G,
      self_mem_thickening_one G⟩
  · have hG2 : twoAnnihilated G := by
      change (2 : ℤ) • 𝟙 (S.obj (ModuleCat.of ℤ (ZMod 2))) = 0
      rw [← S.map_id, ← S.map_zsmul, show (2 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 2)) = 0 by
        ext x; fin_cases x <;> decide, S.map_zero]
    have hsub : (ObjectProperty.singleton G).thickening 1 ≤ twoAnnihilated := by
      rw [ObjectProperty.thickening_one, ObjectProperty.retractClosure_le_iff]
      exact ObjectProperty.limitsClosure_le ((ObjectProperty.shiftClosure_le_iff _ _).2
        (ObjectProperty.singleton_le_iff.mpr hG2))
    have hE2 : (2 : ℤ) • 𝟙 (S.obj (ModuleCat.of ℤ (ZMod 4))) = 0 := hsub E h1
    rw [← S.map_id, ← S.map_zsmul, ← S.map_zero] at hE2
    exact absurd (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (S.map_injective hE2)) (1 : ZMod 4))
      (by decide)

/-- In `DerivedCategory (ModuleCat.{0} ℤ)`, `(ZMod 3)[0]` has infinite level (`⊤`) relative to
`(ZMod 2)[0]`. -/
theorem objLevel_single_zmod2_zmod3 :
    objLevel ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2)))
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 3))) = ⊤ := by
  let S := singleFunctor (ModuleCat.{0} ℤ) 0
  let G := S.obj (ModuleCat.of ℤ (ZMod 2)); let E := S.obj (ModuleCat.of ℤ (ZMod 3))
  rw [objLevel_eq_top_iff]
  intro henv
  have hG_tor : ObjectProperty.isStrictlyTorsion (Submonoid.powers (2 : ℤ)) G := by
    refine ⟨2, ⟨1, pow_one 2⟩, ?_⟩
    rw [← S.map_id, ← S.map_zsmul, show (2 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 2)) = 0 by
      ext x; fin_cases x <;> decide, S.map_zero]
  obtain ⟨s, ⟨k, rfl⟩, hs0⟩ := ((ObjectProperty.singleton G).triangEnvelope_le_iff.mpr
    (ObjectProperty.singleton_le_iff.mpr hG_tor)) E henv
  rw [← S.map_id, ← S.map_zsmul, ← S.map_zero] at hs0
  have hval : (((2 : ℤ) ^ k) • (1 : ZMod 3)) = 0 :=
    DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (S.map_injective hs0)) (1 : ZMod 3)
  have hcast : ((2 : ZMod 3) ^ k) = 0 := by simpa [zsmul_eq_mul] using hval
  exact ((isUnit_iff_exists_inv.mpr ⟨2, by decide⟩).pow k).ne_zero hcast

end DerivedIntWitnesses

end Triangulated

end CategoryTheory

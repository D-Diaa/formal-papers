module

public import PaperLib.Combinatorics.Matroid.CovectorComplex.Minors
public import Mathlib.Order.Height

/-!
# Conformal Order, Poset Rank and Corank, and Oriented Matroid Tope Determination

This module develops the conformal partial order on sign vectors and covector complexes, maximal
covectors, poset rank and corank, negation symmetry and its interplay with Face Symmetry `(FS)` and
Composition `(C)`, the equivalence between maximal covectors and full-support topes on loop-free
complexes, and Mandel's classical determination theorem characterizing the covectors of a finite
oriented matroid from its maximal covectors (or topes).

## Main declarations

- **Conformal order & poset carrier**: `CovectorComplex.ConformalLE`,
  `CovectorComplex.ConformalLT`, `CovectorComplex.Covers`, `CovectorComplex.CovectorPoset`,
  `CovectorComplex.CovectorPoset.instPartialOrder`, `CovectorComplex.CovectorPoset.isMax_iff`,
  `CovectorComplex.CovectorPoset.covBy_iff`, `CovectorComplex.CovectorPoset.isMin_zero`.
- **Maximal covectors, symmetry & poset invariants**: `CovectorComplex.maxCovectors`,
  `CovectorComplex.mem_maxCovectors_iff_not_covers`,
  `CovectorComplex.not_covers_iff_mem_maxCovectors`,
  `CovectorComplex.support_subset_maxCovector`, `CovectorComplex.support_eq_of_mem_maxCovectors`,
  `CovectorComplex.mem_maxCovectors_iff_support`, `CovectorComplex.maxCovectors_nonempty`,
  `CovectorComplex.maxCovectors_eq_topes_of_exists_isFullSupport`,
  `CovectorComplex.maxCovectors_eq_topes_of_forall_ne_zero`, `CovectorComplex.IsSymmetric`,
  `CovectorComplex.hasFaceSymmetry_iff_hasComposition_and_isSymmetric`,
  `CovectorComplex.mem_maxCovectors_neg`, `CovectorComplex.covectorRank`,
  `CovectorComplex.covectorCorank`, `CovectorComplex.complexRank`,
  `CovectorComplex.covectorRank_zero_iff`, `CovectorComplex.covectorCorank_zero_iff`,
  `CovectorComplex.covectorRank_lt_of_conformalLT`,
  `CovectorComplex.covectorCorank_lt_of_conformalLT`,
  `CovectorComplex.covectorRank_add_covectorCorank_le_complexRank`,
  `CovectorComplex.complexRank_univComplex`.
- **Mandel's theorem for oriented matroids**: `CovectorComplex.comp_mem_maxCovectors_of_mem`,
  `CovectorComplex.IsOrientedMatroid.mem_iff_forall_comp_mem_maxCovectors`,
  `CovectorComplex.IsOrientedMatroid.mem_iff_forall_comp_mem_topes`,
  `CovectorComplex.IsOrientedMatroid.eq_of_maxCovectors_eq`,
  `CovectorComplex.IsOrientedMatroid.eq_of_topes_eq`.
- **Benchmark examples & sharpness witnesses**:
  `CovectorComplex.maxCovectors_posTwoComplex_eq_topes`,
  `CovectorComplex.posTwoComplex_not_isOrientedMatroid_mandel_sharpness`,
  `CovectorComplex.loopFinTwoComplex`, `CovectorComplex.maxCovectors_ne_topes_loopFinTwoComplex`,
  `CovectorComplex.exists_isOrientedMatroid_maxCovectors_eq_topes`.
-/

public section

namespace PaperLib

namespace CovectorComplex

/-! ### 1. The Conformal Partial Order and Covering Relation -/

section ConformalOrder

variable {E : Type*}

private theorem signType_neg_eq_zero_iff (s : SignType) : -s = 0 ↔ s = 0 := by
  cases s <;> decide

private theorem signType_ne_neg_of_ne_zero {s : SignType} (hs : s ≠ 0) : s ≠ -s := by
  cases s <;> simp_all

/-- The **conformal partial order** `X ≤ Y` on sign vectors `E → SignType`: every nonzero
coordinate of `X` agrees with `Y`. -/
@[expose]
def ConformalLE (X Y : E → SignType) : Prop :=
  ∀ e, X e = 0 ∨ X e = Y e

/-- Definitional unfolding of `CovectorComplex.ConformalLE`. -/
theorem conformalLE_def (X Y : E → SignType) :
    ConformalLE X Y = ∀ e, X e = 0 ∨ X e = Y e := rfl

/-- Characterization of `CovectorComplex.ConformalLE`. -/
theorem conformalLE_iff (X Y : E → SignType) :
    ConformalLE X Y ↔ ∀ e, X e = 0 ∨ X e = Y e := Iff.rfl

/-- Reflexivity of the conformal order. -/
@[simp]
theorem conformalLE_refl (X : E → SignType) : ConformalLE X X :=
  fun _ ↦ Or.inr rfl

/-- Transitivity of the conformal order. -/
theorem conformalLE_trans {X Y Z : E → SignType} (hXY : ConformalLE X Y)
    (hYZ : ConformalLE Y Z) : ConformalLE X Z := by
  intro e
  rcases hXY e with hX0 | hXYe
  · exact Or.inl hX0
  · rcases hYZ e with hY0 | hYZe
    · exact Or.inl (hXYe.trans hY0)
    · exact Or.inr (hXYe.trans hYZe)

/-- Antisymmetry of the conformal order. -/
theorem conformalLE_antisymm {X Y : E → SignType} (hXY : ConformalLE X Y)
    (hYX : ConformalLE Y X) : X = Y := by
  ext e
  rcases hXY e with hX0 | hXYe
  · rcases hYX e with hY0 | hYXe
    · exact hX0.trans hY0.symm
    · exact hYXe.symm
  · exact hXYe

/-- The zero vector lies below every sign vector in the conformal order. -/
@[simp]
theorem zero_conformalLE (X : E → SignType) : ConformalLE 0 X :=
  fun _ ↦ Or.inl rfl

/-- Only `0` lies below `0` in the conformal order. -/
@[simp, grind =]
theorem conformalLE_zero_iff (X : E → SignType) : ConformalLE X 0 ↔ X = 0 :=
  ⟨fun hX ↦ conformalLE_antisymm hX (zero_conformalLE X), by rintro rfl; exact zero_conformalLE 0⟩

/-- Negation is an order automorphism of the conformal order. -/
@[simp, grind =]
theorem conformalLE_neg_iff (X Y : E → SignType) : ConformalLE (-X) (-Y) ↔ ConformalLE X Y := by
  simp only [conformalLE_iff, Pi.neg_apply, signType_neg_eq_zero_iff, neg_inj]

/-- Every sign vector `X` lies conformally below `comp X Y`. -/
theorem conformalLE_comp_left (X Y : E → SignType) : ConformalLE X (comp X Y) := by
  intro e
  by_cases hX : X e = 0
  · exact Or.inl hX
  · exact Or.inr (comp_apply_of_ne_zero Y hX).symm

/-- Every sign vector `X` lies conformally below `comp X (-Y)`. -/
theorem conformalLE_comp_neg_left (X Y : E → SignType) : ConformalLE X (comp X (-Y)) :=
  conformalLE_comp_left X (-Y)

/-- The conformal order implies subset inclusion of supports. -/
theorem support_subset_of_conformalLE {X Y : E → SignType} (h : ConformalLE X Y) :
    support X ⊆ support Y := by
  intro e he hYe
  rcases h e with hXe | hXYe
  · exact he hXe
  · exact he (hXYe.trans hYe)

/-- Conformal order expressed via support inclusion and agreement on the smaller support. -/
theorem conformalLE_iff_support_subset_and_eq (X Y : E → SignType) :
    ConformalLE X Y ↔ support X ⊆ support Y ∧ ∀ e ∈ support X, X e = Y e :=
  ⟨fun h ↦ ⟨support_subset_of_conformalLE h, fun e he ↦ (h e).resolve_left he⟩,
   fun ⟨_, heq⟩ e ↦ by by_cases hX : X e = 0 <;> [exact Or.inl hX; exact Or.inr (heq e hX)]⟩

/-- If `ConformalLE X Y`, then composing `X` with `Y` yields `Y`. -/
theorem ConformalLE.comp_eq_right {X Y : E → SignType} (h : ConformalLE X Y) :
    comp X Y = Y := by
  ext e
  by_cases hX : X e = 0
  · exact comp_apply_of_zero Y hX
  · rw [comp_apply_of_ne_zero Y hX]
    exact (h e).resolve_left hX

/-- Characterization of `ConformalLE X Y` by the identity `comp X Y = Y`. -/
theorem conformalLE_iff_comp_eq_right (X Y : E → SignType) :
    ConformalLE X Y ↔ comp X Y = Y :=
  ⟨ConformalLE.comp_eq_right, fun h e ↦ by
    by_cases hX : X e = 0
    · exact Or.inl hX
    · exact Or.inr (by rw [← h, comp_apply_of_ne_zero Y hX])⟩

/-- Comparable vectors in the conformal order have empty separator. -/
theorem separator_eq_empty_of_conformalLE {X Y : E → SignType} (h : ConformalLE X Y) :
    separator X Y = ∅ := by
  ext e
  simp only [mem_separator, Set.mem_empty_iff_false, iff_false, not_and]
  intro hopp hXe
  have hXY := (h e).resolve_left hXe
  rw [← hXY] at hopp
  exact signType_ne_neg_of_ne_zero hXe hopp

private theorem reorientVec_eq_iff {ε : E → SignType} (hε : IsFullSupport ε)
    (X Y : E → SignType) :
    (fun e ↦ ε e * X e) = (fun e ↦ ε e * Y e) ↔ X = Y := by
  refine ⟨fun h ↦ funext fun e ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmul := congrArg (ε e * ·) (congr_fun h e)
  simpa [← mul_assoc, hε.mul_self_apply e] using hmul

/-- Reorientation by a full-support sign vector preserves `ConformalLE`. -/
theorem conformalLE_reorient_iff {ε : E → SignType} (hε : IsFullSupport ε)
    (X Y : E → SignType) :
    ConformalLE (fun e ↦ ε e * X e) (fun e ↦ ε e * Y e) ↔ ConformalLE X Y := by
  simp only [conformalLE_iff]
  refine forall_congr' fun e ↦ ?_
  have hmul : ε e * X e = 0 ↔ X e = 0 :=
    ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (hε e), fun h ↦ by simp [h]⟩
  have heq : ε e * X e = ε e * Y e ↔ X e = Y e :=
    ⟨fun h ↦ by simpa [← mul_assoc, hε.mul_self_apply e] using congrArg (ε e * ·) h,
     fun h ↦ by simp [h]⟩
  rw [hmul, heq]

/-- Strict conformal order `X < Y`: `ConformalLE X Y` and `X ≠ Y`. -/
@[expose]
def ConformalLT (X Y : E → SignType) : Prop :=
  ConformalLE X Y ∧ X ≠ Y

/-- Definitional unfolding of `CovectorComplex.ConformalLT`. -/
theorem conformalLT_def (X Y : E → SignType) :
    ConformalLT X Y = (ConformalLE X Y ∧ X ≠ Y) := rfl

/-- Characterization of `CovectorComplex.ConformalLT`. -/
theorem conformalLT_iff (X Y : E → SignType) :
    ConformalLT X Y ↔ ConformalLE X Y ∧ X ≠ Y := Iff.rfl

/-- Irreflexivity of the strict conformal order. -/
theorem conformalLT_irrefl (X : E → SignType) : ¬ ConformalLT X X :=
  fun h ↦ h.2 rfl

/-- Asymmetry of the strict conformal order. -/
theorem conformalLT_asymm {X Y : E → SignType} (h : ConformalLT X Y) : ¬ ConformalLT Y X :=
  fun h' ↦ h.2 (conformalLE_antisymm h.1 h'.1)

/-- Transitivity of the strict conformal order. -/
theorem conformalLT_trans {X Y Z : E → SignType} (hXY : ConformalLT X Y)
    (hYZ : ConformalLT Y Z) : ConformalLT X Z :=
  ⟨conformalLE_trans hXY.1 hYZ.1, fun hXZ ↦
    hXY.2 (conformalLE_antisymm hXY.1 (hXZ ▸ hYZ.1))⟩

/-- Mixed transitivity `X ≤ Y < Z → X < Z`. -/
theorem conformalLT_of_conformalLE_of_conformalLT {X Y Z : E → SignType}
    (hXY : ConformalLE X Y) (hYZ : ConformalLT Y Z) : ConformalLT X Z :=
  ⟨conformalLE_trans hXY hYZ.1, fun hXZ ↦
    hYZ.2 (conformalLE_antisymm hYZ.1 (hXZ ▸ hXY))⟩

/-- Mixed transitivity `X < Y ≤ Z → X < Z`. -/
theorem conformalLT_of_conformalLT_of_conformalLE {X Y Z : E → SignType}
    (hXY : ConformalLT X Y) (hYZ : ConformalLE Y Z) : ConformalLT X Z :=
  ⟨conformalLE_trans hXY.1 hYZ, fun hXZ ↦
    hXY.2 (conformalLE_antisymm hXY.1 (hXZ ▸ hYZ))⟩

/-- Characterization of `ConformalLT` as `X ≤ Y ∧ ¬ (Y ≤ X)`. -/
theorem conformalLT_iff_le_not_le (X Y : E → SignType) :
    ConformalLT X Y ↔ ConformalLE X Y ∧ ¬ ConformalLE Y X :=
  ⟨fun ⟨hXY, hne⟩ ↦ ⟨hXY, fun hYX ↦ hne (conformalLE_antisymm hXY hYX)⟩,
   fun ⟨hXY, hnot⟩ ↦ ⟨hXY, fun hEq ↦ hnot (hEq ▸ conformalLE_refl X)⟩⟩

/-- Strict conformal order implies proper inclusion of supports. -/
theorem support_ssubset_of_conformalLT {X Y : E → SignType} (h : ConformalLT X Y) :
    support X ⊂ support Y := by
  refine ⟨support_subset_of_conformalLE h.1, fun hsub ↦ h.2 ?_⟩
  ext e
  by_cases hX : X e = 0
  · by_contra hY
    exact hsub (fun h0 ↦ hY (hX.trans h0.symm)) hX
  · exact (h.1 e).resolve_left hX

/-- Strict conformal order expressed via `ConformalLE` and proper support inclusion. -/
theorem conformalLT_iff_ssubset (X Y : E → SignType) :
    ConformalLT X Y ↔ ConformalLE X Y ∧ support X ⊂ support Y :=
  ⟨fun h ↦ ⟨h.1, support_ssubset_of_conformalLT h⟩,
   fun ⟨hLE, hss⟩ ↦ ⟨hLE, fun hEq ↦ hss.ne (hEq ▸ rfl)⟩⟩

/-- Negation is an order automorphism of the strict conformal order. -/
@[simp, grind =]
theorem conformalLT_neg_iff (X Y : E → SignType) : ConformalLT (-X) (-Y) ↔ ConformalLT X Y := by
  simp only [conformalLT_iff, conformalLE_neg_iff, ne_eq, neg_inj]

/-- Reorientation by a full-support sign vector preserves `ConformalLT`. -/
theorem conformalLT_reorient_iff {ε : E → SignType} (hε : IsFullSupport ε)
    (X Y : E → SignType) :
    ConformalLT (fun e ↦ ε e * X e) (fun e ↦ ε e * Y e) ↔ ConformalLT X Y := by
  simp only [conformalLT_iff, conformalLE_reorient_iff hε, ne_eq, reorientVec_eq_iff hε]

/-- The **covering relation** in a sign-vector family `L`: `Y` covers `X` in `L` when `X, Y ∈ L`,
`ConformalLT X Y`, and no element of `L` lies strictly between `X` and `Y`. -/
@[expose]
def Covers (L : Set (E → SignType)) (X Y : E → SignType) : Prop :=
  X ∈ L ∧ Y ∈ L ∧ ConformalLT X Y ∧
    ∀ Z ∈ L, ConformalLE X Z → ConformalLE Z Y → Z = X ∨ Z = Y

/-- Definitional unfolding of `CovectorComplex.Covers`. -/
theorem covers_def (L : Set (E → SignType)) (X Y : E → SignType) :
    Covers L X Y = (X ∈ L ∧ Y ∈ L ∧ ConformalLT X Y ∧
      ∀ Z ∈ L, ConformalLE X Z → ConformalLE Z Y → Z = X ∨ Z = Y) := rfl

/-- Characterization of `CovectorComplex.Covers`. -/
theorem covers_iff (L : Set (E → SignType)) (X Y : E → SignType) :
    Covers L X Y ↔ X ∈ L ∧ Y ∈ L ∧ ConformalLT X Y ∧
      ∀ Z ∈ L, ConformalLE X Z → ConformalLE Z Y → Z = X ∨ Z = Y := Iff.rfl

/-- Reorientation by a full-support sign vector preserves covering in `M.covectors`. -/
@[simp]
theorem covers_reorient_iff (M : CovectorComplex E) {ε : E → SignType} (hε : IsFullSupport ε)
    (X Y : E → SignType) :
    Covers (M.reorient ε hε).covectors X Y ↔
      Covers M.covectors (fun e ↦ ε e * X e) (fun e ↦ ε e * Y e) := by
  simp only [covers_iff, mem_covectors_iff, mem_reorient_iff, conformalLT_reorient_iff hε]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h Z hZ hXZ hZY
    have hZ' : (fun e ↦ ε e * Z e) ∈ M.reorient ε hε := by
      rw [mem_reorient_iff, hε.mul_mul_self Z]
      exact hZ
    have hXZ' : ConformalLE X (fun e ↦ ε e * Z e) := by
      rw [← conformalLE_reorient_iff hε]
      simpa [hε.mul_mul_self Z] using hXZ
    have hZY' : ConformalLE (fun e ↦ ε e * Z e) Y := by
      rw [← conformalLE_reorient_iff hε]
      simpa [hε.mul_mul_self Z] using hZY
    rcases h (fun e ↦ ε e * Z e) hZ' hXZ' hZY' with hEq | hEq
    · left; simpa [hε.mul_mul_self] using congrArg (fun W e ↦ ε e * W e) hEq
    · right; simpa [hε.mul_mul_self] using congrArg (fun W e ↦ ε e * W e) hEq
  · intro h Z hZ hXZ hZY
    rcases h (fun e ↦ ε e * Z e) hZ ((conformalLE_reorient_iff hε _ _).mpr hXZ)
        ((conformalLE_reorient_iff hε _ _).mpr hZY) with hEq | hEq
    · left; simpa [hε.mul_mul_self] using congrArg (fun W e ↦ ε e * W e) hEq
    · right; simpa [hε.mul_mul_self] using congrArg (fun W e ↦ ε e * W e) hEq

/-- Wrapper subtype equipping the covectors of `M` with the conformal partial order `ConformalLE`,
distinct from `Pi.partialOrder` on `E → SignType`. -/
@[expose]
def CovectorPoset (M : CovectorComplex E) : Type _ :=
  {X : E → SignType // X ∈ M}

namespace CovectorPoset

/-- Construct an element of `CovectorPoset M` from a sign vector `X` and `hX : X ∈ M`. -/
@[expose]
def mk {M : CovectorComplex E} (X : E → SignType) (hX : X ∈ M) : CovectorPoset M :=
  ⟨X, hX⟩

/-- The underlying sign vector of an element of `CovectorPoset M`. -/
@[expose]
def val {M : CovectorComplex E} (x : CovectorPoset M) : E → SignType :=
  Subtype.val x

/-- Proof that the underlying sign vector of `x : CovectorPoset M` belongs to `M`. -/
theorem mem {M : CovectorComplex E} (x : CovectorPoset M) : x.val ∈ M :=
  Subtype.mem x

/-- Extensionality for `CovectorPoset M`. -/
@[ext]
theorem ext {M : CovectorComplex E} {x y : CovectorPoset M} (h : x.val = y.val) : x = y :=
  Subtype.ext h

/-- Evaluation of `CovectorPoset.mk` under `CovectorPoset.val`. -/
@[simp, grind =]
theorem val_mk {M : CovectorComplex E} (X : E → SignType) (hX : X ∈ M) :
    (CovectorPoset.mk X hX).val = X := rfl

/-- Reconstructing `x : CovectorPoset M` from `x.val` and `x.mem`. -/
@[simp]
theorem mk_val {M : CovectorComplex E} (x : CovectorPoset M) :
    CovectorPoset.mk x.val x.mem = x := rfl

/-- The partial order on `CovectorPoset M` induced by `ConformalLE`. -/
instance instPartialOrder (M : CovectorComplex E) : PartialOrder (CovectorPoset M) where
  le x y := ConformalLE x.val y.val
  lt x y := ConformalLT x.val y.val
  le_refl x := conformalLE_refl x.val
  le_trans _ _ _ hxy hyz := conformalLE_trans hxy hyz
  lt_iff_le_not_ge x y := conformalLT_iff_le_not_le x.val y.val
  le_antisymm _ _ hxy hyx := CovectorPoset.ext (conformalLE_antisymm hxy hyx)

/-- Finiteness of `CovectorPoset M` on a finite ground type `E`. -/
instance instFinite [Finite E] (M : CovectorComplex E) : Finite (CovectorPoset M) :=
  Subtype.finite

/-- Characterization of `≤` on `CovectorPoset M` in terms of `ConformalLE`. -/
@[simp, grind =]
theorem le_iff {M : CovectorComplex E} (x y : CovectorPoset M) :
    x ≤ y ↔ ConformalLE x.val y.val := Iff.rfl

/-- Characterization of `<` on `CovectorPoset M` in terms of `ConformalLT`. -/
@[simp, grind =]
theorem lt_iff {M : CovectorComplex E} (x y : CovectorPoset M) :
    x < y ↔ ConformalLT x.val y.val := Iff.rfl

/-- Characterization of the covering relation `⋖` in `CovectorPoset M`. -/
@[simp, grind =]
theorem covBy_iff {M : CovectorComplex E} (x y : CovectorPoset M) :
    x ⋖ y ↔ Covers M.covectors x.val y.val := by
  constructor
  · rintro ⟨hxy, hno⟩
    refine ⟨x.mem, y.mem, hxy, fun Z hZ hxZ hZy ↦ ?_⟩
    by_contra hne
    push Not at hne
    exact hno (c := CovectorPoset.mk Z hZ) ⟨hxZ, Ne.symm hne.1⟩ ⟨hZy, hne.2⟩
  · rintro ⟨-, -, hxy, hcov⟩
    refine ⟨hxy, fun z hxz hzy ↦ ?_⟩
    rcases hcov z.val z.mem hxz.1 hzy.1 with hzx | hzy'
    · exact hxz.2 hzx.symm
    · exact hzy.2 hzy'

/-- In an oriented matroid `M`, the zero covector is minimal in `CovectorPoset M`. -/
theorem isMin_zero {M : CovectorComplex E} (hM : M.IsOrientedMatroid) :
    IsMin (CovectorPoset.mk 0 hM) :=
  fun y _ ↦ zero_conformalLE y.val

end CovectorPoset

end ConformalOrder

/-! ### 2. Maximal Covectors, Symmetry, Rank, and Corank -/

section MaximalAndRank

variable {E : Type*}

/-- The set of **maximal covectors** of `M` with respect to the conformal partial order. -/
@[expose]
def maxCovectors (M : CovectorComplex E) : Set (E → SignType) :=
  {Y ∈ M.covectors | ∀ Z ∈ M, ConformalLE Y Z → Z = Y}

/-- Definitional unfolding of `CovectorComplex.maxCovectors`. -/
theorem maxCovectors_def (M : CovectorComplex E) :
    M.maxCovectors = {Y ∈ M.covectors | ∀ Z ∈ M, ConformalLE Y Z → Z = Y} := rfl

/-- Membership characterization for `CovectorComplex.maxCovectors`. -/
@[grind =]
theorem mem_maxCovectors_iff (M : CovectorComplex E) (Y : E → SignType) :
    Y ∈ M.maxCovectors ↔ Y ∈ M ∧ ∀ Z ∈ M, ConformalLE Y Z → Z = Y := Iff.rfl

/-- Every maximal covector of `M` belongs to `M`. -/
theorem maxCovectors_subset_covectors (M : CovectorComplex E) : M.maxCovectors ⊆ M.covectors :=
  fun _ h ↦ h.1

/-- An element of `CovectorPoset M` is poset-maximal iff its sign vector belongs to
`M.maxCovectors`. -/
@[simp, grind =]
theorem CovectorPoset.isMax_iff {M : CovectorComplex E} (x : CovectorPoset M) :
    IsMax x ↔ x.val ∈ M.maxCovectors := by
  constructor
  · intro hx
    refine ⟨x.mem, fun Z hZ hxZ ↦ ?_⟩
    exact conformalLE_antisymm (hx (b := CovectorPoset.mk Z hZ) hxZ) hxZ
  · intro hx y hxy
    change ConformalLE y.val x.val
    rw [hx.2 y.val y.mem hxy]
    exact conformalLE_refl x.val

private theorem support_ncard_lt_of_conformalLT [Finite E] {X Y : E → SignType}
    (h : ConformalLT X Y) : (support X).ncard < (support Y).ncard :=
  Set.ncard_lt_ncard (support_ssubset_of_conformalLT h) (Set.toFinite _)

/-- On a finite ground type `E`, a covector `Y ∈ M` has no cover in `M` iff it belongs to
`M.maxCovectors`. -/
theorem not_covers_iff_mem_maxCovectors [Finite E] {M : CovectorComplex E} {Y : E → SignType}
    (hY : Y ∈ M) :
    (¬ ∃ Z ∈ M, Covers M.covectors Y Z) ↔ Y ∈ M.maxCovectors := by
  classical
  constructor
  · intro hnocov
    refine ⟨hY, fun W hW hYW ↦ ?_⟩
    by_contra hne
    have := Fintype.ofFinite E
    let S : Finset (E → SignType) := Finset.univ.filter (fun Z ↦ Z ∈ M ∧ ConformalLT Y Z)
    have hSne : S.Nonempty :=
      ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ W, hW, ⟨hYW, Ne.symm hne⟩⟩⟩
    obtain ⟨Z, hZS, hZmin⟩ := Finset.exists_min_image S (fun Z ↦ (support Z).ncard) hSne
    obtain ⟨hZM, hYZ⟩ := (Finset.mem_filter.mp hZS).2
    refine hnocov ⟨Z, hZM, hY, hZM, hYZ, fun U hU hYU hUZ ↦ ?_⟩
    by_contra hUne
    push Not at hUne
    have hUS : U ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU, ⟨hYU, Ne.symm hUne.1⟩⟩
    have hlt := support_ncard_lt_of_conformalLT ⟨hUZ, hUne.2⟩
    exact absurd hlt (not_lt_of_ge (hZmin U hUS))
  · rintro hYmax ⟨Z, hZM, -, -, hYZ, -⟩
    exact hYZ.2 (hYmax.2 Z hZM hYZ.1).symm

/-- Characterization of `M.maxCovectors` on a finite ground type `E` in terms of nonexistence of a
covering covector. -/
theorem mem_maxCovectors_iff_not_covers [Finite E] (M : CovectorComplex E) (Y : E → SignType) :
    Y ∈ M.maxCovectors ↔ Y ∈ M ∧ ¬ ∃ Z ∈ M, Covers M.covectors Y Z :=
  ⟨fun hY ↦ ⟨hY.1, (not_covers_iff_mem_maxCovectors hY.1).mpr hY⟩,
   fun ⟨hY, hno⟩ ↦ (not_covers_iff_mem_maxCovectors hY).mp hno⟩

/-- For an arbitrary ground type `E`, the support of every covector `W ∈ M` is contained in the
support of every maximal covector `T ∈ M.maxCovectors`. -/
theorem support_subset_maxCovector {M : CovectorComplex E} {W T : E → SignType}
    (hW : W ∈ M) (hT : T ∈ M.maxCovectors) : support W ⊆ support T := by
  have hcomp_eq : comp T W = T :=
    hT.2 (comp T W) (M.comp_mem hT.1 hW) (conformalLE_comp_left T W)
  have hsub : support W ⊆ support (comp T W) := by
    rw [support_comp]
    exact Set.subset_union_right
  rwa [hcomp_eq] at hsub

/-- All maximal covectors of a covector complex `M` have the exact same support. -/
theorem support_eq_of_mem_maxCovectors {M : CovectorComplex E} {T₁ T₂ : E → SignType}
    (h₁ : T₁ ∈ M.maxCovectors) (h₂ : T₂ ∈ M.maxCovectors) :
    support T₁ = support T₂ :=
  Set.Subset.antisymm (support_subset_maxCovector h₁.1 h₂) (support_subset_maxCovector h₂.1 h₁)

/-- Given a maximal covector `T₀ ∈ M.maxCovectors`, a covector `Y` is maximal iff `Y ∈ M` and
`support Y = support T₀`. -/
theorem mem_maxCovectors_iff_support {M : CovectorComplex E} {T₀ : E → SignType}
    (hT₀ : T₀ ∈ M.maxCovectors) (Y : E → SignType) :
    Y ∈ M.maxCovectors ↔ Y ∈ M ∧ support Y = support T₀ := by
  refine ⟨fun hY ↦ ⟨hY.1, support_eq_of_mem_maxCovectors hY hT₀⟩, fun ⟨hY, hsupp⟩ ↦ ?_⟩
  refine ⟨hY, fun Z hZ hYZ ↦ ?_⟩
  have hZsub : support Z ⊆ support Y := hsupp ▸ support_subset_maxCovector hZ hT₀
  ext e
  by_cases hYe : Y e = 0
  · by_contra hZe
    exact hZsub (fun h0 ↦ hZe (h0.trans hYe.symm)) hYe
  · exact ((hYZ e).resolve_left hYe).symm

/-- On a finite ground type `E`, every covector `X ∈ M` lies conformally below a maximal
covector of `M`. -/
theorem exists_maxCovector_conformalLE [Finite E] {M : CovectorComplex E} {X : E → SignType}
    (hX : X ∈ M) : ∃ T ∈ M.maxCovectors, ConformalLE X T := by
  classical
  have := Fintype.ofFinite E
  let S : Finset (E → SignType) := Finset.univ.filter (fun Z ↦ Z ∈ M ∧ ConformalLE X Z)
  have hSne : S.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX, conformalLE_refl X⟩⟩
  obtain ⟨T, hTS, hTmax⟩ := Finset.exists_max_image S (fun Z ↦ (support Z).ncard) hSne
  obtain ⟨hTM, hXT⟩ := (Finset.mem_filter.mp hTS).2
  refine ⟨T, ⟨hTM, fun W hW hTW ↦ ?_⟩, hXT⟩
  by_contra hne
  have hWS : W ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ W, hW, conformalLE_trans hXT hTW⟩
  have hlt := support_ncard_lt_of_conformalLT ⟨hTW, Ne.symm hne⟩
  exact absurd hlt (not_lt_of_ge (hTmax W hWS))

/-- Every nonempty covector complex on a finite ground type `E` possesses at least one maximal
covector. -/
theorem maxCovectors_nonempty [Finite E] {M : CovectorComplex E} (hne : M.covectors.Nonempty) :
    M.maxCovectors.Nonempty := by
  obtain ⟨X, hX⟩ := hne
  obtain ⟨T, hT, -⟩ := exists_maxCovector_conformalLE hX
  exact ⟨T, hT⟩

/-- Every full-support covector (tope) of `M` is poset-maximal. -/
theorem topes_subset_maxCovectors (M : CovectorComplex E) : M.topes ⊆ M.maxCovectors := by
  rintro T ⟨hT, hfull⟩
  exact ⟨hT, fun Z _ hTZ ↦ funext fun e ↦ ((hTZ e).resolve_left (hfull e)).symm⟩

/-- If `M` contains at least one full-support covector, then its maximal covectors coincide with
its topes. -/
theorem maxCovectors_eq_topes_of_exists_isFullSupport {M : CovectorComplex E}
    (hex : ∃ T₀ ∈ M, IsFullSupport T₀) :
    M.maxCovectors = M.topes := by
  obtain ⟨T₀, hT₀, hfull⟩ := hex
  have hT₀max : T₀ ∈ M.maxCovectors := topes_subset_maxCovectors M ⟨hT₀, hfull⟩
  refine Set.Subset.antisymm (fun Y hY ↦ ⟨hY.1, fun e ↦ ?_⟩) (topes_subset_maxCovectors M)
  have he : e ∈ support T₀ := hfull e
  rwa [← support_eq_of_mem_maxCovectors hY hT₀max] at he

/-- If every coordinate `e : E` is nonzero on some covector of `M`, then
`M.maxCovectors = M.topes`. -/
theorem maxCovectors_eq_topes_of_forall_ne_zero {M : CovectorComplex E}
    (hsupp : ∀ e : E, ∃ X ∈ M, X e ≠ 0) :
    M.maxCovectors = M.topes := by
  refine Set.Subset.antisymm (fun Y hY ↦ ⟨hY.1, fun e ↦ ?_⟩) (topes_subset_maxCovectors M)
  obtain ⟨X, hX, hXe⟩ := hsupp e
  exact support_subset_maxCovector hX hY hXe

/-- On a finite ground type `E`, a nonempty covector complex satisfies `M.maxCovectors = M.topes`
iff every coordinate is nonzero on at least one covector of `M`. -/
theorem maxCovectors_eq_topes_iff_forall_ne_zero [Finite E] {M : CovectorComplex E}
    (hne : M.covectors.Nonempty) :
    M.maxCovectors = M.topes ↔ ∀ e : E, ∃ X ∈ M, X e ≠ 0 := by
  refine ⟨fun heq e ↦ ?_, maxCovectors_eq_topes_of_forall_ne_zero⟩
  obtain ⟨T, hT⟩ := maxCovectors_nonempty hne
  have hTtope : T ∈ M.topes := heq ▸ hT
  exact ⟨T, hTtope.1, hTtope.2 e⟩

/-- On a finite ground type `E`, a nonempty covector complex satisfies `M.maxCovectors = M.topes`
iff `M.topes.Nonempty`. -/
theorem maxCovectors_eq_topes_iff_topes_nonempty [Finite E] {M : CovectorComplex E}
    (hne : M.covectors.Nonempty) :
    M.maxCovectors = M.topes ↔ M.topes.Nonempty :=
  ⟨fun heq ↦ by simpa [heq] using maxCovectors_nonempty hne,
   fun ⟨T, hT⟩ ↦ maxCovectors_eq_topes_of_exists_isFullSupport ⟨T, hT.1, hT.2⟩⟩

/-- In every simple covector complex, maximal covectors coincide with topes. -/
theorem IsSimple.maxCovectors_eq_topes {M : CovectorComplex E} (hM : M.IsSimple) :
    M.maxCovectors = M.topes := by
  refine maxCovectors_eq_topes_of_forall_ne_zero fun e ↦ ?_
  obtain ⟨X, hX, hXe⟩ := hM.1 e 1
  exact ⟨X, hX, by simp [hXe]⟩

private def reorientRelIso {E : Type*} {ε : E → SignType} (hε : IsFullSupport ε) :
    (ConformalLT (E := E)) ≃r (ConformalLT (E := E)) where
  toFun Z e := ε e * Z e
  invFun Z e := ε e * Z e
  left_inv := hε.mul_mul_self
  right_inv := hε.mul_mul_self
  map_rel_iff' := conformalLT_reorient_iff hε _ _

/-- Maximal covectors of a reorientation `M.reorient ε hε` are the reoriented maximal covectors
of `M`. -/
@[simp, grind =]
theorem maxCovectors_reorient (M : CovectorComplex E) {ε : E → SignType} (hε : IsFullSupport ε) :
    (M.reorient ε hε).maxCovectors = {X | (fun e ↦ ε e * X e) ∈ M.maxCovectors} := by
  ext X
  simp only [mem_maxCovectors_iff, mem_reorient_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h Z hZ hXZ ↦ ?_, fun h Z hZ hXZ ↦ ?_⟩
  · have hZ' : (fun e ↦ ε e * Z e) ∈ M.reorient ε hε := by
      rw [mem_reorient_iff, hε.mul_mul_self Z]
      exact hZ
    have hXZ' : ConformalLE X (fun e ↦ ε e * Z e) := by
      rw [← conformalLE_reorient_iff hε]
      simpa [hε.mul_mul_self Z] using hXZ
    simpa [hε.mul_mul_self] using congrArg (fun W e ↦ ε e * W e) (h _ hZ' hXZ')
  · have hEq := h (fun e ↦ ε e * Z e) hZ ((conformalLE_reorient_iff hε X Z).mpr hXZ)
    simpa [hε.mul_mul_self] using congrArg (fun W e ↦ ε e * W e) hEq

/-- Symmetry predicate for a sign-vector family `L`: closure under global sign negation. -/
@[expose]
def IsSymmetric (L : Set (E → SignType)) : Prop :=
  ∀ X ∈ L, -X ∈ L

/-- Definitional unfolding of `CovectorComplex.IsSymmetric`. -/
theorem isSymmetric_def (L : Set (E → SignType)) :
    IsSymmetric L = ∀ X ∈ L, -X ∈ L := rfl

/-- Characterization of `CovectorComplex.IsSymmetric`. -/
theorem isSymmetric_iff (L : Set (E → SignType)) :
    IsSymmetric L ↔ ∀ X ∈ L, -X ∈ L := Iff.rfl

/-- Composition `(C)` together with negation symmetry implies Face Symmetry `(FS)`. -/
theorem hasFaceSymmetry_of_hasComposition_of_isSymmetric {L : Set (E → SignType)}
    (hC : HasComposition L) (hSym : IsSymmetric L) : HasFaceSymmetry L :=
  fun X hX Y hY ↦ hC X hX (-Y) (hSym Y hY)

/-- When `0 ∈ L`, Face Symmetry `(FS)` is equivalent to Composition `(C)` together with negation
symmetry. -/
theorem hasFaceSymmetry_iff_hasComposition_and_isSymmetric {L : Set (E → SignType)}
    (h0 : (0 : E → SignType) ∈ L) :
    HasFaceSymmetry L ↔ HasComposition L ∧ IsSymmetric L :=
  ⟨fun hFS ↦ ⟨hasComposition_of_hasFaceSymmetry hFS, fun _ hX ↦ neg_mem_of_zero_mem hFS h0 hX⟩,
   fun ⟨hC, hSym⟩ ↦ hasFaceSymmetry_of_hasComposition_of_isSymmetric hC hSym⟩

/-- In an oriented matroid, maximal covectors are closed under sign negation. -/
theorem mem_maxCovectors_neg {M : CovectorComplex E} (hM : M.IsOrientedMatroid)
    {T : E → SignType} (hT : T ∈ M.maxCovectors) : -T ∈ M.maxCovectors := by
  refine ⟨hM.neg_mem hT.1, fun Z hZ hTZ ↦ ?_⟩
  have hZneg : ConformalLE T (-Z) := by
    rw [← conformalLE_neg_iff, neg_neg]
    exact hTZ
  simpa using congrArg Neg.neg (hT.2 (-Z) (hM.neg_mem hZ) hZneg)

/-- In an oriented matroid, `-T ∈ M.maxCovectors ↔ T ∈ M.maxCovectors`. -/
theorem mem_maxCovectors_neg_iff {M : CovectorComplex E} (hM : M.IsOrientedMatroid)
    (T : E → SignType) :
    -T ∈ M.maxCovectors ↔ T ∈ M.maxCovectors :=
  ⟨fun h ↦ by simpa using mem_maxCovectors_neg hM h, mem_maxCovectors_neg hM⟩

/-- The **poset rank** (lower chain height) of a sign vector `X` in `M`: the `ℕ` truncation of the
maximum cardinality of a strict conformal chain in `{Y ∈ M.covectors | ConformalLT Y X}`. -/
@[expose] noncomputable def covectorRank (M : CovectorComplex E) (X : E → SignType) : ℕ :=
  (({Y ∈ M.covectors | ConformalLT Y X}).chainHeight ConformalLT).toNat

/-- Definitional unfolding of `CovectorComplex.covectorRank`. -/
theorem covectorRank_def (M : CovectorComplex E) (X : E → SignType) :
    M.covectorRank X =
      (({Y ∈ M.covectors | ConformalLT Y X}).chainHeight ConformalLT).toNat := rfl

/-- A sign vector `X` has poset rank `0` in `M` iff no covector of `M` lies strictly below `X`. -/
theorem covectorRank_zero_iff [Finite E] (M : CovectorComplex E) (X : E → SignType) :
    M.covectorRank X = 0 ↔ ∀ Y ∈ M, ¬ ConformalLT Y X := by
  let s : Set (E → SignType) := {Y ∈ M.covectors | ConformalLT Y X}
  have hne_top : s.chainHeight ConformalLT ≠ ⊤ :=
    Set.chainHeight_ne_top_of_finite s _ (Set.toFinite s)
  change (s.chainHeight ConformalLT).toNat = 0 ↔ ∀ Y ∈ M, ¬ ConformalLT Y X
  rw [ENat.toNat_eq_zero, or_iff_left hne_top, Set.chainHeight_eq_zero_iff,
    Set.eq_empty_iff_forall_notMem]
  simp [s]

/-- The zero sign vector always has poset rank `0` in `M`. -/
@[simp]
theorem covectorRank_zero [Finite E] (M : CovectorComplex E) : M.covectorRank 0 = 0 := by
  rw [covectorRank_zero_iff M 0]
  intro Y _ hY0
  exact hY0.2 (conformalLE_antisymm hY0.1 (zero_conformalLE Y))

/-- Strict conformal inequality between `X ∈ M` and `Y` strictly increases `covectorRank`. -/
theorem covectorRank_lt_of_conformalLT [Finite E] {M : CovectorComplex E}
    {X Y : E → SignType} (hX : X ∈ M) (hXY : ConformalLT X Y) :
    M.covectorRank X < M.covectorRank Y := by
  let sX : Set (E → SignType) := {Z ∈ M.covectors | ConformalLT Z X}
  let sY : Set (E → SignType) := {Z ∈ M.covectors | ConformalLT Z Y}
  have hsXfin : sX.Finite := Set.toFinite sX
  have hsYfin : sY.Finite := Set.toFinite sY
  obtain ⟨t, htSub, htEnc, htChain⟩ :=
    Set.exists_eq_chainHeight_of_finite sX ConformalLT hsXfin
  have hXnotMem : X ∉ t := fun hXt ↦ conformalLT_irrefl X (htSub hXt).2
  have hinsSub : insert X t ⊆ sY := by
    intro Z hZ
    rcases Set.mem_insert_iff.mp hZ with rfl | hZt
    · exact ⟨hX, hXY⟩
    · exact ⟨(htSub hZt).1, conformalLT_trans (htSub hZt).2 hXY⟩
  have hinsChain : IsChain ConformalLT (insert X t) :=
    htChain.insert fun Z hZt _ ↦ Or.inr (htSub hZt).2
  have hle : sX.chainHeight ConformalLT + 1 ≤ sY.chainHeight ConformalLT := by
    rw [← htEnc, ← Set.encard_insert_of_notMem hXnotMem]
    exact Set.encard_le_chainHeight_of_isChain sY (insert X t) hinsSub hinsChain
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (Set.chainHeight_ne_top_of_finite sX _ hsXfin)
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp (Set.chainHeight_ne_top_of_finite sY _ hsYfin)
  change (sX.chainHeight ConformalLT).toNat < (sY.chainHeight ConformalLT).toNat
  rw [← ha, ← hb] at hle ⊢
  norm_cast at hle ⊢

/-- Monotonicity of `covectorRank` under `ConformalLE` for `X ∈ M`. -/
theorem covectorRank_le_of_conformalLE [Finite E] {M : CovectorComplex E}
    {X Y : E → SignType} (hX : X ∈ M) (hXY : ConformalLE X Y) :
    M.covectorRank X ≤ M.covectorRank Y := by
  by_cases hEq : X = Y
  · subst hEq; exact le_rfl
  · exact le_of_lt (covectorRank_lt_of_conformalLT hX ⟨hXY, hEq⟩)

private theorem finset_card_le_ncard_of_isChain_ssubset [Finite E] {S : Set E} :
    ∀ n : ℕ, S.ncard ≤ n →
      ∀ U : Finset (Set E), IsChain (· ⊂ ·) (U : Set (Set E)) →
        (∀ A ∈ U, A ⊂ S) → U.card ≤ S.ncard
  | 0, hn, U, _, hUsub => by
    have hS0 : S.ncard = 0 := Nat.eq_zero_of_le_zero hn
    have hSemp : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp hS0
    have hUemp : U = ∅ := Finset.eq_empty_of_forall_notMem fun A hAU ↦
      (hSemp ▸ hUsub A hAU).2 (Set.empty_subset A)
    simp [hUemp, hS0]
  | n + 1, hn, U, hUchain, hUsub => by
    by_cases hU : U = ∅
    · simp [hU]
    · obtain ⟨A, hAU, hAmax⟩ :=
        Finset.exists_max_image U Set.ncard (Finset.nonempty_iff_ne_empty.mpr hU)
      have hA_lt : A.ncard < S.ncard := Set.ncard_lt_ncard (hUsub A hAU) (Set.toFinite S)
      have hU'chain : IsChain (· ⊂ ·) ((U.erase A : Finset (Set E)) : Set (Set E)) :=
        hUchain.mono (by simp)
      have hU'sub : ∀ B ∈ U.erase A, B ⊂ A := by
        intro B hBU'
        rcases hUchain (Finset.mem_erase.mp hBU').2 hAU
            (Finset.mem_erase.mp hBU').1 with hBA | hAB
        · exact hBA
        · have hlt := Set.ncard_lt_ncard hAB (Set.toFinite B)
          exact False.elim (lt_irrefl _ (hlt.trans_le (hAmax B (Finset.mem_erase.mp hBU').2)))
      have ih := finset_card_le_ncard_of_isChain_ssubset n (by omega) (U.erase A) hU'chain hU'sub
      have hcard : U.card = (U.erase A).card + 1 := (Finset.card_erase_add_one hAU).symm
      omega

/-- The poset rank of any sign vector `X` in `M` is at most `(support X).ncard`. -/
theorem covectorRank_le_ncard_support [Finite E] (M : CovectorComplex E) (X : E → SignType) :
    M.covectorRank X ≤ (support X).ncard := by
  classical
  let s : Set (E → SignType) := {Y ∈ M.covectors | ConformalLT Y X}
  obtain ⟨t, htSub, htEnc, htChain⟩ :=
    Set.exists_eq_chainHeight_of_finite s ConformalLT (Set.toFinite s)
  have htfin : t.Finite := Set.toFinite t
  let Tfin : Finset (E → SignType) := htfin.toFinset
  let U : Finset (Set E) := Tfin.image support
  have hinj : Set.InjOn support t := by
    intro Y₁ hY₁ Y₂ hY₂ hsupp
    by_contra hne
    rcases htChain hY₁ hY₂ hne with h12 | h21
    · exact (support_ssubset_of_conformalLT h12).ne hsupp
    · exact (support_ssubset_of_conformalLT h21).ne hsupp.symm
  have hUcard : U.card = Tfin.card := Finset.card_image_of_injOn fun Y₁ hY₁ Y₂ hY₂ hsupp ↦
    hinj (htfin.mem_toFinset.mp hY₁) (htfin.mem_toFinset.mp hY₂) hsupp
  have hUchain : IsChain (· ⊂ ·) (U : Set (Set E)) := by
    have hImg : (U : Set (Set E)) = support '' t := by simp [U, Tfin]
    rw [hImg]
    exact htChain.image_of_map_rel _ _ _ (fun _ _ h ↦ support_ssubset_of_conformalLT h)
  have hUsub : ∀ A ∈ U, A ⊂ support X := by
    intro A hAU
    obtain ⟨Y, hYT, rfl⟩ := Finset.mem_image.mp hAU
    exact support_ssubset_of_conformalLT (htSub (htfin.mem_toFinset.mp hYT)).2
  have hle : U.card ≤ (support X).ncard :=
    finset_card_le_ncard_of_isChain_ssubset (support X).ncard le_rfl U hUchain hUsub
  have htncard : t.encard = (Tfin.card : ℕ∞) := by
    simpa [Tfin] using htfin.encard_eq_coe_toFinset_card
  change (s.chainHeight ConformalLT).toNat ≤ (support X).ncard
  rw [← htEnc, htncard, ENat.toNat_natCast, ← hUcard]
  exact hle

/-- Reorientation shifts `covectorRank` by coordinatewise multiplication by `ε`. -/
theorem covectorRank_reorient (M : CovectorComplex E) {ε : E → SignType}
    (hε : IsFullSupport ε) (X : E → SignType) :
    (M.reorient ε hε).covectorRank X = M.covectorRank (fun e ↦ ε e * X e) := by
  let φ := reorientRelIso hε
  have himg : {Y ∈ (M.reorient ε hε).covectors | ConformalLT Y X} =
      φ '' {Z ∈ M.covectors | ConformalLT Z (fun e ↦ ε e * X e)} := by
    ext Y
    simp only [Set.mem_ofPred_eq, mem_covectors_iff, mem_reorient_iff, Set.mem_image]
    constructor
    · rintro ⟨hYM, hYX⟩
      exact ⟨fun e ↦ ε e * Y e, ⟨hYM, (conformalLT_reorient_iff hε Y X).mpr hYX⟩,
        hε.mul_mul_self Y⟩
    · rintro ⟨Z, ⟨hZM, hZX⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa [φ, reorientRelIso, hε.mul_mul_self Z] using hZM
      · rw [← conformalLT_reorient_iff hε]
        simpa [φ, reorientRelIso, hε.mul_mul_self Z] using hZX
  change (({Y ∈ (M.reorient ε hε).covectors | ConformalLT Y X}).chainHeight
    ConformalLT).toNat = _
  rw [himg, Set.chainHeight_eq_of_relIso _ φ]
  rfl

/-- The **poset corank** (upper chain height) of a sign vector `X` in `M`: the `ℕ` truncation of
the maximum cardinality of a strict conformal chain in `{Y ∈ M.covectors | ConformalLT X Y}`. -/
@[expose] noncomputable def covectorCorank (M : CovectorComplex E) (X : E → SignType) : ℕ :=
  (({Y ∈ M.covectors | ConformalLT X Y}).chainHeight ConformalLT).toNat

/-- Definitional unfolding of `CovectorComplex.covectorCorank`. -/
theorem covectorCorank_def (M : CovectorComplex E) (X : E → SignType) :
    M.covectorCorank X =
      (({Y ∈ M.covectors | ConformalLT X Y}).chainHeight ConformalLT).toNat := rfl

/-- A covector `X ∈ M` has poset corank `0` iff it belongs to `M.maxCovectors`. -/
theorem covectorCorank_zero_iff [Finite E] {M : CovectorComplex E} {X : E → SignType}
    (hX : X ∈ M) :
    M.covectorCorank X = 0 ↔ X ∈ M.maxCovectors := by
  let s : Set (E → SignType) := {Y ∈ M.covectors | ConformalLT X Y}
  have hne_top : s.chainHeight ConformalLT ≠ ⊤ :=
    Set.chainHeight_ne_top_of_finite s _ (Set.toFinite s)
  change (s.chainHeight ConformalLT).toNat = 0 ↔ X ∈ M.maxCovectors
  rw [ENat.toNat_eq_zero, or_iff_left hne_top, Set.chainHeight_eq_zero_iff,
    Set.eq_empty_iff_forall_notMem, mem_maxCovectors_iff]
  refine ⟨fun h ↦ ⟨hX, fun Z hZ hXZ ↦ ?_⟩, fun ⟨_, hmax⟩ Y ⟨hYM, hXY⟩ ↦ ?_⟩
  · by_contra hne
    exact h Z ⟨hZ, ⟨hXZ, Ne.symm hne⟩⟩
  · exact hXY.2 (hmax Y hYM hXY.1).symm

/-- Strict conformal inequality between `X` and `Y ∈ M` strictly decreases `covectorCorank`. -/
theorem covectorCorank_lt_of_conformalLT [Finite E] {M : CovectorComplex E}
    {X Y : E → SignType} (hY : Y ∈ M) (hXY : ConformalLT X Y) :
    M.covectorCorank Y < M.covectorCorank X := by
  let sX : Set (E → SignType) := {Z ∈ M.covectors | ConformalLT X Z}
  let sY : Set (E → SignType) := {Z ∈ M.covectors | ConformalLT Y Z}
  have hsXfin : sX.Finite := Set.toFinite sX
  have hsYfin : sY.Finite := Set.toFinite sY
  obtain ⟨t, htSub, htEnc, htChain⟩ :=
    Set.exists_eq_chainHeight_of_finite sY ConformalLT hsYfin
  have hYnotMem : Y ∉ t := fun hYt ↦ conformalLT_irrefl Y (htSub hYt).2
  have hinsSub : insert Y t ⊆ sX := by
    intro Z hZ
    rcases Set.mem_insert_iff.mp hZ with rfl | hZt
    · exact ⟨hY, hXY⟩
    · exact ⟨(htSub hZt).1, conformalLT_trans hXY (htSub hZt).2⟩
  have hinsChain : IsChain ConformalLT (insert Y t) :=
    htChain.insert fun Z hZt _ ↦ Or.inl (htSub hZt).2
  have hle : sY.chainHeight ConformalLT + 1 ≤ sX.chainHeight ConformalLT := by
    rw [← htEnc, ← Set.encard_insert_of_notMem hYnotMem]
    exact Set.encard_le_chainHeight_of_isChain sX (insert Y t) hinsSub hinsChain
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (Set.chainHeight_ne_top_of_finite sY _ hsYfin)
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp (Set.chainHeight_ne_top_of_finite sX _ hsXfin)
  change (sY.chainHeight ConformalLT).toNat < (sX.chainHeight ConformalLT).toNat
  rw [← ha, ← hb] at hle ⊢
  norm_cast at hle ⊢

/-- Antitonicity of `covectorCorank` under `ConformalLE` when `Y ∈ M`. -/
theorem covectorCorank_le_of_conformalLE [Finite E] {M : CovectorComplex E}
    {X Y : E → SignType} (hY : Y ∈ M) (hXY : ConformalLE X Y) :
    M.covectorCorank Y ≤ M.covectorCorank X := by
  by_cases hEq : X = Y
  · subst hEq; exact le_rfl
  · exact le_of_lt (covectorCorank_lt_of_conformalLT hY ⟨hXY, hEq⟩)

/-- Reorientation shifts `covectorCorank` by coordinatewise multiplication by `ε`. -/
theorem covectorCorank_reorient (M : CovectorComplex E) {ε : E → SignType}
    (hε : IsFullSupport ε) (X : E → SignType) :
    (M.reorient ε hε).covectorCorank X = M.covectorCorank (fun e ↦ ε e * X e) := by
  let φ := reorientRelIso hε
  have himg : {Y ∈ (M.reorient ε hε).covectors | ConformalLT X Y} =
      φ '' {Z ∈ M.covectors | ConformalLT (fun e ↦ ε e * X e) Z} := by
    ext Y
    simp only [Set.mem_ofPred_eq, mem_covectors_iff, mem_reorient_iff, Set.mem_image]
    constructor
    · rintro ⟨hYM, hXY⟩
      exact ⟨fun e ↦ ε e * Y e, ⟨hYM, (conformalLT_reorient_iff hε X Y).mpr hXY⟩,
        hε.mul_mul_self Y⟩
    · rintro ⟨Z, ⟨hZM, hXZ⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa [φ, reorientRelIso, hε.mul_mul_self Z] using hZM
      · rw [← conformalLT_reorient_iff hε]
        simpa [φ, reorientRelIso, hε.mul_mul_self Z] using hXZ
  change (({Y ∈ (M.reorient ε hε).covectors | ConformalLT X Y}).chainHeight
    ConformalLT).toNat = _
  rw [himg, Set.chainHeight_eq_of_relIso _ φ]
  rfl

/-- The **complex rank** (poset height) of a covector complex `M`: one less than the `ℕ` truncation
of `M.covectors.chainHeight ConformalLT` (and `0` when `M` is empty). -/
@[expose] noncomputable def complexRank (M : CovectorComplex E) : ℕ :=
  (M.covectors.chainHeight ConformalLT).toNat - 1

/-- Definitional unfolding of `CovectorComplex.complexRank`. -/
theorem complexRank_def (M : CovectorComplex E) :
    M.complexRank = (M.covectors.chainHeight ConformalLT).toNat - 1 := rfl

/-- An empty covector complex has complex rank `0`. -/
theorem complexRank_eq_zero_of_covectors_eq_empty {M : CovectorComplex E}
    (hempty : M.covectors = ∅) : M.complexRank = 0 := by
  simp [complexRank, hempty]

/-- `emptyComplex E` has complex rank `0`. -/
theorem complexRank_emptyComplex (E : Type*) : (emptyComplex E).complexRank = 0 :=
  complexRank_eq_zero_of_covectors_eq_empty rfl

/-- For every covector `X ∈ M`, the sum of `M.covectorRank X` and `M.covectorCorank X` is at most
`M.complexRank`. -/
theorem covectorRank_add_covectorCorank_le_complexRank [Finite E] {M : CovectorComplex E}
    {X : E → SignType} (hX : X ∈ M) :
    M.covectorRank X + M.covectorCorank X ≤ M.complexRank := by
  let sL : Set (E → SignType) := {Y ∈ M.covectors | ConformalLT Y X}
  let sU : Set (E → SignType) := {Y ∈ M.covectors | ConformalLT X Y}
  have hsLfin : sL.Finite := Set.toFinite sL
  have hsUfin : sU.Finite := Set.toFinite sU
  have hMfin : M.covectors.Finite := Set.toFinite M.covectors
  obtain ⟨tL, htLSub, htLEnc, htLChain⟩ :=
    Set.exists_eq_chainHeight_of_finite sL ConformalLT hsLfin
  obtain ⟨tU, htUSub, htUEnc, htUChain⟩ :=
    Set.exists_eq_chainHeight_of_finite sU ConformalLT hsUfin
  have hdisjLU : Disjoint tL tU := Set.disjoint_left.mpr fun Y hYL hYU ↦
    conformalLT_asymm (htLSub hYL).2 (htUSub hYU).2
  have hXnotLU : X ∉ tL ∪ tU := by
    rintro (hXL | hXU)
    · exact conformalLT_irrefl X (htLSub hXL).2
    · exact conformalLT_irrefl X (htUSub hXU).2
  have hSub : insert X (tL ∪ tU) ⊆ M.covectors := by
    intro Z hZ
    rcases Set.mem_insert_iff.mp hZ with rfl | (hZL | hZU)
    · exact hX
    · exact (htLSub hZL).1
    · exact (htUSub hZU).1
  have hLUChain : IsChain ConformalLT (tL ∪ tU) := by
    intro Y hY Z hZ hne
    rcases hY with hYL | hYU <;> rcases hZ with hZL | hZU
    · exact htLChain hYL hZL hne
    · exact Or.inl (conformalLT_trans (htLSub hYL).2 (htUSub hZU).2)
    · exact Or.inr (conformalLT_trans (htLSub hZL).2 (htUSub hYU).2)
    · exact htUChain hYU hZU hne
  have hinsChain : IsChain ConformalLT (insert X (tL ∪ tU)) :=
    hLUChain.insert fun Z hZ _ ↦ by
      rcases hZ with hZL | hZU
      · exact Or.inr (htLSub hZL).2
      · exact Or.inl (htUSub hZU).2
  have hle : sL.chainHeight ConformalLT + sU.chainHeight ConformalLT + 1 ≤
      M.covectors.chainHeight ConformalLT := by
    rw [← htLEnc, ← htUEnc, ← Set.encard_union_eq hdisjLU,
      ← Set.encard_insert_of_notMem hXnotLU]
    exact Set.encard_le_chainHeight_of_isChain M.covectors _ hSub hinsChain
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (Set.chainHeight_ne_top_of_finite sL _ hsLfin)
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp (Set.chainHeight_ne_top_of_finite sU _ hsUfin)
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp (Set.chainHeight_ne_top_of_finite M.covectors _ hMfin)
  change (sL.chainHeight ConformalLT).toNat + (sU.chainHeight ConformalLT).toNat ≤
    (M.covectors.chainHeight ConformalLT).toNat - 1
  rw [← ha, ← hb, ← hc] at hle ⊢
  have habc : a + b + 1 ≤ c := by exact_mod_cast hle
  simp only [ENat.toNat_natCast]
  omega

/-- Every covector `X ∈ M` has `M.covectorRank X ≤ M.complexRank`. -/
theorem covectorRank_le_complexRank [Finite E] {M : CovectorComplex E} {X : E → SignType}
    (hX : X ∈ M) : M.covectorRank X ≤ M.complexRank :=
  (Nat.le_add_right _ _).trans (covectorRank_add_covectorCorank_le_complexRank hX)

/-- Every covector `X ∈ M` has `M.covectorCorank X ≤ M.complexRank`. -/
theorem covectorCorank_le_complexRank [Finite E] {M : CovectorComplex E} {X : E → SignType}
    (hX : X ∈ M) : M.covectorCorank X ≤ M.complexRank :=
  (Nat.le_add_left _ _).trans (covectorRank_add_covectorCorank_le_complexRank hX)

/-- In any nonempty covector complex on a finite ground type `E`, some maximal covector attains
`M.complexRank`. -/
theorem exists_maxCovector_covectorRank_eq_complexRank [Finite E] {M : CovectorComplex E}
    (hne : M.covectors.Nonempty) :
    ∃ T ∈ M.maxCovectors, M.covectorRank T = M.complexRank := by
  classical
  have hMfin : M.covectors.Finite := Set.toFinite M.covectors
  obtain ⟨t, htSub, htEnc, htChain⟩ :=
    Set.exists_eq_chainHeight_of_finite M.covectors ConformalLT hMfin
  have h1 : 1 ≤ M.covectors.chainHeight ConformalLT :=
    (Set.one_le_chainHeight_iff M.covectors ConformalLT).mpr hne
  have htne : t.Nonempty := by
    rw [← Set.encard_pos, htEnc]
    exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) h1
  have htfin : t.Finite := Set.toFinite t
  let Tfin : Finset (E → SignType) := htfin.toFinset
  have hTfinne : Tfin.Nonempty := by
    obtain ⟨Y, hY⟩ := htne
    exact ⟨Y, htfin.mem_toFinset.mpr hY⟩
  obtain ⟨X, hXT, hXmax⟩ := Finset.exists_max_image Tfin (fun Z ↦ (support Z).ncard) hTfinne
  have hXt : X ∈ t := htfin.mem_toFinset.mp hXT
  have hXM : X ∈ M := htSub hXt
  have htdiff : t \ {X} ⊆ {Y ∈ M.covectors | ConformalLT Y X} := by
    rintro Y ⟨hYt, hYne⟩
    refine ⟨htSub hYt, ?_⟩
    rcases htChain hYt hXt hYne with hYX | hXY
    · exact hYX
    · have hlt := support_ncard_lt_of_conformalLT hXY
      exact False.elim (lt_irrefl _ (hlt.trans_le (hXmax Y (htfin.mem_toFinset.mpr hYt))))
  have hdiff_le : (t \ {X}).encard ≤
      ({Y ∈ M.covectors | ConformalLT Y X}).chainHeight ConformalLT :=
    Set.encard_le_chainHeight_of_isChain _ (t \ {X}) htdiff htChain.diff
  have henc : t.encard = (t \ {X}).encard + 1 := by
    conv_lhs => rw [← Set.insert_sdiff_self_of_mem hXt]
    exact Set.encard_insert_of_notMem (fun h ↦ h.2 rfl)
  have hne_diff : (t \ {X}).encard ≠ ⊤ := by
    intro htop
    have hMtop := Set.chainHeight_ne_top_of_finite M.covectors ConformalLT hMfin
    rw [← htEnc, henc, htop] at hMtop
    simp at hMtop
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hne_diff
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp
    (Set.chainHeight_ne_top_of_finite _ ConformalLT
      (Set.toFinite {Y ∈ M.covectors | ConformalLT Y X}))
  have hrankX_ge : M.complexRank ≤ M.covectorRank X := by
    change (M.covectors.chainHeight ConformalLT).toNat - 1 ≤
      (({Y ∈ M.covectors | ConformalLT Y X}).chainHeight ConformalLT).toNat
    rw [← htEnc, henc]
    rw [← ha, ← hb] at hdiff_le ⊢
    have hab : a ≤ b := by exact_mod_cast hdiff_le
    have ha1 : (a : ℕ∞) + 1 = ((a + 1 : ℕ) : ℕ∞) := by norm_cast
    rw [ha1, ENat.toNat_natCast, ENat.toNat_natCast]
    omega
  have hrankX : M.covectorRank X = M.complexRank :=
    le_antisymm (covectorRank_le_complexRank hXM) hrankX_ge
  obtain ⟨T, hT, hXTle⟩ := exists_maxCovector_conformalLE hXM
  refine ⟨T, hT, le_antisymm (covectorRank_le_complexRank hT.1) ?_⟩
  exact hrankX ▸ covectorRank_le_of_conformalLE hXM hXTle

/-- Complex rank equals the supremum of `M.covectorRank X` over `X ∈ M` when `M` is nonempty. -/
theorem complexRank_eq_sSup_covectorRank [Finite E] {M : CovectorComplex E}
    (hne : M.covectors.Nonempty) :
    M.complexRank = sSup {n : ℕ | ∃ X ∈ M, M.covectorRank X = n} := by
  refine le_antisymm ?_ (csSup_le' fun _ ⟨_, hX, hEq⟩ ↦ hEq ▸ covectorRank_le_complexRank hX)
  obtain ⟨T, hT, hTrank⟩ := exists_maxCovector_covectorRank_eq_complexRank hne
  have hbdd : BddAbove {n : ℕ | ∃ X ∈ M, M.covectorRank X = n} :=
    ⟨M.complexRank, fun _ ⟨_, hX, hEq⟩ ↦ hEq ▸ covectorRank_le_complexRank hX⟩
  exact hTrank ▸ le_csSup hbdd ⟨T, hT.1, rfl⟩

/-- The complex rank of `M` is bounded above by `Nat.card E`. -/
theorem complexRank_le_natCard [Finite E] (M : CovectorComplex E) :
    M.complexRank ≤ Nat.card E := by
  by_cases hne : M.covectors.Nonempty
  · obtain ⟨T, -, hTrank⟩ := exists_maxCovector_covectorRank_eq_complexRank hne
    rw [← hTrank]
    exact (covectorRank_le_ncard_support M T).trans
      ((Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite (Set.univ : Set E))).trans (by simp))
  · rw [complexRank_eq_zero_of_covectors_eq_empty (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact Nat.zero_le _

/-- The complex rank of `M` is bounded above by `Fintype.card E`. -/
theorem complexRank_le_card [Fintype E] (M : CovectorComplex E) :
    M.complexRank ≤ Fintype.card E := by
  simpa only [Nat.card_eq_fintype_card] using M.complexRank_le_natCard

/-- Reorientation preserves `complexRank`. -/
@[simp, grind =]
theorem complexRank_reorient (M : CovectorComplex E) {ε : E → SignType}
    (hε : IsFullSupport ε) :
    (M.reorient ε hε).complexRank = M.complexRank := by
  let φ := reorientRelIso hε
  change ((M.reorient ε hε).covectors.chainHeight ConformalLT).toNat - 1 = _
  rw [covectors_reorient_eq_image M hε]
  have himg : (fun X e ↦ ε e * X e) '' M.covectors = φ '' M.covectors := rfl
  rw [himg, Set.chainHeight_eq_of_relIso M.covectors φ]
  rfl

/-- The full cube complex `univComplex E` has complex rank `Fintype.card E`. -/
theorem complexRank_univComplex [Fintype E] :
    (univComplex E).complexRank = Fintype.card E := by
  refine le_antisymm (univComplex E).complexRank_le_card ?_
  let n := Fintype.card E
  let e : E ≃ Fin n := Fintype.equivFin E
  let c : Fin (n + 1) → (E → SignType) := fun k i ↦ if (e i).1 < k.1 then 1 else 0
  have hc_mono : ∀ {k₁ k₂ : Fin (n + 1)}, k₁ < k₂ → ConformalLT (c k₁) (c k₂) := by
    intro k₁ k₂ hlt
    refine ⟨fun i ↦ ?_, fun hEq ↦ ?_⟩
    · by_cases hi : (e i).1 < k₁.1
      · have hi2 : (e i).1 < k₂.1 := hi.trans hlt
        exact Or.inr (by simp [c, hi, hi2])
      · exact Or.inl (by simp [c, hi])
    · let j : E := e.symm ⟨k₁.1, by omega⟩
      have hj := congr_fun hEq j
      have hk1 : (e j).1 = k₁.1 := by simp [j]
      have h0 : c k₁ j = 0 := by simp [c, hk1]
      have h1 : c k₂ j = 1 := by simp [c, hk1, hlt]
      rw [h0, h1] at hj
      cases hj
  have hc_inj : Function.Injective c := by
    intro k₁ k₂ hEq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact False.elim ((hc_mono hlt).2 hEq)
    · rfl
    · exact False.elim ((hc_mono hgt).2 hEq.symm)
  have hchain : IsChain ConformalLT (Set.range c) := by
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact Or.inl (hc_mono hlt)
    · exact False.elim (hne rfl)
    · exact Or.inr (hc_mono hgt)
  have hle : (Set.range c).encard ≤ (univComplex E).covectors.chainHeight ConformalLT :=
    Set.encard_le_chainHeight_of_isChain _ _ (fun _ _ ↦ mem_univComplex _) hchain
  have henc : (Set.range c).encard = (n + 1 : ℕ∞) := by
    rw [hc_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_cast
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
    (Set.chainHeight_ne_top_of_finite _ ConformalLT (Set.toFinite (univComplex E).covectors))
  rw [henc, ← hm] at hle
  have hm' : n + 1 ≤ m := by exact_mod_cast hle
  change n ≤ ((univComplex E).covectors.chainHeight ConformalLT).toNat - 1
  rw [← hm, ENat.toNat_natCast]
  omega

end MaximalAndRank

/-! ### 3. Mandel's Determination Theorem for Oriented Matroids -/

section OrientedMatroidMandel

variable {E : Type*}

/-- Composing any covector `X ∈ M` on the left with a maximal covector `T ∈ M.maxCovectors`
produces a maximal covector of `M`. -/
theorem comp_mem_maxCovectors_of_mem {M : CovectorComplex E} {X T : E → SignType}
    (hX : X ∈ M) (hT : T ∈ M.maxCovectors) :
    comp X T ∈ M.maxCovectors := by
  refine (mem_maxCovectors_iff_support hT _).mpr ⟨M.comp_mem hX hT.1, ?_⟩
  rw [support_comp]
  exact Set.union_eq_self_of_subset_left (support_subset_maxCovector hX hT)

private theorem om_mandel_backward_aux :
    ∀ (n : ℕ) {E : Type*} [Fintype E], Fintype.card E = n →
      ∀ {M : CovectorComplex E}, M.IsOrientedMatroid → ∀ X : E → SignType,
        (∀ T ∈ M.maxCovectors, comp X T ∈ M.maxCovectors) → X ∈ M
  | 0, E, _, hcard, M, hM, X, _ => by
    have hEmp : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
    exact (funext fun e ↦ hEmp.elim e : X = 0) ▸ hM
  | n + 1, E, _, hcard, M, hM, X, hcomp => by
    classical
    obtain ⟨T₀, hT₀⟩ := maxCovectors_nonempty ⟨0, hM⟩
    have hT₁ : comp X T₀ ∈ M.maxCovectors := hcomp T₀ hT₀
    have hXsub : support X ⊆ support T₀ := by
      rw [← support_eq_of_mem_maxCovectors hT₁ hT₀, support_comp]
      exact Set.subset_union_left
    by_cases hXeq : support X = support T₀
    · have hEq : X = comp X T₀ := funext fun e ↦ by
        by_cases hXe : X e = 0
        · have hT0e : T₀ e = 0 := by
            by_contra hne
            have heX : e ∈ support X := hXeq.symm ▸ hne
            exact heX hXe
          rw [comp_apply_of_zero T₀ hXe, hT0e, hXe]
        · exact (comp_apply_of_ne_zero T₀ hXe).symm
      exact hEq ▸ hT₁.1
    · have hdiff : (support T₀ \ support X).Nonempty := by
        by_contra! hemp
        exact hXeq (Set.Subset.antisymm hXsub (Set.sdiff_eq_empty.mp hemp))
      obtain ⟨e, heT₀, heX⟩ := hdiff
      have hXe0 : X e = 0 := not_not.mp heX
      let M' : CovectorComplex ↥({e}ᶜ : Set E) := M.contract {e}
      have hM' : M'.IsOrientedMatroid := isOrientedMatroid_contract hM {e}
      let X' : ↥({e}ᶜ : Set E) → SignType := fun g ↦ X g.1
      have hcomp' : ∀ Y' ∈ M'.maxCovectors, comp X' Y' ∈ M'.maxCovectors := by
        intro Y' hY'
        obtain ⟨Y, hY, hYe_all, hYY'⟩ := (mem_contract_iff M {e} Y').mp hY'.1
        have hYe : Y e = 0 := hYe_all e (Set.mem_singleton e)
        have hYT₀ : comp Y T₀ ∈ M.maxCovectors := comp_mem_maxCovectors_of_mem hY hT₀
        have hYnT₀ : comp Y (-T₀) ∈ M.maxCovectors :=
          comp_mem_maxCovectors_of_mem hY (mem_maxCovectors_neg hM hT₀)
        let U₁ := comp X (comp Y T₀)
        let U₂ := comp X (comp Y (-T₀))
        have hU₁ : U₁ ∈ M.maxCovectors := hcomp (comp Y T₀) hYT₀
        have hU₂ : U₂ ∈ M.maxCovectors := hcomp (comp Y (-T₀)) hYnT₀
        have heU : e ∈ separator U₁ U₂ := by
          have hU₁e : U₁ e = T₀ e := by simp [U₁, hXe0, hYe]
          have hU₂e : U₂ e = -T₀ e := by simp [U₂, hXe0, hYe]
          exact ⟨by rw [hU₁e, hU₂e, neg_neg], by rw [hU₁e]; exact heT₀⟩
        obtain ⟨Z, hZ, hZe, hZout⟩ := M.strongElimination U₁ hU₁.1 U₂ hU₂.1 e heU
        let Z' : ↥({e}ᶜ : Set E) → SignType := fun g ↦ Z g.1
        have hZ' : Z' ∈ M' := (mem_contract_iff M {e} Z').mpr
          ⟨Z, hZ, fun f hf ↦ (Set.mem_singleton_iff.mp hf) ▸ hZe, fun _ ↦ rfl⟩
        have hZsub : support Z' ⊆ support Y' := support_subset_maxCovector hZ' hY'
        have hZeq : Z = comp X Y := funext fun f ↦ by
          by_cases hfe : f = e
          · subst hfe; rw [hZe, comp_apply_of_zero Y hXe0, hYe]
          · by_cases hXf : X f = 0
            · by_cases hYf : Y f = 0
              · have hfne : f ∈ ({e}ᶜ : Set E) := hfe
                have hnotY' : (⟨f, hfne⟩ : ↥({e}ᶜ : Set E)) ∉ support Y' :=
                  not_not.mpr (by rw [hYY' ⟨f, hfne⟩, hYf])
                have hZf : Z f = 0 := not_not.mp (fun h ↦ hnotY' (hZsub h))
                rw [hZf, comp_apply_of_zero Y hXf, hYf]
              · have hU₁f : U₁ f = Y f := by simp [U₁, hXf, hYf]
                have hU₂f : U₂ f = Y f := by simp [U₂, hXf, hYf]
                have hfS : f ∉ separator U₁ U₂ := fun hS ↦
                  signType_ne_neg_of_ne_zero hYf (by simpa [hU₁f, hU₂f] using hS.1)
                rw [hZout f hfS, comp_apply_of_ne_zero U₂ (by simpa [hU₁f] using hYf), hU₁f,
                  comp_apply_of_zero Y hXf]
            · have hU₁f : U₁ f = X f := comp_apply_of_ne_zero _ hXf
              have hU₂f : U₂ f = X f := comp_apply_of_ne_zero _ hXf
              have hfS : f ∉ separator U₁ U₂ := fun hS ↦
                signType_ne_neg_of_ne_zero hXf (by simpa [hU₁f, hU₂f] using hS.1)
              rw [hZout f hfS, comp_apply_of_ne_zero U₂ (by simpa [hU₁f] using hXf), hU₁f,
                comp_apply_of_ne_zero Y hXf]
        have hcompZ' : comp X' Y' = Z' := funext fun g ↦ by
          have hg := congr_fun hZeq g.1
          simp only [Z', X', comp_apply, hYY' g] at hg ⊢
          exact hg.symm
        have hcomp_mem' : comp X' Y' ∈ M' := hcompZ' ▸ hZ'
        refine (mem_maxCovectors_iff_support hY' _).mpr ⟨hcomp_mem',
          Set.Subset.antisymm (support_subset_maxCovector hcomp_mem' hY') ?_⟩
        rw [support_comp]
        exact Set.subset_union_right
      have hcard' : Fintype.card ↥({e}ᶜ : Set E) = n := by
        have h1 : Fintype.card ↥({e} : Set E) = 1 :=
          Fintype.card_ofSubsingleton ⟨e, Set.mem_singleton e⟩
        rw [Fintype.card_compl_set, h1, hcard]
        omega
      obtain ⟨W, hW, hWe_all, hWX'⟩ :=
        (mem_contract_iff M {e} X').mp (om_mandel_backward_aux n hcard' hM' X' hcomp')
      have hWX : W = X := funext fun f ↦ by
        by_cases hfe : f = e
        · subst hfe; rw [hWe_all f (Set.mem_singleton f), hXe0]
        · exact (hWX' ⟨f, hfe⟩).symm
      exact hWX ▸ hW

/-- **Mandel's Determination Theorem for Oriented Matroids**: in an oriented matroid `M` on a
finite ground type `E`, `X ∈ M` if and only if `comp X T ∈ M.maxCovectors` for every maximal
covector `T ∈ M.maxCovectors`. -/
theorem IsOrientedMatroid.mem_iff_forall_comp_mem_maxCovectors [Finite E]
    {M : CovectorComplex E} (hM : M.IsOrientedMatroid) (X : E → SignType) :
    X ∈ M ↔ ∀ T ∈ M.maxCovectors, comp X T ∈ M.maxCovectors := by
  have := Fintype.ofFinite E
  exact ⟨fun hX _ hT ↦ comp_mem_maxCovectors_of_mem hX hT,
    om_mandel_backward_aux (Fintype.card E) rfl hM X⟩

/-- **Mandel's Determination Theorem for Oriented Matroids (tope form under no loops)**. -/
theorem IsOrientedMatroid.mem_iff_forall_comp_mem_topes_of_forall_ne_zero [Finite E]
    {M : CovectorComplex E} (hM : M.IsOrientedMatroid) (hsupp : ∀ e : E, ∃ Y ∈ M, Y e ≠ 0)
    (X : E → SignType) :
    X ∈ M ↔ ∀ T ∈ M.topes, comp X T ∈ M.topes := by
  rw [← maxCovectors_eq_topes_of_forall_ne_zero hsupp]
  exact hM.mem_iff_forall_comp_mem_maxCovectors X

/-- **Mandel's Determination Theorem for Oriented Matroids (tope form)**: when `M.topes.Nonempty`
on a finite ground type `E`, `X ∈ M` iff `comp X T ∈ M.topes` for every tope `T ∈ M.topes`. -/
theorem IsOrientedMatroid.mem_iff_forall_comp_mem_topes [Finite E]
    {M : CovectorComplex E} (hM : M.IsOrientedMatroid) (ht : M.topes.Nonempty)
    (X : E → SignType) :
    X ∈ M ↔ ∀ T ∈ M.topes, comp X T ∈ M.topes := by
  obtain ⟨T₀, hT₀⟩ := ht
  rw [← maxCovectors_eq_topes_of_exists_isFullSupport ⟨T₀, hT₀.1, hT₀.2⟩]
  exact hM.mem_iff_forall_comp_mem_maxCovectors X

/-- **Mandel's Determination Theorem for simple Oriented Matroids** on a finite ground type `E`. -/
theorem IsOrientedMatroid.mem_iff_forall_comp_mem_topes_of_isSimple [Finite E]
    {M : CovectorComplex E} (hM : M.IsOrientedMatroid) (hS : M.IsSimple) (X : E → SignType) :
    X ∈ M ↔ ∀ T ∈ M.topes, comp X T ∈ M.topes := by
  rw [← hS.maxCovectors_eq_topes]
  exact hM.mem_iff_forall_comp_mem_maxCovectors X

/-- Two oriented matroids on a finite ground type `E` with the same maximal covectors are equal. -/
theorem IsOrientedMatroid.eq_of_maxCovectors_eq [Finite E] {M₁ M₂ : CovectorComplex E}
    (hM₁ : M₁.IsOrientedMatroid) (hM₂ : M₂.IsOrientedMatroid)
    (heq : M₁.maxCovectors = M₂.maxCovectors) : M₁ = M₂ := by
  ext X
  simp only [mem_covectors_iff]
  rw [hM₁.mem_iff_forall_comp_mem_maxCovectors X, hM₂.mem_iff_forall_comp_mem_maxCovectors X, heq]

/-- Two oriented matroids on a finite ground type `E` having a nonempty shared tope set are equal
if they have the same topes. -/
theorem IsOrientedMatroid.eq_of_topes_eq [Finite E] {M₁ M₂ : CovectorComplex E}
    (hM₁ : M₁.IsOrientedMatroid) (hM₂ : M₂.IsOrientedMatroid)
    (ht₁ : M₁.topes.Nonempty) (heq : M₁.topes = M₂.topes) : M₁ = M₂ := by
  obtain ⟨T₁, hT₁⟩ := ht₁
  obtain ⟨T₂, hT₂⟩ : M₂.topes.Nonempty := heq ▸ ⟨T₁, hT₁⟩
  refine hM₁.eq_of_maxCovectors_eq hM₂ ?_
  rw [maxCovectors_eq_topes_of_exists_isFullSupport ⟨T₁, hT₁.1, hT₁.2⟩,
    maxCovectors_eq_topes_of_exists_isFullSupport ⟨T₂, hT₂.1, hT₂.2⟩, heq]

end OrientedMatroidMandel

/-! ### 4. Benchmark Examples and Sharpness Witnesses -/

section ExamplesAndSharpness

/-- The maximal covectors of `posTwoComplex` coincide with its topes and equal
`{allPos (Fin 2), singleNeg 1}`. -/
theorem maxCovectors_posTwoComplex_eq_topes :
    posTwoComplex.maxCovectors = posTwoComplex.topes ∧
      posTwoComplex.maxCovectors = {allPos (Fin 2), singleNeg 1} := by
  have heq : posTwoComplex.maxCovectors = posTwoComplex.topes :=
    maxCovectors_eq_topes_of_exists_isFullSupport
      ⟨allPos (Fin 2), Or.inl rfl, isFullSupport_allPos (Fin 2)⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  ext X
  simp only [mem_topes_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hfull⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hfull 1 (by simp))
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, isFullSupport_allPos (Fin 2)⟩
    · exact ⟨Or.inr (Or.inl rfl), isFullSupport_singleNeg 1⟩

/-- Sharpness of `M.IsOrientedMatroid` in the unsigned Mandel condition (`comp X T`):
`posTwoComplex` is a nonempty non-OM covector complex in which `X = (0, 1)` satisfies
`∀ T ∈ posTwoComplex.maxCovectors, comp X T ∈ posTwoComplex.maxCovectors`, yet
`X ∉ posTwoComplex` (while `comp X (-allPos (Fin 2)) ∉ posTwoComplex.maxCovectors`). -/
theorem posTwoComplex_not_isOrientedMatroid_mandel_sharpness :
    ¬ posTwoComplex.IsOrientedMatroid ∧
      let X : Fin 2 → SignType := fun i ↦ if i = 0 then 0 else 1
      (∀ T ∈ posTwoComplex.maxCovectors, comp X T ∈ posTwoComplex.maxCovectors) ∧
        X ∉ posTwoComplex ∧
        comp X (-allPos (Fin 2)) ∉ posTwoComplex.maxCovectors := by
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  refine ⟨?_, ?_⟩
  · rintro (h | h | h)
    · have h0 := congr_fun h 0; simp at h0
    · have h0 := congr_fun h 0; simp at h0
    · have h0 := congr_fun h 0; simp at h0
  · dsimp only
    let X : Fin 2 → SignType := fun i ↦ if i = 0 then 0 else 1
    refine ⟨fun T hT ↦ ?_, ?_, ?_⟩
    · rw [maxCovectors_posTwoComplex_eq_topes.2] at hT ⊢
      have hcomp : comp X T = allPos (Fin 2) := by
        ext i
        rcases hT with rfl | rfl <;> rcases h01 i with rfl | rfl <;> simp [X]
      rw [hcomp]
      exact Or.inl rfl
    · rintro (h | h | h)
      · have h0 := congr_fun h 0; simp at h0
      · have h0 := congr_fun h 0; simp at h0
      · have h0 := congr_fun h 0; simp at h0
    · intro hmem
      rw [maxCovectors_posTwoComplex_eq_topes.2] at hmem
      rcases hmem with h | h
      · have h0 := congr_fun h 0; simp at h0
      · have h0 := congr_fun h 0; simp at h0

/-- Non-full-support oriented matroid `loopFinTwoComplex` on `Fin 2` whose coordinate `1` is a loop
(identically `0`), consisting of `{(0, 0), (1, 0), (-1, 0)}`. -/
@[expose]
def loopFinTwoComplex : CovectorComplex (Fin 2) where
  covectors := {X : Fin 2 → SignType | X 1 = 0}
  faceSymmetry := fun X hX Y hY ↦ by
    change comp X (-Y) 1 = 0
    have hX1 : X 1 = 0 := hX
    have hY1 : Y 1 = 0 := hY
    simp [hX1, hY1]
  strongElimination := fun X hX Y hY e he ↦ by
    classical
    refine ⟨fun f ↦ if f = e then 0 else comp X Y f, ?_, by simp, fun f hf ↦ ?_⟩
    · have hX1 : X 1 = 0 := hX
      have hY1 : Y 1 = 0 := hY
      by_cases h1e : (1 : Fin 2) = e <;> simp [h1e, hX1, hY1]
    · have hfe : f ≠ e := fun h ↦ hf (h ▸ he)
      simp [hfe]

/-- Membership characterization for `CovectorComplex.loopFinTwoComplex`. -/
@[simp, grind =]
theorem mem_loopFinTwoComplex_iff (X : Fin 2 → SignType) :
    X ∈ loopFinTwoComplex ↔ X 1 = 0 := Iff.rfl

/-- `loopFinTwoComplex` is an oriented matroid. -/
theorem isOrientedMatroid_loopFinTwoComplex : loopFinTwoComplex.IsOrientedMatroid := by
  rfl

/-- `loopFinTwoComplex` has no full-support topes (`topes = ∅`) because coordinate `1` is a loop.
-/
theorem topes_loopFinTwoComplex : loopFinTwoComplex.topes = ∅ := by
  ext X
  simp only [mem_topes_iff, mem_loopFinTwoComplex_iff, isFullSupport_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hX1 hfull ↦ hfull 1 hX1

/-- The maximal covectors of `loopFinTwoComplex` are `(1, 0)` and `(-1, 0)`, strictly differing
from `loopFinTwoComplex.topes = ∅`. -/
theorem maxCovectors_loopFinTwoComplex :
    loopFinTwoComplex.maxCovectors =
      {fun i ↦ if i = 0 then 1 else 0, fun i ↦ if i = 0 then -1 else 0} := by
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  ext X
  simp only [mem_maxCovectors_iff, mem_loopFinTwoComplex_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hX1, hmax⟩
    rcases SignType.trichotomy (X 0) with h0 | h0 | h0
    · right; ext i; rcases h01 i with rfl | rfl <;> simp [h0, hX1]
    · exfalso
      let W : Fin 2 → SignType := fun i ↦ if i = 0 then 1 else 0
      have hX0 : X = 0 := funext fun i ↦ by rcases h01 i with rfl | rfl <;> simp [h0, hX1]
      have hEq := hmax W (by simp [W]) (hX0 ▸ zero_conformalLE W)
      have h0eq := congr_fun hEq 0
      simp [W, h0] at h0eq
    · left; ext i; rcases h01 i with rfl | rfl <;> simp [h0, hX1]
  · rintro (rfl | rfl)
    · refine ⟨by simp, fun Z hZ hle ↦ funext fun i ↦ ?_⟩
      rcases h01 i with rfl | rfl
      · exact ((hle 0).resolve_left (by simp)).symm
      · exact hZ
    · refine ⟨by simp, fun Z hZ hle ↦ funext fun i ↦ ?_⟩
      rcases h01 i with rfl | rfl
      · exact ((hle 0).resolve_left (by simp)).symm
      · exact hZ

/-- `loopFinTwoComplex` exhibits a finite oriented matroid whose maximal covectors differ from its
(empty) tope set. -/
theorem maxCovectors_ne_topes_loopFinTwoComplex :
    loopFinTwoComplex.maxCovectors ≠ loopFinTwoComplex.topes := by
  rw [topes_loopFinTwoComplex, maxCovectors_loopFinTwoComplex]
  intro h
  have hmem : (fun i : Fin 2 ↦ if i = 0 then (1 : SignType) else 0) ∈ (∅ : Set _) :=
    h ▸ Set.mem_insert _ _
  exact hmem

/-- `loopFinTwoComplex` has complex rank `1`. -/
theorem complexRank_loopFinTwoComplex : loopFinTwoComplex.complexRank = 1 := by
  have hle : loopFinTwoComplex.complexRank ≤ 1 := by
    obtain ⟨T, hT, hTrank⟩ :=
      exists_maxCovector_covectorRank_eq_complexRank ⟨0, isOrientedMatroid_loopFinTwoComplex⟩
    rw [← hTrank]
    refine (covectorRank_le_ncard_support loopFinTwoComplex T).trans ?_
    rw [maxCovectors_loopFinTwoComplex] at hT
    rcases hT with rfl | rfl
    · have hsupp : support (fun i : Fin 2 ↦ if i = 0 then (1 : SignType) else 0) = {0} := by
        ext i; rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) i with rfl | rfl <;> simp
      rw [hsupp, Set.ncard_singleton]
    · have hsupp : support (fun i : Fin 2 ↦ if i = 0 then (-1 : SignType) else 0) = {0} := by
        ext i; rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) i with rfl | rfl <;> simp
      rw [hsupp, Set.ncard_singleton]
  have hge : 1 ≤ loopFinTwoComplex.complexRank := by
    let P : Fin 2 → SignType := fun i ↦ if i = 0 then 1 else 0
    have hlt : ConformalLT 0 P :=
      ⟨zero_conformalLE P, fun h ↦ by have h0 := congr_fun h 0; simp [P] at h0⟩
    have h01 : 0 < loopFinTwoComplex.covectorRank P :=
      (covectorRank_zero loopFinTwoComplex) ▸
        covectorRank_lt_of_conformalLT isOrientedMatroid_loopFinTwoComplex hlt
    exact h01.trans_le (covectorRank_le_complexRank (by simp [P]))
  omega

/-- Existence of a nontrivial finite oriented matroid whose maximal covectors coincide with its
nonempty set of topes (witnessed by `directedCircuit (Fin 2)`). -/
theorem exists_isOrientedMatroid_maxCovectors_eq_topes :
    ∃ M : CovectorComplex (Fin 2),
      M.IsOrientedMatroid ∧ M.maxCovectors = M.topes ∧ M.topes.Nonempty := by
  refine ⟨directedCircuit (Fin 2), isOrientedMatroid_directedCircuit (Fin 2), ?_,
    ⟨singleNeg 0, singleNeg_mem_topes_directedCircuit 0⟩⟩
  exact maxCovectors_eq_topes_of_exists_isFullSupport
    ⟨singleNeg 0, (singleNeg_mem_topes_directedCircuit 0).1, isFullSupport_singleNeg 0⟩

end ExamplesAndSharpness

end CovectorComplex

end PaperLib

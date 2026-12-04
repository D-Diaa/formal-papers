module

public import PaperLib.Algebra.Polynomial.DivisionPolynomial.AlgClosed
public import PaperLib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Divisible

import PaperLib.Algebra.DivisionRing.KaplanskyCentralPower
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Quaternion.Basic

/-!
# Radicable and Right Algebraically Closed Division Rings

This module develops the structural theory of radicable division rings and extends the API for
`PaperLib.DivisionRing.IsRightAlgClosed` and `PaperLib.DivisionRing.IsLeftAlgClosed` (defined in
`PaperLib.Algebra.Polynomial.DivisionPolynomial.AlgClosed`) under standard Lean axioms, following
T. Y. Lam, *A First Course in Noncommutative Rings*, §16, and M. Mahdavi-Hezavehi and M. Motiee
(2011):

1. **Supplemental Left Polynomial Evaluation (`Polynomial.op_evalLeft`, etc.)**:
   explicit `Finsupp` and `Finset.range` expansions and opposite-ring duality complementing
   `PaperLib.Algebra.Polynomial.DivisionPolynomial.AlgClosed`.
2. **Radicable Division Rings (`DivisionRing.IsRadicable`)**: surjectivity of `x ↦ x ^ k` (`k ≥ 1`),
   equivalence with `RootableBy Dˣ ℕ`, and the finite `ZMod 2` dichotomy.
3. **Bridges for Right and Left Algebraically Closed Division Rings**: monic characterizations,
   opposite duality, radicability, infinitude, surjectivity, and field equivalence with
   `IsAlgClosed`.
4. **Non-Vanishing on Infinite Division Rings**
   (`DivisionRing.exists_eval_ne_zero_of_infinite`): no nonzero polynomial in `D[X]` vanishes
   identically on an infinite division ring `D`.
5. **Niven–Jacobson Radicability & Classification Corollaries**:
   `Quaternion.isRadicable_of_isRealClosed` and finite-dimensional classification corollaries
   derived from `PaperLib.DivisionRing.nivenJacobsonBaer_tfae`.

## Main declarations

* `Polynomial.evalLeft_eq_sum`, `Polynomial.op_evalLeft`, `Polynomial.evalLeft_eq_sum_range`.
* `DivisionRing.IsRadicable`, `DivisionRing.isRadicable_iff_rootableBy_units_nat`,
  `DivisionRing.IsRadicable.nonempty_ringEquiv_zmod_two_of_finite`,
  `DivisionRing.IsRadicable.infinite_or_nonempty_ringEquiv_zmod_two`.
* `DivisionRing.isRightAlgClosed_iff_monic`, `DivisionRing.isLeftAlgClosed_iff_monic`,
  `DivisionRing.IsRightAlgClosed.isRadicable`, `DivisionRing.IsLeftAlgClosed.isRadicable`,
  `DivisionRing.IsRightAlgClosed.infinite`, `DivisionRing.IsLeftAlgClosed.infinite`,
  `DivisionRing.IsRightAlgClosed.eval_surjective`, `DivisionRing.eval_map_surjective`,
  `DivisionRing.isRightAlgClosed_iff_isAlgClosed`, `DivisionRing.isLeftAlgClosed_iff_isAlgClosed`.
* `DivisionRing.exists_eval_ne_zero_of_infinite`,
  `DivisionRing.eq_zero_of_forall_eval_eq_zero_of_infinite`,
  `DivisionRing.exists_evalLeft_ne_zero_of_infinite`.
* `Quaternion.isRadicable_of_isRealClosed`,
  `DivisionRing.classify_of_isRightAlgClosed_of_isCentral`,
  `DivisionRing.classify_of_isRightAlgClosed_of_finiteDimensional`,
  `DivisionRing.classify_center_of_isRightAlgClosed`,
  `DivisionRing.isRightAlgClosed_iff_isLeftAlgClosed_of_isCentral`,
  `DivisionRing.isRightAlgClosed_iff_isLeftAlgClosed_of_finiteDimensional`.
* `DivisionRing.not_isLeftAlgClosed_real`,
  `DivisionRing.zmod_two_isRadicable_not_isRightAlgClosed`.
-/

public section

open Polynomial MulOpposite IntermediateField
open scoped Quaternion

/-! ### 1. Supplemental Left Polynomial Evaluation and Opposite-Ring Duality -/

namespace Polynomial

/-- Explicit `Finsupp` sum expansion of `PaperLib.Polynomial.evalLeft`. -/
theorem evalLeft_eq_sum {R : Type*} [Semiring R] (P : R[X]) (a : R) :
    PaperLib.Polynomial.evalLeft P a = P.sum fun e c ↦ a ^ e * c := rfl

/-- Opposite-ring duality between `PaperLib.Polynomial.evalLeft` on `R[X]` and
`Polynomial.eval` on `Rᵐᵒᵖ[X]` via `Polynomial.opRingEquiv`. -/
@[simp, grind =]
theorem op_evalLeft {R : Type*} [Semiring R] (P : R[X]) (a : R) :
    op (PaperLib.Polynomial.evalLeft P a) = (opRingEquiv R (op P)).eval (op a) := by
  have hsupp : (opRingEquiv R (op P)).support = P.support := by ext n; simp [mem_support_iff]
  rw [evalLeft_eq_sum, eval_eq_sum, sum_def, sum_def, hsupp]
  change opAddEquiv (∑ n ∈ P.support, a ^ n * P.coeff n) = _
  rw [_root_.map_sum opAddEquiv]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [op_pow]

/-- Explicit `Finset.range` sum expansion of `PaperLib.Polynomial.evalLeft`. -/
theorem evalLeft_eq_sum_range {R : Type*} [Semiring R] (P : R[X]) (a : R) :
    PaperLib.Polynomial.evalLeft P a = ∑ i ∈ Finset.range (P.natDegree + 1), a ^ i * P.coeff i := by
  apply op_injective
  rw [op_evalLeft, eval_eq_sum_range, natDegree_opRingEquiv, unop_op]; symm
  change opAddEquiv (∑ i ∈ Finset.range (P.natDegree + 1), a ^ i * P.coeff i) = _
  rw [_root_.map_sum opAddEquiv]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [op_pow]

end Polynomial

/-! ### 2. Radicable Division Rings and Finite Classification -/

namespace DivisionRing

/-- A division ring `D` is *radicable* if for every `a : D` and every positive integer `k`, there
exists `b : D` such that `b ^ k = a` (equivalently, `Dˣ` is divisible / radicable). -/
class IsRadicable (D : Type*) [DivisionRing D] : Prop where
  /-- Every element of `D` has a `k`-th root for every positive integer `k`. -/
  exists_pow_eq : ∀ (a : D) {k : ℕ}, 0 < k → ∃ b : D, b ^ k = a

/-- Defining characterization of `DivisionRing.IsRadicable`. -/
theorem isRadicable_iff (D : Type*) [DivisionRing D] :
    IsRadicable D ↔ ∀ (a : D) {k : ℕ}, 0 < k → ∃ b : D, b ^ k = a :=
  ⟨fun h ↦ h.exists_pow_eq, fun h ↦ ⟨h⟩⟩

/-- In a radicable division ring `D`, every unit `u : Dˣ` is a `k`-th power in `Dˣ` for `0 < k`. -/
theorem IsRadicable.exists_unit_pow_eq {D : Type*} [DivisionRing D] [IsRadicable D]
    (u : Dˣ) {k : ℕ} (hk : 0 < k) : ∃ v : Dˣ, v ^ k = u := by
  obtain ⟨b, hb⟩ := IsRadicable.exists_pow_eq (u : D) hk
  have hb0 : b ≠ 0 := by rintro rfl; rw [zero_pow hk.ne'] at hb; exact u.ne_zero hb.symm
  exact ⟨Units.mk0 b hb0, Units.ext (by simp [hb])⟩

/-- Canonical `RootableBy Dˣ ℕ` structure induced by `DivisionRing.IsRadicable D`. -/
@[instance_reducible]
noncomputable def IsRadicable.instRootableByUnitsNat {D : Type*} [DivisionRing D]
    [IsRadicable D] : RootableBy Dˣ ℕ :=
  rootableByOfPowLeftSurj (A := Dˣ) (α := ℕ) fun {_} hn u ↦
    IsRadicable.exists_unit_pow_eq u (Nat.pos_of_ne_zero hn)

/-- Any division ring `D` whose unit group satisfies `RootableBy Dˣ ℕ` is radicable. -/
theorem IsRadicable.of_rootableBy_units_nat (D : Type*) [DivisionRing D] [RootableBy Dˣ ℕ] :
    IsRadicable D := ⟨fun a {k} hk ↦ by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, zero_pow hk.ne']⟩
  · obtain ⟨v, hv⟩ := RootableBy.surjective_pow (A := Dˣ) (α := ℕ) hk.ne' (Units.mk0 a ha)
    exact ⟨v, by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hv⟩⟩

/-- `D` is radicable iff its multiplicative group `Dˣ` satisfies `Nonempty (RootableBy Dˣ ℕ)`. -/
theorem isRadicable_iff_rootableBy_units_nat (D : Type*) [DivisionRing D] :
    IsRadicable D ↔ Nonempty (RootableBy Dˣ ℕ) :=
  ⟨fun _ ↦ ⟨IsRadicable.instRootableByUnitsNat⟩, fun ⟨_⟩ ↦ IsRadicable.of_rootableBy_units_nat D⟩

/-- Radicability transports across ring isomorphisms of division rings. -/
theorem IsRadicable.of_ringEquiv {D E : Type*} [DivisionRing D] [DivisionRing E]
    [IsRadicable D] (e : D ≃+* E) : IsRadicable E := ⟨fun a {_} hk ↦ by
  obtain ⟨b, hb⟩ := IsRadicable.exists_pow_eq (e.symm a) hk
  exact ⟨e b, by rw [← map_pow, hb, e.apply_symm_apply]⟩⟩

/-- Two isomorphic division rings are simultaneously radicable. -/
theorem isRadicable_iff_of_ringEquiv {D E : Type*} [DivisionRing D] [DivisionRing E]
    (e : D ≃+* E) : IsRadicable D ↔ IsRadicable E :=
  ⟨fun _ ↦ IsRadicable.of_ringEquiv e, fun _ ↦ IsRadicable.of_ringEquiv e.symm⟩

/-- The opposite division ring `Dᵐᵒᵖ` of a radicable division ring `D` is radicable. -/
instance IsRadicable.instMulOpposite (D : Type*) [DivisionRing D] [IsRadicable D] :
    IsRadicable Dᵐᵒᵖ := ⟨fun a {_} hk ↦ by
  obtain ⟨b, hb⟩ := IsRadicable.exists_pow_eq (unop a) hk
  exact ⟨op b, by rw [← op_pow, hb, op_unop]⟩⟩

/-- A division ring `D` is radicable if and only if `Dᵐᵒᵖ` is radicable. -/
theorem isRadicable_mulOpposite_iff (D : Type*) [DivisionRing D] :
    IsRadicable Dᵐᵒᵖ ↔ IsRadicable D := by
  refine ⟨fun h ↦ ⟨fun a {k} hk ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨b, hb⟩ := @IsRadicable.exists_pow_eq Dᵐᵒᵖ _ h (op a) k hk
  exact ⟨unop b, by simpa [unop_pow] using congrArg unop hb⟩

/-- Every algebraically closed field is radicable. -/
theorem IsRadicable.of_isAlgClosed (F : Type*) [Field F] [IsAlgClosed F] : IsRadicable F :=
  ⟨fun a {_} hk ↦ IsAlgClosed.exists_pow_nat_eq a hk⟩

/-- The two-element field `ZMod 2` is radicable (`x ^ k = x` for every `x : ZMod 2` and `k ≥ 1`). -/
instance instIsRadicableZModTwo : IsRadicable (ZMod 2) :=
  ⟨fun a {k} hk ↦ ⟨a, by fin_cases a; exacts [zero_pow hk.ne', one_pow k]⟩⟩

/-- In a finite radicable division ring `D`, every element is `0` or `1`. -/
theorem IsRadicable.eq_zero_or_eq_one_of_finite {D : Type*} [DivisionRing D] [IsRadicable D]
    [Finite D] (a : D) : a = 0 ∨ a = 1 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    let _ : Fintype Dˣ := Fintype.ofFinite Dˣ
    have hk : 0 < Fintype.card Dˣ := Fintype.card_pos
    obtain ⟨b, hb⟩ := IsRadicable.exists_pow_eq a hk
    have hb0 : b ≠ 0 := by rintro rfl; rw [zero_pow hk.ne'] at hb; exact ha hb.symm
    have hval := congrArg Units.val (pow_card_eq_one (x := Units.mk0 b hb0))
    rw [Units.val_pow_eq_pow_val, Units.val_mk0] at hval
    exact hb.symm.trans hval

/-- Every finite radicable division ring is isomorphic to `ZMod 2`. -/
theorem IsRadicable.nonempty_ringEquiv_zmod_two_of_finite {D : Type*} [DivisionRing D]
    [IsRadicable D] [Finite D] : Nonempty (D ≃+* ZMod 2) := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  have huniv : (Finset.univ : Finset D) = {0, 1} := by
    ext x; simp [IsRadicable.eq_zero_or_eq_one_of_finite x]
  have hcard : Fintype.card D = 2 := by rw [Fintype.card, huniv, Finset.card_pair zero_ne_one]
  exact ⟨(ZMod.ringEquivOfPrime D Nat.prime_two hcard).symm⟩

/-- **Mahdavi-Hezavehi–Motiee dichotomy**: every radicable division ring is either infinite or
ring-isomorphic to `ZMod 2`. -/
theorem IsRadicable.infinite_or_nonempty_ringEquiv_zmod_two (D : Type*) [DivisionRing D]
    [IsRadicable D] : Infinite D ∨ Nonempty (D ≃+* ZMod 2) := by
  by_cases hfin : Finite D
  · exact Or.inr IsRadicable.nonempty_ringEquiv_zmod_two_of_finite
  · exact Or.inl (not_finite_iff_infinite.mp hfin)

/-! ### 3. Bridges for Right and Left Algebraically Closed Division Rings -/

/-- Monic characterization of `PaperLib.DivisionRing.IsRightAlgClosed`: it suffices that every monic
polynomial of positive degree in `D[X]` has a right root in `D`. -/
theorem isRightAlgClosed_iff_monic (D : Type*) [DivisionRing D] :
    PaperLib.DivisionRing.IsRightAlgClosed D ↔
      ∀ {p : D[X]}, p.Monic → 0 < p.natDegree → ∃ a : D, p.eval a = 0 := by
  refine ⟨fun h p _ hp ↦ h p hp, fun h p hp ↦ ?_⟩
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
  let q : D[X] := C p.leadingCoeff⁻¹ * p
  have hdeg : q.natDegree = p.natDegree := natDegree_C_mul (inv_ne_zero hlc)
  have hmon : q.Monic := by
    rw [Monic.def, leadingCoeff, hdeg]; dsimp [q]
    rw [coeff_C_mul, ← leadingCoeff, inv_mul_cancel₀ hlc]
  obtain ⟨a, ha⟩ := h hmon (hdeg.symm ▸ hp)
  rw [eval_C_mul, mul_eq_zero] at ha
  exact ⟨a, ha.resolve_left (inv_ne_zero hlc)⟩

/-- Opposite-ring duality: `D` is right algebraically closed iff `Dᵐᵒᵖ` is left algebraically
closed. -/
theorem isRightAlgClosed_iff_isLeftAlgClosed_mulOpposite (D : Type*) [DivisionRing D] :
    PaperLib.DivisionRing.IsRightAlgClosed D ↔ PaperLib.DivisionRing.IsLeftAlgClosed Dᵐᵒᵖ := by
  let e : D ≃+* Dᵐᵒᵖᵐᵒᵖ :=
    { toFun := fun x ↦ op (op x), invFun := fun x ↦ unop (unop x)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun x y ↦ by simp [op_mul], map_add' := fun x y ↦ by simp [op_add] }
  rw [PaperLib.DivisionRing.isLeftAlgClosed_iff_isRightAlgClosed_mulOpposite,
    PaperLib.RingEquiv.isRightAlgClosed_iff e]

/-- Monic characterization of `PaperLib.DivisionRing.IsLeftAlgClosed`. -/
theorem isLeftAlgClosed_iff_monic (D : Type*) [DivisionRing D] :
    PaperLib.DivisionRing.IsLeftAlgClosed D ↔
      ∀ {p : D[X]}, p.Monic → 0 < p.natDegree → ∃ a : D, PaperLib.Polynomial.evalLeft p a = 0 := by
  rw [PaperLib.DivisionRing.isLeftAlgClosed_iff_isRightAlgClosed_mulOpposite,
    isRightAlgClosed_iff_monic]
  constructor
  · intro h p hmon hp
    have hp' : 0 < (opRingEquiv D (op p)).natDegree := by simpa using hp
    obtain ⟨b, hb⟩ := h (PaperLib.Polynomial.monic_opRingEquiv_iff.mpr hmon) hp'
    exact ⟨unop b, op_injective (by rwa [op_evalLeft, op_unop, op_zero])⟩
  · intro h q hmon hq
    let p : D[X] := unop ((opRingEquiv D).symm q)
    have hop : opRingEquiv D (op p) = q := by simp [p]
    have hmon' : p.Monic := by
      simpa using (PaperLib.Polynomial.monic_opRingEquiv_iff (p := op p)).mp (hop.symm ▸ hmon)
    have hp' : 0 < p.natDegree := by
      have h1 : (opRingEquiv D (op p)).natDegree = p.natDegree := natDegree_opRingEquiv (op p)
      rw [hop] at h1; omega
    obtain ⟨a, ha⟩ := h hmon' hp'
    exact ⟨op a, by rw [← hop, ← op_evalLeft, ha, op_zero]⟩

/-- Every right algebraically closed division ring is radicable (`X ^ k - C a` has a right root). -/
theorem IsRightAlgClosed.isRadicable {D : Type*} [DivisionRing D]
    (hD : PaperLib.DivisionRing.IsRightAlgClosed D) :
    IsRadicable D := ⟨fun a {k} hk ↦ by
  have hpos : 0 < (X ^ k - C a : D[X]).natDegree := by rw [natDegree_X_pow_sub_C]; exact hk
  obtain ⟨b, hb⟩ := hD _ hpos
  exact ⟨b, by rwa [eval_sub, eval_X_pow, eval_C, sub_eq_zero] at hb⟩⟩

/-- Every left algebraically closed division ring is radicable. -/
theorem IsLeftAlgClosed.isRadicable {D : Type*} [DivisionRing D]
    (hD : PaperLib.DivisionRing.IsLeftAlgClosed D) :
    IsRadicable D :=
  (isRadicable_mulOpposite_iff D).mp <|
    IsRightAlgClosed.isRadicable
      ((PaperLib.DivisionRing.isLeftAlgClosed_iff_isRightAlgClosed_mulOpposite (D := D)).mp hD)

/-- The finite field `ZMod 2` is *not* right algebraically closed (`X ^ 2 + X + 1` has no root). -/
theorem not_isRightAlgClosed_zmod_two : ¬ PaperLib.DivisionRing.IsRightAlgClosed (ZMod 2) := by
  intro h
  let p : (ZMod 2)[X] := X ^ 2 + X + 1
  have hp_c2 : p.coeff 2 ≠ 0 := by
    rw [show p = X ^ 2 + X + 1 from rfl, coeff_add, coeff_add, coeff_X_pow,
      coeff_X_of_ne_one (by decide), coeff_one]
    decide
  have hp_deg : 0 < p.natDegree := Nat.zero_lt_two.trans_le (le_natDegree_of_ne_zero hp_c2)
  obtain ⟨a, ha⟩ := h p hp_deg
  dsimp [p] at ha
  rw [eval_add, eval_add, eval_X_pow, eval_X, eval_one] at ha
  revert a ha; decide

/-- Every right algebraically closed division ring is infinite. -/
theorem IsRightAlgClosed.infinite {D : Type*} [DivisionRing D]
    (hD : PaperLib.DivisionRing.IsRightAlgClosed D) :
    Infinite D := by
  have _ : IsRadicable D := IsRightAlgClosed.isRadicable hD
  exact (IsRadicable.infinite_or_nonempty_ringEquiv_zmod_two D).elim id fun ⟨e⟩ ↦
    False.elim (not_isRightAlgClosed_zmod_two ((PaperLib.RingEquiv.isRightAlgClosed_iff e).mp hD))

/-- Every left algebraically closed division ring is infinite. -/
theorem IsLeftAlgClosed.infinite {D : Type*} [DivisionRing D]
    (hD : PaperLib.DivisionRing.IsLeftAlgClosed D) :
    Infinite D :=
  have _ : Infinite Dᵐᵒᵖ :=
    IsRightAlgClosed.infinite
      ((PaperLib.DivisionRing.isLeftAlgClosed_iff_isRightAlgClosed_mulOpposite (D := D)).mp hD)
  Infinite.of_injective (unop : Dᵐᵒᵖ → D) unop_injective

/-- Over a right algebraically closed division ring `D`, right evaluation `p.eval : D → D`
is surjective for every polynomial `p : D[X]` of positive degree (`0 < p.natDegree`). -/
theorem IsRightAlgClosed.eval_surjective {D : Type*} [DivisionRing D]
    (hD : PaperLib.DivisionRing.IsRightAlgClosed D) {p : D[X]} (hp : 0 < p.natDegree) :
    Function.Surjective p.eval := fun d ↦ by
  have hdeg : 0 < (p - C d).natDegree := by
    rwa [natDegree_sub_eq_left_of_natDegree_lt (natDegree_C d ▸ hp)]
  obtain ⟨a, ha⟩ := hD _ hdeg
  exact ⟨a, by rwa [eval_sub, eval_C, sub_eq_zero] at ha⟩

/-- Over a right algebraically closed division ring `D` containing a central field `F`, every
nonconstant polynomial `p : F[X]` (`0 < p.natDegree`) induces a surjective evaluation map on `D`. -/
theorem eval_map_surjective {F D : Type*} [Field F] [DivisionRing D] [Algebra F D]
    (hD : PaperLib.DivisionRing.IsRightAlgClosed D) {p : F[X]} (hp : 0 < p.natDegree) :
    Function.Surjective fun x : D ↦ (p.map (algebraMap F D)).eval x :=
  IsRightAlgClosed.eval_surjective hD
    ((natDegree_map_eq_of_injective (algebraMap F D).injective p).symm ▸ hp)

/-- A commutative field `F` that is right algebraically closed is algebraically closed. -/
theorem isAlgClosed_of_isRightAlgClosed_of_field (F : Type*) [Field F]
    (hF : PaperLib.DivisionRing.IsRightAlgClosed F) : IsAlgClosed F :=
  IsAlgClosed.of_exists_root F fun _ _ hp ↦ hF _ hp.natDegree_pos

/-- For a commutative field `F`, `PaperLib.DivisionRing.IsRightAlgClosed F` is equivalent to
`IsAlgClosed F`. -/
theorem isRightAlgClosed_iff_isAlgClosed (F : Type*) [Field F] :
    PaperLib.DivisionRing.IsRightAlgClosed F ↔ IsAlgClosed F :=
  ⟨fun h ↦ isAlgClosed_of_isRightAlgClosed_of_field F h,
    fun _ ↦ PaperLib.DivisionRing.IsRightAlgClosed.of_isAlgClosed⟩

/-- For a commutative field `F`, `PaperLib.DivisionRing.IsLeftAlgClosed F` is equivalent to
`IsAlgClosed F`. -/
theorem isLeftAlgClosed_iff_isAlgClosed (F : Type*) [Field F] :
    PaperLib.DivisionRing.IsLeftAlgClosed F ↔ IsAlgClosed F :=
  ⟨fun h ↦ IsAlgClosed.of_exists_root F fun _ _ hp ↦ by
    obtain ⟨a, ha⟩ := h _ hp.natDegree_pos
    exact ⟨a, by rwa [← PaperLib.Polynomial.evalLeft_eq_eval]⟩,
    fun _ ↦ PaperLib.DivisionRing.IsLeftAlgClosed.of_isAlgClosed⟩

/-! ### 4. Non-Vanishing of Nonzero Polynomials on Infinite Division Rings -/

section InfiniteNonvanishing

private noncomputable def conjRingEquiv {D : Type*} [DivisionRing D] {u : D} (hu : u ≠ 0) :
    D ≃+* D :=
  { toFun := fun x ↦ u * x * u⁻¹, invFun := fun x ↦ u⁻¹ * x * u
    left_inv := fun x ↦ by simp [mul_assoc, hu], right_inv := fun x ↦ by simp [mul_assoc, hu]
    map_mul' := fun x y ↦ by simp [mul_assoc, hu]
    map_add' := fun x y ↦ by simp [mul_add, add_mul] }

private lemma inv_mul_pow_mul {D : Type*} [DivisionRing D] {u : D} (hu : u ≠ 0) (x : D) :
    ∀ i : ℕ, (u⁻¹ * x * u) ^ i = u⁻¹ * x ^ i * u
  | 0 => by simp [hu]
  | i + 1 => by rw [pow_succ, inv_mul_pow_mul hu x i, pow_succ]; simp [mul_assoc, hu]

private lemma conj_eval {D : Type*} [DivisionRing D] (f : D[X]) {u : D} (hu : u ≠ 0)
    (x : D) :
    u * f.eval (u⁻¹ * x * u) * u⁻¹ = (f.map (conjRingEquiv hu).toRingHom).eval x := by
  rw [eval_eq_sum_range, eval_eq_sum_range,
    natDegree_map_eq_of_injective (conjRingEquiv hu).injective, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_map, inv_mul_pow_mul hu x i]
  change u * (f.coeff i * (u⁻¹ * x ^ i * u)) * u⁻¹ = (u * f.coeff i * u⁻¹) * x ^ i
  simp [mul_assoc, hu]

private lemma mem_center_of_minimal_vanishing {D : Type*} [DivisionRing D] {f : D[X]}
    (hmon : f.Monic) (hvan : ∀ x : D, f.eval x = 0)
    (hmin : ∀ g : D[X], g ≠ 0 → (∀ x : D, g.eval x = 0) → f.natDegree ≤ g.natDegree)
    (i : ℕ) : f.coeff i ∈ Subfield.center D := by
  rw [Subfield.mem_center_iff]; intro u
  by_cases hu : u = 0
  · simp [hu]
  · let σ : D →+* D := (conjRingEquiv hu).toRingHom
    let g : D[X] := f - f.map σ
    have hg_van : ∀ x : D, g.eval x = 0 := fun x ↦ by
      rw [eval_sub, hvan x, ← conj_eval f hu x, hvan (u⁻¹ * x * u), mul_zero, zero_mul, sub_self]
    have hg_zero : g = 0 := by
      by_contra hg0
      have hf_map_mon : (f.map σ).Monic := hmon.map σ
      have hdeg_eq : (f.map σ).degree = f.degree := by
        rw [degree_eq_natDegree hf_map_mon.ne_zero, degree_eq_natDegree hmon.ne_zero,
          natDegree_map_eq_of_injective (conjRingEquiv hu).injective f]
      have hlc_eq : (f.map σ).leadingCoeff = f.leadingCoeff := by
        rw [hf_map_mon.leadingCoeff, hmon.leadingCoeff]
      exact (natDegree_lt_natDegree hg0
        (degree_sub_lt_left hdeg_eq.symm hmon.ne_zero hlc_eq.symm)).not_ge (hmin g hg0 hg_van)
    have hcoeff : f.coeff i = u * f.coeff i * u⁻¹ := by
      have hc := congrArg (fun p : D[X] ↦ p.coeff i) (sub_eq_zero.mp hg_zero)
      rwa [coeff_map] at hc
    calc
      u * f.coeff i = (u * f.coeff i * u⁻¹) * u := by simp [mul_assoc, hu]
      _ = f.coeff i * u := by rw [← hcoeff]

private lemma pow_mem_span_of_central_monic_vanishing {D : Type*} [DivisionRing D]
    {K : Type*} [Field K] [Algebra K D] {f₀ : K[X]} (hmon : f₀.Monic)
    (x : D) (hx : (f₀.map (algebraMap K D)).eval x = 0) :
    ∀ m : ℕ, x ^ m ∈ Submodule.span K (Set.range fun j : Fin f₀.natDegree ↦ x ^ j.1) := by
  set d := f₀.natDegree
  set W := Submodule.span K (Set.range fun j : Fin d ↦ x ^ j.1)
  have hxd : x ^ d = -(∑ i ∈ Finset.range d, algebraMap K D (f₀.coeff i) * x ^ i) := by
    have hx' := hx
    rw [eval_eq_sum_range, natDegree_map_eq_of_injective (algebraMap K D).injective,
      Finset.sum_range_succ] at hx'
    simp only [coeff_map] at hx'
    rw [show f₀.coeff d = 1 from hmon.coeff_natDegree, map_one, one_mul] at hx'
    exact eq_neg_of_add_eq_zero_right hx'
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < d
    · exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
    · push Not at hm
      have hmul : x ^ m =
          -(∑ i ∈ Finset.range d, algebraMap K D (f₀.coeff i) * x ^ (m - d + i)) := by
        rw [show x ^ m = x ^ (m - d) * x ^ d by rw [← pow_add, Nat.sub_add_cancel hm],
          hxd, mul_neg, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, ← Algebra.commutes (f₀.coeff i) (x ^ (m - d)), mul_assoc, ← pow_add]
      rw [hmul]
      refine neg_mem (Submodule.sum_mem W fun i hi ↦ ?_)
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem W _ (ih (m - d + i) (by have := Finset.mem_range.mp hi; omega))

/-- **Lam's non-vanishing theorem**: over any infinite division ring `D`, no nonzero polynomial
`p : D[X]` vanishes identically under right evaluation on `D`. -/
theorem exists_eval_ne_zero_of_infinite {D : Type*} [DivisionRing D] [Infinite D]
    {p : D[X]} (hp : p ≠ 0) : ∃ a : D, p.eval a ≠ 0 := by
  classical
  by_cases hcomm : IsMulCommutative D
  · let _ : Field D :=
      { __ := ‹DivisionRing D›, mul_comm := (IsMulCommutative.is_comm (M := D)).comm }
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset p.roots.toFinset
    refine ⟨a, fun hroot ↦ ha ?_⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hroot)
  · by_contra! hvan_p
    let P : ℕ → Prop := fun d ↦ ∃ g : D[X], g ≠ 0 ∧ g.natDegree = d ∧ ∀ x : D, g.eval x = 0
    have hP : ∃ d, P d := ⟨p.natDegree, p, hp, rfl, hvan_p⟩
    let d := Nat.find hP
    obtain ⟨g, hg0, hgd, hg_van⟩ := Nat.find_spec hP
    have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
    let f : D[X] := C g.leadingCoeff⁻¹ * g
    have hf_deg : f.natDegree = d := by rw [natDegree_C_mul (inv_ne_zero hlc), hgd]
    have hf_mon : f.Monic := by
      dsimp [f]
      rw [Monic.def, leadingCoeff, natDegree_C_mul (inv_ne_zero hlc), coeff_C_mul, ← leadingCoeff,
        inv_mul_cancel₀ hlc]
    have hf_van : ∀ x : D, f.eval x = 0 := fun x ↦ by
      rw [eval_C_mul, hg_van x, mul_zero]
    have hf_min : ∀ h : D[X], h ≠ 0 → (∀ x : D, h.eval x = 0) → f.natDegree ≤ h.natDegree :=
      fun h hh0 hh_van ↦ hf_deg ▸ Nat.find_min' hP ⟨h, hh0, rfl, hh_van⟩
    have hcent : ∀ i, f.coeff i ∈ Subfield.center D :=
      mem_center_of_minimal_vanishing hf_mon hf_van hf_min
    let K := Subfield.center D
    let _ : Algebra K D :=
      { algebraMap := K.subtype, commutes' := fun z x ↦ (Subfield.mem_center_iff.mp z.2 x).symm
        smul_def' := fun _ _ ↦ rfl }
    let f₀ : K[X] := f.sum fun e _ ↦ monomial e ⟨f.coeff e, hcent e⟩
    have hf₀_coeff : ∀ n, f₀.coeff n = ⟨f.coeff n, hcent n⟩ := fun n ↦ by
      dsimp [f₀]; rw [coeff_sum, sum_def]
      simp only [coeff_monomial_apply, Finset.sum_ite_eq', mem_support_iff]
      split_ifs with hn
      · rfl
      · exact Subtype.ext (not_ne_iff.mp hn).symm
    have hf_map : f₀.map (algebraMap K D) = f := by
      ext n; rw [coeff_map, hf₀_coeff]; rfl
    have hf₀_deg : f₀.natDegree = d := by
      have h1 := natDegree_map_eq_of_injective (algebraMap K D).injective f₀
      rwa [hf_map, hf_deg, eq_comm] at h1
    have hf₀_mon : f₀.Monic := by
      rw [Monic.def, leadingCoeff, hf₀_coeff]
      exact Subtype.ext (by
        change f.coeff f₀.natDegree = 1
        rw [hf₀_deg.trans hf_deg.symm, hf_mon.coeff_natDegree])
    by_cases hK_fin : Finite K
    · let _ : Fintype K := Fintype.ofFinite K
      let M : ℕ := Fintype.card K ^ d
      have hpow_one : ∀ x : D, x ≠ 0 → x ^ M.factorial = 1 := by
        intro x hx0
        let W := Submodule.span K (Set.range fun j : Fin f₀.natDegree ↦ x ^ j.1)
        have hmem_all : ∀ m : ℕ, x ^ m ∈ W :=
          pow_mem_span_of_central_monic_vanishing hf₀_mon x (by rw [hf_map]; exact hf_van x)
        let φ : (Fin f₀.natDegree → K) → W := fun c ↦
          ⟨∑ j : Fin f₀.natDegree, c j • x ^ j.1,
            Submodule.sum_mem W fun j _ ↦
              Submodule.smul_mem W (c j) (Submodule.subset_span ⟨j, rfl⟩)⟩
        have hφ_surj : Function.Surjective φ := by
          rintro ⟨y, hy⟩; rw [Submodule.mem_span_range_iff_exists_fun] at hy
          obtain ⟨c, rfl⟩ := hy; exact ⟨c, rfl⟩
        let _ : Finite W := Finite.of_surjective φ hφ_surj
        let _ : Fintype W := Fintype.ofFinite W
        have hcardW : Fintype.card W ≤ M :=
          (Fintype.card_le_of_surjective φ hφ_surj).trans_eq (by simp [M, hf₀_deg])
        let ψ : Fin (M + 1) → W := fun m ↦ ⟨x ^ m.1, hmem_all m.1⟩
        obtain ⟨a, b, hab, hψ⟩ := Fintype.exists_ne_map_eq_of_card_lt ψ
          (by simp only [Fintype.card_fin]; omega)
        have hval : x ^ a.1 = x ^ b.1 := congrArg Subtype.val hψ
        have hab_val : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
        wlog hab_lt : a.1 < b.1 generalizing a b
        · exact this b a hab.symm hψ.symm hval.symm hab_val.symm
            (lt_of_le_of_ne (not_lt.mp hab_lt) hab_val.symm)
        have hpow_diff : x ^ (b.1 - a.1) = 1 := mul_left_cancel₀ (pow_ne_zero a.1 hx0)
          (by rw [← pow_add, Nat.add_sub_of_le hab_lt.le, mul_one, hval])
        obtain ⟨q, hq⟩ := Nat.dvd_factorial (by omega : 1 ≤ b.1 - a.1) (by omega : b.1 - a.1 ≤ M)
        rw [hq, pow_mul, hpow_diff, one_pow]
      exact hcomm (isMulCommutative_of_pow_eq_one (Nat.factorial_pos M) hpow_one)
    · have _ : Infinite K := not_finite_iff_infinite.mp hK_fin
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset f₀.roots.toFinset
      have hev_ne : f₀.eval c ≠ 0 := fun hroot ↦
        hc (Multiset.mem_toFinset.mpr ((mem_roots hf₀_mon.ne_zero).mpr hroot))
      have hmap_ev : f.eval (algebraMap K D c) = algebraMap K D (f₀.eval c) := by
        rw [← hf_map, eval_map_apply]
      exact hev_ne ((algebraMap K D).injective (by rw [← hmap_ev, hf_van, map_zero]))

/-- Over an infinite division ring `D`, `p : D[X]` vanishes identically under right evaluation only
if `p = 0`. -/
theorem eq_zero_of_forall_eval_eq_zero_of_infinite {D : Type*} [DivisionRing D] [Infinite D]
    {p : D[X]} (h : ∀ a : D, p.eval a = 0) : p = 0 := by
  by_contra hp; obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_infinite hp; exact ha (h a)

/-- Over an infinite division ring `D`, no nonzero polynomial `p : D[X]` vanishes identically under
left evaluation on `D`. -/
theorem exists_evalLeft_ne_zero_of_infinite {D : Type*} [DivisionRing D] [Infinite D]
    {p : D[X]} (hp : p ≠ 0) : ∃ a : D, PaperLib.Polynomial.evalLeft p a ≠ 0 := by
  have _ : Infinite Dᵐᵒᵖ := Infinite.of_injective (op : D → Dᵐᵒᵖ) op_injective
  have hq : opRingEquiv D (op p) ≠ 0 := fun h0 ↦
    hp (op_injective ((opRingEquiv D).injective (h0.trans (map_zero _).symm)))
  obtain ⟨b, hb⟩ := exists_eval_ne_zero_of_infinite hq
  exact ⟨unop b, fun h0 ↦ hb (by rw [← op_unop b, ← op_evalLeft, h0, op_zero])⟩

end InfiniteNonvanishing

end DivisionRing

/-! ### 5. Niven–Jacobson Radicability Corollary -/

namespace Quaternion

/-- Over any ordered real closed field `R`, `ℍ[R]` is a radicable division ring. -/
theorem isRadicable_of_isRealClosed {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] : DivisionRing.IsRadicable ℍ[R] :=
  DivisionRing.IsRightAlgClosed.isRadicable (PaperLib.Quaternion.isRightAlgClosed_of_isRealClosed R)

end Quaternion

/-! ### 6. Finite-Dimensional Classification and Left-Right Equivalence -/

namespace DivisionRing

section FiniteDimensionalClassification

private lemma isCentral_of_mem_range_iff {F D : Type*} [Field F] [DivisionRing D] [Algebra F D]
    (hcenter : ∀ x : D, x ∈ Set.range (algebraMap F D) ↔ ∀ y : D, x * y = y * x) :
    Algebra.IsCentral F D := ⟨fun x hx ↦ by
  obtain ⟨r, hr⟩ := (hcenter x).mpr fun y ↦ (Subalgebra.mem_center_iff.mp hx y).symm
  exact Algebra.mem_bot.mpr ⟨r, hr⟩⟩

/-- **Classification of finite-dimensional right algebraically closed division rings**
(central-algebra form): if `D` is a right algebraically closed division ring of finite dimension
over a central field `F` (`Algebra.IsCentral F D`), then either `F` is algebraically closed and
`D ≃ₐ[F] F`, or `F` is real closed and `D ≃ₐ[F] ℍ[F]`. -/
theorem classify_of_isRightAlgClosed_of_isCentral (F D : Type*) [Field F] [DivisionRing D]
    [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    (hD : PaperLib.DivisionRing.IsRightAlgClosed D) :
    (IsAlgClosed F ∧ Nonempty (D ≃ₐ[F] F)) ∨
      (IsRealClosed F ∧ Nonempty (D ≃ₐ[F] ℍ[F])) :=
  ((PaperLib.DivisionRing.nivenJacobsonBaer_tfae F D).out 2 5).mp hD

/-- **Classification of finite-dimensional right algebraically closed division rings** (explicit
center hypothesis): if `D` is a right algebraically closed division ring finite-dimensional over a
subfield `F` whose image is the exact center of `D`, then either `F` is algebraically closed and
`D ≃ₐ[F] F`, or `F` is real closed and `D ≃ₐ[F] ℍ[F]`. -/
theorem classify_of_isRightAlgClosed_of_finiteDimensional (F D : Type*) [Field F]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    (hD : PaperLib.DivisionRing.IsRightAlgClosed D)
    (hcenter : ∀ x : D, x ∈ Set.range (algebraMap F D) ↔ ∀ y : D, x * y = y * x) :
    (IsAlgClosed F ∧ Nonempty (D ≃ₐ[F] F)) ∨
      (IsRealClosed F ∧ Nonempty (D ≃ₐ[F] ℍ[F])) := by
  have _ : Algebra.IsCentral F D := isCentral_of_mem_range_iff hcenter
  exact classify_of_isRightAlgClosed_of_isCentral F D hD

/-- **Classification of finite-dimensional right algebraically closed division rings**
(center-subfield form): if a right algebraically closed division ring `D` is finite-dimensional
over `Subfield.center D`, then either `Subfield.center D` is algebraically closed and
`D ≃+* Subfield.center D`, or `Subfield.center D` is real closed and `D ≃+* ℍ[Subfield.center D]`.
-/
theorem classify_center_of_isRightAlgClosed (D : Type*) [DivisionRing D]
    (hD : PaperLib.DivisionRing.IsRightAlgClosed D) [FiniteDimensional (Subfield.center D) D] :
    (IsAlgClosed (Subfield.center D) ∧ Nonempty (D ≃+* Subfield.center D)) ∨
      (IsRealClosed (Subfield.center D) ∧ Nonempty (D ≃+* ℍ[Subfield.center D])) := by
  let Z := Subfield.center D
  let instAlg : Algebra Z D :=
    { toSMul := inferInstance, algebraMap := Z.subtype
      commutes' := fun z x ↦ (Subfield.mem_center_iff.mp z.2 x).symm, smul_def' := fun _ _ ↦ rfl }
  have hmod_eq : instAlg.toModule = (inferInstance : Module Z D) := by ext; rfl
  have hfin : @FiniteDimensional Z D _ _ instAlg.toModule := by rw [hmod_eq]; infer_instance
  rcases @classify_of_isRightAlgClosed_of_finiteDimensional Z D _ _ instAlg hfin hD
    (fun x ↦ ⟨by rintro ⟨z, rfl⟩ y; exact (Subfield.mem_center_iff.mp z.2 y).symm,
      fun hx ↦ ⟨⟨x, Subfield.mem_center_iff.mpr fun y ↦ (hx y).symm⟩, rfl⟩⟩) with
    ⟨h1, ⟨e⟩⟩ | ⟨h2, ⟨e⟩⟩
  · exact Or.inl ⟨h1, ⟨e.toRingEquiv⟩⟩
  · exact Or.inr ⟨h2, ⟨e.toRingEquiv⟩⟩

/-- For a division ring `D` finite-dimensional over its center `F` (`Algebra.IsCentral F D`),
`D` is right algebraically closed if and only if `D` is left algebraically closed. -/
theorem isRightAlgClosed_iff_isLeftAlgClosed_of_isCentral (F D : Type*) [Field F]
    [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D] :
    PaperLib.DivisionRing.IsRightAlgClosed D ↔ PaperLib.DivisionRing.IsLeftAlgClosed D :=
  (PaperLib.DivisionRing.nivenJacobsonBaer_tfae F D).out 2 3

/-- Explicit-center form of `isRightAlgClosed_iff_isLeftAlgClosed_of_isCentral`. -/
theorem isRightAlgClosed_iff_isLeftAlgClosed_of_finiteDimensional (F D : Type*) [Field F]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    (hcenter : ∀ x : D, x ∈ Set.range (algebraMap F D) ↔ ∀ y : D, x * y = y * x) :
    PaperLib.DivisionRing.IsRightAlgClosed D ↔ PaperLib.DivisionRing.IsLeftAlgClosed D :=
  have _ : Algebra.IsCentral F D := isCentral_of_mem_range_iff hcenter
  isRightAlgClosed_iff_isLeftAlgClosed_of_isCentral F D

end FiniteDimensionalClassification

/-! ### 7. Concrete Non-Vacuity and Sharpness Witnesses -/

-- `ℂ` is a commutative right- and left-algebraically-closed and radicable division ring.
example :
    PaperLib.DivisionRing.IsRightAlgClosed ℂ ∧ PaperLib.DivisionRing.IsLeftAlgClosed ℂ ∧
      IsRadicable ℂ :=
  ⟨PaperLib.DivisionRing.IsRightAlgClosed.of_isAlgClosed,
    PaperLib.DivisionRing.IsLeftAlgClosed.of_isAlgClosed,
    IsRadicable.of_isAlgClosed ℂ⟩

-- The Hamilton quaternions `ℍ[ℝ]` form a genuine noncommutative right- and left-algebraically-
-- closed and radicable division ring.
example :
    PaperLib.DivisionRing.IsRightAlgClosed ℍ[ℝ] ∧ PaperLib.DivisionRing.IsLeftAlgClosed ℍ[ℝ] ∧
      IsRadicable ℍ[ℝ] ∧ ¬ IsMulCommutative ℍ[ℝ] :=
  ⟨PaperLib.Quaternion.isRightAlgClosed_real, PaperLib.Quaternion.isLeftAlgClosed_real,
    Quaternion.isRadicable_of_isRealClosed, not_isMulCommutative_quaternion_real⟩

/-- Separating negative witness: `ℝ` is not left algebraically closed, since `X ^ 2 + 1` has no
real left root. -/
theorem not_isLeftAlgClosed_real : ¬ PaperLib.DivisionRing.IsLeftAlgClosed ℝ := by
  intro h
  obtain ⟨r, hr⟩ := h (X ^ 2 + 1) (by simp)
  rw [PaperLib.Polynomial.evalLeft_add, PaperLib.Polynomial.evalLeft_X_pow,
    PaperLib.Polynomial.evalLeft_one] at hr
  nlinarith

/-- Sharpness witness: `ZMod 2` is a finite radicable division ring (realizing the finite branch of
`IsRadicable.infinite_or_nonempty_ringEquiv_zmod_two`) that is *not* right algebraically closed. -/
theorem zmod_two_isRadicable_not_isRightAlgClosed :
    IsRadicable (ZMod 2) ∧ ¬ PaperLib.DivisionRing.IsRightAlgClosed (ZMod 2) :=
  ⟨inferInstance, not_isRightAlgClosed_zmod_two⟩

end DivisionRing

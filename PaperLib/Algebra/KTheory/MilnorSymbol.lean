module

public import PaperLib.Algebra.KTheory.SteinbergWeyl

import TauCeti.GroupTheory.Commutator
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# Milnor Symbols in `K₂`, the Steinberg Relation, and Surjective Generation over Fields

Building on `PaperLib.Algebra.KTheory.SteinbergWeyl`, this module defines the Milnor symbol
`{u, v} ∈ K₂(R)` (`Algebra.KTheory.milnorSym`) over any commutative ring `R`, proves its
index-independence, skew-symmetry, bimultiplicativity, and functoriality together with the
unit-sum identity `milnorSym_of_add_eq_one` and the Steinberg relation `{u, 1 - u} = 1` over
fields, and establishes via the Steinberg Bruhat decomposition that Milnor symbols generate
`PaperLib.Algebra.KTheory.AlgebraicK2 F` for every field `F` (Milnor, *Introduction to Algebraic
K-Theory*,
§§8–9; Matsumoto, *Ann. Sci. Éc. Norm. Supér.* (4) 2 (1969), 1–62).

## Main declarations

* `Algebra.KTheory.milnorSym_mem_ker`, `Algebra.KTheory.milnorSym`: the Milnor symbol `{u, v}`
  in `PaperLib.Algebra.KTheory.AlgebraicK2 R` (`[CommRing R]`), identified with `⁅h_{ij}(u),
  h_{ik}(v)⁆` for any
  pairwise distinct `i, j, k` (`commutatorElement_steinbergTorus_eq_milnorSym`).
* `Algebra.KTheory.milnorSym_swap`, `Algebra.KTheory.milnorSym_mul_left`,
  `Algebra.KTheory.milnorSym_mul_right`, `Algebra.KTheory.milnorSym_map`: skew-symmetry,
  bimultiplicativity, and naturality of `{u, v}` over arbitrary commutative rings.
* `Algebra.KTheory.milnorSym_of_add_eq_one`, `Algebra.KTheory.milnorSym_one_sub`,
  `Algebra.KTheory.milnorSym_neg_self`, `Algebra.KTheory.milnorSym_self_eq_neg_one`: the
  unit-sum Steinberg relation over commutative rings and `{u, 1 - u} = 1`, `{u, -u} = 1`,
  `{u, u} = {u, -1}` over any field `F`.
* `Algebra.KTheory.upperTriSubgroup`, `Algebra.KTheory.injOn_toStableGL_upperTriSubgroup`,
  `Algebra.KTheory.ker_toStableGL_inf_torusSubgroup_le`,
  `Algebra.KTheory.closure_range_milnorSym`: finite-rank upper-triangular unipotent subgroup of
  `St(R)`, injectivity of `toStableGL` on `upperTriSubgroup`, torus kernel generation by symbols,
  and surjective generation of `PaperLib.Algebra.KTheory.AlgebraicK2 F` by Milnor symbols over
  every field `F`.
* `Algebra.KTheory.milnorSym_rat_half_half`,
  `Algebra.KTheory.exists_steinberg_relation_witness_rat`,
  `Algebra.KTheory.exists_non_unit_diff_field_witness`: concrete non-vacuity witnesses and
  boundary witness for `1 - u = 0`.
-/

public section

noncomputable section

open TauCeti
open PaperLib.Algebra.KTheory.IndexedSteinbergGroup (gen)
open scoped commutatorElement

namespace PaperLib.Algebra.KTheory

/-! ### 1. The Milnor Symbol in `K₂(R)` and the Steinberg Relation -/

section MilnorSymbol

private lemma units_val_inv_neg_aux {R : Type*} [Ring R] (u : Rˣ) :
    (((-u)⁻¹ : Rˣ) : R) = -((u⁻¹ : Rˣ) : R) := by
  have h : (-u)⁻¹ = -u⁻¹ := inv_eq_of_mul_eq_one_right (Units.ext (by simp))
  rw [h]
  rfl

private lemma k2_val_mem_center {R : Type*} [Ring R] (z : AlgebraicK2 R) :
    (z : SteinbergGroup R) ∈ Subgroup.center (SteinbergGroup R) := by
  have hz := AlgebraicK2.subtype_mem_center z
  rwa [AlgebraicK2.subtype_apply] at hz

/-- Over any commutative ring `R`, the multiplicative defect
`h_{01}(u) * h_{01}(v) * (h_{01}(u * v))⁻¹` lies in `ker(toStableGL R) = K₂(R)`. -/
theorem milnorSym_mem_ker {R : Type*} [CommRing R] (u v : Rˣ) :
    steinbergTorus Nat.zero_ne_one u * steinbergTorus Nat.zero_ne_one v *
        (steinbergTorus Nat.zero_ne_one (u * v))⁻¹ ∈
      (SteinbergGroup.toStableGL R).ker := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv,
    toStableGL_steinbergTorus_of_lt (M := 2) (by omega) (by omega) Nat.zero_ne_one u,
    toStableGL_steinbergTorus_of_lt (M := 2) (by omega) (by omega) Nat.zero_ne_one v,
    toStableGL_steinbergTorus_of_lt (M := 2) (by omega) (by omega) Nat.zero_ne_one (u * v),
    ← map_mul, ← map_mul diagGL]
  have hdiag : torusDiag (0 : Fin 2) 1 u *
      torusDiag 0 1 v =
      torusDiag 0 1 (u * v) := by
    ext a
    fin_cases a
    · simp [torusDiag_apply_left]
    · simp [torusDiag_apply_right, mul_inv_rev, mul_comm]
  simp only [Fin.zero_eta, Fin.mk_one]
  rw [hdiag, mul_inv_cancel]

/-- The **Milnor symbol** `{u, v} ∈ K₂(R)` (`PaperLib.Algebra.KTheory.AlgebraicK2 R`) of two units
`u, v : Rˣ`
over a commutative ring `R`, defined by `h_{01}(u) * h_{01}(v) * (h_{01}(u * v))⁻¹`. -/
def milnorSym {R : Type*} [CommRing R] (u v : Rˣ) : AlgebraicK2 R :=
  ⟨steinbergTorus Nat.zero_ne_one u * steinbergTorus Nat.zero_ne_one v *
      (steinbergTorus Nat.zero_ne_one (u * v))⁻¹,
    milnorSym_mem_ker u v⟩

/-- Underlying element of `milnorSym u v` in `PaperLib.Algebra.KTheory.SteinbergGroup R`. -/
@[simp]
theorem coe_milnorSym {R : Type*} [CommRing R] (u v : Rˣ) :
    (milnorSym u v : SteinbergGroup R) =
      steinbergTorus Nat.zero_ne_one u * steinbergTorus Nat.zero_ne_one v *
        (steinbergTorus Nat.zero_ne_one (u * v))⁻¹ := by
  rfl

/-- Commutator presentation `(milnorSym u v).1 = ⁅h_{01}(u), h_{02}(v)⁆` in `SteinbergGroup R`. -/
theorem coe_milnorSym_eq_commutator {R : Type*} [CommRing R] (u v : Rˣ) :
    (milnorSym u v).1 =
      ⁅steinbergTorus Nat.zero_ne_one u, steinbergTorus (by decide : 0 ≠ 2) v⁆ :=
  (commutatorElement_steinbergTorus_zero_one_zero_two u v).symm

/-- Index-independence of the Milnor symbol cocycle: for every pair of distinct indices `i ≠ j`,
`h_{ij}(u) * h_{ij}(v) * (h_{ij}(u * v))⁻¹ = (milnorSym u v).1`. -/
theorem steinbergTorus_mul_mul_inv_eq_milnorSym {R : Type*} [CommRing R] {i j : ℕ}
    (hij : i ≠ j) (u v : Rˣ) :
    steinbergTorus hij u * steinbergTorus hij v * (steinbergTorus hij (u * v))⁻¹ =
      (milnorSym u v).1 := by
  let m := max i j + 2
  have hm1 : m ≠ 1 := by omega
  have h0m : 0 ≠ m := by omega
  have him : i ≠ m := by omega
  have hjm : j ≠ m := by omega
  have ⟨g₂, hg₂⟩ : ∃ g₂ : SteinbergGroup R,
      ∀ w : Rˣ, g₂ * steinbergTorus h0m w * g₂⁻¹ = steinbergTorus him w := by
    rcases eq_or_ne i 0 with rfl | hi0
    · exact ⟨1, fun w ↦ by simp⟩
    · exact ⟨steinbergWeyl hi0 1, steinbergWeyl_one_conj_steinbergTorus_left h0m hi0 him⟩
  let g := steinbergWeyl hjm 1 * g₂ * steinbergWeyl hm1 1
  have hg : ∀ w : Rˣ, g * steinbergTorus Nat.zero_ne_one w * g⁻¹ = steinbergTorus hij w := by
    intro w
    have hassoc : g * steinbergTorus Nat.zero_ne_one w * g⁻¹ =
        steinbergWeyl hjm 1 *
          (g₂ * (steinbergWeyl hm1 1 * steinbergTorus Nat.zero_ne_one w *
            (steinbergWeyl hm1 1)⁻¹) * g₂⁻¹) * (steinbergWeyl hjm 1)⁻¹ := by
      dsimp [g]
      group
    rw [hassoc, steinbergWeyl_one_conj_steinbergTorus_right Nat.zero_ne_one hm1 h0m w, hg₂ w,
      steinbergWeyl_one_conj_steinbergTorus_right him hjm hij w]
  calc
    steinbergTorus hij u * steinbergTorus hij v * (steinbergTorus hij (u * v))⁻¹ =
        g * (milnorSym u v).1 * g⁻¹ := by
      rw [← hg u, ← hg v, ← hg (u * v), coe_milnorSym]
      group
    _ = (milnorSym u v).1 := by
      rw [Subgroup.mem_center_iff.mp (k2_val_mem_center (milnorSym u v)) g, mul_inv_cancel_right]

/-- For any pairwise distinct `i, j, k`, `⁅h_{ij}(u), h_{ik}(v)⁆ = (milnorSym u v).1`. -/
theorem commutatorElement_steinbergTorus_eq_milnorSym {R : Type*} [CommRing R] {i j k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u v : Rˣ) :
    ⁅steinbergTorus hij u, steinbergTorus hik v⁆ = (milnorSym u v).1 := by
  rw [commutatorElement_steinbergTorus_left hij hik hjk u v,
    steinbergTorus_mul_mul_inv_eq_milnorSym hij u v]

/-- Skew-symmetry of the Milnor symbol over any commutative ring: `{u, v} = {v, u}⁻¹`. -/
theorem milnorSym_swap {R : Type*} [CommRing R] (u v : Rˣ) :
    milnorSym u v = (milnorSym v u)⁻¹ := by
  apply Subtype.ext
  change (milnorSym u v).1 = ((milnorSym v u).1)⁻¹
  rw [coe_milnorSym_eq_commutator u v,
    ← commutatorElement_steinbergTorus_eq_milnorSym (by decide : 0 ≠ 2) Nat.zero_ne_one
      (by decide : 2 ≠ 1) v u,
    commutatorElement_inv]

/-- Left multiplicativity of the Milnor symbol over any commutative ring:
`{u₁ * u₂, v} = {u₁, v} * {u₂, v}`. -/
theorem milnorSym_mul_left {R : Type*} [CommRing R] (u₁ u₂ v : Rˣ) :
    milnorSym (u₁ * u₂) v = milnorSym u₁ v * milnorSym u₂ v := by
  apply Subtype.ext
  change (milnorSym (u₁ * u₂) v).1 = (milnorSym u₁ v).1 * (milnorSym u₂ v).1
  set a := steinbergTorus Nat.zero_ne_one u₁
  set b := steinbergTorus Nat.zero_ne_one u₂
  set c := steinbergTorus (by decide : 0 ≠ 2) v
  have hab : a * b = steinbergTorus Nat.zero_ne_one (u₁ * u₂) * (milnorSym u₁ u₂).1 := by
    rw [Subgroup.mem_center_iff.mp (k2_val_mem_center (milnorSym u₁ u₂))
      (steinbergTorus Nat.zero_ne_one (u₁ * u₂)), coe_milnorSym, inv_mul_cancel_right]
  have hwayA : ⁅a * b, c⁆ = (milnorSym (u₁ * u₂) v).1 := by
    have hmul_c := commutatorElement_mul_mul_of_mem_center
      (a := steinbergTorus Nat.zero_ne_one (u₁ * u₂)) (c := c)
      (k2_val_mem_center (milnorSym u₁ u₂)) (Subgroup.one_mem _)
    rw [mul_one] at hmul_c
    rw [hab, hmul_c, ← coe_milnorSym_eq_commutator]
  have hwayB : ⁅a * b, c⁆ = (milnorSym u₁ v).1 * (milnorSym u₂ v).1 := by
    have hbc_mem : ⁅b, c⁆ ∈ Subgroup.center (SteinbergGroup R) := by
      rw [← coe_milnorSym_eq_commutator u₂ v]
      exact k2_val_mem_center (milnorSym u₂ v)
    have hcomm_split : ⁅a * b, c⁆ = a * ⁅b, c⁆ * a⁻¹ * ⁅a, c⁆ := by
      rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
      group
    rw [hcomm_split, Subgroup.mem_center_iff.mp hbc_mem a, mul_inv_cancel_right,
      (Subgroup.mem_center_iff.mp hbc_mem ⁅a, c⁆).symm, ← coe_milnorSym_eq_commutator,
      ← coe_milnorSym_eq_commutator]
  exact hwayA.symm.trans hwayB

/-- Right multiplicativity of the Milnor symbol over any commutative ring:
`{u, v₁ * v₂} = {u, v₁} * {u, v₂}`. -/
theorem milnorSym_mul_right {R : Type*} [CommRing R] (u v₁ v₂ : Rˣ) :
    milnorSym u (v₁ * v₂) = milnorSym u v₁ * milnorSym u v₂ := by
  rw [milnorSym_swap u (v₁ * v₂), milnorSym_mul_left v₁ v₂ u, mul_inv, ← milnorSym_swap u v₁,
    ← milnorSym_swap u v₂]

/-- `{1, v} = 1` in `AlgebraicK2 R`. -/
@[simp]
theorem milnorSym_one_left {R : Type*} [CommRing R] (v : Rˣ) : milnorSym (1 : Rˣ) v = 1 :=
  mul_left_cancel (by rw [← milnorSym_mul_left, one_mul, mul_one])

/-- `{u, 1} = 1` in `AlgebraicK2 R`. -/
@[simp]
theorem milnorSym_one_right {R : Type*} [CommRing R] (u : Rˣ) : milnorSym u (1 : Rˣ) = 1 := by
  rw [milnorSym_swap, milnorSym_one_left, inv_one]

/-- `{u⁻¹, v} = {u, v}⁻¹` in `AlgebraicK2 R`. -/
@[simp]
theorem milnorSym_inv_left {R : Type*} [CommRing R] (u v : Rˣ) :
    milnorSym u⁻¹ v = (milnorSym u v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← milnorSym_mul_left, inv_mul_cancel, milnorSym_one_left])

/-- `{u, v⁻¹} = {u, v}⁻¹` in `AlgebraicK2 R`. -/
@[simp]
theorem milnorSym_inv_right {R : Type*} [CommRing R] (u v : Rˣ) :
    milnorSym u v⁻¹ = (milnorSym u v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← milnorSym_mul_right, inv_mul_cancel, milnorSym_one_right])

/-- Diagonal symbols are `2`-torsion over any commutative ring: `{u, u} ^ 2 = 1`. -/
theorem milnorSym_self_pow_two {R : Type*} [CommRing R] (u : Rˣ) : milnorSym u u ^ 2 = 1 := by
  rw [sq, mul_eq_one_iff_eq_inv]
  exact milnorSym_swap u u

/-- Naturality of the Milnor symbol along a unital ring homomorphism `f : R →+* S`. -/
@[simp]
theorem milnorSym_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u v : Rˣ) :
    AlgebraicK2.map f (milnorSym u v) =
      milnorSym (Units.map f.toMonoidHom u) (Units.map f.toMonoidHom v) := by
  apply Subtype.ext
  rw [AlgebraicK2.subtype_map, coe_milnorSym, coe_milnorSym, map_mul, map_mul, map_inv,
    map_steinbergTorus, map_steinbergTorus, map_steinbergTorus, ← map_mul]

/-- **Unit-sum Steinberg relation** over any commutative ring `R`: if `u, v : Rˣ` satisfy
`(u : R) + (v : R) = 1`, then `milnorSym u v = 1`. -/
theorem milnorSym_of_add_eq_one {R : Type*} [CommRing R] {u v : Rˣ}
    (huv : (u : R) + (v : R) = 1) :
    milnorSym u v = 1 := by
  let hij : (0 : ℕ) ≠ 1 := Nat.zero_ne_one
  let hji : (1 : ℕ) ≠ 0 := hij.symm
  let X : SteinbergGroup R :=
    gen hji (↑v⁻¹ : R) * gen hij (u : R) * gen hji (-1 : R) * gen hij (-((u : R) * (↑v⁻¹ : R)))
  have hgen_weyl_neg : ∀ w : Rˣ,
      gen hji (↑w⁻¹ : R) * gen hij (-(w : R)) = gen hij (w : R) * steinbergWeyl hij (-w) := by
    intro w
    rw [steinbergWeyl_def hij (-w), Units.val_neg, units_val_inv_neg_aux, neg_neg,
      ← mul_assoc (gen hij (w : R)), ← mul_assoc (gen hij (w : R)),
      IndexedSteinbergGroup.gen_mul_gen, add_neg_cancel, IndexedSteinbergGroup.gen_zero, one_mul]
  have hred1 : X = (steinbergTorus hij v⁻¹)⁻¹ := by
    have h10 : gen hji (-1 : R) = gen hij (-1 : R) * steinbergWeyl hij 1 * gen hij (-1 : R) := by
      rw [steinbergWeyl_def hij 1]
      simp only [Units.val_one, inv_one]
      have hcancel : gen hij (-1 : R) * gen hij (1 : R) = 1 := by
        rw [IndexedSteinbergGroup.gen_mul_gen, neg_add_cancel, IndexedSteinbergGroup.gen_zero]
      have hcancel' : gen hij (1 : R) * gen hij (-1 : R) = 1 := by
        rw [IndexedSteinbergGroup.gen_mul_gen, add_neg_cancel, IndexedSteinbergGroup.gen_zero]
      calc
        gen hji (-1 : R) =
            (gen hij (-1 : R) * gen hij (1 : R)) * gen hji (-1 : R) *
              (gen hij (1 : R) * gen hij (-1 : R)) := by rw [hcancel, hcancel', one_mul, mul_one]
        _ = gen hij (-1 : R) * (gen hij (1 : R) * gen hji (-1 : R) * gen hij (1 : R)) *
              gen hij (-1 : R) := by group
    have hu_sub : (u : R) + (-1 : R) = -(v : R) := by
      rw [← huv]
      ring
    have hv_sub : (-1 : R) + -((u : R) * (↑v⁻¹ : R)) = -(↑v⁻¹ : R) := by
      have hv_inv : (v : R) * (↑v⁻¹ : R) = 1 := Units.mul_inv v
      calc
        (-1 : R) + -((u : R) * (↑v⁻¹ : R)) = -((v : R) * (↑v⁻¹ : R) + (u : R) * (↑v⁻¹ : R)) := by
          rw [hv_inv]
          ring
        _ = -(↑v⁻¹ : R) := by rw [← add_mul, add_comm, huv, one_mul]
    have hmove1 : steinbergWeyl hij 1 * gen hij (-(↑v⁻¹ : R)) =
        gen hji (↑v⁻¹ : R) * steinbergWeyl hij 1 := by
      have hc := steinbergWeyl_conj_gen_same hij 1 (-(↑v⁻¹ : R))
      simp only [inv_one, Units.val_one, neg_one_mul, mul_one, neg_neg] at hc
      exact mul_inv_eq_iff_eq_mul.mp hc
    have hmove2 : steinbergWeyl hij (-v) * gen hji (↑v⁻¹ : R) =
        gen hij (-(v : R)) * steinbergWeyl hij (-v) := by
      have hc := steinbergWeyl_conj_gen_opp hij (-v) (↑v⁻¹ : R)
      rw [Units.val_neg, neg_neg, Units.mul_inv, one_mul] at hc
      exact mul_inv_eq_iff_eq_mul.mp hc
    calc
      X = (gen hji (↑v⁻¹ : R) * (gen hij (u : R) * gen hij (-1 : R))) *
          (steinbergWeyl hij 1 * (gen hij (-1 : R) * gen hij (-((u : R) * (↑v⁻¹ : R))))) := by
        dsimp [X]
        rw [h10]
        group
      _ = gen hij (v : R) * (steinbergWeyl hij (-v) * gen hji (↑v⁻¹ : R)) *
          steinbergWeyl hij 1 := by
        rw [IndexedSteinbergGroup.gen_mul_gen, hu_sub, IndexedSteinbergGroup.gen_mul_gen, hv_sub,
          hgen_weyl_neg v, hmove1]
        group
      _ = (gen hij (v : R) * gen hij (-(v : R))) * steinbergWeyl hij (-v) *
          steinbergWeyl hij 1 := by
        rw [hmove2]
        group
      _ = (steinbergTorus hij v⁻¹)⁻¹ := by
        rw [IndexedSteinbergGroup.gen_mul_gen, add_neg_cancel, IndexedSteinbergGroup.gen_zero,
          one_mul, steinbergWeyl_neg_mul_one]
  have hred2 : X = steinbergTorus hij u * (steinbergTorus hij (u * v⁻¹))⁻¹ := by
    have h01 : gen hij (u : R) = steinbergWeyl hij u * gen hij (-(u : R)) * gen hji (↑u⁻¹ : R) := by
      rw [steinbergWeyl_def hij u]
      have hc1 : gen hij (u : R) * gen hij (-(u : R)) = 1 := by
        rw [IndexedSteinbergGroup.gen_mul_gen, add_neg_cancel, IndexedSteinbergGroup.gen_zero]
      have hc2 : gen hji (-(↑u⁻¹ : R)) * gen hji (↑u⁻¹ : R) = 1 := by
        rw [IndexedSteinbergGroup.gen_mul_gen, neg_add_cancel, IndexedSteinbergGroup.gen_zero]
      calc
        gen hij (u : R) = gen hij (u : R) *
            (gen hji (-(↑u⁻¹ : R)) * (gen hij (u : R) * gen hij (-(u : R))) *
              gen hji (↑u⁻¹ : R)) := by rw [hc1, mul_one, hc2, mul_one]
        _ = gen hij (u : R) * gen hji (-(↑u⁻¹ : R)) * gen hij (u : R) *
            gen hij (-(u : R)) * gen hji (↑u⁻¹ : R) := by group
    have hu_inv_sub : (↑u⁻¹ : R) + (-1 : R) = (((u * v⁻¹)⁻¹ : Rˣ) : R) := by
      rw [mul_inv_rev, inv_inv, Units.val_mul]
      calc
        (↑u⁻¹ : R) + (-1 : R) = (↑u⁻¹ : R) * 1 - (↑u⁻¹ : R) * (u : R) := by
          rw [Units.inv_mul u, mul_one]
          ring
        _ = (v : R) * (↑u⁻¹ : R) := by
          rw [← huv]
          ring
    have hu_sq : -(u : R) + (u : R) * (↑v⁻¹ : R) = (u : R) * (u : R) * (↑v⁻¹ : R) := by
      calc
        -(u : R) + (u : R) * (↑v⁻¹ : R) =
            -(u : R) * ((v : R) * (↑v⁻¹ : R)) + (u : R) * 1 * (↑v⁻¹ : R) := by
          rw [Units.mul_inv v, mul_one, mul_one]
        _ = (u : R) * (u : R) * (↑v⁻¹ : R) := by
          rw [← huv]
          ring
    have hmove : steinbergWeyl hij u * gen hij ((u : R) * (u : R) * (↑v⁻¹ : R)) =
        gen hji (-(↑v⁻¹ : R)) * steinbergWeyl hij u := by
      have hc := steinbergWeyl_conj_gen_same hij u ((u : R) * (u : R) * (↑v⁻¹ : R))
      have hmul : -(↑u⁻¹ : R) * ((u : R) * (u : R) * (↑v⁻¹ : R)) * (↑u⁻¹ : R) = -(↑v⁻¹ : R) := by
        calc
          -(↑u⁻¹ : R) * ((u : R) * (u : R) * (↑v⁻¹ : R)) * (↑u⁻¹ : R) =
              -(((↑u⁻¹ : R) * (u : R)) * ((u : R) * (↑u⁻¹ : R)) * (↑v⁻¹ : R)) := by ring
          _ = -(↑v⁻¹ : R) := by rw [Units.inv_mul, Units.mul_inv, one_mul, one_mul]
      rw [hmul] at hc
      exact mul_inv_eq_iff_eq_mul.mp hc
    have hw_torus : steinbergWeyl hij u * steinbergWeyl hij (-(u * v⁻¹)) =
        steinbergTorus hij u * (steinbergTorus hij (u * v⁻¹))⁻¹ := by
      rw [steinbergTorus_def hij u, steinbergTorus_def hij (u * v⁻¹), mul_inv_rev,
        steinbergWeyl_inv, steinbergWeyl_inv, neg_neg, mul_assoc (steinbergWeyl hij u),
        ← mul_assoc (steinbergWeyl hij (-1)), ← steinbergWeyl_inv hij 1, inv_mul_cancel, one_mul]
    calc
      X = gen hji (↑v⁻¹ : R) * steinbergWeyl hij u * gen hij (-(u : R)) *
          (gen hji (↑u⁻¹ : R) * gen hji (-1 : R)) * gen hij (-((u : R) * (↑v⁻¹ : R))) := by
        dsimp [X]
        rw [h01]
        group
      _ = gen hji (↑v⁻¹ : R) * steinbergWeyl hij u * gen hij (-(u : R)) *
          (gen hji (((u * v⁻¹)⁻¹ : Rˣ) : R) * gen hij (-((u * v⁻¹ : Rˣ) : R))) := by
        rw [IndexedSteinbergGroup.gen_mul_gen, hu_inv_sub, Units.val_mul]
        group
      _ = gen hji (↑v⁻¹ : R) * steinbergWeyl hij u *
          (gen hij (-(u : R)) * gen hij ((u : R) * (↑v⁻¹ : R))) *
          steinbergWeyl hij (-(u * v⁻¹)) := by
        rw [hgen_weyl_neg (u * v⁻¹), Units.val_mul]
        group
      _ = (gen hji (↑v⁻¹ : R) * gen hji (-(↑v⁻¹ : R))) *
          steinbergWeyl hij u * steinbergWeyl hij (-(u * v⁻¹)) := by
        rw [IndexedSteinbergGroup.gen_mul_gen, hu_sq, mul_assoc (gen hji (↑v⁻¹ : R)), hmove]
        group
      _ = steinbergTorus hij u * (steinbergTorus hij (u * v⁻¹))⁻¹ := by
        rw [IndexedSteinbergGroup.gen_mul_gen, add_neg_cancel, IndexedSteinbergGroup.gen_zero,
          one_mul, hw_torus]
  have heq : (steinbergTorus hij v⁻¹)⁻¹ = steinbergTorus hij u * (steinbergTorus hij (v⁻¹ * u))⁻¹ :=
    mul_comm v⁻¹ u ▸ hred1.symm.trans hred2
  have hsym_inv : milnorSym v⁻¹ u = 1 := Subtype.ext <| by
    change steinbergTorus hij v⁻¹ * steinbergTorus hij u * (steinbergTorus hij (v⁻¹ * u))⁻¹ = 1
    rw [mul_assoc, ← heq, mul_inv_cancel]
  rw [milnorSym_inv_left] at hsym_inv
  rw [milnorSym_swap, inv_eq_one.mp hsym_inv, inv_one]

/-- **The Steinberg Relation** in `PaperLib.Algebra.KTheory.AlgebraicK2 F` over any field `F`: for
`u : Fˣ` with
`(1 : F) - u ≠ 0`, `{u, 1 - u} = 1`. -/
theorem milnorSym_one_sub {F : Type*} [Field F] (u : Fˣ) (hu : (1 : F) - u ≠ 0) :
    milnorSym u (Units.mk0 ((1 : F) - u) hu) = 1 :=
  milnorSym_of_add_eq_one (by simp)

/-- Over any field `F`, every unit `u : Fˣ` satisfies `{u, -u} = 1` in `AlgebraicK2 F`. -/
theorem milnorSym_neg_self {F : Type*} [Field F] (u : Fˣ) : milnorSym u (-u) = 1 := by
  by_cases hu1 : (u : F) = 1
  · have hu_eq : u = 1 := Units.ext hu1
    rw [hu_eq, milnorSym_one_left]
  · have h1u : (1 : F) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
    have h1u_inv : (1 : F) - (↑u⁻¹ : F) ≠ 0 := fun h ↦
      hu1 (congrArg Units.val (inv_eq_one.mp (Units.ext (sub_eq_zero.mp h).symm)))
    have hprod : Units.mk0 ((1 : F) - u) h1u = (-u) * Units.mk0 ((1 : F) - (↑u⁻¹ : F)) h1u_inv :=
      Units.ext <| by
        simp only [Units.val_mul, Units.val_neg, Units.val_mk0]
        calc
          (1 : F) - u = -(u : F) * 1 + (u : F) * (↑u⁻¹ : F) := by
            rw [Units.mul_inv u]
            ring
          _ = -(u : F) * ((1 : F) - (↑u⁻¹ : F)) := by ring
    have hleft := milnorSym_one_sub u h1u
    have hright : milnorSym u (Units.mk0 ((1 : F) - (↑u⁻¹ : F)) h1u_inv) = 1 := by
      have hinv := milnorSym_one_sub u⁻¹ h1u_inv
      rw [milnorSym_inv_left] at hinv
      exact inv_eq_one.mp hinv
    rwa [hprod, milnorSym_mul_right, hright, mul_one] at hleft

/-- Over any field `F`, `{u, u} = {u, -1}` in `AlgebraicK2 F`. -/
theorem milnorSym_self_eq_neg_one {F : Type*} [Field F] (u : Fˣ) :
    milnorSym u u = milnorSym u (-1) := by
  have hneg : (-u : Fˣ) = (-1 : Fˣ) * u := Units.ext (by simp)
  have h1 := milnorSym_neg_self u
  rw [hneg, milnorSym_mul_right] at h1
  have hsq : milnorSym u (-1) * milnorSym u (-1) = 1 := by
    rw [← milnorSym_mul_right, show (-1 : Fˣ) * (-1 : Fˣ) = 1 from Units.ext (by simp),
      milnorSym_one_right]
  exact (eq_inv_of_mul_eq_one_right h1).trans (eq_inv_of_mul_eq_one_left hsq).symm

end MilnorSymbol

/-! ### 2. Bruhat Decomposition and Surjective Generation of `AlgebraicK2 F` -/

section BruhatGeneration

private def leftStabSubgroup {G : Type*} [Group G] (S : Set G) : Subgroup G where
  carrier := {h | ∀ g, g ∈ S → h * g ∈ S ∧ h⁻¹ * g ∈ S}
  one_mem' _ hg := ⟨by rwa [one_mul], by rwa [inv_one, one_mul]⟩
  mul_mem' {a b} ha hb g hg :=
    ⟨by
      rw [mul_assoc]
      exact (ha _ (hb g hg).1).1,
      by
      rw [mul_inv_rev, mul_assoc]
      exact (hb _ (ha g hg).2).2⟩
  inv_mem' {a} ha g hg := ⟨(ha g hg).2, by
    rw [inv_inv]
    exact (ha g hg).1⟩

private lemma leftStabSubgroup_mem {G : Type*} [Group G] {S : Set G} {h : G}
    (hmul : ∀ {g}, g ∈ S → h * g ∈ S) (hinv : ∀ {g}, g ∈ S → h⁻¹ * g ∈ S) :
    h ∈ leftStabSubgroup S :=
  fun _ hg ↦ ⟨hmul hg, hinv hg⟩

/-- Finite-rank upper-triangular unipotent subgroup `U_m ≤ St(R)` generated by
`{x_{ij}(r) : 0 ≤ i < j < m, r ∈ R}`. -/
def upperTriSubgroup (m : ℕ) (R : Type*) [Ring R] : Subgroup (SteinbergGroup R) :=
  Subgroup.closure {x | ∃ (i j : Fin m) (hij : i < j) (r : R),
    gen (Fin.val_injective.ne hij.ne) r = x}

/-- Explicit subgroup-closure description of `upperTriSubgroup`. -/
theorem upperTriSubgroup_def (m : ℕ) (R : Type*) [Ring R] :
    upperTriSubgroup m R = Subgroup.closure {x | ∃ (i j : Fin m) (hij : i < j) (r : R),
      gen (Fin.val_injective.ne hij.ne) r = x} := by
  rfl

private lemma gen_mem_upperTriSubgroup {R : Type*} [Ring R] {m : ℕ} {i j : Fin m} (hij : i < j)
    (r : R) :
    gen (Fin.val_injective.ne hij.ne) r ∈ upperTriSubgroup m R :=
  Subgroup.subset_closure ⟨i, j, hij, r, rfl⟩

private lemma upperTriSubgroup_le_lowerIndexSubgroup (m : ℕ) (R : Type*) [Ring R] :
    upperTriSubgroup m R ≤ SteinbergGroup.lowerIndexSubgroup m R := by
  rw [upperTriSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨i, j, hij, r, rfl⟩
  exact SteinbergGroup.gen_mem_lowerIndexSubgroup i.isLt j.isLt (Fin.val_injective.ne hij.ne) r

private lemma toStableGL_mem_upperUnitriangularGroup {R : Type*} [Ring R] {m : ℕ}
    {x : SteinbergGroup R} (hx : x ∈ upperTriSubgroup m R) :
    ∃ U : Matrix.GeneralLinearGroup (Fin m) R,
      U ∈ upperUnitriangularGroup (Fin m) R ∧
        SteinbergGroup.toStableGL R x = StableGeneralLinearGroup.of R m U := by
  have hle : upperTriSubgroup m R ≤
      ((upperUnitriangularGroup (Fin m) R).map (StableGeneralLinearGroup.of R m)).comap
        (SteinbergGroup.toStableGL R) := by
    rw [upperTriSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, r, rfl⟩
    refine ⟨transvectionUnit hij.ne r, ?_,
      (SteinbergGroup.toStableGL_gen_of_lt i.isLt j.isLt (Fin.val_injective.ne hij.ne) r).symm⟩
    rw [SetLike.mem_coe, UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
    · have hba : a ≠ b := hab.ne'
      rw [coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
        Matrix.one_apply_ne hba, zero_add, Matrix.single_apply]
      exact ite_eq_right_iff.mpr fun ⟨hia, hjb⟩ ↦ False.elim (by
        have hlt1 : (i : ℕ) < j := hij
        have hlt2 : (b : ℕ) < a := hab
        have heq1 : (i : ℕ) = a := congrArg Fin.val hia
        have heq2 : (j : ℕ) = b := congrArg Fin.val hjb
        omega)
    · rw [coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.single_apply,
        ite_eq_right_iff.mpr (fun h : i = a ∧ j = a ↦ False.elim (hij.ne (h.1.trans h.2.symm))),
        add_zero]
  obtain ⟨U, hU, hUx⟩ := hle hx
  exact ⟨U, hU, hUx.symm⟩

private lemma upperTriSubgroup_succ_decomp {R : Type*} [Ring R] {n : ℕ} {x : SteinbergGroup R}
    (hx : x ∈ upperTriSubgroup (n + 1) R) :
    ∃ u ∈ upperTriSubgroup n R, ∃ p ∈ SteinbergGroup.upperColSubgroup n R, u * p = x := by
  let S : Subgroup (SteinbergGroup R) :=
    { carrier := {g | ∃ u ∈ upperTriSubgroup n R,
        ∃ p ∈ SteinbergGroup.upperColSubgroup n R, u * p = g}
      one_mem' := ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, hu₁, p₁, hp₁, rfl⟩ ⟨u₂, hu₂, p₂, hp₂, rfl⟩
        have hnorm := SteinbergGroup.conj_mem_upperColSubgroup_of_mem_lowerIndexSubgroup
          (upperTriSubgroup_le_lowerIndexSubgroup n R (Subgroup.inv_mem _ hu₂)) hp₁
        rw [inv_inv] at hnorm
        exact ⟨u₁ * u₂, Subgroup.mul_mem _ hu₁ hu₂, u₂⁻¹ * p₁ * u₂ * p₂,
          Subgroup.mul_mem _ hnorm hp₂, by group⟩
      inv_mem' := by
        rintro _ ⟨u, hu, p, hp, rfl⟩
        exact ⟨u⁻¹, Subgroup.inv_mem _ hu, u * p⁻¹ * u⁻¹,
          SteinbergGroup.conj_mem_upperColSubgroup_of_mem_lowerIndexSubgroup
            (upperTriSubgroup_le_lowerIndexSubgroup n R hu) (Subgroup.inv_mem _ hp), by group⟩ }
  have hle : upperTriSubgroup (n + 1) R ≤ S := by
    rw [upperTriSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, r, rfl⟩
    by_cases hj : (j : ℕ) < n
    · have hi : (i : ℕ) < n := lt_trans hij hj
      have hij' : (⟨i, hi⟩ : Fin n) < ⟨j, hj⟩ := hij
      exact ⟨gen (Fin.val_injective.ne hij'.ne) r, gen_mem_upperTriSubgroup hij' r,
        1, Subgroup.one_mem _, mul_one _⟩
    · have hjn : (j : ℕ) = n := by omega
      let i' : Fin n := ⟨i, by omega⟩
      rw [IndexedSteinbergGroup.gen_congr rfl hjn _ i'.isLt.ne r]
      exact ⟨1, Subgroup.one_mem _, gen i'.isLt.ne r,
        SteinbergGroup.gen_mem_upperColSubgroup i' r, one_mul _⟩
  exact hle hx

private lemma upperColSubgroup_matrix_block {R : Type*} [Ring R] {n : ℕ} {p : SteinbergGroup R}
    (hp : p ∈ SteinbergGroup.upperColSubgroup n R) :
    ∃ P : Matrix.GeneralLinearGroup (Fin (n + 1)) R,
      SteinbergGroup.toStableGL R p = StableGeneralLinearGroup.of R (n + 1) P ∧
        ∀ a b : Fin n,
          (P : Matrix (Fin (n + 1)) (Fin (n + 1)) R) a.castSucc b.castSucc =
            (1 : Matrix (Fin n) (Fin n) R) a b := by
  let H : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) R) :=
    { carrier := {P |
        (∀ a b : Fin n, (P : Matrix (Fin (n + 1)) (Fin (n + 1)) R) a.castSucc b.castSucc =
          (1 : Matrix (Fin n) (Fin n) R) a b) ∧
        (∀ b : Fin n, (P : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) b.castSucc = 0) ∧
        (∀ a b : Fin n,
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) R) a.castSucc b.castSucc =
            (1 : Matrix (Fin n) (Fin n) R) a b) ∧
        (∀ b : Fin n,
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) b.castSucc = 0)}
      one_mem' := ⟨fun a b ↦ by simp [Matrix.one_apply, Fin.castSucc_inj],
        fun b ↦ by simp [(Fin.castSucc_ne_last b).symm],
        fun a b ↦ by simp [Matrix.one_apply, Fin.castSucc_inj],
        fun b ↦ by simp [(Fin.castSucc_ne_last b).symm]⟩
      mul_mem' := by
        rintro P Q ⟨hP1, hP2, hPi1, hPi2⟩ ⟨hQ1, hQ2, hQi1, hQi2⟩
        have htl : ∀ M₁ M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
            (∀ a b : Fin n, M₁ a.castSucc b.castSucc = (1 : Matrix (Fin n) (Fin n) R) a b) →
            (∀ a b : Fin n, M₂ a.castSucc b.castSucc = (1 : Matrix (Fin n) (Fin n) R) a b) →
            (∀ b : Fin n, M₂ (Fin.last n) b.castSucc = 0) →
            ∀ a b : Fin n, (M₁ * M₂) a.castSucc b.castSucc =
              (1 : Matrix (Fin n) (Fin n) R) a b := fun M₁ M₂ h₁ h₂ h₂0 a b ↦ by
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc, h₂0 b, mul_zero, add_zero]
          simp_rw [h₁, h₂]
          rw [← Matrix.mul_apply, one_mul]
        have hbl : ∀ M₁ M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
            (∀ b : Fin n, M₁ (Fin.last n) b.castSucc = 0) →
            (∀ b : Fin n, M₂ (Fin.last n) b.castSucc = 0) →
            ∀ b : Fin n, (M₁ * M₂) (Fin.last n) b.castSucc = 0 := fun M₁ M₂ h₁0 h₂0 b ↦ by
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc, h₂0 b, mul_zero, add_zero]
          exact Finset.sum_eq_zero fun c _ ↦ by rw [h₁0 c, zero_mul]
        refine ⟨htl P Q hP1 hQ1 hQ2, hbl P Q hP2 hQ2, ?_, ?_⟩
        · rw [mul_inv_rev, Units.val_mul]
          exact htl _ _ hQi1 hPi1 hPi2
        · rw [mul_inv_rev, Units.val_mul]
          exact hbl _ _ hQi2 hPi2
      inv_mem' := fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h4, by simpa using h1, by simpa using h2⟩ }
  have hle : SteinbergGroup.upperColSubgroup n R ≤
      (H.map (StableGeneralLinearGroup.of R (n + 1))).comap (SteinbergGroup.toStableGL R) := by
    rw [SteinbergGroup.upperColSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨i, r, rfl⟩
    refine ⟨transvectionUnit (Fin.castSucc_ne_last i) r, ?_,
      (SteinbergGroup.toStableGL_gen_of_lt (Nat.lt_succ_of_lt i.isLt) (Nat.lt_succ_self n)
        i.isLt.ne r).symm⟩
    have htr : ∀ s : R,
        (∀ a b : Fin n,
          (transvectionUnit (Fin.castSucc_ne_last i) s : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
            a.castSucc b.castSucc = (1 : Matrix (Fin n) (Fin n) R) a b) ∧
        (∀ b : Fin n,
          (transvectionUnit (Fin.castSucc_ne_last i) s : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
            (Fin.last n) b.castSucc = 0) := fun s ↦
      ⟨fun a b ↦ by
        rw [coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, Matrix.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (Fin.castSucc_ne_last b h.2.symm)), add_zero]
        simp [Matrix.one_apply, Fin.castSucc_inj],
       fun b ↦ by
        rw [coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, Matrix.single_apply,
          Matrix.one_apply_ne (Fin.castSucc_ne_last b).symm, zero_add,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (Fin.castSucc_ne_last i h.1))]⟩
    exact ⟨(htr r).1, (htr r).2, by simpa [transvectionUnit_inv] using (htr (-r)).1,
      by simpa [transvectionUnit_inv] using (htr (-r)).2⟩
  obtain ⟨P, hP, hPp⟩ := hle hp
  exact ⟨P, hPp.symm, hP.1⟩

/-- `SteinbergGroup.toStableGL R` is injective on `upperTriSubgroup m R` for every `m` and every
associative unital ring `R`. -/
theorem injOn_toStableGL_upperTriSubgroup (m : ℕ) (R : Type*) [Ring R] :
    Set.InjOn (SteinbergGroup.toStableGL R) (upperTriSubgroup m R) := by
  suffices hker : ∀ k : ℕ, ∀ x ∈ upperTriSubgroup k R, SteinbergGroup.toStableGL R x = 1 → x = 1 by
    intro x hx y hy hxy
    have hmul : SteinbergGroup.toStableGL R (x * y⁻¹) = 1 := by
      rw [map_mul, map_inv, hxy, mul_inv_cancel]
    exact eq_of_mul_inv_eq_one (hker m (x * y⁻¹) (Subgroup.mul_mem _ hx (Subgroup.inv_mem _ hy))
      hmul)
  intro k
  induction k with
  | zero =>
    intro x hx _
    have hbot : upperTriSubgroup 0 R = ⊥ := by
      rw [upperTriSubgroup_def, Subgroup.closure_eq_bot_iff]
      rintro _ ⟨i, _, _, _, _⟩
      exact i.elim0
    exact Subgroup.mem_bot.mp (hbot ▸ hx)
  | succ n ih =>
    intro x hx hx1
    obtain ⟨u, hu, p, hp, rfl⟩ := upperTriSubgroup_succ_decomp hx
    obtain ⟨B, _, hBu⟩ := toStableGL_mem_upperUnitriangularGroup (Subgroup.inv_mem _ hu)
    obtain ⟨P, hPp, hP_tl⟩ := upperColSubgroup_matrix_block hp
    have hp_eq_uinv : SteinbergGroup.toStableGL R p = SteinbergGroup.toStableGL R u⁻¹ := by
      rw [map_mul] at hx1
      rw [map_inv]
      exact eq_inv_of_mul_eq_one_right hx1
    rw [hPp, hBu, ← StableGeneralLinearGroup.of_stabilizeGL (Nat.le_succ n) B] at hp_eq_uinv
    have hPB := StableGeneralLinearGroup.of_injective (n + 1) hp_eq_uinv
    have hB1 : B = 1 := by
      ext a b
      have hmat : (P : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
          (stabilizeGL R (Nat.le_succ n) B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :=
        congrArg Units.val hPB
      have hentry := congr_fun (congr_fun hmat a.castSucc) b.castSucc
      rw [hP_tl a b, coe_stabilizeGL_apply] at hentry
      simpa [a.isLt, b.isLt] using hentry.symm
    have hu1 : SteinbergGroup.toStableGL R u = 1 := by
      have huinv1 : SteinbergGroup.toStableGL R u⁻¹ = 1 := by rw [hBu, hB1, map_one]
      rw [map_inv] at huinv1
      exact inv_eq_one.mp huinv1
    have hu_eq : u = 1 := ih u hu hu1
    rw [hu_eq, one_mul] at hx1 ⊢
    exact SteinbergGroup.injOn_toStableGL_upperColSubgroup n R hp (Subgroup.one_mem _)
      (hx1.trans (map_one (SteinbergGroup.toStableGL R)).symm)

private def symSubgroup (R : Type*) [CommRing R] : Subgroup (SteinbergGroup R) :=
  Subgroup.closure {z | ∃ u v : Rˣ, (milnorSym u v).1 = z}

private lemma symSubgroup_le_ker {R : Type*} [CommRing R] :
    symSubgroup R ≤ (SteinbergGroup.toStableGL R).ker := by
  rw [symSubgroup, Subgroup.closure_le]
  rintro _ ⟨u, v, rfl⟩
  exact (milnorSym u v).2

private lemma symSubgroup_le_center {R : Type*} [CommRing R] :
    symSubgroup R ≤ Subgroup.center (SteinbergGroup R) :=
  SteinbergGroup.ker_toStableGL_eq_center R ▸ symSubgroup_le_ker

private lemma torus_mul_list_prod {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (idx : Fin n → {p : ℕ // 0 ≠ p}), Function.Injective idx →
      ∀ (k₀ : Fin n) (u : Rˣ) (c : Fin n → Rˣ),
        ∃ s ∈ symSubgroup R,
          steinbergTorus (idx k₀).2 u *
              (List.ofFn fun k : Fin n ↦ steinbergTorus (idx k).2 (c k)).prod =
            (List.ofFn fun k : Fin n ↦
              steinbergTorus (idx k).2 (Function.update c k₀ (u * c k₀) k)).prod * s
  | 0, _, _, k₀, _, _ => k₀.elim0
  | n + 1, idx, hidx, k₀, u, c => by
    rw [List.ofFn_succ, List.prod_cons]
    rcases Fin.eq_zero_or_eq_succ k₀ with rfl | ⟨k', rfl⟩
    · have h0 : steinbergTorus (idx 0).2 u * steinbergTorus (idx 0).2 (c 0) =
          steinbergTorus (idx 0).2 (u * c 0) * (milnorSym u (c 0)).1 := by
        rw [Subgroup.mem_center_iff.mp (k2_val_mem_center (milnorSym u (c 0)))
          (steinbergTorus (idx 0).2 (u * c 0)),
          ← steinbergTorus_mul_mul_inv_eq_milnorSym (idx 0).2 u (c 0), inv_mul_cancel_right]
      have hcent := (Subgroup.mem_center_iff.mp (k2_val_mem_center (milnorSym u (c 0)))
        (List.ofFn fun k : Fin n ↦ steinbergTorus (idx k.succ).2 (c k.succ)).prod).symm
      refine ⟨(milnorSym u (c 0)).1, Subgroup.subset_closure ⟨u, c 0, rfl⟩, ?_⟩
      rw [List.ofFn_succ, List.prod_cons, Function.update_self]
      have htail : (List.ofFn fun k : Fin n ↦
          steinbergTorus (idx k.succ).2 (Function.update c 0 (u * c 0) k.succ)) =
          List.ofFn fun k : Fin n ↦ steinbergTorus (idx k.succ).2 (c k.succ) :=
        congrArg List.ofFn (funext fun k ↦ by rw [Function.update_of_ne (Fin.succ_ne_zero k)])
      rw [htail, ← mul_assoc, h0, mul_assoc, hcent, ← mul_assoc]
    · have hne0 : (idx k'.succ).1 ≠ (idx 0).1 :=
        fun h ↦ Fin.succ_ne_zero k' (hidx (Subtype.ext h))
      have hcomm : steinbergTorus (idx k'.succ).2 u * steinbergTorus (idx 0).2 (c 0) =
          steinbergTorus (idx 0).2 (c 0) * steinbergTorus (idx k'.succ).2 u *
            (milnorSym u (c 0)).1 := by
        have hc := commutatorElement_steinbergTorus_eq_milnorSym (idx k'.succ).2 (idx 0).2 hne0
          u (c 0)
        have hcent := (Subgroup.mem_center_iff.mp (k2_val_mem_center (milnorSym u (c 0)))
          (steinbergTorus (idx 0).2 (c 0) * steinbergTorus (idx k'.succ).2 u)).symm
        calc
          steinbergTorus (idx k'.succ).2 u * steinbergTorus (idx 0).2 (c 0) =
              ⁅steinbergTorus (idx k'.succ).2 u, steinbergTorus (idx 0).2 (c 0)⁆ *
                (steinbergTorus (idx 0).2 (c 0) * steinbergTorus (idx k'.succ).2 u) := by
            rw [commutatorElement_def]
            group
          _ = steinbergTorus (idx 0).2 (c 0) * steinbergTorus (idx k'.succ).2 u *
                (milnorSym u (c 0)).1 := by
            rw [hc, hcent, mul_assoc]
      obtain ⟨s', hs', ih_eq⟩ := torus_mul_list_prod n (idx ∘ Fin.succ)
        (hidx.comp (Fin.succ_injective n)) k' u (c ∘ Fin.succ)
      dsimp only [Function.comp_apply] at ih_eq
      have hcent := (Subgroup.mem_center_iff.mp (k2_val_mem_center (milnorSym u (c 0)))
        (List.ofFn fun k : Fin n ↦ steinbergTorus (idx k.succ).2 (c k.succ)).prod).symm
      refine ⟨s' * (milnorSym u (c 0)).1,
        Subgroup.mul_mem _ hs' (Subgroup.subset_closure ⟨u, c 0, rfl⟩), ?_⟩
      rw [List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero k').symm]
      have htail : (List.ofFn fun k : Fin n ↦
          steinbergTorus (idx k.succ).2 (Function.update c k'.succ (u * c k'.succ) k.succ)) =
          List.ofFn fun k : Fin n ↦ steinbergTorus (idx k.succ).2
            (Function.update (c ∘ Fin.succ) k' (u * c k'.succ) k) := by
        refine congrArg List.ofFn (funext fun k ↦ ?_)
        by_cases hkk' : k = k'
        · subst hkk'
          simp
        · simp [Function.update_of_ne hkk', Function.update_of_ne (Fin.succ_inj.ne.mpr hkk')]
      rw [htail]
      calc
        steinbergTorus (idx k'.succ).2 u *
            (steinbergTorus (idx 0).2 (c 0) *
              (List.ofFn fun k : Fin n ↦ steinbergTorus (idx k.succ).2 (c k.succ)).prod) =
          steinbergTorus (idx 0).2 (c 0) * steinbergTorus (idx k'.succ).2 u *
            ((milnorSym u (c 0)).1 *
              (List.ofFn fun k : Fin n ↦ steinbergTorus (idx k.succ).2 (c k.succ)).prod) := by
          rw [← mul_assoc, hcomm]
          group
        _ = steinbergTorus (idx 0).2 (c 0) *
            (steinbergTorus (idx k'.succ).2 u *
              (List.ofFn fun k : Fin n ↦ steinbergTorus (idx k.succ).2 (c k.succ)).prod) *
            (milnorSym u (c 0)).1 := by
          rw [hcent]
          group
        _ = steinbergTorus (idx 0).2 (c 0) *
            (List.ofFn fun k : Fin n ↦ steinbergTorus (idx k.succ).2
              (Function.update (c ∘ Fin.succ) k' (u * c k'.succ) k)).prod *
            (s' * (milnorSym u (c 0)).1) := by
          rw [ih_eq]
          group

/-- Over any commutative ring `R`, every element of `torusSubgroup m R` lying in
`ker(toStableGL R)` belongs to the subgroup generated by Milnor symbols. -/
theorem ker_toStableGL_inf_torusSubgroup_le {R : Type*} [CommRing R] (m : ℕ)
    {x : SteinbergGroup R} (hx_torus : x ∈ torusSubgroup m R)
    (hx_ker : SteinbergGroup.toStableGL R x = 1) :
    x ∈ Subgroup.closure {z : SteinbergGroup R | ∃ u v : Rˣ, (milnorSym u v).1 = z} := by
  cases m with
  | zero =>
    have hbot : torusSubgroup 0 R = ⊥ := by
      rw [torusSubgroup_def, Subgroup.closure_eq_bot_iff]
      rintro _ ⟨i, _, _, _, _⟩
      exact i.elim0
    have hx1 : x = 1 := Subgroup.mem_bot.mp (hbot ▸ hx_torus)
    rw [hx1]
    exact Subgroup.one_mem _
  | succ n =>
    let idx : Fin n → {p : ℕ // 0 ≠ p} := fun k ↦ ⟨k.1 + 1, Nat.zero_ne_add_one k.1⟩
    have hidx : Function.Injective idx := fun a b h ↦
      Fin.ext (Nat.add_right_cancel (congrArg Subtype.val h))
    let Tset : Set (SteinbergGroup R) :=
      {g | ∃ (c : Fin n → Rˣ) (s : SteinbergGroup R), s ∈ symSubgroup R ∧
        (List.ofFn fun k : Fin n ↦ steinbergTorus (idx k).2 (c k)).prod * s = g}
    have h1_mem : (1 : SteinbergGroup R) ∈ Tset := by
      refine ⟨fun _ ↦ 1, 1, Subgroup.one_mem _, ?_⟩
      have hones : (List.ofFn fun k : Fin n ↦ steinbergTorus (idx k).2 (1 : Rˣ)) =
          List.replicate n 1 := List.ext_get (by simp) fun k _ _ ↦ by simp
      rw [hones, List.prod_replicate, one_pow, mul_one]
    have hmul_zero_k : ∀ (k₀ : Fin n) (u : Rˣ) {g : SteinbergGroup R}, g ∈ Tset →
        steinbergTorus (idx k₀).2 u * g ∈ Tset := by
      rintro k₀ u _ ⟨c, s, hs, rfl⟩
      obtain ⟨s', hs', heq⟩ := torus_mul_list_prod n idx hidx k₀ u c
      exact ⟨Function.update c k₀ (u * c k₀), s' * s, Subgroup.mul_mem _ hs' hs,
        by rw [← mul_assoc, ← heq, mul_assoc]⟩
    have hinv_zero_k : ∀ (k₀ : Fin n) (u : Rˣ) {g : SteinbergGroup R}, g ∈ Tset →
        (steinbergTorus (idx k₀).2 u)⁻¹ * g ∈ Tset := by
      intro k₀ u g hg
      have hinv_eq : (steinbergTorus (idx k₀).2 u)⁻¹ =
          steinbergTorus (idx k₀).2 u⁻¹ * ((milnorSym u u⁻¹).1)⁻¹ := by
        have hm := steinbergTorus_mul_mul_inv_eq_milnorSym (idx k₀).2 u u⁻¹
        rw [mul_inv_cancel, steinbergTorus_one, inv_one, mul_one] at hm
        exact inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, hm, mul_inv_cancel])
      obtain ⟨c, s, hs, rfl⟩ := hg
      have hcent := (Subgroup.mem_center_iff.mp
        (symSubgroup_le_center (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨u, u⁻¹, rfl⟩)))
        (List.ofFn fun k : Fin n ↦ steinbergTorus (idx k).2 (c k)).prod).symm
      have hg' : ((milnorSym u u⁻¹).1)⁻¹ *
          ((List.ofFn fun k : Fin n ↦ steinbergTorus (idx k).2 (c k)).prod * s) ∈ Tset :=
        ⟨c, ((milnorSym u u⁻¹).1)⁻¹ * s,
          Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨u, u⁻¹, rfl⟩)) hs,
          by rw [← mul_assoc, ← hcent, mul_assoc]⟩
      rw [hinv_eq, mul_assoc]
      exact hmul_zero_k k₀ u⁻¹ hg'
    have h0k_stab : ∀ (k₀ : Fin n) (u : Rˣ),
        steinbergTorus (idx k₀).2 u ∈ leftStabSubgroup Tset :=
      fun k₀ u ↦ leftStabSubgroup_mem (hmul_zero_k k₀ u) (hinv_zero_k k₀ u)
    have hle_stab : torusSubgroup (n + 1) R ≤ leftStabSubgroup Tset := by
      rw [torusSubgroup_def, Subgroup.closure_le]
      rintro _ ⟨a, b, hab, u, rfl⟩
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · exact False.elim (hab rfl)
        · exact h0k_stab b' u
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · rw [steinbergTorus_symm (Fin.val_injective.ne hab.symm) u]
          exact Subgroup.inv_mem _ (h0k_stab a' u)
        · have heq := eq_mul_inv_of_mul_eq (steinbergTorus_mul_steinbergTorus_adj (idx a').2
            (Fin.val_injective.ne hab) (idx b').2 u)
          rw [heq]
          exact Subgroup.mul_mem _ (h0k_stab b' u) (Subgroup.inv_mem _ (h0k_stab a' u))
    have hx_tset : x ∈ Tset := by
      simpa only [mul_one] using (hle_stab hx_torus 1 h1_mem).1
    obtain ⟨c, s, hs, rfl⟩ := hx_tset
    have hprod_ker : SteinbergGroup.toStableGL R
        (List.ofFn fun k : Fin n ↦ steinbergTorus (idx k).2 (c k)).prod = 1 := by
      rwa [map_mul, symSubgroup_le_ker hs, mul_one] at hx_ker
    have hgl_prod : (List.ofFn fun k : Fin n ↦
        diagGL (torusDiag 0 k.succ (c k))).prod = 1 := by
      apply StableGeneralLinearGroup.of_injective (n + 1)
      rw [map_one, map_list_prod, List.map_ofFn]
      have hmap_eq : (List.ofFn ((StableGeneralLinearGroup.of R (n + 1)) ∘ fun k : Fin n ↦
            diagGL (torusDiag 0 k.succ (c k)))).prod =
          SteinbergGroup.toStableGL R
            (List.ofFn fun k : Fin n ↦ steinbergTorus (idx k).2 (c k)).prod := by
        rw [map_list_prod, List.map_ofFn]
        refine congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_))
        exact (toStableGL_steinbergTorus_of_lt (Nat.zero_lt_succ n)
          (Nat.succ_lt_succ k.isLt) (idx k).2 (c k)).symm
      exact hmap_eq.trans hprod_ker
    have hc_one : ∀ k₀ : Fin n, c k₀ = 1 := by
      intro k₀
      have htuple : (List.ofFn fun k : Fin n ↦
          torusDiag 0 k.succ (c k)).prod = 1 := by
        apply diagGL_injective (k := R)
        rw [map_one, map_list_prod, List.map_ofFn]
        exact hgl_prod
      have heval : (List.ofFn fun k : Fin n ↦
          torusDiag 0 k.succ (c k) k₀.succ).prod = 1 := by
        have h1 := congr_fun htuple k₀.succ
        have hprod_eval : ∀ l : List (Fin (n + 1) → Rˣ), l.prod k₀.succ =
            (l.map fun f ↦ f k₀.succ).prod := by
          intro l
          induction l with
          | nil => rfl
          | cons f fs ih =>
            rw [List.prod_cons, List.map_cons, List.prod_cons, Pi.mul_apply, ih]
        rwa [hprod_eval, List.map_ofFn] at h1
      have hsingle : ∀ l : Fin n,
          torusDiag 0 l.succ (c l) k₀.succ =
            if l = k₀ then (c k₀)⁻¹ else 1 := by
        intro l
        by_cases hlk : l = k₀
        · subst hlk
          simp only [↓reduceIte]
          exact torusDiag_apply_right (Fin.succ_ne_zero l).symm (c l)
        · simp only [hlk, ↓reduceIte]
          exact torusDiag_apply_of_ne (Fin.succ_ne_zero k₀)
            (Fin.succ_inj.ne.mpr (Ne.symm hlk)) (c l)
      have hlist_split : ∀ (m' : ℕ) (f : Fin m' → Rˣ) (i₀ : Fin m'),
          (∀ j, j ≠ i₀ → f j = 1) → (List.ofFn f).prod = f i₀ := by
        intro m'
        induction m' with
        | zero => exact fun _ i₀ _ ↦ i₀.elim0
        | succ m' ih =>
          intro f i₀ hf
          rw [List.ofFn_succ, List.prod_cons]
          rcases Fin.eq_zero_or_eq_succ i₀ with rfl | ⟨j₀, rfl⟩
          · have hrep : (List.ofFn fun j : Fin m' ↦ f j.succ) = List.replicate m' 1 :=
              List.ext_getElem (by simp) fun j hj1 _ ↦ by
                simp only [List.getElem_ofFn, List.getElem_replicate]
                exact hf (Fin.succ ⟨j, by simpa using hj1⟩) (Fin.succ_ne_zero _)
            rw [hrep, List.prod_replicate, one_pow, mul_one]
          · rw [hf 0 (Fin.succ_ne_zero j₀).symm, one_mul]
            exact ih (f ∘ Fin.succ) j₀ fun j hj ↦ hf j.succ (Fin.succ_inj.ne.mpr hj)
      rw [hlist_split n _ k₀ (fun l hl ↦ by simp [hsingle l, hl]), hsingle k₀] at heval
      simp only [↓reduceIte] at heval
      exact inv_eq_one.mp heval
    have hprod_one : (List.ofFn fun k : Fin n ↦ steinbergTorus (idx k).2 (c k)).prod = 1 := by
      have hones : (List.ofFn fun k : Fin n ↦ steinbergTorus (idx k).2 (c k)) =
          List.replicate n 1 := List.ext_getElem (by simp) fun k hk1 _ ↦ by
        simp [hc_one ⟨k, by simpa using hk1⟩]
      rw [hones, List.prod_replicate, one_pow]
    rwa [hprod_one, one_mul]

private def upperTriComplSubgroup (m k : ℕ) (R : Type*) [Ring R] : Subgroup (SteinbergGroup R) :=
  Subgroup.closure {x | ∃ (a b : Fin m) (hab : a < b),
    ¬((a : ℕ) = k ∧ (b : ℕ) = k + 1) ∧ ∃ s : R, gen (Fin.val_injective.ne hab.ne) s = x}

private lemma gen_adj_conj_upperTriCompl {R : Type*} [Ring R] {m k : ℕ} (hk : k + 1 < m)
    (t : R) {u' : SteinbergGroup R} (hu' : u' ∈ upperTriComplSubgroup m k R) :
    gen (Nat.ne_of_lt (Nat.lt_succ_self k)) t * u' *
        (gen (Nat.ne_of_lt (Nat.lt_succ_self k)) t)⁻¹ ∈
      upperTriComplSubgroup m k R := by
  let hkk1 := Nat.ne_of_lt (Nat.lt_succ_self k)
  have hle : upperTriComplSubgroup m k R ≤ (upperTriComplSubgroup m k R).comap
      (MulAut.conj (gen hkk1 t)).toMonoidHom := by
    rw [upperTriComplSubgroup, Subgroup.closure_le]
    rintro _ ⟨a, b, hab, hnot, s, rfl⟩
    have hab_lt : (a : ℕ) < b := hab
    by_cases hak1 : k + 1 = (a : ℕ)
    · have hkb_lt : (⟨k, by omega⟩ : Fin m) < b := by
        change k < (b : ℕ)
        omega
      have hkb_ne : k ≠ (b : ℕ) := by omega
      have hconj : gen hkk1 t * gen (Fin.val_injective.ne hab.ne) s * (gen hkk1 t)⁻¹ =
          gen hkb_ne (t * s) * gen (Fin.val_injective.ne hab.ne) s := by
        have hgen_a := IndexedSteinbergGroup.gen_congr hak1.symm rfl (Fin.val_injective.ne hab.ne)
          (show k + 1 ≠ (b : ℕ) by omega) s
        have h1 : gen hkk1 t * gen (show k + 1 ≠ (b : ℕ) by omega) s * (gen hkk1 t)⁻¹ =
            ⁅gen hkk1 t, gen (show k + 1 ≠ (b : ℕ) by omega) s⁆ *
              gen (show k + 1 ≠ (b : ℕ) by omega) s := by
          rw [commutatorElement_def]
          group
        rw [hgen_a, h1, IndexedSteinbergGroup.commutatorElement_gen hkk1 _ hkb_ne]
      have hkb_not : ¬((⟨k, by omega⟩ : Fin m).1 = k ∧ (b : ℕ) = k + 1) := by
        change ¬(k = k ∧ (b : ℕ) = k + 1)
        omega
      change gen hkk1 t * gen (Fin.val_injective.ne hab.ne) s * (gen hkk1 t)⁻¹ ∈
        upperTriComplSubgroup m k R
      rw [hconj]
      exact Subgroup.mul_mem _
        (Subgroup.subset_closure ⟨⟨k, by omega⟩, b, hkb_lt, hkb_not, t * s, rfl⟩)
        (Subgroup.subset_closure ⟨a, b, hab, hnot, s, rfl⟩)
    · by_cases hkb : k = (b : ℕ)
      · have hak1_lt : a < (⟨k + 1, hk⟩ : Fin m) := by
          change (a : ℕ) < k + 1
          omega
        have hak1_ne : (a : ℕ) ≠ k + 1 := by omega
        have hconj : gen hkk1 t * gen (Fin.val_injective.ne hab.ne) s * (gen hkk1 t)⁻¹ =
            gen hak1_ne (-(s * t)) * gen (Fin.val_injective.ne hab.ne) s := by
          have hgen_b := IndexedSteinbergGroup.gen_congr rfl hkb.symm (Fin.val_injective.ne hab.ne)
            (show (a : ℕ) ≠ k by omega) s
          have h1 : gen hkk1 t * gen (show (a : ℕ) ≠ k by omega) s * (gen hkk1 t)⁻¹ =
              ⁅gen (show (a : ℕ) ≠ k by omega) s, gen hkk1 t⁆⁻¹ *
                gen (show (a : ℕ) ≠ k by omega) s := by
            rw [← commutatorElement_inv, commutatorElement_def]
            group
          rw [hgen_b, h1, IndexedSteinbergGroup.commutatorElement_gen _ hkk1 hak1_ne,
            IndexedSteinbergGroup.gen_inv]
        have hak1_not : ¬((a : ℕ) = k ∧ (⟨k + 1, hk⟩ : Fin m).1 = k + 1) := by
          change ¬((a : ℕ) = k ∧ k + 1 = k + 1)
          omega
        change gen hkk1 t * gen (Fin.val_injective.ne hab.ne) s * (gen hkk1 t)⁻¹ ∈
          upperTriComplSubgroup m k R
        rw [hconj]
        exact Subgroup.mul_mem _
          (Subgroup.subset_closure ⟨a, ⟨k + 1, hk⟩, hak1_lt, hak1_not, -(s * t), rfl⟩)
          (Subgroup.subset_closure ⟨a, b, hab, hnot, s, rfl⟩)
      · change gen hkk1 t * gen (Fin.val_injective.ne hab.ne) s * (gen hkk1 t)⁻¹ ∈
          upperTriComplSubgroup m k R
        rw [(IndexedSteinbergGroup.commute_gen hkk1 (Fin.val_injective.ne hab.ne) hak1 hkb t s).eq,
          mul_inv_cancel_right]
        exact Subgroup.subset_closure ⟨a, b, hab, hnot, s, rfl⟩
  exact hle hu'

private lemma upperTriSubgroup_split_adj {R : Type*} [Ring R] {m k : ℕ} (hk : k + 1 < m)
    {u : SteinbergGroup R} (hu : u ∈ upperTriSubgroup m R) :
    ∃ u' ∈ upperTriComplSubgroup m k R, ∃ r : R,
      u' * gen (Nat.ne_of_lt (Nat.lt_succ_self k)) r = u := by
  let hkk1 := Nat.ne_of_lt (Nat.lt_succ_self k)
  let S : Subgroup (SteinbergGroup R) :=
    { carrier := {g | ∃ u' ∈ upperTriComplSubgroup m k R, ∃ r : R, u' * gen hkk1 r = g}
      one_mem' := ⟨1, Subgroup.one_mem _, 0, by rw [IndexedSteinbergGroup.gen_zero, mul_one]⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, hu₁, r₁, rfl⟩ ⟨u₂, hu₂, r₂, rfl⟩
        refine ⟨u₁ * (gen hkk1 r₁ * u₂ * (gen hkk1 r₁)⁻¹),
          Subgroup.mul_mem _ hu₁ (gen_adj_conj_upperTriCompl hk r₁ hu₂), r₁ + r₂, ?_⟩
        rw [← IndexedSteinbergGroup.gen_mul_gen]
        group
      inv_mem' := by
        rintro _ ⟨u', hu', r, rfl⟩
        refine ⟨gen hkk1 (-r) * u'⁻¹ * (gen hkk1 (-r))⁻¹,
          gen_adj_conj_upperTriCompl hk (-r) (Subgroup.inv_mem _ hu'), -r, ?_⟩
        rw [← IndexedSteinbergGroup.gen_inv hkk1 r]
        group }
  have hle : upperTriSubgroup m R ≤ S := by
    rw [upperTriSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨a, b, hab, s, rfl⟩
    by_cases h_eq : (a : ℕ) = k ∧ (b : ℕ) = k + 1
    · refine ⟨1, Subgroup.one_mem _, s, ?_⟩
      rw [one_mul]
      exact IndexedSteinbergGroup.gen_congr h_eq.1.symm h_eq.2.symm _ _ s
    · exact ⟨gen (Fin.val_injective.ne hab.ne) s,
        Subgroup.subset_closure ⟨a, b, hab, h_eq, s, rfl⟩, 0,
        by rw [IndexedSteinbergGroup.gen_zero, mul_one]⟩
  exact hle hu

private lemma steinbergWeyl_adj_conj_upperTriCompl {R : Type*} [Ring R] {m k : ℕ}
    (hk : k + 1 < m) (c : Rˣ) {u' : SteinbergGroup R} (hu' : u' ∈ upperTriComplSubgroup m k R) :
    steinbergWeyl (Nat.ne_of_lt (Nat.lt_succ_self k)) c * u' *
        (steinbergWeyl (Nat.ne_of_lt (Nat.lt_succ_self k)) c)⁻¹ ∈
      upperTriSubgroup m R := by
  let i₀ : Fin m := ⟨k, by omega⟩
  let j₀ : Fin m := ⟨k + 1, hk⟩
  have hi₀_val : (i₀ : ℕ) = k := by rfl
  have hj₀_val : (j₀ : ℕ) = k + 1 := by rfl
  have hij₀ : i₀ ≠ j₀ := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self k))
  have hle : upperTriComplSubgroup m k R ≤ (upperTriSubgroup m R).comap
      (MulAut.conj (steinbergWeyl (Fin.val_injective.ne hij₀) c)).toMonoidHom := by
    rw [upperTriComplSubgroup, Subgroup.closure_le]
    rintro _ ⟨a, b, hab, hnot, s, rfl⟩
    obtain ⟨s', hs'⟩ := steinbergWeyl_conj_gen_exists hij₀ hab.ne c s
    have hlt_swap : Equiv.swap i₀ j₀ a < Equiv.swap i₀ j₀ b := by
      have hab_val : (a : ℕ) < b := hab
      rcases eq_or_ne a i₀ with rfl | hai
      · have hbj : b ≠ j₀ := fun h ↦ hnot ⟨hi₀_val, (congrArg Fin.val h).trans hj₀_val⟩
        have hbj_val : (b : ℕ) ≠ k + 1 := fun h ↦ hbj (Fin.ext (h.trans hj₀_val.symm))
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.ne.symm hbj]
        change k + 1 < (b : ℕ)
        omega
      · rcases eq_or_ne a j₀ with rfl | haj
        · have hbi : b ≠ i₀ := fun h ↦ by
            have hb_eq : (b : ℕ) = k := (congrArg Fin.val h).trans hi₀_val
            omega
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbi hab.ne.symm]
          change k < (b : ℕ)
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
          rcases eq_or_ne b i₀ with rfl | hbi
          · rw [Equiv.swap_apply_left]
            change (a : ℕ) < k + 1
            omega
          · rcases eq_or_ne b j₀ with rfl | hbj
            · have hai_val : (a : ℕ) ≠ k := fun h ↦ hai (Fin.ext (h.trans hi₀_val.symm))
              rw [Equiv.swap_apply_right]
              change (a : ℕ) < k
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne hbi hbj]
              exact hab
    change steinbergWeyl (Fin.val_injective.ne hij₀) c * gen (Fin.val_injective.ne hab.ne) s *
      (steinbergWeyl (Fin.val_injective.ne hij₀) c)⁻¹ ∈ upperTriSubgroup m R
    rw [hs']
    exact gen_mem_upperTriSubgroup hlt_swap s'
  exact hle hu'

private def bruhatSet (m : ℕ) (F : Type*) [Field F] : Set (SteinbergGroup F) :=
  {g | ∃ u₁ ∈ upperTriSubgroup m F, ∃ w σ, IsMonomialFor m w σ ∧
    ∃ u₂ ∈ upperTriSubgroup m F, u₁ * w * u₂ = g}

private lemma lowerIndexSubgroup_le_bruhatSet {F : Type*} [Field F] (m : ℕ) :
    (SteinbergGroup.lowerIndexSubgroup m F : Set (SteinbergGroup F)) ⊆ bruhatSet m F := by
  have h1_mem : (1 : SteinbergGroup F) ∈ bruhatSet m F :=
    ⟨1, Subgroup.one_mem _, 1, 1, isMonomialFor_one m, 1, Subgroup.one_mem _, by simp⟩
  have hmul_upper : ∀ {u : SteinbergGroup F}, u ∈ upperTriSubgroup m F →
      ∀ {g : SteinbergGroup F}, g ∈ bruhatSet m F → u * g ∈ bruhatSet m F := by
    rintro u hu _ ⟨u₁, hu₁, w, σ, hw, u₂, hu₂, rfl⟩
    exact ⟨u * u₁, Subgroup.mul_mem _ hu hu₁, w, σ, hw, u₂, hu₂, by group⟩
  have hmul_weyl_adj : ∀ {k : ℕ} (hk : k + 1 < m) (c : Fˣ) {g : SteinbergGroup F},
      g ∈ bruhatSet m F →
        steinbergWeyl (Nat.ne_of_lt (Nat.lt_succ_self k)) c * g ∈ bruhatSet m F := by
    rintro k hk c _ ⟨u₁, hu₁, w, σ, hw, u₂, hu₂, rfl⟩
    let i₀ : Fin m := ⟨k, by omega⟩
    let j₀ : Fin m := ⟨k + 1, hk⟩
    have hij₀ : i₀ ≠ j₀ := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self k))
    have hij_lt : i₀ < j₀ := Nat.lt_succ_self k
    let wk := steinbergWeyl (Fin.val_injective.ne hij₀) c
    obtain ⟨u₁', hu₁', r, rfl⟩ := upperTriSubgroup_split_adj hk hu₁
    have hu₁'' : wk * u₁' * wk⁻¹ ∈ upperTriSubgroup m F :=
      steinbergWeyl_adj_conj_upperTriCompl hk c hu₁'
    suffices hmid : wk * gen (Fin.val_injective.ne hij₀) r * w ∈ bruhatSet m F by
      obtain ⟨v₁, hv₁, w', σ', hw', v₂, hv₂, hmid_eq⟩ := hmid
      refine ⟨(wk * u₁' * wk⁻¹) * v₁, Subgroup.mul_mem _ hu₁'' hv₁, w', σ', hw',
        v₂ * u₂, Subgroup.mul_mem _ hv₂ hu₂, ?_⟩
      change (wk * u₁' * wk⁻¹) * v₁ * w' * (v₂ * u₂) =
        wk * (u₁' * gen (Fin.val_injective.ne hij₀) r * w * u₂)
      calc
        (wk * u₁' * wk⁻¹) * v₁ * w' * (v₂ * u₂) =
            (wk * u₁' * wk⁻¹) * (v₁ * w' * v₂) * u₂ := by group
        _ = wk * (u₁' * gen (Fin.val_injective.ne hij₀) r * w * u₂) := by
          rw [hmid_eq]
          group
    rcases lt_or_gt_of_ne (σ.symm.injective.ne hij₀) with hlt_ord | hgt_ord
    · obtain ⟨r', hr'⟩ := hw.2.2 i₀ j₀ hij₀ r
      refine ⟨1, Subgroup.one_mem _, wk * w, Equiv.swap i₀ j₀ * σ,
        isMonomialFor_weyl_mul hij₀ c hw, gen (Fin.val_injective.ne hlt_ord.ne) r',
        gen_mem_upperTriSubgroup hlt_ord r', ?_⟩
      rw [← hr']
      group
    · by_cases hr0 : r = 0
      · rw [hr0, IndexedSteinbergGroup.gen_zero, mul_one]
        exact ⟨1, Subgroup.one_mem _, wk * w, Equiv.swap i₀ j₀ * σ,
          isMonomialFor_weyl_mul hij₀ c hw, 1, Subgroup.one_mem _, by simp⟩
      · let s : Fˣ := -c⁻¹ * Units.mk0 r hr0 * c⁻¹
        have hs_val : (s : F) = -(↑c⁻¹ : F) * r * (↑c⁻¹ : F) := by simp [s, mul_assoc]
        have hmove_same : wk * gen (Fin.val_injective.ne hij₀) r =
            gen (Fin.val_injective.ne hij₀).symm (s : F) * wk := by
          rw [hs_val]
          exact mul_inv_eq_iff_eq_mul.mp
            (steinbergWeyl_conj_gen_same (Fin.val_injective.ne hij₀) c r)
        have hexpand_ji : gen (Fin.val_injective.ne hij₀).symm (s : F) =
            gen (Fin.val_injective.ne hij₀) (↑s⁻¹ : F) *
              steinbergWeyl (Fin.val_injective.ne hij₀) (-s⁻¹) *
              gen (Fin.val_injective.ne hij₀) (↑s⁻¹ : F) := by
          rw [steinbergWeyl_def (Fin.val_injective.ne hij₀) (-s⁻¹), Units.val_neg,
            units_val_inv_neg_aux, inv_inv, neg_neg]
          have hc_lr : gen (Fin.val_injective.ne hij₀) (↑s⁻¹ : F) *
              gen (Fin.val_injective.ne hij₀) (-(↑s⁻¹ : F)) = 1 := by
            rw [IndexedSteinbergGroup.gen_mul_gen, add_neg_cancel, IndexedSteinbergGroup.gen_zero]
          have hc_rl : gen (Fin.val_injective.ne hij₀) (-(↑s⁻¹ : F)) *
              gen (Fin.val_injective.ne hij₀) (↑s⁻¹ : F) = 1 := by
            rw [IndexedSteinbergGroup.gen_mul_gen, neg_add_cancel, IndexedSteinbergGroup.gen_zero]
          calc
            gen (Fin.val_injective.ne hij₀).symm (s : F) =
                (gen (Fin.val_injective.ne hij₀) (↑s⁻¹ : F) *
                    gen (Fin.val_injective.ne hij₀) (-(↑s⁻¹ : F))) *
                  gen (Fin.val_injective.ne hij₀).symm (s : F) *
                  (gen (Fin.val_injective.ne hij₀) (-(↑s⁻¹ : F)) *
                    gen (Fin.val_injective.ne hij₀) (↑s⁻¹ : F)) := by
              rw [hc_lr, hc_rl, one_mul, mul_one]
            _ = gen (Fin.val_injective.ne hij₀) (↑s⁻¹ : F) *
                (gen (Fin.val_injective.ne hij₀) (-(↑s⁻¹ : F)) *
                  gen (Fin.val_injective.ne hij₀).symm (s : F) *
                  gen (Fin.val_injective.ne hij₀) (-(↑s⁻¹ : F))) *
                gen (Fin.val_injective.ne hij₀) (↑s⁻¹ : F) := by group
        let w₁ := wk * w
        have hw₁ : IsMonomialFor m w₁ (Equiv.swap i₀ j₀ * σ) :=
          isMonomialFor_weyl_mul hij₀ c hw
        obtain ⟨r'', hr''⟩ := hw₁.2.2 i₀ j₀ hij₀ (↑s⁻¹ : F)
        have hlt_w₁ : (Equiv.swap i₀ j₀ * σ).symm i₀ < (Equiv.swap i₀ j₀ * σ).symm j₀ := by
          simpa [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right] using hgt_ord
        have hr''_eq : w₁⁻¹ * gen (Fin.val_injective.ne hij₀) (↑s⁻¹ : F) * w₁ =
            gen (Fin.val_injective.ne hlt_w₁.ne) r'' := hr''
        refine ⟨gen (Fin.val_injective.ne hij_lt.ne) (↑s⁻¹ : F),
          gen_mem_upperTriSubgroup hij_lt (↑s⁻¹ : F),
          steinbergWeyl (Fin.val_injective.ne hij₀) (-s⁻¹) * w₁,
          Equiv.swap i₀ j₀ * (Equiv.swap i₀ j₀ * σ),
          isMonomialFor_weyl_mul hij₀ (-s⁻¹) hw₁,
          gen (Fin.val_injective.ne hlt_w₁.ne) r'',
          gen_mem_upperTriSubgroup hlt_w₁ r'', ?_⟩
        calc
          gen (Fin.val_injective.ne hij_lt.ne) (↑s⁻¹ : F) *
              (steinbergWeyl (Fin.val_injective.ne hij₀) (-s⁻¹) * w₁) *
              gen (Fin.val_injective.ne hlt_w₁.ne) r'' =
            (gen (Fin.val_injective.ne hij₀) (↑s⁻¹ : F) *
              steinbergWeyl (Fin.val_injective.ne hij₀) (-s⁻¹) *
              gen (Fin.val_injective.ne hij₀) (↑s⁻¹ : F)) * wk * w := by
            rw [← hr''_eq]
            dsimp [w₁]
            group
          _ = wk * gen (Fin.val_injective.ne hij₀) r * w := by
            rw [← hexpand_ji, ← hmove_same]
  let Stab := leftStabSubgroup (bruhatSet m F)
  have hupper_stab : ∀ {i j : Fin m} (hij : i < j) (r : F),
      gen (Fin.val_injective.ne hij.ne) r ∈ Stab := fun hij r ↦
    leftStabSubgroup_mem (hmul_upper (gen_mem_upperTriSubgroup hij r)) fun hg ↦ by
      rw [IndexedSteinbergGroup.gen_inv]
      exact hmul_upper (gen_mem_upperTriSubgroup hij (-r)) hg
  have hweyl_stab : ∀ {k : ℕ} (hk : k + 1 < m),
      steinbergWeyl (Nat.ne_of_lt (Nat.lt_succ_self k)) (1 : Fˣ) ∈ Stab := fun hk ↦
    leftStabSubgroup_mem (hmul_weyl_adj hk 1) fun hg ↦ by
      rw [steinbergWeyl_inv]
      exact hmul_weyl_adj hk (-1) hg
  have hlower_adj : ∀ {k : ℕ} (hk : k + 1 < m) (r : F),
      gen (Nat.ne_of_lt (Nat.lt_succ_self k)).symm r ∈ Stab := by
    intro k hk r
    have hconj := steinbergWeyl_conj_gen_same (Nat.ne_of_lt (Nat.lt_succ_self k)) (1 : Fˣ) (-r)
    simp only [inv_one, Units.val_one, neg_one_mul, mul_one, neg_neg] at hconj
    rw [← hconj]
    have hij_fin : (⟨k, by omega⟩ : Fin m) < ⟨k + 1, hk⟩ := Nat.lt_succ_self k
    exact Subgroup.mul_mem Stab
      (Subgroup.mul_mem Stab (hweyl_stab hk) (hupper_stab hij_fin (-r)))
      (Subgroup.inv_mem Stab (hweyl_stab hk))
  have hlower_all : ∀ (d : ℕ) {p q : Fin m} (hq_lt_p : q < p), (p : ℕ) - (q : ℕ) = d →
      ∀ r : F, gen (Fin.val_injective.ne hq_lt_p.ne') r ∈ Stab := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro p q hqp hd r
      have hqp_val : (q : ℕ) < p := hqp
      by_cases hstep1 : (p : ℕ) = (q : ℕ) + 1
      · rw [IndexedSteinbergGroup.gen_congr hstep1 rfl _
          (Nat.ne_of_lt (Nat.lt_succ_self (q : ℕ))).symm r]
        exact hlower_adj (hstep1 ▸ p.isLt) r
      · let l : Fin m := ⟨(q : ℕ) + 1, by omega⟩
        have hql : q < l := Nat.lt_succ_self (q : ℕ)
        have hlp : l < p := by
          change (q : ℕ) + 1 < p
          omega
        have hcomm := IndexedSteinbergGroup.commutatorElement_gen
          (Fin.val_injective.ne hlp.ne') (Fin.val_injective.ne hql.ne')
          (Fin.val_injective.ne hqp.ne') r 1
        rw [mul_one] at hcomm
        rw [← hcomm]
        have hd_lp : (p : ℕ) - ((q : ℕ) + 1) < d := by omega
        have hd_ql : ((q : ℕ) + 1) - (q : ℕ) = 1 := by omega
        have ha_mem := ih ((p : ℕ) - (l : ℕ)) hd_lp hlp rfl r
        have hb_mem := ih 1 (by omega) hql hd_ql 1
        rw [commutatorElement_def]
        exact Subgroup.mul_mem _
          (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha_mem hb_mem) (Subgroup.inv_mem _ ha_mem))
          (Subgroup.inv_mem _ hb_mem)
  have hle_stab : SteinbergGroup.lowerIndexSubgroup m F ≤ Stab := by
    rw [SteinbergGroup.lowerIndexSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨p, q, hpq, r, rfl⟩
    rcases lt_or_gt_of_ne hpq with hp_lt_q | hq_lt_p
    · exact hupper_stab hp_lt_q r
    · exact hlower_all ((p : ℕ) - (q : ℕ)) hq_lt_p rfl r
  intro g hg
  simpa only [mul_one] using (hle_stab hg 1 h1_mem).1

private lemma perm_eq_one_of_diag_mul_perm_upperTri {F : Type*} [Field F] {m : ℕ}
    {d : Fin m → Fˣ} {σ : Equiv.Perm (Fin m)}
    (hU : diagGL d * permutationGL σ ∈ upperUnitriangularGroup (Fin m) F) :
    σ = 1 ∧ d = 1 := by
  have htri := UpperUnitriangularGroup.isUpperTriangular ⟨_, hU⟩
  have hdiag := UpperUnitriangularGroup.apply_diag ⟨_, hU⟩
  have hle : ∀ b : Fin m, (σ b : ℕ) ≤ (b : ℕ) := by
    intro b
    by_contra hnot
    have hlt : b < σ b := Nat.lt_of_not_ge hnot
    have hzero : ((diagGL d * permutationGL σ : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F) (σ b) b = 0 := htri hlt
    rw [coe_mul_permutationGL_apply, diagGL_apply] at hzero
    simp only [↓reduceIte] at hzero
    exact Units.ne_zero (d (σ b)) hzero
  have hsum_eq : ∑ b : Fin m, (σ b : ℕ) = ∑ b : Fin m, (b : ℕ) :=
    Equiv.sum_comp σ fun x : Fin m ↦ (x : ℕ)
  have hσ_eq : ∀ b : Fin m, σ b = b := fun b ↦
    Fin.ext ((Finset.sum_eq_sum_iff_of_le fun x _ ↦ hle x).mp hsum_eq b (Finset.mem_univ b))
  have hσ1 : σ = 1 := Equiv.ext hσ_eq
  refine ⟨hσ1, funext fun a ↦ Units.ext ?_⟩
  have ha : ((diagGL d * permutationGL σ : Matrix.GeneralLinearGroup (Fin m) F) :
      Matrix (Fin m) (Fin m) F) a a = 1 := hdiag a
  rw [hσ1, coe_mul_permutationGL_apply, Equiv.Perm.one_apply, diagGL_apply] at ha
  simpa only [↓reduceIte, Pi.one_apply, Units.val_one] using ha

/-- **Surjective Generation of `K₂(F)` by Milnor Symbols**: for every field `F`, the commutative
group `PaperLib.Algebra.KTheory.AlgebraicK2 F` is generated by the image of
`Algebra.KTheory.milnorSym`. -/
theorem closure_range_milnorSym (F : Type*) [Field F] :
    Subgroup.closure {z : AlgebraicK2 F | ∃ u v : Fˣ, milnorSym u v = z} = ⊤ := by
  ext z
  simp only [Subgroup.mem_top, iff_true]
  obtain ⟨m, _, hzm⟩ := SteinbergGroup.exists_gt_mem_lowerIndexSubgroup z.1 1
  obtain ⟨u₁, hu₁, w, σ, hw, u₂, hu₂, hbruhat⟩ := lowerIndexSubgroup_le_bruhatSet m hzm
  obtain ⟨U₁, hU₁, hU₁_eq⟩ := toStableGL_mem_upperUnitriangularGroup hu₁
  obtain ⟨U₂, hU₂, hU₂_eq⟩ := toStableGL_mem_upperUnitriangularGroup hu₂
  obtain ⟨⟨t, ht, htw⟩, ⟨d, hd⟩, _⟩ := hw
  have hgl_prod : U₁ * (diagGL d * permutationGL σ) * U₂ = 1 := by
    apply StableGeneralLinearGroup.of_injective m
    have hz_ker : SteinbergGroup.toStableGL F z.1 = 1 := z.2
    rw [← hbruhat, map_mul, map_mul, hU₁_eq, hd, hU₂_eq, ← map_mul, ← map_mul,
      ← map_one (StableGeneralLinearGroup.of F m)] at hz_ker
    exact hz_ker
  have hmon_eq : diagGL d * permutationGL σ = (U₂ * U₁)⁻¹ := by
    apply mul_left_cancel (a := U₁)
    apply mul_right_cancel (b := U₂)
    rw [hgl_prod]
    group
  have hmon_upper : diagGL d * permutationGL σ ∈ upperUnitriangularGroup (Fin m) F := by
    rw [hmon_eq]
    exact Subgroup.inv_mem _ (Subgroup.mul_mem _ hU₂ hU₁)
  obtain ⟨rfl, rfl⟩ := perm_eq_one_of_diag_mul_perm_upperTri hmon_upper
  have hU₂U₁ : U₂ * U₁ = 1 := by
    have hinv1 : (U₂ * U₁)⁻¹ = 1 := by
      rw [← hmon_eq, map_one, map_one, mul_one]
    exact inv_eq_one.mp hinv1
  have hu₂u₁_one : u₂ * u₁ = 1 := by
    refine injOn_toStableGL_upperTriSubgroup m F (Subgroup.mul_mem _ hu₂ hu₁)
      (Subgroup.one_mem _) ?_
    rw [map_mul, hU₂_eq, hU₁_eq, ← map_mul, hU₂U₁, map_one, map_one]
  have hz_eq_t : z.1 = t := by
    have hz_cent := Subgroup.mem_center_iff.mp (k2_val_mem_center z) u₁⁻¹
    have hconj : u₁⁻¹ * z.1 * u₁ = w := by
      rw [← hbruhat]
      calc
        u₁⁻¹ * (u₁ * w * u₂) * u₁ = w * (u₂ * u₁) := by group
        _ = w := by rw [hu₂u₁_one, mul_one]
    rw [hz_cent, inv_mul_cancel_right] at hconj
    rw [weylLift_one, mul_one] at htw
    exact hconj.trans htw.symm
  have hz_sym : z.1 ∈ Subgroup.closure {x : SteinbergGroup F | ∃ u v : Fˣ, (milnorSym u v).1 = x} :=
    hz_eq_t ▸ ker_toStableGL_inf_torusSubgroup_le m ht (hz_eq_t ▸ z.2)
  have hmap : Subgroup.closure {x : SteinbergGroup F | ∃ u v : Fˣ, (milnorSym u v).1 = x} =
      (Subgroup.closure {w : AlgebraicK2 F | ∃ u v : Fˣ, milnorSym u v = w}).map
        (AlgebraicK2.subtype F) := by
    rw [MonoidHom.map_closure]
    congr 1
    ext x
    simp [AlgebraicK2.subtype_apply]
  rw [hmap] at hz_sym
  obtain ⟨y, hy, hyz⟩ := hz_sym
  rw [← AlgebraicK2.subtype_apply z] at hyz
  have hy_eq : y = z := AlgebraicK2.subtype_injective F hyz
  exact hy_eq ▸ hy

end BruhatGeneration

/-! ### 3. Concrete Non-Vacuity Witnesses and Boundary Case -/

section Witnesses

/-- Concrete evaluation `{1/2, 1/2} = 1` in `K₂(ℚ)` from `1/2 + 1/2 = 1`. -/
theorem milnorSym_rat_half_half :
    milnorSym (Units.mk0 (1 / 2 : ℚ) (by norm_num))
      (Units.mk0 (1 / 2 : ℚ) (by norm_num)) = 1 :=
  milnorSym_of_add_eq_one (by norm_num)

/-- Non-vacuity witness over `ℚ`: distinct non-identity units `u = 3/5` and `v = 2/5` satisfy
`u + v = 1`, `milnorSym u v = 1`, and `steinbergTorus (0 ≠ 1) u ≠ 1` simultaneously. -/
theorem exists_steinberg_relation_witness_rat :
    ∃ u v : ℚˣ, u ≠ 1 ∧ v ≠ 1 ∧ u ≠ v ∧ (u : ℚ) + (v : ℚ) = 1 ∧
      milnorSym u v = 1 ∧ steinbergTorus Nat.zero_ne_one u ≠ 1 := by
  let u : ℚˣ := Units.mk0 (3 / 5 : ℚ) (by norm_num)
  let v : ℚˣ := Units.mk0 (2 / 5 : ℚ) (by norm_num)
  refine ⟨u, v, ?_, ?_, ?_, by norm_num [u, v], milnorSym_of_add_eq_one (by norm_num [u, v]), ?_⟩
  · intro h
    have hval := congrArg Units.val h
    norm_num [u] at hval
  · intro h
    have hval := congrArg Units.val h
    norm_num [v] at hval
  · intro h
    have hval := congrArg Units.val h
    norm_num [u, v] at hval
  · intro htor
    have hgl := congrArg (SteinbergGroup.toStableGL ℚ) htor
    rw [map_one, toStableGL_steinbergTorus_of_lt (M := 2) (by omega) (by omega),
      ← map_one (StableGeneralLinearGroup.of ℚ 2),
      ← map_one (diagGL (k := ℚ) (ι := Fin 2))] at hgl
    have h0 := congr_fun (diagGL_injective (StableGeneralLinearGroup.of_injective 2 hgl))
      ⟨0, by omega⟩
    rw [torusDiag_apply_left, Pi.one_apply] at h0
    have hval := congrArg Units.val h0
    norm_num [u] at hval

/-- Boundary sharpness of the hypothesis `(1 : F) - u ≠ 0` in `milnorSym_one_sub`: over every
field `F`, `u = 1` is the unique unit in `Fˣ` for which `(1 : F) - u` fails to be a unit in `F`. -/
private theorem exists_non_unit_diff_field_witness (F : Type*) [Field F] :
    ∃! u : Fˣ, ¬IsUnit ((1 : F) - u) := by
  refine ⟨1, by simp, fun u hu ↦ ?_⟩
  by_contra hne
  have hval_ne : (u : F) ≠ 1 := fun h ↦ hne (Units.ext h)
  exact hu (IsUnit.mk0 _ (sub_ne_zero.mpr (Ne.symm hval_ne)))

end Witnesses

end PaperLib.Algebra.KTheory

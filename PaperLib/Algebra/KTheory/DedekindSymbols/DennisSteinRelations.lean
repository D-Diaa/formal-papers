module

public import PaperLib.Algebra.KTheory.MatsumotoPresentation
public import PaperLib.Algebra.KTheory.MilnorSymbol
public import PaperLib.Algebra.KTheory.TameSymbol
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Commutator

/-!
# Dennis–Stein Symbols, Defining Relations, Local Collapse, and Rank-`2` Ping-Pong in `K₂`

Following R. K. Dennis and M. R. Stein (Lecture Notes in Mathematics 342, 1973, 243–280, and
*Advances in Mathematics* 18 (1975), 182–238) and J. Milnor (*Introduction to Algebraic K-Theory*,
§9–§10), any `a, b : R` with `1 - a * b ∈ Rˣ` defines a **Dennis–Stein symbol**
`⟨a, b⟩ ∈ PaperLib.Algebra.KTheory.AlgebraicK2 R`:

1. **Commutative-Ring Milnor Symbol Laws**: `steinbergTorus_mul_neg_self`, `{u, -u} = 1`,
   `{u, u} = {u, -1}`, `ℤ`-power bimultiplicativity, and fourth/sixth root-of-unity vanishing.
2. **Dennis–Stein Symbols and Relations (DS1)–(DS3)**: `dennisSteinElemAt`, `dennisSteinElem`,
   `dennisSteinSym`, index independence, functoriality, unit compatibility, skew-symmetry (DS1),
   unit rescaling (DS3), cocycle multiplicativity (DS2), and explicit inversion formulas.
3. **Local-Ring Collapse**: over a commutative local ring `A`, every Dennis–Stein symbol equals a
   single unit Milnor symbol (`exists_milnorSym_eq_dennisSteinSym_of_isLocalRing`).
4. **Arithmetic Witnesses and Sharpness over `ℤ` and `ℤ[1/5]`**: `⟨-1, -2⟩ = {-1, -1} ≠ 1` over
   `ℤ`, and `⟨2, -2⟩ ∉ closure(range milnorSym)` over `Localization.Away (5 : ℤ)`.
5. **Rank-`2` Hecke Ping-Pong over `ℤ`**: hyperbolic cone ping-pong for `w_{01}(1)` and
   `x_{01}(1) x_{10}(-1)` proving `ker_inf_lowerIndexSubgroup_two_int`.
-/

public section

noncomputable section
open TauCeti
open PaperLib.Algebra.KTheory.IndexedSteinbergGroup (gen)
open scoped commutatorElement

namespace PaperLib.Algebra.KTheory.DedekindSymbols

/-! ### 1. Commutative-Ring Diagonal and Root-of-Unity Vanishing Laws for Milnor Symbols -/

section CommRingMilnorLaws
private lemma units_inv_neg_aux {R : Type*} [Ring R] (u : Rˣ) : (-u)⁻¹ = -u⁻¹ :=
  inv_eq_of_mul_eq_one_right (Units.ext (by simp))

private lemma units_val_inv_neg_aux {R : Type*} [Ring R] (u : Rˣ) :
    (((-u)⁻¹ : Rˣ) : R) = -((u⁻¹ : Rˣ) : R) := by
  rw [units_inv_neg_aux]
  rfl

private lemma k2_val_mem_center {R : Type*} [Ring R] (z : AlgebraicK2 R) :
    (z : SteinbergGroup R) ∈ Subgroup.center (SteinbergGroup R) := by
  have hz := AlgebraicK2.subtype_mem_center z
  rwa [AlgebraicK2.subtype_apply] at hz

private lemma k2_conj_eq_self {R : Type*} [Ring R] (z : AlgebraicK2 R) (g : SteinbergGroup R) :
    g * (z : SteinbergGroup R) * g⁻¹ = (z : SteinbergGroup R) := by
  rw [Subgroup.mem_center_iff.mp (k2_val_mem_center z) g, mul_inv_cancel_right]

/-- Over any associative unital ring `R`, `h_{ij}(u) * h_{ij}(-u) = h_{ij}(u * (-u))` holds in
`PaperLib.Algebra.KTheory.SteinbergGroup R`. -/
theorem steinbergTorus_mul_neg_self {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    steinbergTorus hij u * steinbergTorus hij (-u) = steinbergTorus hij (u * (-u)) := by
  have hconj := steinbergWeyl_conj_steinbergWeyl_same hij u (-1)
  have hu_eq : u * (-1 : Rˣ)⁻¹ * u = u * (-u) := Units.ext (by simp)
  have hmid : steinbergWeyl hij u * steinbergWeyl hij (-1) * steinbergWeyl hij (-u) =
        steinbergWeyl hij (u * (-u)) := by
    rw [← steinbergWeyl_inv hij u, hconj, hu_eq]
  calc
    steinbergTorus hij u * steinbergTorus hij (-u) =
        (steinbergWeyl hij u * steinbergWeyl hij (-1) * steinbergWeyl hij (-u)) *
          steinbergWeyl hij (-1) := by
      rw [steinbergTorus_def, steinbergTorus_def]
      group
    _ = steinbergTorus hij (u * (-u)) := by
      rw [hmid, steinbergTorus_def]

/-- Over every commutative ring `R`, `{u, -u} = 1` holds unconditionally in `AlgebraicK2 R` for
every unit `u : Rˣ`. -/
theorem milnorSym_neg_self_commRing {R : Type*} [CommRing R] (u : Rˣ) : milnorSym u (-u) = 1 :=
  Subtype.ext <| by
    rw [coe_milnorSym, steinbergTorus_mul_neg_self, mul_inv_cancel]
    rfl

/-- Over every commutative ring `R`, `{u, u} = {u, -1}` holds in `AlgebraicK2 R` for every unit
`u : Rˣ`. -/
theorem milnorSym_self_eq_neg_one_commRing {R : Type*} [CommRing R] (u : Rˣ) :
    milnorSym u u = milnorSym u (-1) := by
  have hneg : (-u : Rˣ) = (-1 : Rˣ) * u := Units.ext (by simp)
  have h1 := milnorSym_neg_self_commRing u
  rw [hneg, milnorSym_mul_right] at h1
  have hsq : milnorSym u (-1) * milnorSym u (-1) = 1 := by
    rw [← milnorSym_mul_right, show (-1 : Rˣ) * (-1 : Rˣ) = 1 from Units.ext (by simp),
      milnorSym_one_right]
  exact (eq_inv_of_mul_eq_one_right h1).trans (eq_inv_of_mul_eq_one_left hsq).symm

/-- Left integer-power bimultiplicativity of `milnorSym` over an arbitrary commutative ring. -/
theorem milnorSym_zpow_left_commRing {R : Type*} [CommRing R] (u v : Rˣ) (n : ℤ) :
    milnorSym (u ^ n) v = milnorSym u v ^ n :=
  (MonoidHom.mk' (fun x : Rˣ ↦ milnorSym x v) fun x₁ x₂ ↦ milnorSym_mul_left x₁ x₂ v).map_zpow u n

/-- Right integer-power bimultiplicativity of `milnorSym` over an arbitrary commutative ring. -/
theorem milnorSym_zpow_right_commRing {R : Type*} [CommRing R] (u v : Rˣ) (n : ℤ) :
    milnorSym u (v ^ n) = milnorSym u v ^ n :=
  (MonoidHom.mk' (fun y : Rˣ ↦ milnorSym u y) fun y₁ y₂ ↦ milnorSym_mul_right u y₁ y₂).map_zpow v n

/-- If `g : Rˣ` satisfies `g ^ 2 = -1`, then `{g ^ m, g ^ n} = 1` in `AlgebraicK2 R` for all
`m, n : ℤ`. -/
theorem milnorSym_eq_one_of_sq_eq_neg_one {R : Type*} [CommRing R] {g : Rˣ}
    (hg : g ^ 2 = -1) (m n : ℤ) :
    milnorSym (g ^ m) (g ^ n) = 1 := by
  have hgg : milnorSym g g = 1 := by
    have h1 : milnorSym g g = milnorSym g (g ^ (2 : ℤ)) := by
      have hg2 : g ^ (2 : ℤ) = -1 := by simpa using hg
      rw [hg2]
      exact milnorSym_self_eq_neg_one_commRing g
    rw [milnorSym_zpow_right_commRing, zpow_two] at h1
    exact mul_left_cancel (h1.symm.trans (mul_one (milnorSym g g)).symm)
  rw [milnorSym_zpow_left_commRing, milnorSym_zpow_right_commRing, hgg, one_zpow, one_zpow]

/-- If `Rˣ` is generated by a unit `g` satisfying `g ^ 2 = -1` (such as `GaussianIntˣ`), then
every unit Milnor symbol `{u, v}` in `AlgebraicK2 R` equals `1`. -/
theorem milnorSym_eq_one_of_units_generated_by_fourth_root {R : Type*} [CommRing R] {g : Rˣ}
    (hg : g ^ 2 = -1) (hgen : ∀ u : Rˣ, ∃ m : ℤ, g ^ m = u) (u v : Rˣ) :
    milnorSym u v = 1 := by
  obtain ⟨m, rfl⟩ := hgen u
  obtain ⟨n, rfl⟩ := hgen v
  exact milnorSym_eq_one_of_sq_eq_neg_one hg m n

/-- If `ζ : Rˣ` satisfies `(ζ : R) + (↑ζ⁻¹ : R) = 1`, then `{ζ ^ m, ζ ^ n} = 1` in `AlgebraicK2 R`
for all `m, n : ℤ`. -/
theorem milnorSym_eq_one_of_add_inv_eq_one {R : Type*} [CommRing R] {ζ : Rˣ}
    (hζ : (ζ : R) + (↑ζ⁻¹ : R) = 1) (m n : ℤ) :
    milnorSym (ζ ^ m) (ζ ^ n) = 1 := by
  have hζζ : milnorSym ζ ζ = 1 := by
    have hsum := milnorSym_of_add_eq_one hζ
    rw [milnorSym_inv_right] at hsum
    exact inv_eq_one.mp hsum
  rw [milnorSym_zpow_left_commRing, milnorSym_zpow_right_commRing, hζζ, one_zpow, one_zpow]

/-- If `Rˣ` is generated by a unit `ζ` satisfying `ζ + ζ⁻¹ = 1` (such as `-ω` in
`EisensteinIntˣ`), then every unit Milnor symbol `{u, v}` in `AlgebraicK2 R` equals `1`. -/
theorem milnorSym_eq_one_of_units_generated_by_sixth_root {R : Type*} [CommRing R] {ζ : Rˣ}
    (hζ : (ζ : R) + (↑ζ⁻¹ : R) = 1) (hgen : ∀ u : Rˣ, ∃ m : ℤ, ζ ^ m = u) (u v : Rˣ) :
    milnorSym u v = 1 := by
  obtain ⟨m, rfl⟩ := hgen u
  obtain ⟨n, rfl⟩ := hgen v
  exact milnorSym_eq_one_of_add_inv_eq_one hζ m n

end CommRingMilnorLaws

/-! ### 2. Dennis–Stein Symbols and Defining Relations (DS1)–(DS3) -/

section DennisSteinCalculus

/-- Five-factor Dennis–Stein element at distinct indices `i ≠ j` in `SteinbergGroup R` associated
to `a, b : R` with `h : IsUnit (1 - a * b)`. -/
def dennisSteinElemAt {R : Type*} [CommRing R] {i j : ℕ} (hij : i ≠ j) (a b : R)
    (h : IsUnit (1 - a * b)) : SteinbergGroup R :=
  gen hij.symm (-b * (↑h.unit⁻¹ : R)) * gen hij (-a) * gen hij.symm b *
    gen hij (a * (↑h.unit⁻¹ : R)) * (steinbergTorus hij h.unit)⁻¹

/-- Canonical `(0, 1)`-indexed Dennis–Stein element in `SteinbergGroup R`. -/
def dennisSteinElem {R : Type*} [CommRing R] (a b : R) (h : IsUnit (1 - a * b)) :
    SteinbergGroup R :=
  dennisSteinElemAt Nat.zero_ne_one a b h

/-- For any `a, b : R` with `h : IsUnit (1 - a * b)`, `dennisSteinElem a b h` lies in
`ker(SteinbergGroup.toStableGL R) = AlgebraicK2 R`. -/
theorem dennisSteinElem_mem_ker {R : Type*} [CommRing R] (a b : R) (h : IsUnit (1 - a * b)) :
    dennisSteinElem a b h ∈ (SteinbergGroup.toStableGL R).ker := by
  set u : Rˣ := h.unit
  have hu : (u : R) = 1 - a * b := IsUnit.unit_spec h
  have hu_inv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
  have hinv_u : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
  rw [MonoidHom.mem_ker, dennisSteinElem, dennisSteinElemAt, map_mul, map_mul, map_mul, map_mul,
    map_inv,
    SteinbergGroup.toStableGL_gen_of_lt (M := 2) (by omega) (by omega) Nat.zero_ne_one.symm,
    SteinbergGroup.toStableGL_gen_of_lt (M := 2) (by omega) (by omega) Nat.zero_ne_one,
    SteinbergGroup.toStableGL_gen_of_lt (M := 2) (by omega) (by omega) Nat.zero_ne_one.symm,
    SteinbergGroup.toStableGL_gen_of_lt (M := 2) (by omega) (by omega) Nat.zero_ne_one,
    toStableGL_steinbergTorus_of_lt (M := 2) (by omega) (by omega) Nat.zero_ne_one u,
    ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    ← map_one (StableGeneralLinearGroup.of R 2)]
  refine congrArg (StableGeneralLinearGroup.of R 2) ?_
  apply mul_eq_one_iff_eq_inv.mpr
  rw [inv_inv]
  ext p q
  fin_cases p
  · fin_cases q
    · simp only [Fin.zero_eta, Units.val_mul, coe_transvectionUnit_eq_one_add_single,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, zero_ne_one, one_ne_zero,
        and_self, and_false, false_and, ↓reduceIte, diagGL_apply, torusDiag_apply_left]
      rw [hu]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Units.val_mul, coe_transvectionUnit_eq_one_add_single,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, zero_ne_one, one_ne_zero,
        and_self, and_false, false_and, ↓reduceIte, diagGL_apply]
      trans ((1 - a * b) * (↑u⁻¹ : R) * a - a)
      · ring
      · rw [← hu, hu_inv, one_mul, sub_self]
  · fin_cases q
    · simp only [Fin.mk_one, Fin.zero_eta, Units.val_mul, coe_transvectionUnit_eq_one_add_single,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, zero_ne_one, one_ne_zero,
        and_self, and_false, false_and, ↓reduceIte, diagGL_apply]
      trans (-b * ((↑u⁻¹ : R) * (1 - a * b)) + b)
      · ring
      · rw [← hu, hinv_u, mul_one, neg_add_cancel]
    · simp only [Fin.zero_eta, Fin.mk_one, Units.val_mul, coe_transvectionUnit_eq_one_add_single,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, zero_ne_one, one_ne_zero,
        and_self, and_false, false_and, ↓reduceIte, diagGL_apply,
        torusDiag_apply_right (by decide : (0 : Fin 2) ≠ 1)]
      trans ((-b * ((↑u⁻¹ : R) * (1 - a * b)) + b) * (a * (↑u⁻¹ : R)) +
        (↑u⁻¹ : R) + (1 - (1 - a * b) * (↑u⁻¹ : R)))
      · ring
      · rw [← hu, hinv_u, hu_inv]
        ring

/-- The **Dennis–Stein symbol** `⟨a, b⟩ ∈ PaperLib.Algebra.KTheory.AlgebraicK2 R` associated to `a,
b : R` with
`h : IsUnit (1 - a * b)` over any commutative ring `R`. -/
def dennisSteinSym {R : Type*} [CommRing R] (a b : R) (h : IsUnit (1 - a * b)) : AlgebraicK2 R :=
  ⟨dennisSteinElem a b h, dennisSteinElem_mem_ker a b h⟩

/-- Underlying element of `dennisSteinSym a b h` inside `SteinbergGroup R`. -/
theorem coe_dennisSteinSym {R : Type*} [CommRing R] (a b : R) (h : IsUnit (1 - a * b)) :
    (dennisSteinSym a b h : SteinbergGroup R) = dennisSteinElem a b h := by
      rfl

/-- Proof-irrelevance and argument congruence for `dennisSteinSym`. -/
theorem dennisSteinSym_congr {R : Type*} [CommRing R] {a a' b b' : R} (ha : a = a') (hb : b = b')
    (h : IsUnit (1 - a * b)) (h' : IsUnit (1 - a' * b')) :
    dennisSteinSym a b h = dennisSteinSym a' b' h' := by
  subst ha
  subst hb
  rfl

private lemma conj_mul_five {G : Type*} [Group G] (g x₁ x₂ x₃ x₄ x₅ : G) :
    g * (x₁ * x₂ * x₃ * x₄ * x₅) * g⁻¹ =
      (g * x₁ * g⁻¹) * (g * x₂ * g⁻¹) * (g * x₃ * g⁻¹) * (g * x₄ * g⁻¹) * (g * x₅ * g⁻¹) := by
  group

private lemma dennisSteinElemAt_shift_right {R : Type*} [CommRing R] {i j k : ℕ}
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) (a b : R) (h : IsUnit (1 - a * b)) :
    steinbergWeyl hkj 1 * dennisSteinElemAt hij a b h * (steinbergWeyl hkj 1)⁻¹ =
      dennisSteinElemAt hik a b h := by
  have ht : steinbergWeyl hkj 1 * (steinbergTorus hij h.unit)⁻¹ * (steinbergWeyl hkj 1)⁻¹ =
        (steinbergTorus hik h.unit)⁻¹ := by
    rw [← steinbergWeyl_one_conj_steinbergTorus_right hij hkj hik h.unit]
    group
  rw [dennisSteinElemAt, conj_mul_five, steinbergWeyl_conj_gen_right_left hkj hij.symm hik.symm 1,
    steinbergWeyl_conj_gen_right_right hkj hij hik 1,
    steinbergWeyl_conj_gen_right_left hkj hij.symm hik.symm 1,
    steinbergWeyl_conj_gen_right_right hkj hij hik 1, ht]
  simp [dennisSteinElemAt]

private lemma dennisSteinElemAt_shift_left {R : Type*} [CommRing R] {i j k : ℕ}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (a b : R) (h : IsUnit (1 - a * b)) :
    steinbergWeyl hki 1 * dennisSteinElemAt hij a b h * (steinbergWeyl hki 1)⁻¹ =
      dennisSteinElemAt hkj a b h := by
  have ht : steinbergWeyl hki 1 * (steinbergTorus hij h.unit)⁻¹ * (steinbergWeyl hki 1)⁻¹ =
        (steinbergTorus hkj h.unit)⁻¹ := by
    rw [← steinbergWeyl_one_conj_steinbergTorus_left hij hki hkj h.unit]
    group
  rw [dennisSteinElemAt, conj_mul_five, steinbergWeyl_conj_gen_right_right hki hij.symm hkj.symm 1,
    steinbergWeyl_conj_gen_right_left hki hij hkj 1,
    steinbergWeyl_conj_gen_right_right hki hij.symm hkj.symm 1,
    steinbergWeyl_conj_gen_right_left hki hij hkj 1, ht]
  simp [dennisSteinElemAt]

/-- Index independence of `dennisSteinElemAt`: for every pair of distinct indices `i ≠ j`,
`dennisSteinElemAt hij a b h` coincides with `(dennisSteinSym a b h : SteinbergGroup R)`. -/
theorem dennisSteinElemAt_eq_dennisSteinSym {R : Type*} [CommRing R] {i j : ℕ} (hij : i ≠ j)
    (a b : R) (h : IsUnit (1 - a * b)) :
    dennisSteinElemAt hij a b h = (dennisSteinSym a b h : SteinbergGroup R) := by
  let m := max i (max j 1) + 1
  have hm0 : 0 ≠ m := by omega
  have hm1 : m ≠ 1 := by omega
  have hmi : i ≠ m := by omega
  have hmj : j ≠ m := by omega
  have h0m : dennisSteinElemAt hm0 a b h = (dennisSteinSym a b h : SteinbergGroup R) := by
    rw [← dennisSteinElemAt_shift_right Nat.zero_ne_one hm1 hm0 a b h]
    exact k2_conj_eq_self (dennisSteinSym a b h) (steinbergWeyl hm1 1)
  have him : dennisSteinElemAt hmi a b h = (dennisSteinSym a b h : SteinbergGroup R) := by
    by_cases hi0 : i = 0
    · subst hi0
      exact h0m
    · rw [← dennisSteinElemAt_shift_left hm0 hi0 hmi a b h, h0m]
      exact k2_conj_eq_self (dennisSteinSym a b h) (steinbergWeyl hi0 1)
  rw [← dennisSteinElemAt_shift_right hmi hmj hij a b h, him]
  exact k2_conj_eq_self (dennisSteinSym a b h) (steinbergWeyl hmj 1)

/-- Rearranged opposite-root unipotent commutation law in `SteinbergGroup R` via `dennisSteinSym`:
`x_{ij}(-a) * x_{ji}(b) = ⟨a, b⟩ * x_{ji}(b u⁻¹) * h_{ij}(u) * x_{ij}(-a u⁻¹)` where
`u = (1 - a * b) ∈ Rˣ`. -/
theorem gen_mul_gen_opp_eq_dennisStein {R : Type*} [CommRing R] {i j : ℕ} (hij : i ≠ j)
    (a b : R) (h : IsUnit (1 - a * b)) :
    gen hij (-a) * gen hij.symm b = (dennisSteinSym a b h : SteinbergGroup R) *
        gen hij.symm (b * (↑h.unit⁻¹ : R)) *
        steinbergTorus hij h.unit *
        gen hij (-(a * (↑h.unit⁻¹ : R))) := by
  have hd := (dennisSteinElemAt_eq_dennisSteinSym hij a b h).symm
  rw [dennisSteinElemAt] at hd
  have hleft : gen hij.symm (b * (↑h.unit⁻¹ : R)) * gen hij.symm (-b * (↑h.unit⁻¹ : R)) = 1 := by
    rw [IndexedSteinbergGroup.gen_mul_gen, show b * (↑h.unit⁻¹ : R) + -b * (↑h.unit⁻¹ : R) = 0 by
      ring, IndexedSteinbergGroup.gen_zero]
  have hright : gen hij (a * (↑h.unit⁻¹ : R)) * gen hij (-(a * (↑h.unit⁻¹ : R))) = 1 := by
    rw [IndexedSteinbergGroup.gen_mul_gen, add_neg_cancel, IndexedSteinbergGroup.gen_zero]
  have hcent := Subgroup.mem_center_iff.mp (k2_val_mem_center (dennisSteinSym a b h))
    (gen hij.symm (b * (↑h.unit⁻¹ : R)))
  calc
    gen hij (-a) * gen hij.symm b =
        (gen hij.symm (b * (↑h.unit⁻¹ : R)) * gen hij.symm (-b * (↑h.unit⁻¹ : R))) *
          (gen hij (-a) * gen hij.symm b) *
          (gen hij (a * (↑h.unit⁻¹ : R)) * gen hij (-(a * (↑h.unit⁻¹ : R)))) := by
      rw [hleft, hright, one_mul, mul_one]
    _ = gen hij.symm (b * (↑h.unit⁻¹ : R)) *
          (gen hij.symm (-b * (↑h.unit⁻¹ : R)) * gen hij (-a) * gen hij.symm b *
            gen hij (a * (↑h.unit⁻¹ : R)) * (steinbergTorus hij h.unit)⁻¹) *
          steinbergTorus hij h.unit * gen hij (-(a * (↑h.unit⁻¹ : R))) := by group
    _ = (dennisSteinSym a b h : SteinbergGroup R) * gen hij.symm (b * (↑h.unit⁻¹ : R)) *
          steinbergTorus hij h.unit *
          gen hij (-(a * (↑h.unit⁻¹ : R))) := by
      rw [← hd, hcent]

/-- Left zero normalization `⟨0, b⟩ = 1` in `AlgebraicK2 R`. -/
@[scoped simp]
theorem dennisSteinSym_zero_left {R : Type*} [CommRing R] (b : R)
    (h : IsUnit (1 - (0 : R) * b) := by simp) :
    dennisSteinSym 0 b h = 1 := by
  have hu1 : h.unit = 1 := Units.ext (by simp)
  apply Subtype.ext
  rw [coe_dennisSteinSym, dennisSteinElem, dennisSteinElemAt, hu1]
  simp

/-- Right zero normalization `⟨a, 0⟩ = 1` in `AlgebraicK2 R`. -/
@[scoped simp]
theorem dennisSteinSym_zero_right {R : Type*} [CommRing R] (a : R)
    (h : IsUnit (1 - a * (0 : R)) := by simp) :
    dennisSteinSym a 0 h = 1 := by
  have hu1 : h.unit = 1 := Units.ext (by simp)
  apply Subtype.ext
  rw [coe_dennisSteinSym, dennisSteinElem, dennisSteinElemAt, hu1]
  simp

/-- Right identity normalization `⟨a, 1⟩ = 1` in `AlgebraicK2 R` for every `a : R` with
`IsUnit (1 - a)`. -/
theorem dennisSteinSym_one_right {R : Type*} [CommRing R] (a : R) (h : IsUnit (1 - a * 1)) :
    dennisSteinSym a 1 h = 1 := by
  let hij := Nat.zero_ne_one
  let u : Rˣ := h.unit
  have hu : (u : R) = 1 - a := (IsUnit.unit_spec h).trans (by ring)
  have h10_one : gen hij.symm (1 : R) = gen hij 1 * steinbergWeyl hij (-1) * gen hij 1 := by
    rw [steinbergWeyl_def hij (-1), Units.val_neg, Units.val_one, units_val_inv_neg_aux, inv_one,
      Units.val_one, neg_neg, ← IndexedSteinbergGroup.gen_inv hij (1 : R)]
    group
  have hleft_weyl : gen hij.symm (-(1 : R) * (↑u⁻¹ : R)) * gen hij (u : R) =
      gen hij (-(u : R)) * steinbergWeyl hij u := by
    rw [neg_one_mul, steinbergWeyl_def hij u, ← IndexedSteinbergGroup.gen_inv hij (u : R)]
    group
  have hsum_left : -a + (1 : R) = (u : R) := by linear_combination -hu
  have hsum_right : (1 : R) + a * (↑u⁻¹ : R) = (↑u⁻¹ : R) := by
    linear_combination (↑u⁻¹ : R) * hu - Units.mul_inv u
  apply Subtype.ext
  rw [coe_dennisSteinSym, dennisSteinElem, dennisSteinElemAt, show h.unit = u from rfl, h10_one]
  rw [show gen hij.symm (-(1 : R) * (↑u⁻¹ : R)) * gen hij (-a) *
        (gen hij 1 * steinbergWeyl hij (-1) * gen hij 1) * gen hij (a * (↑u⁻¹ : R)) *
        (steinbergTorus hij u)⁻¹ =
      gen hij.symm (-(1 : R) * (↑u⁻¹ : R)) * (gen hij (-a) * gen hij 1) *
        steinbergWeyl hij (-1) * (gen hij 1 * gen hij (a * (↑u⁻¹ : R))) *
        (steinbergTorus hij u)⁻¹ by group,
    IndexedSteinbergGroup.gen_mul_gen, hsum_left, IndexedSteinbergGroup.gen_mul_gen, hsum_right,
    show gen hij.symm (-(1 : R) * (↑u⁻¹ : R)) * gen hij (u : R) * steinbergWeyl hij (-1) *
        gen hij (↑u⁻¹ : R) * (steinbergTorus hij u)⁻¹ =
      (gen hij.symm (-(1 : R) * (↑u⁻¹ : R)) * gen hij (u : R)) * steinbergWeyl hij (-1) *
        gen hij (↑u⁻¹ : R) * (steinbergTorus hij u)⁻¹ by group,
    hleft_weyl,
    show gen hij (-(u : R)) * steinbergWeyl hij u * steinbergWeyl hij (-1) *
        gen hij (↑u⁻¹ : R) * (steinbergTorus hij u)⁻¹ =
      gen hij (-(u : R)) * ((steinbergWeyl hij u * steinbergWeyl hij (-1)) *
        gen hij (↑u⁻¹ : R) * (steinbergTorus hij u)⁻¹) by group,
    ← steinbergTorus_def hij u, steinbergTorus_conj_gen_same hij u (↑u⁻¹ : R),
    Units.mul_inv u, one_mul, IndexedSteinbergGroup.gen_mul_gen, neg_add_cancel,
    IndexedSteinbergGroup.gen_zero, Subgroup.coe_one]

/-- Covariant functoriality of `dennisSteinSym` along a ring homomorphism `f : R →+* S`. -/
theorem dennisSteinSym_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R)
    (h : IsUnit (1 - a * b)) :
    AlgebraicK2.map f (dennisSteinSym a b h) =
      dennisSteinSym (f a) (f b) ((show f (1 - a * b) = 1 - f a * f b by simp) ▸ h.map f) := by
  let hS : IsUnit (1 - f a * f b) := (show f (1 - a * b) = 1 - f a * f b by simp) ▸ h.map f
  have hunit : Units.map f.toMonoidHom h.unit = hS.unit := Units.ext (by simp [IsUnit.unit_spec])
  have hunit_inv : f (↑h.unit⁻¹ : R) = (↑hS.unit⁻¹ : S) := by
    have h1 := congrArg (fun x : Sˣ ↦ (x : S)) (congrArg Inv.inv hunit)
    rwa [← map_inv (Units.map f.toMonoidHom) h.unit] at h1
  apply Subtype.ext
  rw [AlgebraicK2.subtype_map, coe_dennisSteinSym, coe_dennisSteinSym, dennisSteinElem,
    dennisSteinElemAt, map_mul, map_mul, map_mul, map_mul, map_inv, SteinbergGroup.map_gen,
    SteinbergGroup.map_gen, SteinbergGroup.map_gen, SteinbergGroup.map_gen, map_steinbergTorus,
    hunit]
  simp [dennisSteinElem, dennisSteinElemAt, hunit_inv]

/-- Compatibility of `dennisSteinSym` with `milnorSym` on a unit first argument: for `v : Rˣ`,
`⟨(v : R), b⟩ = {v, 1 - v b}` in `AlgebraicK2 R`. -/
theorem dennisSteinSym_eq_milnorSym_left {R : Type*} [CommRing R] (v : Rˣ) (b : R)
    (h : IsUnit (1 - (v : R) * b)) :
    dennisSteinSym (v : R) b h = milnorSym v h.unit := by
  let hij := Nat.zero_ne_one
  let u : Rˣ := h.unit
  have hu : (u : R) = 1 - (v : R) * b := IsUnit.unit_spec h
  have hx01 : gen hij (-(v : R)) =
      gen hij.symm (-(↑v⁻¹ : R)) * steinbergWeyl hij (-v) * gen hij.symm (-(↑v⁻¹ : R)) := by
    have hopp := steinbergWeyl_eq_opp hij (-v)
    rw [show -((-v)⁻¹ : Rˣ) = v⁻¹ from Units.ext (by simp), steinbergWeyl_def hij.symm v⁻¹,
      inv_inv] at hopp
    rw [hopp, ← IndexedSteinbergGroup.gen_inv hij.symm (↑v⁻¹ : R)]
    group
  let t : Rˣ := v * u⁻¹
  have hleft_param : -b * (↑u⁻¹ : R) + -(↑v⁻¹ : R) = -(((v * u)⁻¹ : Rˣ) : R) := by
    rw [mul_inv_rev, Units.val_mul]
    linear_combination (↑v⁻¹ : R) * Units.mul_inv u - (↑v⁻¹ : R) * (↑u⁻¹ : R) * hu +
      b * (↑u⁻¹ : R) * Units.inv_mul v
  have hright_param : -(↑v⁻¹ : R) + b = -(↑t⁻¹ : R) := by
    rw [show (↑t⁻¹ : R) = (↑v⁻¹ : R) * (u : R) by simp [t, mul_inv_rev, mul_comm]]
    linear_combination (↑v⁻¹ : R) * hu - b * Units.inv_mul v
  have h10_01 : gen hij.symm (-(↑t⁻¹ : R)) * gen hij (t : R) =
      gen hij (-(t : R)) * steinbergWeyl hij t := by
    rw [steinbergWeyl_def hij t, ← IndexedSteinbergGroup.gen_inv hij (t : R)]
    group
  have hmove_weyl : steinbergWeyl hij (-v) * gen hij (-(t : R)) =
      gen hij.symm (((v * u)⁻¹ : Rˣ) : R) * steinbergWeyl hij (-v) := by
    have hc := steinbergWeyl_conj_gen_same hij (-v) (-(t : R))
    have hparam : -(((-v)⁻¹ : Rˣ) : R) * -(t : R) * (((-v)⁻¹ : Rˣ) : R) =
        (((v * u)⁻¹ : Rˣ) : R) := by
      change -(((-v)⁻¹ : Rˣ) : R) * -(((v * u⁻¹ : Rˣ) : R)) * (((-v)⁻¹ : Rˣ) : R) = _
      rw [units_val_inv_neg_aux, mul_inv_rev, Units.val_mul, Units.val_mul]
      linear_combination (↑u⁻¹ : R) * (↑v⁻¹ : R) * Units.inv_mul v
    exact mul_inv_eq_iff_eq_mul.mp (hparam ▸ hc)
  have hweyl_pair : steinbergWeyl hij (-v) * steinbergWeyl hij t =
      steinbergTorus hij (-v) * (steinbergTorus hij (-t))⁻¹ := by
    rw [steinbergTorus_def hij (-v), steinbergTorus_def hij (-t), mul_inv_rev, steinbergWeyl_inv,
      steinbergWeyl_inv, neg_neg, neg_neg, mul_assoc (steinbergWeyl hij (-v)),
      ← mul_assoc (steinbergWeyl hij (-1)), ← steinbergWeyl_inv hij 1, inv_mul_cancel, one_mul]
  have hden_eq : (dennisSteinSym (v : R) b h : SteinbergGroup R) =
      steinbergTorus hij (-v) * (steinbergTorus hij (-t))⁻¹ * (steinbergTorus hij u)⁻¹ := by
    rw [coe_dennisSteinSym, dennisSteinElem, dennisSteinElemAt, hx01]
    change gen hij.symm (-b * (↑u⁻¹ : R)) *
        (gen hij.symm (-(↑v⁻¹ : R)) * steinbergWeyl hij (-v) * gen hij.symm (-(↑v⁻¹ : R))) *
        gen hij.symm b * gen hij (t : R) * (steinbergTorus hij u)⁻¹ = _
    rw [show gen hij.symm (-b * (↑u⁻¹ : R)) *
          (gen hij.symm (-(↑v⁻¹ : R)) * steinbergWeyl hij (-v) * gen hij.symm (-(↑v⁻¹ : R))) *
          gen hij.symm b * gen hij (t : R) * (steinbergTorus hij u)⁻¹ =
        (gen hij.symm (-b * (↑u⁻¹ : R)) * gen hij.symm (-(↑v⁻¹ : R))) * steinbergWeyl hij (-v) *
          (gen hij.symm (-(↑v⁻¹ : R)) * gen hij.symm b) * gen hij (t : R) *
          (steinbergTorus hij u)⁻¹ by group,
      IndexedSteinbergGroup.gen_mul_gen, hleft_param, IndexedSteinbergGroup.gen_mul_gen,
      hright_param,
      show gen hij.symm (-(((v * u)⁻¹ : Rˣ) : R)) * steinbergWeyl hij (-v) *
          gen hij.symm (-(↑t⁻¹ : R)) * gen hij (t : R) * (steinbergTorus hij u)⁻¹ =
        gen hij.symm (-(((v * u)⁻¹ : Rˣ) : R)) * steinbergWeyl hij (-v) *
          (gen hij.symm (-(↑t⁻¹ : R)) * gen hij (t : R)) * (steinbergTorus hij u)⁻¹ by group,
      h10_01,
      show gen hij.symm (-(((v * u)⁻¹ : Rˣ) : R)) * steinbergWeyl hij (-v) *
          (gen hij (-(t : R)) * steinbergWeyl hij t) * (steinbergTorus hij u)⁻¹ =
        gen hij.symm (-(((v * u)⁻¹ : Rˣ) : R)) * (steinbergWeyl hij (-v) * gen hij (-(t : R))) *
          steinbergWeyl hij t * (steinbergTorus hij u)⁻¹ by group,
      hmove_weyl, ← mul_assoc (gen hij.symm (-(((v * u)⁻¹ : Rˣ) : R))),
      IndexedSteinbergGroup.gen_mul_gen, neg_add_cancel, IndexedSteinbergGroup.gen_zero, one_mul,
      mul_assoc (steinbergWeyl hij (-v)), ← hweyl_pair]
    group
  have hprod_ut : u * (-t) = -v := Units.ext (by
    simp only [t, Units.val_mul, Units.val_neg]
    linear_combination -(v : R) * Units.mul_inv u)
  have hmil : steinbergTorus hij (-v) * (steinbergTorus hij (-t))⁻¹ * (steinbergTorus hij u)⁻¹ =
      ((milnorSym u (-t) : AlgebraicK2 R)⁻¹ : AlgebraicK2 R) := by
    have hm := hprod_ut ▸ steinbergTorus_mul_mul_inv_eq_milnorSym hij u (-t)
    rw [Subgroup.coe_inv, ← hm]
    group
  have hsym_eq : (milnorSym u (-t))⁻¹ = milnorSym v u := by
    rw [show -t = v * (-u)⁻¹ from Units.ext (by simp [t]), milnorSym_mul_right,
      milnorSym_inv_right, milnorSym_neg_self_commRing, inv_one, mul_one, ← milnorSym_swap]
  exact Subtype.ext (hden_eq.trans (hmil.trans (congrArg Subtype.val hsym_eq)))

/-- **(DS1) Skew-Symmetry of Dennis–Stein Symbols**: for all `a, b : R` with `1 - a * b ∈ Rˣ`,
`⟨b, a⟩ = ⟨a, b⟩⁻¹` in `AlgebraicK2 R`. -/
theorem dennisSteinSym_swap {R : Type*} [CommRing R] (a b : R)
    (hab : IsUnit (1 - a * b)) (hba : IsUnit (1 - b * a) := mul_comm a b ▸ hab) :
    dennisSteinSym b a hba = (dennisSteinSym a b hab)⁻¹ := by
  let hij := Nat.zero_ne_one
  let hik : 0 ≠ 2 := by decide
  let hjk : 1 ≠ 2 := by decide
  let u : Rˣ := hab.unit
  have hu_eq : hba.unit = u := Units.ext ((IsUnit.unit_spec hba).trans
    ((by ring : 1 - b * a = 1 - a * b).trans (IsUnit.unit_spec hab).symm))
  let w := steinbergWeyl hij (1 : Rˣ)
  let t := steinbergTorus hik (-1 : Rˣ)
  let g := t * w
  have hg_01 : ∀ r : R, g * gen hij r * g⁻¹ = gen hij.symm r := fun r ↦ by
    rw [show g * gen hij r * g⁻¹ = t * (w * gen hij r * w⁻¹) * t⁻¹ by
      dsimp only [g]
      group,
      show w * gen hij r * w⁻¹ = gen hij.symm (-r) by
        simpa [w] using steinbergWeyl_conj_gen_same hij (1 : Rˣ) r]
    simpa [t] using steinbergTorus_conj_gen_left_right hik hij.symm hjk (-1 : Rˣ) (-r)
  have hg_10 : ∀ r : R, g * gen hij.symm r * g⁻¹ = gen hij r := fun r ↦ by
    rw [show g * gen hij.symm r * g⁻¹ = t * (w * gen hij.symm r * w⁻¹) * t⁻¹ by
      dsimp only [g]
      group,
      show w * gen hij.symm r * w⁻¹ = gen hij (-r) by
        simpa [w] using steinbergWeyl_conj_gen_opp hij (1 : Rˣ) r]
    simpa [t] using steinbergTorus_conj_gen_left_left hik hij hjk.symm (-1 : Rˣ) (-r)
  have hg_torus : g * steinbergTorus hij u * g⁻¹ = (steinbergTorus hij u)⁻¹ := by
    have hw_torus : w * steinbergTorus hij u * w⁻¹ = steinbergTorus hij u⁻¹ := by
      rw [steinbergTorus_def, show w * (steinbergWeyl hij u * steinbergWeyl hij (-1)) * w⁻¹ =
        (w * steinbergWeyl hij u * w⁻¹) * (w * steinbergWeyl hij (-1) * w⁻¹) by group,
        show w * steinbergWeyl hij u * w⁻¹ = steinbergWeyl hij u⁻¹ by
          simpa [w] using steinbergWeyl_conj_steinbergWeyl_same hij (1 : Rˣ) u,
        show w * steinbergWeyl hij (-1 : Rˣ) * w⁻¹ = steinbergWeyl hij (-1 : Rˣ) by
          simpa [w] using steinbergWeyl_conj_steinbergWeyl_same hij (1 : Rˣ) (-1 : Rˣ),
        ← steinbergTorus_def]
    have ht_torus : t * steinbergTorus hij u⁻¹ * t⁻¹ =
        (milnorSym (-1) u⁻¹ : SteinbergGroup R) * steinbergTorus hij u⁻¹ := by
      rw [show t * steinbergTorus hij u⁻¹ * t⁻¹ =
          ⁅t, steinbergTorus hij u⁻¹⁆ * steinbergTorus hij u⁻¹ by
        rw [commutatorElement_def]
        group, commutatorElement_steinbergTorus_eq_milnorSym hik hij hjk.symm (-1 : Rˣ) u⁻¹]
    have hu_inv_eq : steinbergTorus hij u⁻¹ =
        (milnorSym u u⁻¹ : SteinbergGroup R) * (steinbergTorus hij u)⁻¹ := by
      have hm := steinbergTorus_mul_mul_inv_eq_milnorSym hij u u⁻¹
      rw [mul_inv_cancel, steinbergTorus_one, inv_one, mul_one] at hm
      rw [show steinbergTorus hij u⁻¹ =
          (steinbergTorus hij u)⁻¹ * (steinbergTorus hij u * steinbergTorus hij u⁻¹) by group,
        hm, Subgroup.mem_center_iff.mp (k2_val_mem_center (milnorSym u u⁻¹))
          (steinbergTorus hij u)⁻¹]
    have hprod_one : milnorSym (-1 : Rˣ) u⁻¹ * milnorSym u u⁻¹ = 1 := by
      rw [← milnorSym_mul_left, show (-1 : Rˣ) * u = -u from Units.ext (by simp),
        milnorSym_inv_right, milnorSym_swap, inv_inv, milnorSym_neg_self_commRing]
    have hprod_val :
        (milnorSym (-1 : Rˣ) u⁻¹ : SteinbergGroup R) * (milnorSym u u⁻¹ : SteinbergGroup R) = 1 :=
      congrArg Subtype.val hprod_one
    rw [show g * steinbergTorus hij u * g⁻¹ = t * (w * steinbergTorus hij u * w⁻¹) * t⁻¹ by
      dsimp only [g]
      group, hw_torus, ht_torus, hu_inv_eq, ← mul_assoc, hprod_val, one_mul]
  let zInv : AlgebraicK2 R := (dennisSteinSym a b hab)⁻¹
  have hshift : (zInv : SteinbergGroup R) =
      gen hij (-a * (↑u⁻¹ : R)) * gen hij.symm (-b) * gen hij a *
        gen hij.symm (b * (↑u⁻¹ : R)) * steinbergTorus hij u := by
    have hcent : (steinbergTorus hij u)⁻¹ * (zInv : SteinbergGroup R) * steinbergTorus hij u =
        (zInv : SteinbergGroup R) := by
      simpa only [inv_inv] using k2_conj_eq_self zInv (steinbergTorus hij u)⁻¹
    have hz_def : (zInv : SteinbergGroup R) =
        steinbergTorus hij u * gen hij (-a * (↑u⁻¹ : R)) * gen hij.symm (-b) *
          gen hij a * gen hij.symm (b * (↑u⁻¹ : R)) := by
      change (dennisSteinElemAt hij a b hab)⁻¹ = _
      rw [dennisSteinElemAt, show hab.unit = u from rfl]
      simp only [mul_inv_rev, inv_inv, IndexedSteinbergGroup.gen_inv]
      rw [show -(a * (↑u⁻¹ : R)) = -a * (↑u⁻¹ : R) by ring,
        show -(-b * (↑u⁻¹ : R)) = b * (↑u⁻¹ : R) by ring]
      group
    rw [← hcent, hz_def]
    group
  apply Subtype.ext
  change dennisSteinElemAt hij b a hba = (zInv : SteinbergGroup R)
  rw [← k2_conj_eq_self zInv g, hshift, conj_mul_five, hg_01, hg_10, hg_01, hg_10, hg_torus]
  simp [dennisSteinElemAt, hu_eq]

/-- Compatibility of `dennisSteinSym` with `milnorSym` on a unit second argument: for `v : Rˣ`,
`⟨a, (v : R)⟩ = {1 - a v, v}` in `AlgebraicK2 R`. -/
theorem dennisSteinSym_eq_milnorSym_right {R : Type*} [CommRing R] (a : R) (v : Rˣ)
    (h : IsUnit (1 - a * (v : R))) :
    dennisSteinSym a (v : R) h = milnorSym h.unit v := by
  have hba : IsUnit (1 - (v : R) * a) := mul_comm a (v : R) ▸ h
  have hu_eq : hba.unit = h.unit := Units.ext ((IsUnit.unit_spec hba).trans
    ((mul_comm (v : R) a ▸ rfl : 1 - (v : R) * a = 1 - a * (v : R)).trans
      (IsUnit.unit_spec h).symm))
  rw [dennisSteinSym_swap (v : R) a hba h, dennisSteinSym_eq_milnorSym_left v a hba, hu_eq,
    ← milnorSym_swap]

/-- Left identity normalization `⟨1, b⟩ = 1` in `AlgebraicK2 R` for every `b : R` with
`IsUnit (1 - b)`. -/
theorem dennisSteinSym_one_left {R : Type*} [CommRing R] (b : R) (h : IsUnit (1 - 1 * b)) :
    dennisSteinSym 1 b h = 1 := by
  change dennisSteinSym ((1 : Rˣ) : R) b h = 1
  rw [dennisSteinSym_eq_milnorSym_left, milnorSym_one_left]

/-- **(DS3) Unit-Rescaling Law for Dennis–Stein Symbols**: rescaling `(a, c)` to `(a * v, c * v⁻¹)`
shifts `⟨a, c⟩` by `{1 - a c, v}`. -/
theorem dennisSteinSym_mul_unit_cancel {R : Type*} [CommRing R] (a c : R) (v : Rˣ)
    (h : IsUnit (1 - a * c))
    (hv : IsUnit (1 - (a * (v : R)) * (c * (↑v⁻¹ : R))) :=
      (show a * c = (a * (v : R)) * (c * (↑v⁻¹ : R)) by
        linear_combination -a * c * Units.mul_inv v) ▸ h) :
    dennisSteinSym (a * (v : R)) (c * (↑v⁻¹ : R)) hv * milnorSym h.unit v =
      dennisSteinSym a c h := by
  let hij := Nat.zero_ne_one
  let hik : 0 ≠ 2 := by decide
  let hjk : 1 ≠ 2 := by decide
  let u : Rˣ := h.unit
  have hu_eq : hv.unit = u := Units.ext ((IsUnit.unit_spec hv).trans
    ((by linear_combination -a * c * Units.mul_inv v :
      1 - (a * (v : R)) * (c * (↑v⁻¹ : R)) = 1 - a * c).trans (IsUnit.unit_spec h).symm))
  let g := steinbergTorus hik v
  have hg_torus : g * (steinbergTorus hij u)⁻¹ * g⁻¹ =
      (steinbergTorus hij u)⁻¹ * (milnorSym u v : SteinbergGroup R) := by
    have hconj_u : g * steinbergTorus hij u * g⁻¹ =
        (milnorSym v u : SteinbergGroup R) * steinbergTorus hij u := by
      rw [show g * steinbergTorus hij u * g⁻¹ = ⁅g, steinbergTorus hij u⁆ * steinbergTorus hij u by
        rw [commutatorElement_def]
        group, commutatorElement_steinbergTorus_eq_milnorSym hik hij hjk.symm v u]
    rw [show g * (steinbergTorus hij u)⁻¹ * g⁻¹ = (g * steinbergTorus hij u * g⁻¹)⁻¹ by group,
      hconj_u, mul_inv_rev, ← Subgroup.coe_inv, congrArg Subtype.val (milnorSym_swap u v).symm]
  have hrhs : g * dennisSteinElemAt hij a c h * g⁻¹ =
      dennisSteinElemAt hij (a * (v : R)) (c * (↑v⁻¹ : R)) hv *
        (milnorSym u v : SteinbergGroup R) := by
    rw [dennisSteinElemAt, dennisSteinElemAt, conj_mul_five,
      steinbergTorus_conj_gen_left_right hik hij.symm hjk v,
      steinbergTorus_conj_gen_left_left hik hij hjk.symm v,
      steinbergTorus_conj_gen_left_right hik hij.symm hjk v,
      steinbergTorus_conj_gen_left_left hik hij hjk.symm v, hg_torus, hu_eq,
      show (-c * (↑u⁻¹ : R)) * (↑v⁻¹ : R) = -(c * (↑v⁻¹ : R)) * (↑u⁻¹ : R) by ring,
      show (v : R) * -a = -(a * (v : R)) by ring,
      show (v : R) * (a * (↑u⁻¹ : R)) = a * (v : R) * (↑u⁻¹ : R) by ring]
    group
  apply Subtype.ext
  change dennisSteinElemAt hij (a * (v : R)) (c * (↑v⁻¹ : R)) hv *
      (milnorSym u v : SteinbergGroup R) = (dennisSteinSym a c h : SteinbergGroup R)
  rw [← k2_conj_eq_self (dennisSteinSym a c h) g, coe_dennisSteinSym, dennisSteinElem, hrhs]

/-- **(DS2) Left Multiplicativity (Cocycle Law) of Dennis–Stein Symbols**:
`⟨a, c⟩ * ⟨b, c⟩ = ⟨a + b - a * b * c, c⟩` whenever `1 - a * c` and `1 - b * c` are units. -/
theorem dennisSteinSym_mul_left {R : Type*} [CommRing R] (a b c : R)
    (ha : IsUnit (1 - a * c)) (hb : IsUnit (1 - b * c))
    (hab : IsUnit (1 - (a + b - a * b * c) * c) :=
      (by ring : (1 - a * c) * (1 - b * c) = 1 - (a + b - a * b * c) * c) ▸ ha.mul hb) :
    dennisSteinSym a c ha * dennisSteinSym b c hb = dennisSteinSym (a + b - a * b * c) c hab := by
  let hij := Nat.zero_ne_one
  let u : Rˣ := ha.unit
  let v : Rˣ := hb.unit
  have hu : (u : R) = 1 - a * c := IsUnit.unit_spec ha
  have hv : (v : R) = 1 - b * c := IsUnit.unit_spec hb
  let s : R := a + b - a * b * c
  have hs_av : a * (v : R) + b = s := by linear_combination a * hv
  have hs_bu : a + b * (u : R) = s := by linear_combination b * hu
  have huv_unit : hab.unit = u * v := Units.ext (by
    rw [IsUnit.unit_spec hab, Units.val_mul, hu, hv]
    ring)
  have hav_unit : IsUnit (1 - (a * (v : R)) * (c * (↑v⁻¹ : R))) :=
    (show 1 - a * c = 1 - (a * (v : R)) * (c * (↑v⁻¹ : R)) by
      linear_combination a * c * Units.mul_inv v) ▸ ha
  have hav_eq : hav_unit.unit = u := Units.ext (by
    rw [IsUnit.unit_spec hav_unit, hu]
    linear_combination -a * c * Units.mul_inv v)
  let tail : SteinbergGroup R :=
    gen hij.symm (c * (((u * v)⁻¹ : Rˣ) : R)) * steinbergTorus hij (u * v) *
      gen hij (-(s * (((u * v)⁻¹ : Rˣ) : R)))
  have hway1 : gen hij (-s) * gen hij.symm c =
      (dennisSteinSym s c hab : SteinbergGroup R) * tail := by
    have h1 := gen_mul_gen_opp_eq_dennisStein hij s c hab
    rw [huv_unit] at h1
    simpa only [tail, mul_assoc] using h1
  have hpush_torus : gen hij (-(a * (v : R) * (↑u⁻¹ : R))) * steinbergTorus hij v =
      steinbergTorus hij v * gen hij (-(a * (((u * v)⁻¹ : Rˣ) : R))) := by
    have hc' := steinbergTorus_conj_gen_same hij v (-(a * (((u * v)⁻¹ : Rˣ) : R)))
    have hparam : (v : R) * -(a * (((u * v)⁻¹ : Rˣ) : R)) * (v : R) =
        -(a * (v : R) * (↑u⁻¹ : R)) := by
      rw [mul_inv_rev, Units.val_mul]
      linear_combination -a * (v : R) * (↑u⁻¹ : R) * Units.mul_inv v
    exact (mul_inv_eq_iff_eq_mul.mp (hparam ▸ hc')).symm
  have hx01_combine : gen hij (-(a * (((u * v)⁻¹ : Rˣ) : R))) * gen hij (-(b * (↑v⁻¹ : R))) =
      gen hij (-(s * (((u * v)⁻¹ : Rˣ) : R))) := by
    rw [IndexedSteinbergGroup.gen_mul_gen]
    refine congrArg (gen hij) ?_
    rw [← hs_bu, mul_inv_rev, Units.val_mul]
    linear_combination b * (↑v⁻¹ : R) * Units.mul_inv u
  have htorus_combine : steinbergTorus hij u * steinbergTorus hij v =
      (milnorSym u v : SteinbergGroup R) * steinbergTorus hij (u * v) := by
    rw [← steinbergTorus_mul_mul_inv_eq_milnorSym hij u v]
    group
  have hway2 : gen hij (-s) * gen hij.symm c = ((dennisSteinSym b c hb : SteinbergGroup R) *
        (dennisSteinSym (a * (v : R)) (c * (↑v⁻¹ : R)) hav_unit : SteinbergGroup R) *
        (milnorSym u v : SteinbergGroup R)) * tail := by
    have hsplit_s : gen hij (-s) = gen hij (-(a * (v : R))) * gen hij (-b) := by
      rw [IndexedSteinbergGroup.gen_mul_gen, ← neg_add, hs_av]
    have hb_step := gen_mul_gen_opp_eq_dennisStein hij b c hb
    have hav_step := hav_eq ▸ gen_mul_gen_opp_eq_dennisStein hij (a * (v : R))
      (c * (↑v⁻¹ : R)) hav_unit
    have hc_b := Subgroup.mem_center_iff.mp (k2_val_mem_center (dennisSteinSym b c hb))
      (gen hij (-(a * (v : R))))
    have hc_uv := Subgroup.mem_center_iff.mp (k2_val_mem_center (milnorSym u v))
      (gen hij.symm (c * (((u * v)⁻¹ : Rˣ) : R)))
    rw [hsplit_s, mul_assoc, hb_step, show hb.unit = v from rfl]
    rw [show gen hij (-(a * (v : R))) * ((dennisSteinSym b c hb : SteinbergGroup R) *
          gen hij.symm (c * (↑v⁻¹ : R)) * steinbergTorus hij v * gen hij (-(b * (↑v⁻¹ : R)))) =
        (gen hij (-(a * (v : R))) * (dennisSteinSym b c hb : SteinbergGroup R)) *
          gen hij.symm (c * (↑v⁻¹ : R)) * steinbergTorus hij v * gen hij (-(b * (↑v⁻¹ : R)))
          by group,
      hc_b,
      show (dennisSteinSym b c hb : SteinbergGroup R) * gen hij (-(a * (v : R))) *
          gen hij.symm (c * (↑v⁻¹ : R)) * steinbergTorus hij v * gen hij (-(b * (↑v⁻¹ : R))) =
        (dennisSteinSym b c hb : SteinbergGroup R) *
          (gen hij (-(a * (v : R))) * gen hij.symm (c * (↑v⁻¹ : R))) *
          steinbergTorus hij v * gen hij (-(b * (↑v⁻¹ : R)) ) by group,
      hav_step, show c * (↑v⁻¹ : R) * (↑u⁻¹ : R) = c * (((u * v)⁻¹ : Rˣ) : R) by
        rw [mul_inv_rev, Units.val_mul, mul_assoc],
      show (dennisSteinSym b c hb : SteinbergGroup R) *
          ((dennisSteinSym (a * (v : R)) (c * (↑v⁻¹ : R)) hav_unit : SteinbergGroup R) *
            gen hij.symm (c * (((u * v)⁻¹ : Rˣ) : R)) * steinbergTorus hij u *
            gen hij (-(a * (v : R) * (↑u⁻¹ : R)))) *
          steinbergTorus hij v * gen hij (-(b * (↑v⁻¹ : R))) =
        (dennisSteinSym b c hb : SteinbergGroup R) *
          (dennisSteinSym (a * (v : R)) (c * (↑v⁻¹ : R)) hav_unit : SteinbergGroup R) *
          gen hij.symm (c * (((u * v)⁻¹ : Rˣ) : R)) * steinbergTorus hij u *
          (gen hij (-(a * (v : R) * (↑u⁻¹ : R))) * steinbergTorus hij v) *
          gen hij (-(b * (↑v⁻¹ : R))) by group,
      hpush_torus,
      show (dennisSteinSym b c hb : SteinbergGroup R) *
          (dennisSteinSym (a * (v : R)) (c * (↑v⁻¹ : R)) hav_unit : SteinbergGroup R) *
          gen hij.symm (c * (((u * v)⁻¹ : Rˣ) : R)) * steinbergTorus hij u *
          (steinbergTorus hij v * gen hij (-(a * (((u * v)⁻¹ : Rˣ) : R)))) *
          gen hij (-(b * (↑v⁻¹ : R))) =
        (dennisSteinSym b c hb : SteinbergGroup R) *
          (dennisSteinSym (a * (v : R)) (c * (↑v⁻¹ : R)) hav_unit : SteinbergGroup R) *
          gen hij.symm (c * (((u * v)⁻¹ : Rˣ) : R)) *
          (steinbergTorus hij u * steinbergTorus hij v) *
          (gen hij (-(a * (((u * v)⁻¹ : Rˣ) : R))) * gen hij (-(b * (↑v⁻¹ : R)))) by group,
      htorus_combine, hx01_combine,
      show (dennisSteinSym b c hb : SteinbergGroup R) *
          (dennisSteinSym (a * (v : R)) (c * (↑v⁻¹ : R)) hav_unit : SteinbergGroup R) *
          gen hij.symm (c * (((u * v)⁻¹ : Rˣ) : R)) *
          ((milnorSym u v : SteinbergGroup R) * steinbergTorus hij (u * v)) *
          gen hij (-(s * (((u * v)⁻¹ : Rˣ) : R))) =
        (dennisSteinSym b c hb : SteinbergGroup R) *
          (dennisSteinSym (a * (v : R)) (c * (↑v⁻¹ : R)) hav_unit : SteinbergGroup R) *
          (gen hij.symm (c * (((u * v)⁻¹ : Rˣ) : R)) * (milnorSym u v : SteinbergGroup R)) *
          steinbergTorus hij (u * v) * gen hij (-(s * (((u * v)⁻¹ : Rˣ) : R))) by group,
      hc_uv]
    dsimp only [tail]
    group
  have hk2_eq : dennisSteinSym b c hb *
      (dennisSteinSym (a * (v : R)) (c * (↑v⁻¹ : R)) hav_unit * milnorSym u v) =
      dennisSteinSym s c hab :=
    Subtype.ext (by simpa [mul_assoc] using mul_right_cancel (hway2.symm.trans hway1))
  rwa [dennisSteinSym_mul_unit_cancel a c v ha hav_unit, mul_comm (dennisSteinSym b c hb)] at hk2_eq

/-- **(DS2) Right Multiplicativity of Dennis–Stein Symbols**:
`⟨a, b⟩ * ⟨a, c⟩ = ⟨a, b + c - a * b * c⟩` whenever `1 - a * b` and `1 - a * c` are units. -/
theorem dennisSteinSym_mul_right {R : Type*} [CommRing R] (a b c : R)
    (hb : IsUnit (1 - a * b)) (hc : IsUnit (1 - a * c))
    (hbc : IsUnit (1 - a * (b + c - a * b * c)) :=
      (by ring : (1 - a * b) * (1 - a * c) = 1 - a * (b + c - a * b * c)) ▸ hb.mul hc) :
    dennisSteinSym a b hb * dennisSteinSym a c hc = dennisSteinSym a (b + c - a * b * c) hbc := by
  have hb' : IsUnit (1 - b * a) := mul_comm a b ▸ hb
  have hc' : IsUnit (1 - c * a) := mul_comm a c ▸ hc
  have hbc' : IsUnit (1 - (b + c - b * c * a) * a) :=
    (by ring : 1 - a * (b + c - a * b * c) = 1 - (b + c - b * c * a) * a) ▸ hbc
  have hleft := dennisSteinSym_mul_left b c a hb' hc' hbc'
  have harg : b + c - b * c * a = b + c - a * b * c := by ring
  have hbc'' : IsUnit (1 - (b + c - a * b * c) * a) := harg ▸ hbc'
  rw [dennisSteinSym_swap a b hb hb', dennisSteinSym_swap a c hc hc',
    dennisSteinSym_congr harg rfl hbc' hbc'',
    dennisSteinSym_swap a (b + c - a * b * c) hbc hbc'', ← mul_inv] at hleft
  exact inv_injective hleft

/-- Whenever `1 - a * b` is a unit in `R`, `1 - (-a * (1 - a * b)⁻¹) * b = (1 - a * b)⁻¹` is also
a unit in `R`. -/
theorem isUnit_inv_param_left {R : Type*} [CommRing R] (a b : R) (h : IsUnit (1 - a * b)) :
    IsUnit (1 - (-a * (↑h.unit⁻¹ : R)) * b) := by
  have hu_inv : (1 - a * b) * (↑h.unit⁻¹ : R) = 1 := by
    simpa only [IsUnit.unit_spec] using Units.mul_inv h.unit
  exact (show (↑h.unit⁻¹ : R) = 1 - (-a * (↑h.unit⁻¹ : R)) * b by linear_combination hu_inv) ▸
    Units.isUnit h.unit⁻¹

/-- Explicit left inverse formula for Dennis–Stein symbols:
`(⟨a, b⟩)⁻¹ = ⟨-a * (1 - a * b)⁻¹, b⟩`. -/
theorem dennisSteinSym_inv_left {R : Type*} [CommRing R] (a b : R) (h : IsUnit (1 - a * b))
    (hinv : IsUnit (1 - (-a * (↑h.unit⁻¹ : R)) * b) := isUnit_inv_param_left a b h) :
    (dennisSteinSym a b h)⁻¹ = dennisSteinSym (-a * (↑h.unit⁻¹ : R)) b hinv := by
  have hu_inv : (1 - a * b) * (↑h.unit⁻¹ : R) = 1 := by
    simpa only [IsUnit.unit_spec] using Units.mul_inv h.unit
  have hsum : a + (-a * (↑h.unit⁻¹ : R)) - a * (-a * (↑h.unit⁻¹ : R)) * b = 0 := by
    linear_combination -a * hu_inv
  have h0_unit :
      IsUnit (1 - (a + (-a * (↑h.unit⁻¹ : R)) - a * (-a * (↑h.unit⁻¹ : R)) * b) * b) := by
    rw [hsum, zero_mul, sub_zero]
    exact isUnit_one
  have hmul := dennisSteinSym_mul_left a (-a * (↑h.unit⁻¹ : R)) b h hinv h0_unit
  rw [dennisSteinSym_congr hsum rfl h0_unit (by simp), dennisSteinSym_zero_left] at hmul
  exact inv_eq_of_mul_eq_one_right hmul

/-- Explicit right inverse formula for Dennis–Stein symbols:
`(⟨a, b⟩)⁻¹ = ⟨a, -b * (1 - a * b)⁻¹⟩`. -/
theorem dennisSteinSym_inv_right {R : Type*} [CommRing R] (a b : R) (h : IsUnit (1 - a * b))
    (hinv : IsUnit (1 - a * (-b * (↑h.unit⁻¹ : R))) :=
      (by ring : 1 - (-a * (↑h.unit⁻¹ : R)) * b = 1 - a * (-b * (↑h.unit⁻¹ : R))) ▸
        isUnit_inv_param_left a b h) :
    (dennisSteinSym a b h)⁻¹ = dennisSteinSym a (-b * (↑h.unit⁻¹ : R)) hinv := by
  have hba : IsUnit (1 - b * a) := mul_comm a b ▸ h
  have hu_eq : hba.unit = h.unit := Units.ext ((IsUnit.unit_spec hba).trans
    ((mul_comm b a ▸ rfl : 1 - b * a = 1 - a * b).trans (IsUnit.unit_spec h).symm))
  have hinv' : IsUnit (1 - (-b * (↑hba.unit⁻¹ : R)) * a) := by
    rwa [hu_eq, mul_comm _ a]
  have hl := dennisSteinSym_inv_left b a hba hinv'
  have hinv'' : IsUnit (1 - (-b * (↑h.unit⁻¹ : R)) * a) := hu_eq ▸ hinv'
  rw [dennisSteinSym_swap a b h hba, inv_inv,
    dennisSteinSym_congr (by rw [hu_eq]) rfl hinv' hinv'',
    dennisSteinSym_swap a (-b * (↑h.unit⁻¹ : R)) hinv hinv''] at hl
  exact inv_eq_iff_eq_inv.mpr hl

end DennisSteinCalculus

/-! ### 3. Local-Ring Collapse of Dennis–Stein Symbols to Unit Milnor Symbols -/

section LocalRingCollapse

/-- Over a commutative local ring `A`, `1 - a * b` is a unit whenever `b` lies in the maximal
ideal of `A`. -/
theorem isUnit_one_sub_of_mem_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A]
    (a : A) {b : A} (hb : b ∈ IsLocalRing.maximalIdeal A) :
    IsUnit (1 - a * b) := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hmem
  have hab : a * b ∈ IsLocalRing.maximalIdeal A := Ideal.mul_mem_left _ a hb
  have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    have hsum := Ideal.add_mem _ hmem hab
    rwa [sub_add_cancel] at hsum
  exact (Ideal.IsPrime.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- Over a commutative local ring `A`, `1 + a * b` is a unit whenever `b` lies in the maximal
ideal of `A`. -/
theorem isUnit_one_add_of_mem_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A]
    (a : A) {b : A} (hb : b ∈ IsLocalRing.maximalIdeal A) :
    IsUnit (1 + a * b) := by
  have h := isUnit_one_sub_of_mem_maximalIdeal (-a) hb
  rwa [neg_mul, sub_neg_eq_add] at h

/-- **Collapse of Dennis–Stein Symbols to Unit Milnor Symbols over Local Rings**: over every
commutative local ring `A`, every Dennis–Stein symbol `⟨a, b⟩` equals a single unit Milnor symbol
`{u, v}` for suitable `u, v : Aˣ`. -/
theorem exists_milnorSym_eq_dennisSteinSym_of_isLocalRing {A : Type*} [CommRing A] [IsLocalRing A]
    (a b : A) (h : IsUnit (1 - a * b)) :
    ∃ u v : Aˣ, milnorSym u v = dennisSteinSym a b h := by
  by_cases ha : IsUnit a
  · exact ⟨ha.unit, h.unit, (dennisSteinSym_eq_milnorSym_left ha.unit b h).symm⟩
  · by_cases hb : IsUnit b
    · exact ⟨h.unit, hb.unit, (dennisSteinSym_eq_milnorSym_right a hb.unit h).symm⟩
    · have ha_max : a ∈ IsLocalRing.maximalIdeal A := by
        by_contra hnot
        exact ha (IsLocalRing.notMem_maximalIdeal.mp hnot)
      have hb_max : b ∈ IsLocalRing.maximalIdeal A := by
        by_contra hnot
        exact hb (IsLocalRing.notMem_maximalIdeal.mp hnot)
      have h1b : IsUnit (1 - 1 * b) := isUnit_one_sub_of_mem_maximalIdeal 1 hb_max
      have ha1 : IsUnit (a - 1) := by
        have h1a : IsUnit (1 - 1 * a) := isUnit_one_sub_of_mem_maximalIdeal 1 ha_max
        have heq : a - 1 = -(1 - 1 * a) := by ring
        exact heq ▸ h1a.neg
      let y : Aˣ := ha1.unit * h1b.unit⁻¹
      have hy_mul : (y : A) * (1 - b) = a - 1 := by
        have h1b_val : (h1b.unit : A) = 1 - b := (IsUnit.unit_spec h1b).trans (by ring)
        calc
          (y : A) * (1 - b) = (a - 1) * ((↑h1b.unit⁻¹ : A) * (1 - b)) := by
            dsimp [y]
            ring
          _ = a - 1 := by
            rw [← h1b_val, Units.inv_mul, mul_one]
      have hy_unit : IsUnit (1 - (y : A) * b) := by
        have hprod : (1 - b) * (1 - (y : A) * b) = 1 - a * b := by
          calc
            (1 - b) * (1 - (y : A) * b) = 1 - b - ((y : A) * (1 - b)) * b := by ring
            _ = 1 - a * b := by
              rw [hy_mul]
              ring
        exact isUnit_of_mul_isUnit_right (hprod.symm ▸ h)
      have hcomb : 1 + (y : A) - 1 * (y : A) * b = a := by
        calc
          1 + (y : A) - 1 * (y : A) * b = 1 + (y : A) * (1 - b) := by ring
          _ = a := by
            rw [hy_mul]
            ring
      have hds2 := dennisSteinSym_mul_left 1 (y : A) b h1b hy_unit (hcomb.symm ▸ h)
      rw [dennisSteinSym_one_left b h1b, one_mul,
        dennisSteinSym_eq_milnorSym_left y b hy_unit] at hds2
      exact ⟨y, hy_unit.unit, hds2.trans (dennisSteinSym_congr hcomb rfl _ h)⟩

end LocalRingCollapse

/-! ### 4. Concrete `0`-Axiom Arithmetic Witnesses and Sharpness over `ℤ` and `ℤ[1/5]` -/

section ArithmeticWitnesses

/-- Unit witness `IsUnit (1 - (-1) * (-2))` over `ℤ`. -/
theorem isUnit_int_neg_one_neg_two : IsUnit ((1 : ℤ) - (-1) * (-2)) := by
  have heq : (1 : ℤ) - (-1) * (-2) = -1 := by norm_num
  exact heq.symm ▸ (-1 : ℤˣ).isUnit

/-- Over `ℤ`, the Dennis–Stein symbol `⟨-1, -2⟩` (`1 - (-1) * (-2) = -1 ∈ ℤˣ`) coincides with
`milnorSym (-1) (-1)`. -/
theorem dennisSteinSym_int_neg_one_neg_two :
    dennisSteinSym (-1 : ℤ) (-2 : ℤ) isUnit_int_neg_one_neg_two =
      milnorSym (-1 : ℤˣ) (-1 : ℤˣ) := by
  have hu : isUnit_int_neg_one_neg_two.unit = (-1 : ℤˣ) := Units.ext <| by
    rw [IsUnit.unit_spec]
    norm_num
  change dennisSteinSym ((-1 : ℤˣ) : ℤ) (-2 : ℤ) isUnit_int_neg_one_neg_two =
    milnorSym (-1 : ℤˣ) (-1 : ℤˣ)
  rw [dennisSteinSym_eq_milnorSym_left, hu]

/-- Nontriviality of Dennis–Stein symbols over `ℤ`: `⟨-1, -2⟩ ≠ 1` in `AlgebraicK2 ℤ`. -/
theorem dennisSteinSym_int_neg_one_neg_two_ne_one :
    dennisSteinSym (-1 : ℤ) (-2 : ℤ) isUnit_int_neg_one_neg_two ≠ 1 := by
  rw [dennisSteinSym_int_neg_one_neg_two]
  intro h1
  have hmap := congrArg (AlgebraicK2.map (Int.castRingHom ℚ)) h1
  rw [map_one, milnorSym_map] at hmap
  have hneg1 : Units.map (Int.castRingHom ℚ).toMonoidHom (-1 : ℤˣ) = (-1 : ℚˣ) :=
    Units.ext (by simp)
  rw [hneg1] at hmap
  exact milnorSym_neg_one_rat_ne_one hmap

private lemma isSteinbergSymbol_padicTameSymbol (p : ℕ) [Fact p.Prime] :
    IsSteinbergSymbol (padicTameSymbol p) where
  map_mul_left := padicTameSymbol_mul_left p
  map_mul_right := padicTameSymbol_mul_right p
  steinberg := padicTameSymbol_one_sub p

private lemma int_dvd_five_pow_eq {a : ℤ} {n : ℕ} (hdvd : a ∣ (5 : ℤ) ^ n) :
    ∃ k : ℕ, a = (5 : ℤ) ^ k ∨ a = -((5 : ℤ) ^ k) := by
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    exact absurd (zero_dvd_iff.mp hdvd) (pow_ne_zero n (by norm_num))
  have hnat : a.natAbs ∣ 5 ^ n := by
    have hcast : ((a.natAbs : ℤ) ∣ ((5 ^ n : ℕ) : ℤ)) := by
      simpa [Int.natAbs_dvd] using hdvd
    exact Int.ofNat_dvd.mp hcast
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hnat
  refine ⟨k, ?_⟩
  rcases Int.natAbs_eq a with hpos | hneg
  · left
    rw [hpos, hk]
    push_cast
    rfl
  · right
    rw [hneg, hk]
    push_cast
    rfl

private lemma away_five_unit_decomp (u : (Localization.Away (5 : ℤ))ˣ) : ∃ (e m : ℤ),
      (-1 : (Localization.Away (5 : ℤ))ˣ) ^ e * (IsLocalization.Away.algebraMap_isUnit (5 : ℤ)
            (S := Localization.Away (5 : ℤ))).unit ^ m = u := by
  let R5 := Localization.Away (5 : ℤ)
  let u5 : R5ˣ := (IsLocalization.Away.algebraMap_isUnit (5 : ℤ) (S := R5)).unit
  have hu5_val : (u5 : R5) = algebraMap ℤ R5 5 :=
    IsUnit.unit_spec (IsLocalization.Away.algebraMap_isUnit (5 : ℤ) (S := R5))
  obtain ⟨⟨a, ⟨_, r, rfl⟩⟩, ha_sec⟩ := IsLocalization.surj (Submonoid.powers (5 : ℤ)) (u : R5)
  obtain ⟨⟨b, ⟨_, s, rfl⟩⟩, hb_sec⟩ := IsLocalization.surj (Submonoid.powers (5 : ℤ)) (↑u⁻¹ : R5)
  dsimp only at ha_sec hb_sec
  have hprod_R5 : algebraMap ℤ R5 (a * b) = algebraMap ℤ R5 ((5 : ℤ) ^ (r + s)) := by
    rw [map_mul, ← ha_sec, ← hb_sec, pow_add, map_mul]
    linear_combination (algebraMap ℤ R5 (5 ^ r) * algebraMap ℤ R5 (5 ^ s)) * Units.mul_inv u
  obtain ⟨⟨_, t, rfl⟩, hab_eq⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers (5 : ℤ)) R5).mp hprod_R5
  dsimp only at hab_eq
  obtain ⟨k, hk_pos | hk_neg⟩ := int_dvd_five_pow_eq (a := a) (n := t + (r + s))
    ⟨b * (5 : ℤ) ^ t, by
      rw [pow_add, ← hab_eq]
      ring⟩
  · refine ⟨0, (k : ℤ) - (r : ℤ), mul_right_cancel (b := u5 ^ (r : ℕ)) ?_⟩
    rw [zpow_zero, one_mul, ← zpow_natCast u5 r, ← zpow_add, sub_add_cancel, zpow_natCast,
      zpow_natCast]
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu5_val, ← map_pow,
      ← map_pow, ← hk_pos, ha_sec]
  · refine ⟨1, (k : ℤ) - (r : ℤ), mul_right_cancel (b := u5 ^ (r : ℕ)) ?_⟩
    rw [zpow_one, mul_assoc, ← zpow_natCast u5 r, ← zpow_add, sub_add_cancel, zpow_natCast,
      zpow_natCast]
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, hu5_val, neg_one_mul, ← map_pow, ← map_pow, ← map_neg, ← hk_neg,
      ha_sec]

/-- **Sharpness of Local-Ring Generation over `ℤ[1/5]`**: over the non-local localization
`R = Localization.Away (5 : ℤ)`, `2` and `-2` are non-units with `1 - 2 * (-2) = 5 ∈ Rˣ`, every
element in the subgroup generated by unit Milnor symbols has exponent dividing `2`, whereas the
Dennis–Stein symbol `⟨2, -2⟩ ∈ AlgebraicK2 R` has square `≠ 1` and therefore does **not** belong to
the subgroup generated by unit Milnor symbols. -/
theorem dennisSteinSym_away_five_not_mem_closure_milnorSym :
    let R5 := Localization.Away (5 : ℤ)
    have h5 : IsUnit ((1 : R5) - (2 : R5) * (-2 : R5)) := by
      have heq : (1 : R5) - (2 : R5) * (-2 : R5) = algebraMap ℤ R5 5 := by
        rw [map_ofNat]
        norm_num
      rw [heq]
      exact IsLocalization.Away.algebraMap_isUnit (5 : ℤ)
    ¬ IsUnit (2 : R5) ∧ ¬ IsUnit (-2 : R5) ∧
      (∀ z ∈ Subgroup.closure {w : AlgebraicK2 R5 | ∃ u v : R5ˣ, milnorSym u v = w}, z ^ 2 = 1) ∧
      dennisSteinSym (2 : R5) (-2 : R5) h5 ^ 2 ≠ 1 ∧
      dennisSteinSym (2 : R5) (-2 : R5) h5 ∉
        Subgroup.closure {w : AlgebraicK2 R5 | ∃ u v : R5ˣ, milnorSym u v = w} := by
  intro R5 h5
  have h5_zmod2 : IsUnit (algebraMap ℤ (ZMod 2) 5) := by
    have h1 : algebraMap ℤ (ZMod 2) 5 = 1 := by decide
    rw [h1]
    exact isUnit_one
  let toZMod2 : R5 →+* ZMod 2 := IsLocalization.Away.lift (5 : ℤ) h5_zmod2
  have hnot2 : ¬ IsUnit (2 : R5) := by
    intro hu2
    have hmap2 : IsUnit (toZMod2 (2 : R5)) := hu2.map toZMod2
    rw [map_ofNat] at hmap2
    have hzero : (2 : ZMod 2) = 0 := by decide
    rw [hzero] at hmap2
    exact not_isUnit_zero hmap2
  have hnot_neg2 : ¬ IsUnit (-2 : R5) := fun hun2 ↦ hnot2 (by simpa using hun2.neg)
  have hpow2_all : ∀ z ∈ Subgroup.closure {w : AlgebraicK2 R5 | ∃ u v : R5ˣ, milnorSym u v = w},
        z ^ 2 = 1 := by
    let H2 : Subgroup (AlgebraicK2 R5) :=
      { carrier := {z | z ^ 2 = 1}
        one_mem' := one_pow 2
        mul_mem' := fun {x y} hx hy ↦ by
          change (x * y) ^ 2 = 1
          rw [mul_pow, hx, hy, one_mul]
        inv_mem' := fun {x} hx ↦ by
          change x⁻¹ ^ 2 = 1
          rw [inv_pow, hx, inv_one] }
    have hle : Subgroup.closure {w : AlgebraicK2 R5 | ∃ u v : R5ˣ, milnorSym u v = w} ≤ H2 := by
      rw [Subgroup.closure_le]
      rintro _ ⟨u, v, rfl⟩
      let u5 : R5ˣ := (IsLocalization.Away.algebraMap_isUnit (5 : ℤ) (S := R5)).unit
      obtain ⟨e₁, m₁, rfl⟩ := away_five_unit_decomp u
      obtain ⟨e₂, m₂, rfl⟩ := away_five_unit_decomp v
      change milnorSym ((-1 : R5ˣ) ^ e₁ * u5 ^ m₁) ((-1 : R5ˣ) ^ e₂ * u5 ^ m₂) ^ 2 = 1
      rw [milnorSym_mul_left, milnorSym_mul_right, milnorSym_mul_right,
        milnorSym_zpow_left_commRing, milnorSym_zpow_left_commRing,
        milnorSym_zpow_left_commRing, milnorSym_zpow_left_commRing,
        milnorSym_zpow_right_commRing, milnorSym_zpow_right_commRing,
        milnorSym_zpow_right_commRing, milnorSym_zpow_right_commRing]
      have hsq_nn : milnorSym (-1 : R5ˣ) (-1 : R5ˣ) ^ 2 = 1 := milnorSym_self_pow_two (-1)
      have hsq_n5 : milnorSym (-1 : R5ˣ) u5 ^ 2 = 1 := by
        rw [sq, ← milnorSym_mul_left, show (-1 : R5ˣ) * (-1 : R5ˣ) = 1 from Units.ext (by simp),
          milnorSym_one_left]
      have hsq_5n : milnorSym u5 (-1 : R5ˣ) ^ 2 = 1 := by
        rw [sq, ← milnorSym_mul_right, show (-1 : R5ˣ) * (-1 : R5ˣ) = 1 from Units.ext (by simp),
          milnorSym_one_right]
      have hsq_55 : milnorSym u5 u5 ^ 2 = 1 := milnorSym_self_pow_two u5
      have hzpow_sq : ∀ {w : AlgebraicK2 R5}, w ^ 2 = 1 → ∀ a b : ℤ, ((w ^ b) ^ a) ^ 2 = 1 := by
        intro w hw a b
        rw [← zpow_natCast _ 2, ← zpow_mul, ← zpow_mul,
          show b * (a * (2 : ℕ)) = (2 : ℕ) * (b * a) by ring,
          zpow_mul, zpow_natCast, hw, one_zpow]
      rw [mul_pow, mul_pow, mul_pow, hzpow_sq hsq_nn e₁ e₂, hzpow_sq hsq_n5 e₁ m₂,
        hzpow_sq hsq_5n m₁ e₂, hzpow_sq hsq_55 m₁ m₂]
      simp
    exact fun z hz ↦ hle hz
  have hds_sq_ne : dennisSteinSym (2 : R5) (-2 : R5) h5 ^ 2 ≠ 1 := by
    let hFact5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h5_rat : IsUnit (algebraMap ℤ ℚ 5) := (Units.mk0 (5 : ℚ) (by norm_num)).isUnit
    let toRat : R5 →+* ℚ := IsLocalization.Away.lift (5 : ℤ) h5_rat
    let tame5 : AlgebraicK2 ℚ →* (ZMod 5)ˣ :=
      k2SymbolLift (@isSteinbergSymbol_padicTameSymbol 5 hFact5)
    let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let u5_q : ℚˣ := Units.mk0 (5 : ℚ) (by norm_num)
    have hmap_ds :
        AlgebraicK2.map toRat (dennisSteinSym (2 : R5) (-2 : R5) h5) = milnorSym u2 u5_q := by
      rw [dennisSteinSym_map]
      have h2_eq : toRat (2 : R5) = (u2 : ℚ) := map_ofNat toRat 2
      have hn2_eq : toRat (-2 : R5) = (-2 : ℚ) := by rw [map_neg, map_ofNat]
      have hunit_q : IsUnit ((1 : ℚ) - (u2 : ℚ) * (-2 : ℚ)) := by
        have heq : (1 : ℚ) - (u2 : ℚ) * (-2 : ℚ) = 5 := by norm_num [u2]
        rw [heq]
        exact u5_q.isUnit
      have hcong := dennisSteinSym_congr h2_eq hn2_eq (by
          have hf : toRat (1 - (2 : R5) * (-2 : R5)) = 1 - toRat 2 * toRat (-2) := by simp
          exact hf ▸ h5.map toRat)
        hunit_q
      rw [hcong, dennisSteinSym_eq_milnorSym_left u2 (-2 : ℚ) hunit_q]
      refine congrArg (milnorSym u2) (Units.ext ?_)
      rw [IsUnit.unit_spec hunit_q]
      norm_num [u2, u5_q]
    intro hsq1
    have htame_sq :
        tame5 (AlgebraicK2.map toRat (dennisSteinSym (2 : R5) (-2 : R5) h5)) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, hsq1, map_one, map_one]
    rw [hmap_ds, k2SymbolLift_milnorSym] at htame_sq
    have hval := congrArg (fun x : (ZMod 5)ˣ ↦ (x : ZMod 5)) htame_sq
    rw [Units.val_pow_eq_pow_val, Units.val_one, coe_padicTameSymbol_five_two_five] at hval
    exact absurd hval (by decide)
  refine ⟨hnot2, hnot_neg2, hpow2_all, hds_sq_ne, fun hmem ↦ hds_sq_ne (hpow2_all _ hmem)⟩

/-- Over the non-local localization `Localization.Away (5 : ℤ)` (`ℤ[1/5]`), unit Milnor symbols do
not generate `PaperLib.Algebra.KTheory.AlgebraicK2 (Localization.Away (5 : ℤ))`. -/
theorem closure_range_milnorSym_away_five_ne_top : Subgroup.closure
        {w : AlgebraicK2 (Localization.Away (5 : ℤ)) |
          ∃ u v : (Localization.Away (5 : ℤ))ˣ, milnorSym u v = w} ≠
      ⊤ := by
  obtain ⟨_, _, _, _, hnot_mem⟩ := dennisSteinSym_away_five_not_mem_closure_milnorSym
  intro htop
  rw [htop] at hnot_mem
  exact hnot_mem (Subgroup.mem_top _)

end ArithmeticWitnesses

/-! ### 5. Rank-`2` Hecke Ping-Pong on `lowerIndexSubgroup 2 ℤ` -/
private def leftStab {G : Type*} [Group G] (T : Set G) : Subgroup G where
  carrier := {h | ∀ y ∈ T, h * y ∈ T ∧ h⁻¹ * y ∈ T}
  one_mem' y hy := ⟨by simpa using hy, by simpa using hy⟩
  mul_mem' {a b} ha hb y hy := ⟨mul_assoc a b y ▸ (ha _ (hb y hy).1).1, by
    rw [mul_inv_rev, mul_assoc]
    exact (hb _ (ha y hy).2).2⟩
  inv_mem' {a} ha y hy := ⟨(ha y hy).2, by simpa using (ha y hy).1⟩

private lemma mem_leftStab_of_pow_eq_one {G : Type*} [Group G] {T : Set G} {a : G} {n : ℕ}
    (ha : a ^ (n + 1) = 1) (hmul : ∀ y ∈ T, a * y ∈ T) : a ∈ leftStab T := by
  have hpow : ∀ k : ℕ, ∀ y ∈ T, a ^ k * y ∈ T := fun k ↦ by
    induction k with
    | zero => exact fun y hy ↦ by simpa using hy
    | succ k ih => exact fun y hy ↦ pow_succ' a k ▸ mul_assoc a (a ^ k) y ▸ hmul _ (ih y hy)
  exact fun y hy ↦ ⟨hmul y hy, inv_eq_of_mul_eq_one_right (pow_succ' a n ▸ ha) ▸ hpow n y hy⟩

private lemma gen_int_eq_zpow {i j : ℕ} (hij : i ≠ j) (r : ℤ) : gen hij r = (gen hij 1) ^ r := by
  let φ : Multiplicative ℤ →* SteinbergGroup ℤ :=
    { toFun := fun a ↦ gen hij (Multiplicative.toAdd a)
      map_one' := IndexedSteinbergGroup.gen_zero hij
      map_mul' := fun a b ↦ (IndexedSteinbergGroup.gen_mul_gen hij _ _).symm }
  change φ (Multiplicative.ofAdd r) = (φ (Multiplicative.ofAdd 1)) ^ r
  rw [← φ.map_zpow]
  exact congrArg φ (Multiplicative.toAdd.injective (by simp))

section RankTwoHeckePingPong
private def x01Int : SteinbergGroup ℤ := gen Nat.zero_ne_one 1

private def y10Int : SteinbergGroup ℤ := gen Nat.zero_ne_one.symm (-1)

private def w01Int : SteinbergGroup ℤ := steinbergWeyl Nat.zero_ne_one (1 : ℤˣ)

private def t01Int : SteinbergGroup ℤ := x01Int * y10Int

private lemma w01Int_eq_xyx : w01Int = x01Int * y10Int * x01Int := by
  simp [w01Int, steinbergWeyl_def, x01Int, y10Int]

private lemma w01Int_eq_yxy : w01Int = y10Int * x01Int * y10Int := by
  have hopp := steinbergWeyl_eq_opp Nat.zero_ne_one (1 : ℤˣ)
  simp only [inv_one, steinbergWeyl_def, Units.val_neg, Units.val_one, inv_neg, neg_neg] at hopp
  exact w01Int_eq_xyx.trans hopp

private lemma t01Int_pow_three : t01Int ^ 3 = w01Int ^ 2 := by
  calc
    t01Int ^ 3 = (x01Int * y10Int * x01Int) * (y10Int * x01Int * y10Int) := by
      dsimp only [t01Int]
      rw [pow_succ, pow_succ, pow_one]
      group
    _ = w01Int ^ 2 := by rw [← w01Int_eq_xyx, ← w01Int_eq_yxy, sq]

private lemma w01Int_pow_four_and_eight :
    w01Int ^ 4 = (milnorSym (-1 : ℤˣ) (-1 : ℤˣ)).1 ∧ w01Int ^ 8 = 1 := by
  have htor : steinbergTorus Nat.zero_ne_one (-1 : ℤˣ) = (w01Int ^ 2)⁻¹ := by
    dsimp only [w01Int]
    rw [steinbergTorus_def, ← steinbergWeyl_inv Nat.zero_ne_one (1 : ℤˣ), sq, mul_inv_rev]
  have hmil : (milnorSym (-1 : ℤˣ) (-1 : ℤˣ)).1 = (w01Int ^ 4)⁻¹ := by
    rw [coe_milnorSym, show (-1 : ℤˣ) * (-1 : ℤˣ) = 1 from Units.ext rfl, steinbergTorus_one,
      inv_one, mul_one, htor]
    group
  have hsq : ((milnorSym (-1 : ℤˣ) (-1 : ℤˣ)).1) ^ 2 = 1 := by
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using
      congrArg Subtype.val (milnorSym_self_pow_two (-1 : ℤˣ))
  have h8 : w01Int ^ 8 = 1 := inv_eq_one.mp
    ((by group : (w01Int ^ 8)⁻¹ = ((w01Int ^ 4)⁻¹) ^ 2).trans (hmil ▸ hsq))
  exact ⟨(eq_inv_of_mul_eq_one_left ((by group : w01Int ^ 4 * w01Int ^ 4 = w01Int ^ 8).trans
    h8)).trans hmil.symm, h8⟩

private def heckeStep {G : Type*} [Group G] (t : G) (c : Fin 2) : G := if c = 0 then t else t ^ 2

private def heckeWord {G : Type*} [Group G] (w t : G) (o : Option (Fin 2)) (l : List (Fin 2))
    (bR : Bool) : G :=
  o.elim 1 (heckeStep t) * (l.map fun c ↦ w * heckeStep t c).prod * (if bR then w else 1)

private lemma map_heckeWord {G₁ G₂ : Type*} [Group G₁] [Group G₂] (f : G₁ →* G₂) (w t : G₁)
    (o : Option (Fin 2)) (l : List (Fin 2)) (bR : Bool) :
    f (heckeWord w t o l bR) = heckeWord (f w) (f t) o l bR := by
  have hs : ∀ c, f (heckeStep t c) = heckeStep (f t) c := fun c ↦ by
    fin_cases c
    · rfl
    · simp [heckeStep, map_pow]
  have ho : f (o.elim 1 (heckeStep t)) = o.elim 1 (heckeStep (f t)) := by
    cases o
    · exact f.map_one
    · exact hs _
  have hb : f (if bR then w else 1) = if bR then f w else 1 := by
    cases bR
    · exact f.map_one
    · rfl
  dsimp only [heckeWord]
  rw [map_mul, map_mul, ho, hb, map_list_prod, List.map_map,
    show List.map (f ∘ fun c ↦ w * heckeStep t c) l =
      List.map (fun c ↦ f w * heckeStep (f t) c) l from
      List.map_congr_left fun c _ ↦ by simp [hs c]]

private def heckeSetInt : Set (SteinbergGroup ℤ) :=
  {g | ∃ (n : ℕ) (o : Option (Fin 2)) (l : List (Fin 2)) (bR : Bool),
    (w01Int ^ 2) ^ n * heckeWord w01Int t01Int o l bR = g}

private lemma mul_w01Int_mem_heckeSet {g : SteinbergGroup ℤ} (hg : g ∈ heckeSetInt) :
    w01Int * g ∈ heckeSetInt := by
  obtain ⟨n, o, l, bR, rfl⟩ := hg
  have hc : w01Int * (w01Int ^ 2) ^ n = (w01Int ^ 2) ^ n * w01Int :=
    (((Commute.refl w01Int).pow_left 2).symm.pow_right n).eq
  rw [← mul_assoc, hc, mul_assoc]
  cases o with
  | some c =>
    refine ⟨n, none, c :: l, bR, ?_⟩
    simp only [heckeWord, Option.elim_none, Option.elim_some, List.map_cons, List.prod_cons,
      one_mul]
    group
  | none =>
    cases l with
    | nil =>
      cases bR with
      | false => exact ⟨n, none, [], true, by simp [heckeWord]⟩
      | true =>
        refine ⟨n + 1, none, [], false, ?_⟩
        simp only [heckeWord, Option.elim_none, List.map_nil, List.prod_nil, mul_one, one_mul,
          Bool.false_eq_true, ↓reduceIte, pow_succ]
        group
    | cons c l' =>
      refine ⟨n + 1, some c, l', bR, ?_⟩
      simp only [heckeWord, Option.elim_none, Option.elim_some, List.map_cons, List.prod_cons,
        one_mul, pow_succ]
      group

private lemma mul_t01Int_mem_heckeSet {g : SteinbergGroup ℤ} (hg : g ∈ heckeSetInt) :
    t01Int * g ∈ heckeSetInt := by
  obtain ⟨n, o, l, bR, rfl⟩ := hg
  have hc : t01Int * (w01Int ^ 2) ^ n = (w01Int ^ 2) ^ n * t01Int :=
    ((t01Int_pow_three ▸ (Commute.refl t01Int).pow_left 3).symm.pow_right n).eq
  rw [← mul_assoc, hc, mul_assoc]
  cases o with
  | none =>
    refine ⟨n, some 0, l, bR, ?_⟩
    simp only [heckeWord, Option.elim_none, Option.elim_some, heckeStep, ↓reduceIte, one_mul]
    group
  | some c =>
    fin_cases c
    · refine ⟨n, some 1, l, bR, ?_⟩
      rw [Fin.zero_eta]
      simp only [heckeWord, Option.elim_some, heckeStep, one_ne_zero, ↓reduceIte, sq]
      group
    · refine ⟨n + 1, none, l, bR, ?_⟩
      rw [Fin.mk_one]
      simp only [heckeWord, Option.elim_none, Option.elim_some, heckeStep, one_ne_zero, ↓reduceIte,
        one_mul, pow_succ _ n]
      rw [← t01Int_pow_three]
      group

private lemma lowerIndexSubgroup_two_le_heckeSet :
    (SteinbergGroup.lowerIndexSubgroup 2 ℤ : Set (SteinbergGroup ℤ)) ⊆ heckeSetInt := by
  let S := leftStab heckeSetInt
  have hw_S : w01Int ∈ S := mem_leftStab_of_pow_eq_one w01Int_pow_four_and_eight.2
    fun _ ↦ mul_w01Int_mem_heckeSet
  have ht12 : t01Int ^ 12 = 1 := ((by group : t01Int ^ 12 = (t01Int ^ 3) ^ 4).trans
    (by rw [t01Int_pow_three])).trans
    ((by group : (w01Int ^ 2) ^ 4 = w01Int ^ 8).trans w01Int_pow_four_and_eight.2)
  have ht_S : t01Int ∈ S := mem_leftStab_of_pow_eq_one ht12 fun _ ↦ mul_t01Int_mem_heckeSet
  have hx_S : x01Int ∈ S := (show x01Int = t01Int⁻¹ * w01Int by
      dsimp only [t01Int]
      rw [w01Int_eq_xyx]
      group) ▸ Subgroup.mul_mem S (Subgroup.inv_mem S ht_S) hw_S
  have hy_S : y10Int ∈ S := (show y10Int = w01Int⁻¹ * t01Int ^ 2 by
      dsimp only [t01Int]
      rw [w01Int_eq_xyx, sq]
      group) ▸ Subgroup.mul_mem S (Subgroup.inv_mem S hw_S) (Subgroup.pow_mem S ht_S 2)
  have hle : SteinbergGroup.lowerIndexSubgroup 2 ℤ ≤ S := by
    rw [SteinbergGroup.lowerIndexSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨p, q, hpq, r, rfl⟩
    fin_cases p
    · fin_cases q
      · exact False.elim (hpq rfl)
      · exact gen_int_eq_zpow _ r ▸ Subgroup.zpow_mem S hx_S r
    · fin_cases q
      · exact (show gen (Fin.val_injective.ne hpq) r = y10Int ^ (-r) by
          dsimp only [y10Int]
          rw [gen_int_eq_zpow _ r, gen_int_eq_zpow _ (-1), ← zpow_mul, neg_one_mul,
            neg_neg]) ▸ Subgroup.zpow_mem S hy_S (-r)
      · exact False.elim (hpq rfl)
  exact fun g hg ↦ by simpa only [mul_one] using (hle hg 1 ⟨0, none, [], false,
    by simp [heckeWord]⟩).1

private def glTwoW : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  weylGL (by decide : (0 : Fin 2) ≠ 1) (1 : ℤˣ)

private def glTwoT : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  transvectionUnit (by decide : (0 : Fin 2) ≠ 1) 1 *
    transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (-1)

private lemma mulVec_glTwoW (v : Fin 2 → ℤ) :
    (glTwoW : Matrix (Fin 2) (Fin 2) ℤ).mulVec v = ![v 1, -v 0] := by
  ext i
  fin_cases i
  · simp [glTwoW, Matrix.mulVec, dotProduct, coe_weylGL_apply]
  · simp [glTwoW, Matrix.mulVec, dotProduct, coe_weylGL_apply]

private lemma mulVec_glTwoT (v : Fin 2 → ℤ) :
    (glTwoT : Matrix (Fin 2) (Fin 2) ℤ).mulVec v = ![v 1, v 1 - v 0] := by
  ext i
  fin_cases i
  · simp [glTwoT, Units.val_mul, coe_transvectionUnit_eq_one_add_single, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  · simp [glTwoT, Units.val_mul, coe_transvectionUnit_eq_one_add_single, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    ring

private lemma one_le_sq_of_ne_zero {z : ℤ} (hz : z ≠ 0) : 1 ≤ z * z := by
  rcases lt_or_gt_of_ne hz with h | h
  · nlinarith
  · nlinarith

private lemma mulVec_glTwoStep_cone (c : Fin 2) (v : Fin 2 → ℤ) {N : ℤ}
    (hN : 1 ≤ N) (hv : v 0 * v 1 ≤ -N) :
    N + 1 ≤ (((heckeStep glTwoT c : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ).mulVec v) 0 *
      (((heckeStep glTwoT c : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ).mulVec v) 1 := by
  have ha2 := one_le_sq_of_ne_zero (z := v 0) fun h ↦ by linarith [mul_eq_zero_of_left h (v 1)]
  have hb2 := one_le_sq_of_ne_zero (z := v 1) fun h ↦ by linarith [mul_eq_zero_of_right (v 0) h]
  fin_cases c
  · simp only [heckeStep, Fin.zero_eta, ↓reduceIte, mulVec_glTwoT, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith
  · simp only [heckeStep, Fin.mk_one, one_ne_zero, ↓reduceIte, sq, Units.val_mul,
      ← Matrix.mulVec_mulVec, mulVec_glTwoT, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith

private lemma mulVec_wtList_cone :
    ∀ (l : List (Fin 2)) (v : Fin 2 → ℤ) {N : ℤ}, 1 ≤ N → v 0 * v 1 ≤ -N →
      ((((l.map fun c ↦ glTwoW * heckeStep glTwoT c).prod :
          Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).mulVec v) 0 *
        ((((l.map fun c ↦ glTwoW * heckeStep glTwoT c).prod :
          Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).mulVec v) 1 ≤
        -(N + l.length)
  | [], v, _, _, hv => by simpa using hv
  | c :: l', v, N, hN, hv => by
    simp only [List.map_cons, List.prod_cons, Units.val_mul, ← Matrix.mulVec_mulVec,
      List.length_cons]
    have hstep := mulVec_glTwoStep_cone c _ (by omega : 1 ≤ N + l'.length)
      (mulVec_wtList_cone l' v hN hv)
    rw [mulVec_glTwoW]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    linarith

/-- **Rank-`2` Hecke Ping-Pong Kernel Theorem**: every element of `lowerIndexSubgroup 2 ℤ` mapping
to `1` in `StableGeneralLinearGroup ℤ` is either `1` or `(milnorSym (-1) (-1)).1`. -/
theorem ker_inf_lowerIndexSubgroup_two_int {g : SteinbergGroup ℤ}
    (hg : g ∈ SteinbergGroup.lowerIndexSubgroup 2 ℤ)
    (hker : SteinbergGroup.toStableGL ℤ g = 1) :
    g = 1 ∨ g = (milnorSym (-1 : ℤˣ) (-1 : ℤˣ)).1 := by
  obtain ⟨n, o, l, bR, rfl⟩ := lowerIndexSubgroup_two_le_heckeSet hg
  have hw_gl : SteinbergGroup.toStableGL ℤ w01Int = StableGeneralLinearGroup.of ℤ 2 glTwoW :=
    toStableGL_steinbergWeyl_of_lt (M := 2) (by omega) (by omega) Nat.zero_ne_one 1
  have ht_gl : SteinbergGroup.toStableGL ℤ t01Int = StableGeneralLinearGroup.of ℤ 2 glTwoT := by
    dsimp only [t01Int, x01Int, y10Int]
    rw [map_mul, SteinbergGroup.toStableGL_gen_of_lt (M := 2) (by omega) (by omega) Nat.zero_ne_one,
      SteinbergGroup.toStableGL_gen_of_lt (M := 2) (by omega) (by omega) Nat.zero_ne_one.symm,
      ← map_mul]
    rfl
  have hgl_eq : (glTwoW ^ 2) ^ n * heckeWord glTwoW glTwoT o l bR = 1 :=
    StableGeneralLinearGroup.of_injective 2 (by
      rw [map_one, map_mul, map_pow, map_pow, ← hw_gl,
        map_heckeWord (StableGeneralLinearGroup.of ℤ 2), ← hw_gl, ← ht_gl,
        ← map_heckeWord (SteinbergGroup.toStableGL ℤ), ← map_pow, ← map_pow, ← map_mul, hker])
  have hw2_mat : ((glTwoW ^ 2 : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      -1 := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [sq, Units.val_mul, glTwoW, Matrix.mul_apply, Fin.sum_univ_two, coe_weylGL_apply]
      · simp [sq, Units.val_mul, glTwoW, Matrix.mul_apply, Fin.sum_univ_two, coe_weylGL_apply]
    · fin_cases j
      · simp [sq, Units.val_mul, glTwoW, Matrix.mul_apply, Fin.sum_univ_two, coe_weylGL_apply]
      · simp [sq, Units.val_mul, glTwoW, Matrix.mul_apply, Fin.sum_univ_two, coe_weylGL_apply]
  have hneg_pow : ∀ m : ℕ, ((-1 : Matrix (Fin 2) (Fin 2) ℤ) ^ m) = ((-1 : ℤ) ^ m) • 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => simp only [pow_succ, ih, smul_mul_assoc, one_mul, mul_smul, neg_one_smul]
  have hmat_alt : ((heckeWord glTwoW glTwoT o l bR : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = ((-1 : ℤ) ^ n) • 1 := by
    have hmul := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) ℤ ↦
      ((-1 : Matrix (Fin 2) (Fin 2) ℤ) ^ n) * (M : Matrix (Fin 2) (Fin 2) ℤ)) hgl_eq
    simp only [Units.val_mul, Units.val_one, mul_one, Units.val_pow_eq_pow_val, hw2_mat,
      ← mul_assoc, ← pow_add, ← two_mul] at hmul
    rwa [show ((-1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (2 * n)) = 1 by
      rw [pow_mul]
      simp, one_mul, hneg_pow n] at hmul
  let vInit : Fin 2 → ℤ := if bR then ![1, 1] else ![1, -1]
  have hvR : ((if bR then glTwoW else 1 : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ).mulVec vInit = ![1, -1] := by
    cases bR
    · simp [vInit]
    · simp [vInit, mulVec_glTwoW]
  have hvL_cone := mulVec_wtList_cone l ![1, -1] le_rfl (by norm_num)
  have hempty : o = none ∧ l = [] ∧ bR = false := by
    have heval := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ A.mulVec vInit) hmat_alt
    dsimp only [heckeWord] at heval
    rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvR,
      Matrix.smul_mulVec, Matrix.one_mulVec] at heval
    have hrhs_prod : (((-1 : ℤ) ^ n • vInit) 0) * (((-1 : ℤ) ^ n • vInit) 1) =
        vInit 0 * vInit 1 := by
      have hsq1 : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      linear_combination (vInit 0 * vInit 1) * hsq1
    cases o with
    | some c =>
      exfalso
      have hpos := mulVec_glTwoStep_cone c _ (by omega : 1 ≤ 1 + (l.length : ℤ)) hvL_cone
      rw [Option.elim_some] at heval
      rw [heval, hrhs_prod] at hpos
      cases bR
      · simp [vInit] at hpos
        omega
      · simp [vInit] at hpos
        omega
    | none =>
      rw [Option.elim_none, Units.val_one, Matrix.one_mulVec] at heval
      rw [heval, hrhs_prod] at hvL_cone
      cases bR with
      | true =>
        simp [vInit] at hvL_cone
        omega
      | false =>
        simp only [vInit, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hvL_cone
        exact ⟨rfl, List.eq_nil_of_length_eq_zero (by omega), rfl⟩
  rcases hempty with ⟨rfl, rfl, rfl⟩
  rw [show heckeWord w01Int t01Int (none : Option (Fin 2)) ([] : List (Fin 2)) false = 1 by
    simp [heckeWord], mul_one]
  simp only [heckeWord, Option.elim_none, List.map_nil, List.prod_nil, mul_one,
    Bool.false_eq_true, ↓reduceIte, Units.val_one] at hmat_alt
  have h00 : (1 : ℤ) = (-1 : ℤ) ^ n := by simpa using congr_fun (congr_fun hmat_alt 0) 0
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (w01Int ^ 2) ^ (m + m) = (w01Int ^ 4) ^ m by group, w01Int_pow_four_and_eight.1]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · refine Or.inl ?_
      rw [← two_mul, pow_mul, ← Subgroup.coe_pow, milnorSym_self_pow_two, Subgroup.coe_one, one_pow]
    · refine Or.inr ?_
      rw [pow_add, pow_one, pow_mul, ← Subgroup.coe_pow, milnorSym_self_pow_two, Subgroup.coe_one,
        one_pow, one_mul]
  · rw [pow_add, pow_one, pow_mul] at h00
    norm_num at h00

end RankTwoHeckePingPong

end PaperLib.Algebra.KTheory.DedekindSymbols

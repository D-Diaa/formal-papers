module

public import PaperLib.Computability.Circuit.Barrington
public import PaperLib.Computability.Circuit.ThresholdCircuit
public import Mathlib.GroupTheory.Perm.Fin

import PaperLib.Computability.Circuit.CarrySaveFormula
import Mathlib.Data.Nat.Bitwise
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Barrington's Theorem over $S_5$ and $\mathrm{NC}^1$-to-$S_5$-Product Reduction

This module instantiates Barrington's width-$5$ theorem (`BooleanCircuit.GroupProgram`,
`BooleanCircuit.GroupProgram.ComputesWith`, `BooleanCircuit.barrington_formula_of_commutator_bound`)
over the alternating group $A_5 \le S_5$ (`Computability.barrington_formula_to_permBP`), defines
the $8$-bit $S_5$ iterated product language (`Computability.s5IterProdLang`) via
`BooleanCircuit.blockWordProd`, and proves the uniform $\mathrm{TC}^0$ reduction showing that if
`s5IterProdLang` lies in $\mathrm{TC}^0$, then $\mathrm{TC}^0 = \mathrm{NC}^1$ under standard Lean
axioms.

## Main declarations

- Explicit $S_5$ algebra: `Computability.s5Cycle`, `s5Cycle_ne_one`, `s5CommA`, `s5CommB`,
  `s5CommConjA`, `s5CommConjB`, `s5CommConjAInv`, `s5CommConjBInv`, `s5InvConj`, and conjugacy /
  commutator laws (`s5CommA_mul_s5CommB_comm`, `s5InvConj_conj`).
- Barrington's theorem over $S_5$: `Computability.barrington_formula_to_permBP`.
- $8$-bit encoding & reduction: `Computability.s5ToBits`, `bitsToS5`, `bitsToS5_s5ToBits`,
  `s5IterProdLang`, `s5IterProdLang_eq_true_iff_blockWordProd`, `s5IterProdLang_eq_true_iff`,
  `barrington_inNC1_implies_tc0_of_s5IterProdInTC0`, `tc0EqNC1_of_s5IterProd_inTC0`,
  `not_inTC0_s5IterProd_of_tc0NeNC1`.
- Concrete examples: `Computability.barrington_and2_witness`, `barrington_xor2_witness`.
-/

namespace Computability

open BooleanCircuit
open scoped commutatorElement

/-! ### Explicit $S_5$ Commutator and Conjugacy Identities -/

private def vec5 (a b c d e : Fin 5) : Fin 5 → Fin 5 := fun i ↦
  match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

private lemma forall_fin5 {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) : ∀ i : Fin 5, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4

private def perm5 (f g : Fin 5 → Fin 5) (hl : ∀ i, g (f i) = i) (hr : ∀ i, f (g i) = i) :
    Equiv.Perm (Fin 5) := ⟨f, g, hl, hr⟩

/-- Canonical $5$-cycle `(0 1 2 3 4)` in $S_5$. -/
public def s5Cycle : Equiv.Perm (Fin 5) := perm5 (vec5 1 2 3 4 0) (vec5 4 0 1 2 3)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

/-- `s5Cycle` is non-identity in $S_5$. -/
public lemma s5Cycle_ne_one : s5Cycle ≠ 1 := fun h ↦
  absurd (congrArg (fun p : Equiv.Perm (Fin 5) ↦ p 0) h) (by change (1 : Fin 5) ≠ 0; decide)

/-- First commutator witness $5$-cycle in $S_5$ (`0 ↦ 2 ↦ 1 ↦ 4 ↦ 3 ↦ 0`). -/
public def s5CommA : Equiv.Perm (Fin 5) := perm5 (vec5 2 4 1 0 3) (vec5 3 2 0 4 1)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

/-- Second commutator witness $5$-cycle in $S_5$ (`0 ↦ 1 ↦ 4 ↦ 2 ↦ 3 ↦ 0`). -/
public def s5CommB : Equiv.Perm (Fin 5) := perm5 (vec5 1 4 3 0 2) (vec5 3 0 4 2 1)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

/-- Conjugator in $S_5$ sending `s5Cycle` to `s5CommA`. -/
public def s5CommConjA : Equiv.Perm (Fin 5) := perm5 (vec5 0 2 1 4 3) (vec5 0 2 1 4 3)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

/-- Conjugator in $S_5$ sending `s5Cycle` to `s5CommB`. -/
public def s5CommConjB : Equiv.Perm (Fin 5) := perm5 (vec5 0 1 4 2 3) (vec5 0 1 3 4 2)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

/-- Conjugator in $S_5$ sending `s5Cycle` to `s5CommA⁻¹`. -/
public def s5CommConjAInv : Equiv.Perm (Fin 5) := perm5 (vec5 0 3 4 1 2) (vec5 0 3 4 1 2)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

/-- Conjugator in $S_5$ sending `s5Cycle` to `s5CommB⁻¹`. -/
public def s5CommConjBInv : Equiv.Perm (Fin 5) := perm5 (vec5 0 3 2 4 1) (vec5 0 4 2 1 3)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

/-- Conjugator in $S_5$ sending `s5Cycle⁻¹` to `s5Cycle`. -/
public def s5InvConj : Equiv.Perm (Fin 5) := perm5 (vec5 0 4 3 2 1) (vec5 0 4 3 2 1)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

/-- Explicit commutator identity `s5CommA * s5CommB * s5CommA⁻¹ * s5CommB⁻¹ = s5Cycle`. -/
public lemma s5CommA_mul_s5CommB_comm : s5CommA * s5CommB * s5CommA⁻¹ * s5CommB⁻¹ = s5Cycle :=
  Equiv.ext (forall_fin5 rfl rfl rfl rfl rfl)

/-- Conjugating `s5Cycle` by `s5CommConjA` yields `s5CommA`. -/
public lemma s5CommConjA_conj : s5CommConjA * s5Cycle * s5CommConjA⁻¹ = s5CommA :=
  Equiv.ext (forall_fin5 rfl rfl rfl rfl rfl)

/-- Conjugating `s5Cycle` by `s5CommConjB` yields `s5CommB`. -/
public lemma s5CommConjB_conj : s5CommConjB * s5Cycle * s5CommConjB⁻¹ = s5CommB :=
  Equiv.ext (forall_fin5 rfl rfl rfl rfl rfl)

/-- Conjugating `s5Cycle` by `s5CommConjAInv` yields `s5CommA⁻¹`. -/
public lemma s5CommConjAInv_conj : s5CommConjAInv * s5Cycle * s5CommConjAInv⁻¹ = s5CommA⁻¹ :=
  Equiv.ext (forall_fin5 rfl rfl rfl rfl rfl)

/-- Conjugating `s5Cycle` by `s5CommConjBInv` yields `s5CommB⁻¹`. -/
public lemma s5CommConjBInv_conj : s5CommConjBInv * s5Cycle * s5CommConjBInv⁻¹ = s5CommB⁻¹ :=
  Equiv.ext (forall_fin5 rfl rfl rfl rfl rfl)

/-- Conjugating `s5Cycle⁻¹` by `s5InvConj` yields `s5Cycle`. -/
public lemma s5InvConj_conj : s5InvConj * s5Cycle⁻¹ * s5InvConj⁻¹ = s5Cycle :=
  Equiv.ext (forall_fin5 rfl rfl rfl rfl rfl)

/-! ### 8-Bit $S_5$ Encoding and Iterated Product Language -/

private def s5ToNat (g : Equiv.Perm (Fin 5)) : ℕ :=
  let (a, g4) := Equiv.Perm.decomposeFin g; let (b, g3) := Equiv.Perm.decomposeFin g4
  let (c, g2) := Equiv.Perm.decomposeFin g3; let (d, _) := Equiv.Perm.decomposeFin g2
  a.val + 5 * (b.val + 4 * (c.val + 3 * d.val))

private lemma s5ToNat_lt (g : Equiv.Perm (Fin 5)) : s5ToNat g < 120 := by
  dsimp only [s5ToNat]
  set p4 := Equiv.Perm.decomposeFin g; set p3 := Equiv.Perm.decomposeFin p4.2
  set p2 := Equiv.Perm.decomposeFin p3.2; set p1 := Equiv.Perm.decomposeFin p2.2
  have := p4.1.isLt; have := p3.1.isLt; have := p2.1.isLt; have := p1.1.isLt; omega

private def bitsToNat : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, b => (b 0).toNat + 2 * bitsToNat (fun i : Fin k ↦ b i.succ)

private lemma bitsToNat_testBit :
    ∀ (k m : ℕ), m < 2 ^ k → bitsToNat (fun i : Fin k ↦ m.testBit i.val) = m
  | 0, m, hm => by simp [bitsToNat]; omega
  | k + 1, m, hm => by
    have ih := bitsToNat_testBit k (m / 2) (by rw [pow_succ'] at hm; omega)
    have hsucc : (fun i : Fin k ↦ m.testBit i.succ.val) =
        (fun i : Fin k ↦ (m / 2).testBit i.val) := funext fun i ↦ by
      rw [Fin.val_succ, Nat.testBit_succ]
    simp only [bitsToNat, Fin.val_zero, Nat.testBit_zero, hsucc, ih]
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;> simp [hm2] <;> omega

private def natToS5 (n : ℕ) : Equiv.Perm (Fin 5) :=
  let a : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by decide)⟩
  let b : Fin 4 := ⟨(n / 5) % 4, Nat.mod_lt _ (by decide)⟩
  let c : Fin 3 := ⟨((n / 5) / 4) % 3, Nat.mod_lt _ (by decide)⟩
  let d : Fin 2 := ⟨(((n / 5) / 4) / 3) % 2, Nat.mod_lt _ (by decide)⟩
  Equiv.Perm.decomposeFin.symm (a, Equiv.Perm.decomposeFin.symm (b,
    Equiv.Perm.decomposeFin.symm (c, Equiv.Perm.decomposeFin.symm (d, 1))))

private lemma natToS5_s5ToNat (g : Equiv.Perm (Fin 5)) : natToS5 (s5ToNat g) = g := by
  dsimp only [s5ToNat, natToS5]
  set p4 := Equiv.Perm.decomposeFin g; set p3 := Equiv.Perm.decomposeFin p4.2
  set p2 := Equiv.Perm.decomposeFin p3.2; set p1 := Equiv.Perm.decomposeFin p2.2
  have := p4.1.isLt; have := p3.1.isLt; have := p2.1.isLt; have := p1.1.isLt
  set n := p4.1.val + 5 * (p3.1.val + 4 * (p2.1.val + 3 * p1.1.val))
  have ha : (⟨n % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = p4.1 := Fin.ext (by dsimp [n]; omega)
  have hb : (⟨(n / 5) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = p3.1 :=
    Fin.ext (by dsimp [n]; omega)
  have hc : (⟨((n / 5) / 4) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = p2.1 :=
    Fin.ext (by dsimp [n]; omega)
  have hd : (⟨(((n / 5) / 4) / 3) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = p1.1 :=
    Fin.ext (by dsimp [n]; omega)
  change Equiv.Perm.decomposeFin.symm (⟨n % 5, _⟩, Equiv.Perm.decomposeFin.symm
    (⟨(n / 5) % 4, _⟩, Equiv.Perm.decomposeFin.symm (⟨((n / 5) / 4) % 3, _⟩,
      Equiv.Perm.decomposeFin.symm (⟨(((n / 5) / 4) / 3) % 2, _⟩, 1)))) = g
  rw [ha, hb, hc, hd, Subsingleton.elim (1 : Equiv.Perm (Fin 1)) p1.2]
  have h1 : Equiv.Perm.decomposeFin.symm (p1.1, p1.2) = p2.2 :=
    Equiv.Perm.decomposeFin.symm_apply_apply p2.2
  have h2 : Equiv.Perm.decomposeFin.symm (p2.1, p2.2) = p3.2 :=
    Equiv.Perm.decomposeFin.symm_apply_apply p3.2
  have h3 : Equiv.Perm.decomposeFin.symm (p3.1, p3.2) = p4.2 :=
    Equiv.Perm.decomposeFin.symm_apply_apply p4.2
  rw [h1, h2, h3]; exact Equiv.Perm.decomposeFin.symm_apply_apply g

/-- Explicit $8$-bit binary encoding of a permutation in $S_5$. -/
def s5ToBits (g : Equiv.Perm (Fin 5)) : Fin 8 → Bool := fun i ↦ (s5ToNat g).testBit i.val

/-- Decodes an $8$-bit word into a permutation in $S_5$. -/
def bitsToS5 (b : Fin 8 → Bool) : Equiv.Perm (Fin 5) := natToS5 (bitsToNat b)

/-- `bitsToS5` is a left inverse to `s5ToBits` on every permutation in $S_5$. -/
@[simp, grind =] lemma bitsToS5_s5ToBits (g : Equiv.Perm (Fin 5)) :
    bitsToS5 (s5ToBits g) = g := by
  have hlt : s5ToNat g < 2 ^ 8 := lt_trans (s5ToNat_lt g) (by decide)
  have heq : s5ToBits g = fun i : Fin 8 ↦ (s5ToNat g).testBit i.val := rfl
  rw [bitsToS5, heq, bitsToNat_testBit 8 (s5ToNat g) hlt, natToS5_s5ToNat]

private lemma prod_eq_s5Cycle_iff (g : Equiv.Perm (Fin 5)) :
    (List.finRange 5).all (fun i ↦ g i == s5Cycle i) = true ↔ g = s5Cycle := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  exact Equiv.ext_iff.symm

/-- The $S_5$ iterated multiplication decision language: splits `x : Fin n → Bool` into `n / 8`
contiguous $8$-bit blocks decoded via `bitsToS5` and accepts iff `BooleanCircuit.blockWordProd`
equals `s5Cycle`. -/
def s5IterProdLang (n : ℕ) (x : Fin n → Bool) : Bool :=
  (List.finRange 5).all fun i ↦ blockWordProd bitsToS5 n x i == s5Cycle i

/-- Equivalence unfolding `s5IterProdLang` directly into `BooleanCircuit.blockWordProd`. -/
lemma s5IterProdLang_eq_true_iff_blockWordProd (n : ℕ) (x : Fin n → Bool) :
    s5IterProdLang n x = true ↔ blockWordProd bitsToS5 n x = s5Cycle :=
  prod_eq_s5Cycle_iff _

/-- Bridges `BooleanCircuit.blockWordProd bitsToS5` to `List.ofFn` over `n / 8` blocks. -/
lemma blockWordProd_bitsToS5_eq_listOfFn (n : ℕ) (x : Fin n → Bool) :
    blockWordProd bitsToS5 n x =
      (List.ofFn fun k : Fin (n / 8) ↦
        bitsToS5 (fun j : Fin 8 ↦ x ⟨8 * k.val + j.val, by omega⟩)).prod := by
  rw [blockWordProd_def, List.ofFn_eq_map]
  refine congrArg List.prod (List.map_congr_left fun k _ ↦ congrArg bitsToS5 (funext fun j ↦ ?_))
  congr 1; ext; dsimp; omega

/-- Equivalence unfolding `s5IterProdLang` into equality of the `List.ofFn` $S_5$ iterated product
with `s5Cycle`. -/
@[simp, grind =] lemma s5IterProdLang_eq_true_iff (n : ℕ) (x : Fin n → Bool) :
    s5IterProdLang n x = true ↔
      (List.ofFn fun k : Fin (n / 8) ↦
        bitsToS5 (fun j : Fin 8 ↦ x ⟨8 * k.val + j.val, by omega⟩)).prod = s5Cycle := by
  rw [s5IterProdLang_eq_true_iff_blockWordProd, blockWordProd_bitsToS5_eq_listOfFn]

/-! ### Barrington's Theorem over $S_5$ via `BooleanCircuit.GroupProgram` -/

private def s5Cycle3 : Equiv.Perm (Fin 5) := perm5 (vec5 1 2 0 3 4) (vec5 2 0 1 3 4)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

private def s5DoubleTrans : Equiv.Perm (Fin 5) := perm5 (vec5 1 0 3 2 4) (vec5 1 0 3 2 4)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

private def s5Swap01 : Equiv.Perm (Fin 5) := perm5 (vec5 1 0 2 3 4) (vec5 1 0 2 3 4)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

private def s5C3A : Equiv.Perm (Fin 5) := perm5 (vec5 0 2 1 4 3) (vec5 0 2 1 4 3)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

private def s5C3B : Equiv.Perm (Fin 5) := perm5 (vec5 1 0 2 4 3) (vec5 1 0 2 4 3)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

private def s5DtA : Equiv.Perm (Fin 5) := perm5 (vec5 0 2 3 1 4) (vec5 0 3 1 2 4)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

private def s5DtB : Equiv.Perm (Fin 5) := perm5 (vec5 2 0 1 3 4) (vec5 1 2 0 3 4)
  (forall_fin5 rfl rfl rfl rfl rfl) (forall_fin5 rfl rfl rfl rfl rfl)

private lemma commutator_mem_a5 (u v : Equiv.Perm (Fin 5)) :
    ⁅u, v⁆ ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup, commutatorElement_def, map_mul, map_mul, map_mul,
    map_inv, map_inv]
  have hu : Equiv.Perm.sign u = 1 ∨ Equiv.Perm.sign u = -1 := Int.units_eq_one_or _
  have hv : Equiv.Perm.sign v = 1 ∨ Equiv.Perm.sign v = -1 := Int.units_eq_one_or _
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [hu, hv]

private lemma s5Swap01_eq_swap : s5Swap01 = Equiv.swap 0 1 :=
  Equiv.ext (forall_fin5 rfl rfl rfl rfl rfl)

private lemma s5Swap01_mul_not_mem_a5 (g : Equiv.Perm (Fin 5))
    (hg : g ∈ alternatingGroup (Fin 5)) : s5Swap01 * g ∉ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup] at hg ⊢
  rw [map_mul, hg, mul_one, s5Swap01_eq_swap, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1)]
  decide

private abbrev Tup5 := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5

private def tup5Fn (t : Tup5) : Fin 5 → Fin 5 := vec5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

private def s5Conjs : List (Tup5 × Tup5) := [
  ((0, 1, 2, 3, 4), (0, 1, 2, 3, 4)), ((2, 3, 4, 0, 1), (3, 4, 0, 1, 2)),
  ((2, 4, 3, 0, 1), (3, 4, 0, 2, 1)), ((1, 2, 3, 4, 0), (4, 0, 1, 2, 3)),
  ((1, 2, 3, 0, 4), (3, 0, 1, 2, 4)), ((1, 2, 4, 0, 3), (3, 0, 1, 4, 2)),
  ((1, 3, 2, 0, 4), (3, 0, 2, 1, 4)), ((1, 3, 4, 0, 2), (3, 0, 4, 1, 2)),
  ((1, 3, 2, 4, 0), (4, 0, 2, 1, 3)), ((1, 4, 2, 0, 3), (3, 0, 2, 4, 1)),
  ((1, 4, 3, 0, 2), (3, 0, 4, 2, 1)), ((1, 4, 2, 3, 0), (4, 0, 2, 3, 1)),
  ((0, 1, 3, 4, 2), (0, 1, 4, 2, 3)), ((0, 1, 2, 4, 3), (0, 1, 2, 4, 3)),
  ((0, 1, 3, 2, 4), (0, 1, 3, 2, 4)), ((0, 1, 4, 3, 2), (0, 1, 4, 3, 2)),
  ((0, 1, 4, 2, 3), (0, 1, 3, 4, 2)), ((0, 2, 1, 3, 4), (0, 2, 1, 3, 4)),
  ((0, 2, 3, 4, 1), (0, 4, 1, 2, 3)), ((0, 2, 4, 3, 1), (0, 4, 1, 3, 2)),
  ((0, 2, 3, 1, 4), (0, 3, 1, 2, 4)), ((0, 2, 4, 1, 3), (0, 3, 1, 4, 2)),
  ((0, 2, 1, 4, 3), (0, 2, 1, 4, 3)), ((0, 3, 4, 2, 1), (0, 4, 3, 1, 2)),
  ((0, 3, 1, 2, 4), (0, 2, 3, 1, 4)), ((0, 3, 2, 4, 1), (0, 4, 2, 1, 3)),
  ((0, 3, 2, 1, 4), (0, 3, 2, 1, 4)), ((0, 3, 4, 1, 2), (0, 3, 4, 1, 2)),
  ((0, 3, 1, 4, 2), (0, 2, 4, 1, 3)), ((0, 4, 3, 2, 1), (0, 4, 3, 2, 1)),
  ((0, 4, 1, 2, 3), (0, 2, 3, 4, 1)), ((0, 4, 2, 3, 1), (0, 4, 2, 3, 1)),
  ((0, 4, 2, 1, 3), (0, 3, 2, 4, 1)), ((0, 4, 3, 1, 2), (0, 3, 4, 2, 1)),
  ((0, 4, 1, 3, 2), (0, 2, 4, 3, 1))
]

private def a5Table : List (Tup5 × ℕ × Fin 4) := [
  ((0, 1, 2, 3, 4), 0, 0), ((0, 1, 3, 4, 2), 1, 1),
  ((0, 1, 4, 2, 3), 2, 1), ((0, 2, 1, 4, 3), 3, 2),
  ((0, 2, 3, 1, 4), 4, 1), ((0, 2, 4, 3, 1), 5, 1),
  ((0, 3, 1, 2, 4), 6, 1), ((0, 3, 2, 4, 1), 7, 1),
  ((0, 3, 4, 1, 2), 8, 2), ((0, 4, 1, 3, 2), 9, 1),
  ((0, 4, 2, 1, 3), 10, 1), ((0, 4, 3, 2, 1), 11, 2),
  ((1, 0, 2, 4, 3), 12, 2), ((1, 0, 3, 2, 4), 0, 2),
  ((1, 0, 4, 3, 2), 13, 2), ((1, 2, 0, 3, 4), 0, 1),
  ((1, 2, 3, 4, 0), 0, 3), ((1, 2, 4, 0, 3), 13, 3),
  ((1, 3, 0, 4, 2), 12, 3), ((1, 3, 2, 0, 4), 14, 1),
  ((1, 3, 4, 2, 0), 14, 3), ((1, 4, 0, 2, 3), 15, 3),
  ((1, 4, 2, 3, 0), 16, 1), ((1, 4, 3, 0, 2), 16, 3),
  ((2, 0, 1, 3, 4), 17, 1), ((2, 0, 3, 4, 1), 18, 3),
  ((2, 0, 4, 1, 3), 19, 3), ((2, 1, 0, 4, 3), 18, 2),
  ((2, 1, 3, 0, 4), 20, 1), ((2, 1, 4, 3, 0), 21, 1),
  ((2, 3, 0, 1, 4), 17, 2), ((2, 3, 1, 4, 0), 17, 3),
  ((2, 3, 4, 0, 1), 21, 3), ((2, 4, 0, 3, 1), 22, 2),
  ((2, 4, 1, 0, 3), 22, 3), ((2, 4, 3, 1, 0), 20, 3),
  ((3, 0, 1, 4, 2), 23, 3), ((3, 0, 2, 1, 4), 24, 1),
  ((3, 0, 4, 2, 1), 25, 3), ((3, 1, 0, 2, 4), 26, 1),
  ((3, 1, 2, 4, 0), 27, 1), ((3, 1, 4, 0, 2), 25, 2),
  ((3, 2, 0, 4, 1), 27, 3), ((3, 2, 1, 0, 4), 24, 2),
  ((3, 2, 4, 1, 0), 24, 3), ((3, 4, 0, 1, 2), 28, 3),
  ((3, 4, 1, 2, 0), 26, 3), ((3, 4, 2, 0, 1), 28, 2),
  ((4, 0, 1, 2, 3), 29, 3), ((4, 0, 2, 3, 1), 30, 1),
  ((4, 0, 3, 1, 2), 31, 3), ((4, 1, 0, 3, 2), 32, 1),
  ((4, 1, 2, 0, 3), 33, 1), ((4, 1, 3, 2, 0), 31, 2),
  ((4, 2, 0, 1, 3), 33, 3), ((4, 2, 1, 3, 0), 30, 2),
  ((4, 2, 3, 0, 1), 30, 3), ((4, 3, 0, 2, 1), 34, 3),
  ((4, 3, 1, 0, 2), 32, 3), ((4, 3, 2, 1, 0), 34, 2)
]

private def repTuple : Fin 4 → Tup5
  | 0 => (0, 1, 2, 3, 4) | 1 => (1, 2, 0, 3, 4) | 2 => (1, 0, 3, 2, 4) | 3 => (1, 2, 3, 4, 0)

private def swap01Tup (t : Tup5) : Tup5 :=
  let sw (x : Fin 5) : Fin 5 := if x = 0 then 1 else if x = 1 then 0 else x
  (sw t.1, sw t.2.1, sw t.2.2.1, sw t.2.2.2.1, sw t.2.2.2.2)

private def allPermTuples : List Tup5 :=
  (List.finRange 5).flatMap fun a ↦
    ((List.finRange 5).filter (· != a)).flatMap fun b ↦
      ((List.finRange 5).filter (fun x ↦ x != a && x != b)).flatMap fun c ↦
        ((List.finRange 5).filter (fun x ↦ x != a && x != b && x != c)).flatMap fun d ↦
          ((List.finRange 5).filter (fun x ↦ x != a && x != b && x != c && x != d)).map fun e ↦
            (a, b, c, d, e)

private def conjCheck : Bool :=
  s5Conjs.all fun (p, pi) ↦
    (List.finRange 5).all fun i ↦ tup5Fn pi (tup5Fn p i) == i && tup5Fn p (tup5Fn pi i) == i

private def a5TableCheck : Bool :=
  a5Table.all fun (g, pidx, ridx) ↦
    match s5Conjs[pidx]? with
    | none => false
    | some (p, pi) =>
      (List.finRange 5).all fun i ↦
        tup5Fn g i == tup5Fn p (tup5Fn (repTuple ridx) (tup5Fn pi i))

private def allTuplesCovered : Bool :=
  allPermTuples.all fun t ↦
    (a5Table.any fun e ↦ e.1 == t) || (a5Table.any fun e ↦ swap01Tup e.1 == t)

private lemma conjCheck_true : conjCheck = true := by decide

private lemma a5TableCheck_true : a5TableCheck = true := by decide

private lemma allTuplesCovered_true : allTuplesCovered = true := by decide

private lemma perm_mem_allPermTuples (h : Equiv.Perm (Fin 5)) :
    (h 0, h 1, h 2, h 3, h 4) ∈ allPermTuples := by
  have hi := h.injective
  simp only [allPermTuples, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange,
    Bool.and_eq_true, bne_iff_ne, true_and]
  exact ⟨h 0, h 1, ⟨hi.ne (by decide), h 2, ⟨⟨hi.ne (by decide), hi.ne (by decide)⟩, h 3,
    ⟨⟨⟨hi.ne (by decide), hi.ne (by decide)⟩, hi.ne (by decide)⟩, h 4,
      ⟨⟨⟨hi.ne (by decide), hi.ne (by decide)⟩, hi.ne (by decide)⟩, hi.ne (by decide)⟩, rfl⟩⟩⟩⟩

private def repPerm : Fin 4 → Equiv.Perm (Fin 5)
  | 0 => 1 | 1 => s5Cycle3 | 2 => s5DoubleTrans | 3 => s5Cycle

private lemma repPerm_eval (r : Fin 4) (i : Fin 5) : repPerm r i = tup5Fn (repTuple r) i := by
  fin_cases r <;> fin_cases i <;> rfl

private lemma repPerm_comm (r : Fin 4) : ∃ a b : Equiv.Perm (Fin 5),
    a ∈ alternatingGroup (Fin 5) ∧ b ∈ alternatingGroup (Fin 5) ∧ repPerm r = ⁅a, b⁆ := by
  fin_cases r
  · exact ⟨1, 1, (alternatingGroup (Fin 5)).one_mem, (alternatingGroup (Fin 5)).one_mem,
    by simp [repPerm]⟩
  · refine ⟨s5C3A, s5C3B, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup]; decide
    · rw [Equiv.Perm.mem_alternatingGroup]; decide
    · rw [commutatorElement_def]; exact Equiv.ext (forall_fin5 rfl rfl rfl rfl rfl)
  · refine ⟨s5DtA, s5DtB, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup]; decide
    · rw [Equiv.Perm.mem_alternatingGroup]; decide
    · rw [commutatorElement_def]; exact Equiv.ext (forall_fin5 rfl rfl rfl rfl rfl)
  · refine ⟨s5CommA, s5CommB, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup]; decide
    · rw [Equiv.Perm.mem_alternatingGroup]; decide
    · rw [commutatorElement_def, s5CommA_mul_s5CommB_comm]; rfl

private lemma entry_is_commutator {e : Tup5 × ℕ × Fin 4} (he : e ∈ a5Table) :
    ∃ (p : Equiv.Perm (Fin 5)) (a b : Equiv.Perm (Fin 5)),
      a ∈ alternatingGroup (Fin 5) ∧ b ∈ alternatingGroup (Fin 5) ∧
      (∀ i : Fin 5, tup5Fn e.1 i = (p * ⁅a, b⁆ * p⁻¹) i) := by
  have hc := conjCheck_true
  have ha := a5TableCheck_true
  simp only [a5TableCheck, List.all_eq_true] at ha
  have hae := ha e he
  cases hget : s5Conjs[e.2.1]? with
  | none => simp [hget] at hae
  | some ppi =>
    have hmem : ppi ∈ s5Conjs := List.mem_of_getElem? hget
    simp only [conjCheck, List.all_eq_true, List.mem_finRange, Bool.and_eq_true, beq_iff_eq,
      true_implies] at hc
    have hinv := hc ppi hmem
    let p : Equiv.Perm (Fin 5) := perm5 (tup5Fn ppi.1) (tup5Fn ppi.2)
      (fun i ↦ (hinv i).1) (fun i ↦ (hinv i).2)
    obtain ⟨a₀, b₀, ha₀, hb₀, hr_eq⟩ := repPerm_comm e.2.2
    refine ⟨p, a₀, b₀, ha₀, hb₀, fun i ↦ ?_⟩
    simp only [hget, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at hae
    rw [hae i, ← hr_eq, ← repPerm_eval]
    rfl

private lemma a5_commutator_bound :
    ∀ h ∈ alternatingGroup (Fin 5), ∃ a b : Fin 1 → Equiv.Perm (Fin 5),
      (∀ r, a r ∈ alternatingGroup (Fin 5) ∧ b r ∈ alternatingGroup (Fin 5)) ∧
        h = ((List.finRange 1).map fun r ↦ ⁅a r, b r⁆).prod := by
  intro h hh
  have hcov := allTuplesCovered_true
  simp only [allTuplesCovered, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    beq_iff_eq] at hcov
  rcases hcov _ (perm_mem_allPermTuples h) with ⟨e, he, hEq⟩ | ⟨e, he, hEq⟩
  · obtain ⟨p, a₀, b₀, ha₀, hb₀, heval⟩ := entry_is_commutator he
    have hh_eq : h = p * ⁅a₀, b₀⁆ * p⁻¹ := Equiv.ext fun i ↦ by
      have ht : h i = tup5Fn e.1 i := by
        fin_cases i <;> simp [tup5Fn, vec5, hEq]
      rw [ht, heval i]
    refine ⟨fun _ ↦ p * a₀ * p⁻¹, fun _ ↦ p * b₀ * p⁻¹, fun _ ↦ ⟨?_, ?_⟩, ?_⟩
    · exact alternatingGroup.normal.conj_mem _ ha₀ p
    · exact alternatingGroup.normal.conj_mem _ hb₀ p
    · simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, hh_eq]
      group
  · obtain ⟨p, a₀, b₀, ha₀, hb₀, heval⟩ := entry_is_commutator he
    let g' : Equiv.Perm (Fin 5) := p * ⁅a₀, b₀⁆ * p⁻¹
    have hg' : g' ∈ alternatingGroup (Fin 5) := by
      rw [show g' = ⁅p * a₀ * p⁻¹, p * b₀ * p⁻¹⁆ from by dsimp [g']; group]
      exact commutator_mem_a5 _ _
    have hh_eq : h = s5Swap01 * g' := Equiv.ext fun i ↦ by
      have ht : h i = tup5Fn (swap01Tup e.1) i := by
        fin_cases i <;> simp [tup5Fn, vec5, hEq]
      rw [ht]
      have hsw : ∀ y : Fin 5, s5Swap01 y = if y = 0 then 1 else if y = 1 then 0 else y := by
        intro y; fin_cases y <;> rfl
      change tup5Fn (swap01Tup e.1) i = s5Swap01 (g' i)
      rw [hsw, ← heval i]
      fin_cases i <;> rfl
    exfalso; rw [hh_eq] at hh; exact s5Swap01_mul_not_mem_a5 g' hg' hh


private lemma s5Cycle_mem_alternatingGroup : s5Cycle ∈ alternatingGroup (Fin 5) := by
  rw [← s5CommA_mul_s5CommB_comm]
  exact commutator_mem_a5 s5CommA s5CommB

/-- Barrington's theorem over $S_5$: every De Morgan formula $\varphi$ over a nonempty type
compiles to a nonempty `BooleanCircuit.GroupProgram` over `Equiv.Perm (Fin 5)` of length
$\le 4^{\mathrm{depth}(\varphi)}$ computing $\varphi$ via `s5Cycle`. -/
theorem barrington_formula_to_permBP {α : Type*} [Nonempty α] (φ : Formula α) :
    ∃ P : GroupProgram α (Equiv.Perm (Fin 5)),
      1 ≤ P.length ∧ P.length ≤ 4 ^ φ.depth ∧ P.ComputesWith s5Cycle (fun v ↦ φ.eval v) := by
  simpa using barrington_formula_of_commutator_bound (alternatingGroup (Fin 5)) 1 le_rfl
    a5_commutator_bound φ s5Cycle_mem_alternatingGroup

/-! ### Uniform $\mathrm{NC}^1$-to-$S_5$-Product Reduction in $\mathrm{TC}^0$ -/

private def inputCircuit {α : Type*} (idx : α) : ThresholdCircuit α :=
  ⟨0, fun k ↦ Fin.elim0 k, .input idx⟩

private lemma inputCircuit_spec {α : Type*} (idx : α) :
    (inputCircuit idx).depth = 0 ∧ (inputCircuit idx).totalSize = 0 ∧
      ∀ v, (inputCircuit idx).eval v = v idx := by
  refine ⟨?_, ?_, fun v ↦ ?_⟩
  · rw [ThresholdCircuit.depth_def, show (inputCircuit idx).output = .input idx from rfl]; simp
  · rw [ThresholdCircuit.totalSize_def, ThresholdCircuit.wireCount_def]
    change 0 + ∑ _ : Fin 0, _ = 0; simp
  · rw [ThresholdCircuit.eval_def, show (inputCircuit idx).output = .input idx from rfl]; simp

private def bitSelectCircuit {α : Type*} (idx : α) (b₀ b₁ : Bool) : ThresholdCircuit α :=
  match b₀, b₁ with
  | false, false => ThresholdCircuit.const false | true, true => ThresholdCircuit.const true
  | false, true => inputCircuit idx | true, false => (inputCircuit idx).compl

private lemma bitSelectCircuit_spec {α : Type*} (idx : α) (b₀ b₁ : Bool) :
    (bitSelectCircuit idx b₀ b₁).depth ≤ 1 ∧ (bitSelectCircuit idx b₀ b₁).totalSize ≤ 2 ∧
      ∀ v : α → Bool, (bitSelectCircuit idx b₀ b₁).eval v = if v idx then b₁ else b₀ := by
  obtain ⟨hd, hts, hev⟩ := inputCircuit_spec idx
  cases b₀ <;> cases b₁
  · simp [bitSelectCircuit]
  · simp [bitSelectCircuit, hd, hts, hev]
  · refine ⟨by simp [bitSelectCircuit, hd], by simp [bitSelectCircuit, hts], fun v ↦ ?_⟩
    simp only [bitSelectCircuit, ThresholdCircuit.eval_compl, hev v]; cases v idx <;> rfl
  · simp [bitSelectCircuit]

private def barLen (bp : ∀ k, GroupProgram (Fin (k + 1)) (Equiv.Perm (Fin 5))) :
    ℕ → ℕ | 0 => 0 | k + 1 => 8 * (bp k).length

private def barInnerSucc {k : ℕ}
    (bp_k : GroupProgram (Fin (k + 1)) (Equiv.Perm (Fin 5))) :
    Fin (8 * bp_k.length) → ThresholdCircuit (Fin (k + 1)) := fun r ↦
  let instr := bp_k[r.val / 8]'(by have hr := r.isLt; omega)
  let j : Fin 8 := ⟨r.val % 8, Nat.mod_lt _ (by decide)⟩
  bitSelectCircuit instr.var (s5ToBits instr.onFalse j) (s5ToBits instr.onTrue j)

private def barOuter (L0 : Bool) (C_s5 : ∀ N, ThresholdCircuit (Fin N))
    (bp : ∀ k, GroupProgram (Fin (k + 1)) (Equiv.Perm (Fin 5))) :
    ∀ n, ThresholdCircuit (Fin (barLen bp n))
  | 0 => ThresholdCircuit.const L0 | k + 1 => C_s5 (8 * (bp k).length)

private def barInner (bp : ∀ k, GroupProgram (Fin (k + 1)) (Equiv.Perm (Fin 5))) :
    ∀ n, Fin (barLen bp n) → ThresholdCircuit (Fin n)
  | 0 => Fin.elim0 | k + 1 => barInnerSucc (bp k)

private lemma barInnerSucc_eval {k : ℕ}
    (bp_k : GroupProgram (Fin (k + 1)) (Equiv.Perm (Fin 5)))
    {i : ℕ} (hi : i < bp_k.length) (j : Fin 8) (x : Fin (k + 1) → Bool) :
    (barInnerSucc bp_k ⟨8 * i + j.val, by have := j.isLt; omega⟩).eval x =
      let instr := bp_k[i]'hi
      if x instr.var then s5ToBits instr.onTrue j else s5ToBits instr.onFalse j := by
  dsimp only [barInnerSucc]; rw [(bitSelectCircuit_spec _ _ _).2.2]
  have hq : (8 * i + j.val) / 8 = i := by omega
  have hj : (⟨(8 * i + j.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = j :=
    Fin.ext (by dsimp; have := j.isLt; omega)
  simp only [hq, hj]

private lemma barOuter_eval_succ (L0 : Bool) {k : ℕ} (C_s5 : ∀ N, ThresholdCircuit (Fin N))
    (bp : ∀ k, GroupProgram (Fin (k + 1)) (Equiv.Perm (Fin 5)))
    (hes5 : ∀ N y, (C_s5 N).eval y = s5IterProdLang N y) (x : Fin (k + 1) → Bool)
    {f : Bool} (hf : (bp k).eval x = if f then s5Cycle else 1) :
    (barOuter L0 C_s5 bp (k + 1)).eval (fun r ↦ (barInner bp (k + 1) r).eval x) = f := by
  change (C_s5 (8 * (bp k).length)).eval (fun r ↦ (barInnerSucc (bp k) r).eval x) = f
  rw [hes5]
  have hdiv : 8 * (bp k).length / 8 = (bp k).length := Nat.mul_div_right _ (by decide)
  have hlist : (List.ofFn fun p : Fin (8 * (bp k).length / 8) ↦ bitsToS5 (fun j : Fin 8 ↦
      (barInnerSucc (bp k) ⟨8 * p.val + j.val, by have := j.isLt; omega⟩).eval x)) =
      (bp k).map fun ins ↦ ins.eval x := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_ofFn, List.getElem_map]
    have hi' : i < (bp k).length := by simpa [hdiv] using hi₁
    have hsub : (fun j : Fin 8 ↦ (barInnerSucc (bp k)
        ⟨8 * i + j.val, by have := j.isLt; omega⟩).eval x) = fun j : Fin 8 ↦
        let instr := (bp k)[i]'hi'
        if x instr.var then s5ToBits instr.onTrue j else s5ToBits instr.onFalse j :=
      funext fun j ↦ barInnerSucc_eval (bp k) hi' j x
    rw [hsub, GroupInstr.eval_def]
    by_cases hx : x ((bp k)[i]'hi').var <;> simp [hx]
  have hprod : (List.ofFn fun p : Fin (8 * (bp k).length / 8) ↦ bitsToS5 (fun j : Fin 8 ↦
      (barInnerSucc (bp k) ⟨8 * p.val + j.val, by have := j.isLt; omega⟩).eval x)).prod =
      (bp k).eval x := by rw [hlist, ← GroupProgram.eval_def]
  have hiff : s5IterProdLang (8 * (bp k).length) (fun r ↦ (barInnerSucc (bp k) r).eval x) = true ↔
      (bp k).eval x = s5Cycle := by rw [s5IterProdLang_eq_true_iff, hprod]
  cases hfval : f
  · exact Bool.eq_false_iff.mpr fun ht ↦
      s5Cycle_ne_one ((hiff.mp ht).symm.trans (by simpa [hfval] using hf))
  · exact hiff.mpr (by simpa [hfval] using hf)

private lemma inTC0_of_barrington_programs (hs5 : InTC0 s5IterProdLang)
    (L : (n : ℕ) → (Fin n → Bool) → Bool)
    (bp : ∀ k, GroupProgram (Fin (k + 1)) (Equiv.Perm (Fin 5))) (cm₀ : ℕ)
    (hlen : ∀ k, (bp k).length ≤ (k + 3) ^ cm₀)
    (heval : ∀ k, (bp k).ComputesWith s5Cycle (L (k + 1))) : InTC0 L := by
  rcases inTC0_iff.mp hs5 with ⟨d₀, c₀, C_s5, hds5, hss5, hes5⟩
  let cm : ℕ := cm₀ + 3; let c_out : ℕ := (cm + 2) * c₀
  have hm_poly : ∀ n, barLen bp n ≤ (n + 2) ^ cm := fun n ↦ by
    cases n with
    | zero => simp [barLen]
    | succ k =>
      have h8 : 8 ≤ (k + 1 + 2) ^ 3 :=
        le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega) 3)
      calc barLen bp (k + 1) = 8 * (bp k).length := rfl
        _ ≤ (k + 1 + 2) ^ 3 * (k + 1 + 2) ^ cm₀ := Nat.mul_le_mul h8 (hlen k)
        _ = (k + 1 + 2) ^ cm := by rw [← pow_add, add_comm 3 _]
  have hdo : ∀ n, (barOuter (L 0 Fin.elim0) C_s5 bp n).depth ≤ d₀ := fun n ↦ by
    cases n with | zero => simp [barOuter] | succ k => exact hds5 (8 * (bp k).length)
  have hso : ∀ n, (barOuter (L 0 Fin.elim0) C_s5 bp n).totalSize ≤ (n + 2) ^ c_out := fun n ↦ by
    cases n with
    | zero => simp [barOuter]
    | succ k =>
      have h1 : 1 ≤ (k + 1 + 2) ^ cm := Nat.one_le_pow _ _ (by omega)
      have hsq : 3 ≤ (k + 1 + 2) ^ 2 := by
        rw [sq]; exact le_trans (by decide : 3 ≤ 2 * 2) (Nat.mul_le_mul (by omega) (by omega))
      have hbase : 8 * (bp k).length + 2 ≤ (k + 1 + 2) ^ (cm + 2) := by
        calc 8 * (bp k).length + 2 ≤ (k + 1 + 2) ^ cm + 2 :=
            Nat.add_le_add_right (hm_poly (k + 1)) 2
          _ ≤ 3 * (k + 1 + 2) ^ cm := by omega
          _ ≤ (k + 1 + 2) ^ 2 * (k + 1 + 2) ^ cm := Nat.mul_le_mul_right _ hsq
          _ = (k + 1 + 2) ^ (cm + 2) := by rw [← pow_add, add_comm 2 cm]
      calc (barOuter (L 0 Fin.elim0) C_s5 bp (k + 1)).totalSize ≤ (8 * (bp k).length + 2) ^ c₀ :=
          hss5 _
        _ ≤ ((k + 1 + 2) ^ (cm + 2)) ^ c₀ := Nat.pow_le_pow_left hbase c₀
        _ = (k + 1 + 2) ^ c_out := by rw [← pow_mul]
  have hdi : ∀ n r, (barInner bp n r).depth ≤ 1 := fun n r ↦ by
    cases n with | zero => exact Fin.elim0 r | succ k => exact (bitSelectCircuit_spec _ _ _).1
  have hsi : ∀ n r, (barInner bp n r).totalSize ≤ (n + 2) ^ 1 := fun n r ↦ by
    cases n with | zero => exact Fin.elim0 r | succ k =>
      exact le_trans (bitSelectCircuit_spec _ _ _).2.1 (by simp)
  have hcomp := InTC0.compose_fin (barLen bp) cm hm_poly (barOuter (L 0 Fin.elim0) C_s5 bp)
    d₀ c_out hdo hso (barInner bp) 1 1 hdi hsi
  have heq : (fun n x ↦ (barOuter (L 0 Fin.elim0) C_s5 bp n).eval
      (fun r ↦ (barInner bp n r).eval x)) = L := by
    ext n x; cases n with
    | zero => simp only [barOuter, ThresholdCircuit.eval_const]; congr 1
              exact funext fun i ↦ i.elim0
    | succ k =>
      exact barOuter_eval_succ (L 0 Fin.elim0) C_s5 bp hes5 x <|
        GroupProgram.computesWith_iff.mp (heval k) x
  rwa [heq] at hcomp

/-- Conditional $\mathrm{NC}^1 \subseteq \mathrm{TC}^0$ reduction via Barrington's theorem: if
`s5IterProdLang` lies in $\mathrm{TC}^0$, then every `BooleanCircuit.InNC1` language lies in
$\mathrm{TC}^0$. -/
theorem barrington_inNC1_implies_tc0_of_s5IterProdInTC0 (hs5 : InTC0 s5IterProdLang) :
    ∀ L, BooleanCircuit.InNC1 L → InTC0 L := by
  intro L hL; rcases inNC1_iff_formula.mp hL with ⟨c₁, c₂, φ, hdp, _, heφ⟩
  choose bp hbp_pos hbp_len hbp_comp using fun k ↦ barrington_formula_to_permBP (φ (k + 1))
  refine inTC0_of_barrington_programs hs5 L bp (4 * c₁ + 2 * c₂) (fun k ↦ ?_) (fun k ↦ ?_)
  · have hlen := hbp_len k
    have h4 : 4 ^ (φ (k + 1)).depth ≤ 2 ^ (2 * c₁ * Nat.clog 2 (k + 3) + 2 * c₂) := by
      calc 4 ^ (φ (k + 1)).depth = (2 ^ 2) ^ (φ (k + 1)).depth := by norm_num
        _ = 2 ^ (2 * (φ (k + 1)).depth) := by rw [← pow_mul]
        _ ≤ 2 ^ (2 * (c₁ * Nat.clog 2 (k + 3) + c₂)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (hdp (k + 1)))
        _ = 2 ^ (2 * c₁ * Nat.clog 2 (k + 3) + 2 * c₂) := by ring_nf
    have hb := two_pow_clog_sq_bound (2 * c₁) (2 * c₂) (k + 1)
    rw [show 2 * (2 * c₁) + 2 * c₂ = 4 * c₁ + 2 * c₂ by omega] at hb
    exact le_trans hlen (le_trans h4 hb)
  · rw [GroupProgram.computesWith_iff]; intro x
    rw [← heφ (k + 1) x]; exact GroupProgram.computesWith_iff.mp (hbp_comp k) x

/-- If `s5IterProdLang` lies in $\mathrm{TC}^0$, then $\mathrm{TC}^0 = \mathrm{NC}^1$. -/
theorem tc0EqNC1_of_s5IterProd_inTC0 (hs5 : InTC0 s5IterProdLang) : TC0EqNC1 :=
  tc0EqNC1_iff_inTC0_of_inNC1.mpr (barrington_inNC1_implies_tc0_of_s5IterProdInTC0 hs5)

/-- If $\mathrm{TC}^0 \ne \mathrm{NC}^1$, then `s5IterProdLang` cannot lie in $\mathrm{TC}^0$. -/
theorem not_inTC0_s5IterProd_of_tc0NeNC1 (hne : TC0NeNC1) : ¬ InTC0 s5IterProdLang :=
  fun h ↦ (tc0NeNC1_iff.mp hne) (tc0EqNC1_of_s5IterProd_inTC0 h)

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness: `barrington_formula_to_permBP` on 2-variable `AND` yields a
`GroupProgram` of length $\le 4$ computing `x 0 && x 1` via `s5Cycle`. -/
lemma barrington_and2_witness :
    ∃ P : GroupProgram (Fin 2) (Equiv.Perm (Fin 5)),
      1 ≤ P.length ∧ P.length ≤ 4 ∧
        ∀ x : Fin 2 → Bool, P.eval x = if (x 0 && x 1) then s5Cycle else 1 := by
  let φ : Formula (Fin 2) := (Formula.var 0).inf (Formula.var 1)
  obtain ⟨P, hpos, hlen, hcomp⟩ := barrington_formula_to_permBP φ
  refine ⟨P, hpos, ?_, fun x ↦ ?_⟩
  · simpa [φ, Formula.depth_inf, Formula.depth_var] using hlen
  · simpa [φ] using GroupProgram.computesWith_iff.mp hcomp x

/-- Non-vacuity witness: `barrington_formula_to_permBP` on 2-variable De Morgan `XOR` yields a
`GroupProgram` of length $\le 64$ computing `xor (x 0) (x 1)` via `s5Cycle`. -/
lemma barrington_xor2_witness :
    ∃ P : GroupProgram (Fin 2) (Equiv.Perm (Fin 5)),
      1 ≤ P.length ∧ P.length ≤ 64 ∧
        ∀ x : Fin 2 → Bool, P.eval x = if xor (x 0) (x 1) then s5Cycle else 1 := by
  let φ : Formula (Fin 2) :=
    ((Formula.var 0).inf (Formula.var 1).compl).sup ((Formula.var 0).compl.inf (Formula.var 1))
  obtain ⟨P, hpos, hlen, hcomp⟩ := barrington_formula_to_permBP φ
  refine ⟨P, hpos, ?_, fun x ↦ ?_⟩
  · have hdep : φ.depth = 3 := by
      simp [φ, Formula.depth_sup, Formula.depth_inf, Formula.depth_compl]
    simpa [hdep] using hlen
  · have hev : φ.eval x = xor (x 0) (x 1) := by simp [φ]; cases x 0 <;> cases x 1 <;> rfl
    simpa [hev] using GroupProgram.computesWith_iff.mp hcomp x

end Computability

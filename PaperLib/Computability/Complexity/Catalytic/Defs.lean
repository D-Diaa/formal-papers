/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Basic

import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Reversible Transparent Register Programs over Commutative Rings

This module develops the foundational model of reversible transparent (catalytic) register programs
over an arbitrary commutative unital ring `R`, following Ben-Or and Cleve (1992) and Buhrman,
Cleve, Koucký, Loff, and Speelman (2014).

Every elementary instruction updates a single designated target register `i : ρ` by adding a
constant `c`, a scalar multiple `c * r_j` of a distinct register `j ≠ i`, a scalar multiple
`c * x_k` of an input coordinate `k : ι`, or a signed product `± r_j * r_k` of registers
`j, k ≠ i`. Because the additive increment never depends on the target register `i`, every
instruction and every finite program is an exact bijection on the register state space `ρ → R`
with a syntactic inverse of identical length.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.Catalytic.Sign`: sign `{+1, -1}` for bilinear register transvections,
  with ring interpretation `Sign.val` and involution `Sign.flip`.
* `PaperLib.Computability.Catalytic.Instr`: elementary transparent register instructions
  (`addConst`, `addReg`, `addInput`, `addMul`), single-step semantics `Instr.exec`, syntactic
  inverse `Instr.inv`, permutation equivalence `Instr.execEquiv`, and relabeling maps
  `Instr.mapReg`, `Instr.mapInput`, and `Instr.mapRing`.
* `PaperLib.Computability.Catalytic.Program`: finite sequential transparent register programs with
  execution `Program.exec`, syntactic inversion `Program.inv`, concatenation `Program.append`,
  permutation equivalence `Program.execEquiv`, target-register preservation, and structural maps
  `Program.mapReg`, `Program.mapInput`, and `Program.mapRing`.
* `PaperLib.Computability.Catalytic.Program.Computes`,
  `PaperLib.Computability.Catalytic.Program.ComputesScaled`: exact transparent computation
  predicates guaranteeing restoration of all auxiliary catalytic registers to their arbitrary
  initial contents `τ`.

## Main results

* `PaperLib.Computability.Catalytic.Instr.exec_inv_left`,
  `PaperLib.Computability.Catalytic.Instr.exec_inv_right`: exact invertibility of every elementary
  transparent instruction.
* `PaperLib.Computability.Catalytic.Program.exec_append`,
  `PaperLib.Computability.Catalytic.Program.exec_inv_left`,
  `PaperLib.Computability.Catalytic.Program.exec_inv_right`: sequential composition and exact
  invertibility of transparent register programs.
* `PaperLib.Computability.Catalytic.Program.exec_eq_of_not_mem_targets`: framing invariance for
  registers outside the instruction target set.
* `PaperLib.Computability.Catalytic.Program.Computes.add`, `.sub`, `.inv`, `.zero`, `.const`,
  `.input`, `.sumList`, `.mapReg`, `.mapInput`, `.mapRing`: algebraic closure properties of
  transparent computability.

## References

* M. Ben-Or and R. Cleve, *Computing Algebraic Formulas Using a Constant Number of Registers*,
  SIAM Journal on Computing **21** (1992), no. 1, 54–58, `doi:10.1137/0221006`.
* H. Buhrman, R. Cleve, M. Koucký, B. Loff, and F. Speelman, *Computing with a Full Memory:
  Catalytic Space*, in *Proceedings of the 46th Annual ACM Symposium on Theory of Computing*
  (STOC 2014), ACM, 2014, pp. 857–866, `doi:10.1145/2591796.2591874`.
-/

public section

namespace PaperLib.Computability.Catalytic

/-! ### Signs for Bilinear Transvections -/

/-- Sign `{+1, -1}` attached to a bilinear register transvection `r_i ← r_i ± r_j * r_k`. -/
inductive Sign : Type
  /-- Positive sign `+1`. -/
  | pos : Sign
  /-- Negative sign `-1`. -/
  | neg : Sign
  deriving DecidableEq, Repr

namespace Sign

/-- Negation involution on `Sign`. -/
@[expose]
def flip : Sign → Sign
  | .pos => .neg
  | .neg => .pos

/-- Definitional unfolding of `Sign.flip`. -/
lemma flip_def (s : Sign) : s.flip = match s with | .pos => .neg | .neg => .pos := by rfl

@[simp, grind =] lemma flip_pos : Sign.pos.flip = .neg := by rfl

@[simp, grind =] lemma flip_neg : Sign.neg.flip = .pos := by rfl

@[simp, grind =]
lemma flip_flip (s : Sign) : s.flip.flip = s := by cases s <;> rfl

/-- Interpretation of `Sign` as `± 1` in any ring `R`. -/
@[expose]
def val {R : Type*} [Ring R] : Sign → R
  | .pos => 1
  | .neg => -1

/-- Definitional unfolding of `Sign.val`. -/
lemma val_def {R : Type*} [Ring R] (s : Sign) :
    s.val (R := R) = match s with | .pos => 1 | .neg => -1 := by rfl

@[simp, grind =] lemma val_pos {R : Type*} [Ring R] : (Sign.pos.val : R) = 1 := by rfl

@[simp, grind =] lemma val_neg {R : Type*} [Ring R] : (Sign.neg.val : R) = -1 := by rfl

@[simp, grind =]
lemma val_flip {R : Type*} [Ring R] (s : Sign) : (s.flip.val : R) = -s.val := by
  cases s <;> simp

@[grind =]
lemma val_add_val_flip {R : Type*} [Ring R] (s : Sign) : (s.val : R) + s.flip.val = 0 := by
  cases s <;> simp

@[simp, grind =]
lemma map_val {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (s : Sign) :
    φ (s.val : R) = s.val := by
  cases s <;> simp

end Sign

/-! ### Elementary Transparent Register Instructions -/

/-- An elementary transparent register instruction over ring `R`, input index type `ι`, and
register index type `ρ`. Each instruction updates a designated target register `i : ρ` by an
additive increment independent of `r_i`. -/
inductive Instr (R : Type*) (ι : Type*) (ρ : Type*) : Type _
  /-- Constant shift: `r_i ← r_i + c`. -/
  | addConst (i : ρ) (c : R) : Instr R ι ρ
  /-- Linear register transvection: `r_i ← r_i + c * r_j` with `i ≠ j`. -/
  | addReg (i : ρ) (c : R) (j : ρ) (hij : i ≠ j) : Instr R ι ρ
  /-- Input load: `r_i ← r_i + c * x_k`. -/
  | addInput (i : ρ) (c : R) (k : ι) : Instr R ι ρ
  /-- Bilinear register transvection: `r_i ← r_i ± r_j * r_k` with `i ≠ j` and `i ≠ k`. -/
  | addMul (i : ρ) (s : Sign) (j k : ρ) (hij : i ≠ j) (hik : i ≠ k) : Instr R ι ρ

namespace Instr

section Core

variable {R ι ρ : Type*}

/-- The unique target register modified by an elementary transparent instruction. -/
@[expose]
def target : Instr R ι ρ → ρ
  | .addConst i _ => i
  | .addReg i _ _ _ => i
  | .addInput i _ _ => i
  | .addMul i _ _ _ _ _ => i

/-- Definitional unfolding of `Instr.target`. -/
lemma target_def (ins : Instr R ι ρ) :
    ins.target = match ins with
      | .addConst i _ => i
      | .addReg i _ _ _ => i
      | .addInput i _ _ => i
      | .addMul i _ _ _ _ _ => i := by rfl

@[simp, grind =] lemma target_addConst (i : ρ) (c : R) :
    (Instr.addConst (ι := ι) i c).target = i := by rfl

@[simp, grind =] lemma target_addReg (i : ρ) (c : R) (j : ρ) (hij : i ≠ j) :
    (Instr.addReg (ι := ι) i c j hij).target = i := by rfl

@[simp, grind =] lemma target_addInput (i : ρ) (c : R) (k : ι) :
    (Instr.addInput i c k).target = i := by rfl

@[simp, grind =] lemma target_addMul (i : ρ) (s : Sign) (j k : ρ) (hij : i ≠ j) (hik : i ≠ k) :
    (Instr.addMul (R := R) (ι := ι) i s j k hij hik).target = i := by rfl

/-- Additive increment added to `ins.target` on input `x` and state `τ`. -/
def delta [CommRing R] (x : ι → R) (τ : ρ → R) : Instr R ι ρ → R
  | .addConst _ c => c
  | .addReg _ c j _ => c * τ j
  | .addInput _ c k => c * x k
  | .addMul _ s j k _ _ => s.val * (τ j * τ k)

/-- Definitional unfolding of `Instr.delta`. -/
lemma delta_def [CommRing R] (x : ι → R) (τ : ρ → R) (ins : Instr R ι ρ) :
    ins.delta x τ = match ins with
      | .addConst _ c => c
      | .addReg _ c j _ => c * τ j
      | .addInput _ c k => c * x k
      | .addMul _ s j k _ _ => s.val * (τ j * τ k) := by rfl

@[simp, grind =] lemma delta_addConst [CommRing R] (x : ι → R) (τ : ρ → R) (i : ρ) (c : R) :
    (Instr.addConst i c).delta x τ = c := by rfl

@[simp, grind =] lemma delta_addReg [CommRing R] (x : ι → R) (τ : ρ → R) (i : ρ) (c : R)
    (j : ρ) (hij : i ≠ j) :
    (Instr.addReg i c j hij).delta x τ = c * τ j := by rfl

@[simp, grind =] lemma delta_addInput [CommRing R] (x : ι → R) (τ : ρ → R) (i : ρ) (c : R)
    (k : ι) :
    (Instr.addInput i c k).delta x τ = c * x k := by rfl

@[simp, grind =] lemma delta_addMul [CommRing R] (x : ι → R) (τ : ρ → R) (i : ρ) (s : Sign)
    (j k : ρ) (hij : i ≠ j) (hik : i ≠ k) :
    (Instr.addMul i s j k hij hik).delta x τ = s.val * (τ j * τ k) := by rfl

/-- Single-step execution of an elementary transparent instruction on input `x` and state `τ`. -/
def exec [CommRing R] [DecidableEq ρ] (ins : Instr R ι ρ) (x : ι → R) (τ : ρ → R) : ρ → R :=
  Function.update τ ins.target (τ ins.target + ins.delta x τ)

/-- Definitional unfolding of `Instr.exec`. -/
lemma exec_def [CommRing R] [DecidableEq ρ] (ins : Instr R ι ρ) (x : ι → R) (τ : ρ → R) :
    ins.exec x τ = Function.update τ ins.target (τ ins.target + ins.delta x τ) := by rfl

@[simp, grind =]
lemma exec_addConst [CommRing R] [DecidableEq ρ] (i : ρ) (c : R) (x : ι → R) (τ : ρ → R) :
    (Instr.addConst i c).exec x τ = Function.update τ i (τ i + c) := by rfl

@[simp, grind =]
lemma exec_addReg [CommRing R] [DecidableEq ρ] (i : ρ) (c : R) (j : ρ) (hij : i ≠ j)
    (x : ι → R) (τ : ρ → R) :
    (Instr.addReg i c j hij).exec x τ = Function.update τ i (τ i + c * τ j) := by rfl

@[simp, grind =]
lemma exec_addInput [CommRing R] [DecidableEq ρ] (i : ρ) (c : R) (k : ι)
    (x : ι → R) (τ : ρ → R) :
    (Instr.addInput i c k).exec x τ = Function.update τ i (τ i + c * x k) := by rfl

@[simp, grind =]
lemma exec_addMul [CommRing R] [DecidableEq ρ] (i : ρ) (s : Sign) (j k : ρ)
    (hij : i ≠ j) (hik : i ≠ k) (x : ι → R) (τ : ρ → R) :
    (Instr.addMul i s j k hij hik).exec x τ =
      Function.update τ i (τ i + s.val * (τ j * τ k)) := by rfl

/-- Updating the target register does not change `ins.delta x τ`. -/
@[simp, grind =]
lemma delta_update_target [CommRing R] [DecidableEq ρ] (ins : Instr R ι ρ)
    (x : ι → R) (τ : ρ → R) (v : R) :
    ins.delta x (Function.update τ ins.target v) = ins.delta x τ := by
  cases ins with
  | addConst i c => rfl
  | addReg i c j hij =>
    simp only [target_addReg, delta_addReg, Function.update_of_ne hij.symm]
  | addInput i c k => rfl
  | addMul i s j k hij hik =>
    simp only [target_addMul, delta_addMul, Function.update_of_ne hij.symm,
      Function.update_of_ne hik.symm]

/-- Executing an elementary instruction leaves every register different from `ins.target` fixed. -/
lemma exec_apply_of_ne [CommRing R] [DecidableEq ρ] (ins : Instr R ι ρ)
    (x : ι → R) (τ : ρ → R) {r : ρ} (hr : r ≠ ins.target) :
    ins.exec x τ r = τ r := by
  rw [exec_def, Function.update_of_ne hr]

/-- Syntactic inverse of an elementary transparent instruction. -/
def inv [CommRing R] : Instr R ι ρ → Instr R ι ρ
  | .addConst i c => .addConst i (-c)
  | .addReg i c j hij => .addReg i (-c) j hij
  | .addInput i c k => .addInput i (-c) k
  | .addMul i s j k hij hik => .addMul i s.flip j k hij hik

/-- Definitional unfolding of `Instr.inv`. -/
lemma inv_def [CommRing R] (ins : Instr R ι ρ) :
    ins.inv = match ins with
      | .addConst i c => .addConst i (-c)
      | .addReg i c j hij => .addReg i (-c) j hij
      | .addInput i c k => .addInput i (-c) k
      | .addMul i s j k hij hik => .addMul i s.flip j k hij hik := by rfl

@[simp, grind =] lemma inv_addConst [CommRing R] (i : ρ) (c : R) :
    (Instr.addConst (ι := ι) i c).inv = .addConst i (-c) := by rfl

@[simp, grind =] lemma inv_addReg [CommRing R] (i : ρ) (c : R) (j : ρ) (hij : i ≠ j) :
    (Instr.addReg (ι := ι) i c j hij).inv = .addReg i (-c) j hij := by rfl

@[simp, grind =] lemma inv_addInput [CommRing R] (i : ρ) (c : R) (k : ι) :
    (Instr.addInput (ρ := ρ) i c k).inv = .addInput i (-c) k := by rfl

@[simp, grind =] lemma inv_addMul [CommRing R] (i : ρ) (s : Sign) (j k : ρ)
    (hij : i ≠ j) (hik : i ≠ k) :
    (Instr.addMul (R := R) (ι := ι) i s j k hij hik).inv = .addMul i s.flip j k hij hik := by rfl

@[simp, grind =]
lemma target_inv [CommRing R] (ins : Instr R ι ρ) : ins.inv.target = ins.target := by
  cases ins <;> rfl

@[simp, grind =]
lemma inv_inv [CommRing R] (ins : Instr R ι ρ) : ins.inv.inv = ins := by
  cases ins <;> simp

@[simp, grind =]
lemma delta_inv [CommRing R] (ins : Instr R ι ρ) (x : ι → R) (τ : ρ → R) :
    ins.inv.delta x τ = -ins.delta x τ := by
  cases ins <;> simp

/-- Left invertibility of every elementary transparent instruction. -/
@[simp, grind =]
theorem exec_inv_left [CommRing R] [DecidableEq ρ] (ins : Instr R ι ρ)
    (x : ι → R) (τ : ρ → R) :
    ins.inv.exec x (ins.exec x τ) = τ := by
  rw [exec_def, exec_def, target_inv, delta_inv, delta_update_target, Function.update_idem]
  simp only [Function.update_self, add_neg_cancel_right, Function.update_eq_self]

/-- Right invertibility of every elementary transparent instruction. -/
@[simp, grind =]
theorem exec_inv_right [CommRing R] [DecidableEq ρ] (ins : Instr R ι ρ)
    (x : ι → R) (τ : ρ → R) :
    ins.exec x (ins.inv.exec x τ) = τ := by
  simpa only [inv_inv] using exec_inv_left ins.inv x τ

/-- Every elementary transparent instruction acts as an explicit permutation of `ρ → R`. -/
def execEquiv [CommRing R] [DecidableEq ρ] (ins : Instr R ι ρ) (x : ι → R) :
    Equiv.Perm (ρ → R) where
  toFun := ins.exec x
  invFun := ins.inv.exec x
  left_inv := exec_inv_left ins x
  right_inv := exec_inv_right ins x

@[simp, grind =]
lemma execEquiv_apply [CommRing R] [DecidableEq ρ] (ins : Instr R ι ρ)
    (x : ι → R) (τ : ρ → R) :
    ins.execEquiv x τ = ins.exec x τ := by rfl

@[simp, grind =]
lemma execEquiv_symm_apply [CommRing R] [DecidableEq ρ] (ins : Instr R ι ρ)
    (x : ι → R) (τ : ρ → R) :
    (ins.execEquiv x).symm τ = ins.inv.exec x τ := by rfl

end Core

/-! ### Functorial Maps on Registers, Inputs, and Rings -/

section Maps

variable {R S ι ι' ρ ρ' : Type*}

/-- Relabels register indices of an elementary instruction along an injective map `σ : ρ → ρ'`. -/
def mapReg (σ : ρ → ρ') (hσ : Function.Injective σ) : Instr R ι ρ → Instr R ι ρ'
  | .addConst i c => .addConst (σ i) c
  | .addReg i c j hij => .addReg (σ i) c (σ j) (hσ.ne hij)
  | .addInput i c k => .addInput (σ i) c k
  | .addMul i s j k hij hik => .addMul (σ i) s (σ j) (σ k) (hσ.ne hij) (hσ.ne hik)

@[simp, grind =]
lemma target_mapReg (σ : ρ → ρ') (hσ : Function.Injective σ) (ins : Instr R ι ρ) :
    (ins.mapReg σ hσ).target = σ ins.target := by
  cases ins <;> rfl

@[simp, grind =]
lemma mapReg_inv [CommRing R] (σ : ρ → ρ') (hσ : Function.Injective σ) (ins : Instr R ι ρ) :
    (ins.mapReg σ hσ).inv = ins.inv.mapReg σ hσ := by
  cases ins <;> rfl

@[simp, grind =]
lemma delta_mapReg [CommRing R] (σ : ρ → ρ') (hσ : Function.Injective σ)
    (ins : Instr R ι ρ) (x : ι → R) (τ : ρ' → R) :
    (ins.mapReg σ hσ).delta x τ = ins.delta x (τ ∘ σ) := by
  cases ins <;> rfl

/-- Executing a register-renamed instruction agrees with `ins.exec` on `τ ∘ σ` and leaves every
register outside `Set.range σ` fixed. -/
theorem exec_mapReg [CommRing R] [DecidableEq ρ] [DecidableEq ρ']
    (σ : ρ → ρ') (hσ : Function.Injective σ) (ins : Instr R ι ρ)
    (x : ι → R) (τ : ρ' → R) :
    (ins.mapReg σ hσ).exec x τ =
      Function.update τ (σ ins.target) (ins.exec x (τ ∘ σ) ins.target) := by
  simp only [exec_def, target_mapReg, delta_mapReg, Function.update_self, Function.comp_apply]

/-- Pulling back `exec_mapReg` along `σ` recovers `ins.exec x (τ ∘ σ)`. -/
lemma exec_mapReg_comp [CommRing R] [DecidableEq ρ] [DecidableEq ρ']
    (σ : ρ → ρ') (hσ : Function.Injective σ) (ins : Instr R ι ρ)
    (x : ι → R) (τ : ρ' → R) :
    (ins.mapReg σ hσ).exec x τ ∘ σ = ins.exec x (τ ∘ σ) := by
  funext r
  rw [Function.comp_apply, exec_mapReg, exec_def]
  by_cases h : r = ins.target
  · subst h; simp
  · rw [Function.update_of_ne (hσ.ne h), Function.update_of_ne h]; rfl

/-- Reindexes input coordinates of an elementary instruction along `φ : ι → ι'`. -/
def mapInput (φ : ι → ι') : Instr R ι ρ → Instr R ι' ρ
  | .addConst i c => .addConst i c
  | .addReg i c j hij => .addReg i c j hij
  | .addInput i c k => .addInput i c (φ k)
  | .addMul i s j k hij hik => .addMul i s j k hij hik

@[simp, grind =]
lemma target_mapInput (φ : ι → ι') (ins : Instr R ι ρ) :
    (ins.mapInput φ).target = ins.target := by
  cases ins <;> rfl

@[simp, grind =]
lemma mapInput_inv [CommRing R] (φ : ι → ι') (ins : Instr R ι ρ) :
    (ins.mapInput φ).inv = ins.inv.mapInput φ := by
  cases ins <;> rfl

@[simp, grind =]
lemma exec_mapInput [CommRing R] [DecidableEq ρ] (φ : ι → ι') (ins : Instr R ι ρ)
    (x : ι' → R) (τ : ρ → R) :
    (ins.mapInput φ).exec x τ = ins.exec (x ∘ φ) τ := by
  cases ins <;> rfl

/-- Pushes scalar constants of an elementary instruction forward along a ring homomorphism
`f : R →+* S`. -/
def mapRing [CommRing R] [CommRing S] (f : R →+* S) : Instr R ι ρ → Instr S ι ρ
  | .addConst i c => .addConst i (f c)
  | .addReg i c j hij => .addReg i (f c) j hij
  | .addInput i c k => .addInput i (f c) k
  | .addMul i s j k hij hik => .addMul i s j k hij hik

@[simp, grind =]
lemma target_mapRing [CommRing R] [CommRing S] (f : R →+* S) (ins : Instr R ι ρ) :
    (ins.mapRing f).target = ins.target := by
  cases ins <;> rfl

@[simp, grind =]
lemma mapRing_inv [CommRing R] [CommRing S] (f : R →+* S) (ins : Instr R ι ρ) :
    (ins.mapRing f).inv = ins.inv.mapRing f := by
  cases ins <;> simp [mapRing]

@[simp, grind =]
lemma delta_mapRing [CommRing R] [CommRing S] (f : R →+* S) (ins : Instr R ι ρ)
    (x : ι → R) (τ : ρ → R) :
    (ins.mapRing f).delta (f ∘ x) (f ∘ τ) = f (ins.delta x τ) := by
  cases ins <;> simp [mapRing]

/-- Pushing an elementary instruction forward along a ring homomorphism commutes with execution. -/
theorem exec_mapRing [CommRing R] [CommRing S] [DecidableEq ρ] (f : R →+* S)
    (ins : Instr R ι ρ) (x : ι → R) (τ : ρ → R) :
    (ins.mapRing f).exec (f ∘ x) (f ∘ τ) = f ∘ ins.exec x τ := by
  funext r
  rw [exec_def, target_mapRing, delta_mapRing, Function.comp_apply, exec_def]
  by_cases h : r = ins.target
  · subst h; simp
  · simp [Function.update_of_ne h]

end Maps

end Instr

/-! ### Transparent Register Programs -/

/-- A reversible transparent (catalytic) register program over ring `R`, input index type `ι`, and
register index type `ρ`, represented as a finite sequence of elementary transparent instructions. -/
@[ext]
structure Program (R : Type*) (ι : Type*) (ρ : Type*) : Type _ where
  /-- Ordered list of elementary transparent instructions executed left-to-right. -/
  instrs : List (Instr R ι ρ)

namespace Program

section Core

variable {R S ι ι' ρ ρ' : Type*}

/-- The empty transparent register program. -/
@[expose]
def nil : Program R ι ρ := ⟨[]⟩

/-- A single-instruction transparent register program. -/
@[expose]
def single (ins : Instr R ι ρ) : Program R ι ρ := ⟨[ins]⟩

/-- Sequential concatenation of two transparent register programs. -/
@[expose]
def append (P Q : Program R ι ρ) : Program R ι ρ := ⟨P.instrs ++ Q.instrs⟩

/-- Number of elementary instructions in a transparent register program. -/
@[expose]
def length (P : Program R ι ρ) : ℕ := P.instrs.length

/-- List of target registers written by a transparent register program. -/
@[expose]
def targets (P : Program R ι ρ) : List ρ := P.instrs.map Instr.target

/-- Definitional unfolding of `Program.length`. -/
lemma length_def (P : Program R ι ρ) : P.length = P.instrs.length := by rfl

/-- Definitional unfolding of `Program.append`. -/
lemma append_def (P Q : Program R ι ρ) : P.append Q = ⟨P.instrs ++ Q.instrs⟩ := by rfl

@[simp, grind =] lemma instrs_nil : (Program.nil : Program R ι ρ).instrs = [] := by rfl

@[simp, grind =] lemma instrs_single (ins : Instr R ι ρ) :
    (Program.single ins).instrs = [ins] := by rfl

@[simp, grind =] lemma instrs_append (P Q : Program R ι ρ) :
    (P.append Q).instrs = P.instrs ++ Q.instrs := by rfl

@[simp, grind =] lemma length_nil : (Program.nil : Program R ι ρ).length = 0 := by rfl

@[simp, grind =] lemma length_single (ins : Instr R ι ρ) :
    (Program.single ins).length = 1 := by rfl

@[simp, grind =] lemma length_append (P Q : Program R ι ρ) :
    (P.append Q).length = P.length + Q.length := List.length_append

@[simp, grind =] lemma append_nil (P : Program R ι ρ) : P.append .nil = P := by
  ext; simp

@[simp, grind =] lemma nil_append (P : Program R ι ρ) : Program.nil.append P = P := by
  ext; simp

lemma append_assoc (P Q T : Program R ι ρ) :
    (P.append Q).append T = P.append (Q.append T) := by
  ext; simp [List.append_assoc]

/-- Left-to-right sequential execution of a transparent register program. -/
def exec [CommRing R] [DecidableEq ρ] (P : Program R ι ρ) (x : ι → R) (τ : ρ → R) : ρ → R :=
  P.instrs.foldl (fun s ins ↦ ins.exec x s) τ

/-- Definitional unfolding of `Program.exec`. -/
lemma exec_def [CommRing R] [DecidableEq ρ] (P : Program R ι ρ) (x : ι → R) (τ : ρ → R) :
    P.exec x τ = P.instrs.foldl (fun s ins ↦ ins.exec x s) τ := by rfl

@[simp, grind =]
lemma exec_nil [CommRing R] [DecidableEq ρ] (x : ι → R) (τ : ρ → R) :
    (Program.nil : Program R ι ρ).exec x τ = τ := by rfl

@[simp, grind =]
lemma exec_single [CommRing R] [DecidableEq ρ] (ins : Instr R ι ρ) (x : ι → R) (τ : ρ → R) :
    (Program.single ins).exec x τ = ins.exec x τ := by rfl

/-- Execution of concatenated transparent programs is sequential composition. -/
@[simp, grind =]
theorem exec_append [CommRing R] [DecidableEq ρ] (P Q : Program R ι ρ)
    (x : ι → R) (τ : ρ → R) :
    (P.append Q).exec x τ = Q.exec x (P.exec x τ) := by
  simp only [exec_def, instrs_append, List.foldl_append]

/-- Syntactic inverse of a transparent register program: reverse the instruction list and invert
each instruction. -/
def inv [CommRing R] (P : Program R ι ρ) : Program R ι ρ :=
  ⟨(P.instrs.map Instr.inv).reverse⟩

/-- Definitional unfolding of `Program.inv`. -/
lemma inv_def [CommRing R] (P : Program R ι ρ) :
    P.inv = ⟨(P.instrs.map Instr.inv).reverse⟩ := by rfl

@[simp, grind =]
lemma length_inv [CommRing R] (P : Program R ι ρ) : P.inv.length = P.length := by
  simp [inv_def, length_def]

@[simp, grind =]
lemma inv_nil [CommRing R] : (Program.nil : Program R ι ρ).inv = .nil := by rfl

@[simp, grind =]
lemma inv_single [CommRing R] (ins : Instr R ι ρ) :
    (Program.single ins).inv = .single ins.inv := by rfl

@[simp, grind =]
lemma inv_append [CommRing R] (P Q : Program R ι ρ) :
    (P.append Q).inv = Q.inv.append P.inv := by
  ext
  simp [inv_def, append_def, List.map_append, List.reverse_append]

@[simp, grind =]
lemma inv_inv [CommRing R] (P : Program R ι ρ) : P.inv.inv = P := by
  ext
  simp [inv_def, List.map_reverse, List.map_map, Function.comp_def]

/-- Exact left invertibility of every transparent register program. -/
@[simp, grind =]
theorem exec_inv_left [CommRing R] [DecidableEq ρ] (P : Program R ι ρ)
    (x : ι → R) (τ : ρ → R) :
    P.inv.exec x (P.exec x τ) = τ := by
  rcases P with ⟨l⟩
  induction l generalizing τ with
  | nil => rfl
  | cons ins rest ih =>
    have h1 : (Program.mk (ins :: rest)).exec x τ = (Program.mk rest).exec x (ins.exec x τ) := rfl
    have h2 : (Program.mk (ins :: rest)).inv =
        (Program.mk rest).inv.append (Program.single ins.inv) := by
      ext; simp [inv_def, append_def]
    rw [h1, h2, exec_append, ih, exec_single, Instr.exec_inv_left]

/-- Exact right invertibility of every transparent register program. -/
@[simp, grind =]
theorem exec_inv_right [CommRing R] [DecidableEq ρ] (P : Program R ι ρ)
    (x : ι → R) (τ : ρ → R) :
    P.exec x (P.inv.exec x τ) = τ := by
  simpa only [inv_inv] using exec_inv_left P.inv x τ

/-- Every transparent register program acts as an explicit permutation of `ρ → R`. -/
def execEquiv [CommRing R] [DecidableEq ρ] (P : Program R ι ρ) (x : ι → R) :
    Equiv.Perm (ρ → R) where
  toFun := P.exec x
  invFun := P.inv.exec x
  left_inv := exec_inv_left P x
  right_inv := exec_inv_right P x

@[simp, grind =]
lemma execEquiv_apply [CommRing R] [DecidableEq ρ] (P : Program R ι ρ)
    (x : ι → R) (τ : ρ → R) :
    P.execEquiv x τ = P.exec x τ := by rfl

@[simp, grind =]
lemma execEquiv_symm_apply [CommRing R] [DecidableEq ρ] (P : Program R ι ρ)
    (x : ι → R) (τ : ρ → R) :
    (P.execEquiv x).symm τ = P.inv.exec x τ := by rfl

/-- Framing invariance: any register not targeted by any instruction in `P` retains its initial
value `τ r`. -/
theorem exec_eq_of_not_mem_targets [CommRing R] [DecidableEq ρ] (P : Program R ι ρ)
    (x : ι → R) (τ : ρ → R) {r : ρ} (hr : r ∉ P.targets) :
    P.exec x τ r = τ r := by
  rcases P with ⟨l⟩
  induction l generalizing τ with
  | nil => rfl
  | cons ins rest ih =>
    simp only [targets, List.map_cons, List.mem_cons, not_or] at hr
    have hstep : (Program.mk (ins :: rest)).exec x τ r =
        (Program.mk rest).exec x (ins.exec x τ) r := rfl
    rw [hstep, ih (ins.exec x τ) hr.2, Instr.exec_apply_of_ne ins x τ hr.1]

/-- Sequential concatenation of a list of transparent register programs. -/
def concatList (Ps : List (Program R ι ρ)) : Program R ι ρ :=
  ⟨Ps.flatMap Program.instrs⟩

@[simp, grind =]
lemma concatList_nil : (concatList ([] : List (Program R ι ρ))) = .nil := by rfl

@[simp, grind =]
lemma concatList_cons (P : Program R ι ρ) (Ps : List (Program R ι ρ)) :
    concatList (P :: Ps) = P.append (concatList Ps) := by rfl

@[simp, grind =]
lemma length_concatList (Ps : List (Program R ι ρ)) :
    (concatList Ps).length = (Ps.map Program.length).sum := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih => simp [ih]

/-- Relabels register indices of a program along an injective map `σ : ρ → ρ'`. -/
def mapReg (σ : ρ → ρ') (hσ : Function.Injective σ) (P : Program R ι ρ) : Program R ι ρ' :=
  ⟨P.instrs.map (Instr.mapReg σ hσ)⟩

@[simp, grind =]
lemma length_mapReg (σ : ρ → ρ') (hσ : Function.Injective σ) (P : Program R ι ρ) :
    (P.mapReg σ hσ).length = P.length := by
  simp [mapReg, length_def]

@[simp, grind =]
lemma mapReg_append (σ : ρ → ρ') (hσ : Function.Injective σ) (P Q : Program R ι ρ) :
    (P.append Q).mapReg σ hσ = (P.mapReg σ hσ).append (Q.mapReg σ hσ) := by
  ext; simp [mapReg, append_def]

@[simp, grind =]
lemma mapReg_inv [CommRing R] (σ : ρ → ρ') (hσ : Function.Injective σ) (P : Program R ι ρ) :
    (P.mapReg σ hσ).inv = P.inv.mapReg σ hσ := by
  ext; simp [mapReg, inv_def, List.map_reverse, List.map_map, Function.comp_def]

/-- Executing `P.mapReg σ hσ` agrees with `P.exec` on `τ ∘ σ` along `σ` and leaves every register
outside `Set.range σ` fixed. -/
theorem exec_mapReg [CommRing R] [DecidableEq ρ] [DecidableEq ρ']
    (σ : ρ → ρ') (hσ : Function.Injective σ) (P : Program R ι ρ)
    (x : ι → R) (τ : ρ' → R) :
    (∀ r : ρ, (P.mapReg σ hσ).exec x τ (σ r) = P.exec x (τ ∘ σ) r) ∧
      (∀ r' : ρ', (∀ r : ρ, σ r ≠ r') → (P.mapReg σ hσ).exec x τ r' = τ r') := by
  rcases P with ⟨l⟩
  induction l generalizing τ with
  | nil => exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  | cons ins rest ih =>
    have hstep1 : (Program.mk (ins :: rest) |>.mapReg σ hσ).exec x τ =
        ((Program.mk rest).mapReg σ hσ).exec x ((ins.mapReg σ hσ).exec x τ) := rfl
    have hstep2 : (Program.mk (ins :: rest)).exec x (τ ∘ σ) =
        (Program.mk rest).exec x (ins.exec x (τ ∘ σ)) := rfl
    obtain ⟨ih1, ih2⟩ := ih ((ins.mapReg σ hσ).exec x τ)
    constructor
    · intro r
      rw [hstep1, hstep2, ih1 r, Instr.exec_mapReg_comp σ hσ]
    · intro r' hr'
      rw [hstep1, ih2 r' hr', Instr.exec_mapReg, Function.update_of_ne (hr' ins.target).symm]

/-- Reindexes input coordinates of a program along `φ : ι → ι'`. -/
def mapInput (φ : ι → ι') (P : Program R ι ρ) : Program R ι' ρ :=
  ⟨P.instrs.map (Instr.mapInput φ)⟩

@[simp, grind =]
lemma length_mapInput (φ : ι → ι') (P : Program R ι ρ) :
    (P.mapInput φ).length = P.length := by
  simp [mapInput, length_def]

@[simp, grind =]
lemma exec_mapInput [CommRing R] [DecidableEq ρ] (φ : ι → ι') (P : Program R ι ρ)
    (x : ι' → R) (τ : ρ → R) :
    (P.mapInput φ).exec x τ = P.exec (x ∘ φ) τ := by
  rcases P with ⟨l⟩
  induction l generalizing τ with
  | nil => rfl
  | cons ins rest ih =>
    change ((Program.mk rest).mapInput φ).exec x ((ins.mapInput φ).exec x τ) =
      (Program.mk rest).exec (x ∘ φ) (ins.exec (x ∘ φ) τ)
    rw [Instr.exec_mapInput, ih]

/-- Pushes a transparent register program forward along a ring homomorphism `f : R →+* S`. -/
def mapRing [CommRing R] [CommRing S] (f : R →+* S) (P : Program R ι ρ) : Program S ι ρ :=
  ⟨P.instrs.map (Instr.mapRing f)⟩

@[simp, grind =]
lemma length_mapRing [CommRing R] [CommRing S] (f : R →+* S) (P : Program R ι ρ) :
    (P.mapRing f).length = P.length := by
  simp [mapRing, length_def]

@[simp, grind =]
lemma mapRing_append [CommRing R] [CommRing S] (f : R →+* S) (P Q : Program R ι ρ) :
    (P.append Q).mapRing f = (P.mapRing f).append (Q.mapRing f) := by
  ext; simp [mapRing, append_def]

@[simp, grind =]
lemma mapRing_inv [CommRing R] [CommRing S] (f : R →+* S) (P : Program R ι ρ) :
    (P.mapRing f).inv = P.inv.mapRing f := by
  ext; simp [mapRing, inv_def, List.map_reverse, List.map_map, Function.comp_def]

/-- Executing `P.mapRing f` on `(f ∘ x, f ∘ τ)` equals `f ∘ P.exec x τ`. -/
theorem exec_mapRing [CommRing R] [CommRing S] [DecidableEq ρ] (f : R →+* S)
    (P : Program R ι ρ) (x : ι → R) (τ : ρ → R) :
    (P.mapRing f).exec (f ∘ x) (f ∘ τ) = f ∘ P.exec x τ := by
  rcases P with ⟨l⟩
  induction l generalizing τ with
  | nil => rfl
  | cons ins rest ih =>
    change ((Program.mk rest).mapRing f).exec (f ∘ x) ((ins.mapRing f).exec (f ∘ x) (f ∘ τ)) =
      f ∘ (Program.mk rest).exec x (ins.exec x τ)
    rw [Instr.exec_mapRing, ih]

end Core

/-! ### Transparent Computation Predicate and Linear Closure -/

section Computes

variable {R S ι ι' ρ ρ' : Type*}

/-- Elementary program adding constant `c` to register `o`. -/
@[expose]
def constProg (o : ρ) (c : R) : Program R ι ρ := .single (.addConst o c)

/-- Elementary program adding `c * x k` to register `o`. -/
@[expose]
def inputProg (o : ρ) (c : R) (k : ι) : Program R ι ρ := .single (.addInput o c k)

/-- Elementary program adding `c * r_j` to register `o` (`o ≠ j`). -/
@[expose]
def regAddProg (o : ρ) (c : R) (j : ρ) (hoj : o ≠ j) : Program R ι ρ :=
  .single (.addReg o c j hoj)

@[simp, grind =] lemma length_constProg (o : ρ) (c : R) :
    (constProg (ι := ι) o c).length = 1 := by rfl

@[simp, grind =] lemma length_inputProg (o : ρ) (c : R) (k : ι) :
    (inputProg (ρ := ρ) o c k).length = 1 := by rfl

@[simp, grind =] lemma length_regAddProg (o : ρ) (c : R) (j : ρ) (hoj : o ≠ j) :
    (regAddProg (ι := ι) o c j hoj).length = 1 := by rfl

variable [CommRing R] [DecidableEq ρ]

/-- `P.Computes o f` means that for every input `x : ι → R` and every arbitrary initial register
state `τ : ρ → R`, executing `P` adds `f x` to register `o` while restoring every other register
`r ≠ o` to its initial value `τ r`. -/
def Computes (P : Program R ι ρ) (o : ρ) (f : (ι → R) → R) : Prop :=
  ∀ (x : ι → R) (τ : ρ → R), P.exec x τ = Function.update τ o (τ o + f x)

/-- Definitional unfolding of `Program.Computes`. -/
lemma computes_def (P : Program R ι ρ) (o : ρ) (f : (ι → R) → R) :
    P.Computes o f = ∀ (x : ι → R) (τ : ρ → R), P.exec x τ = Function.update τ o (τ o + f x) := by
  rfl

/-- Unfolded execution law for a transparent program satisfying `P.Computes o f`. -/
theorem Computes.exec_eq {P : Program R ι ρ} {o : ρ} {f : (ι → R) → R}
    (hP : P.Computes o f) (x : ι → R) (τ : ρ → R) :
    P.exec x τ = Function.update τ o (τ o + f x) :=
  hP x τ

/-- Constructor for `Program.Computes` from the pointwise execution law. -/
theorem Computes.of_exec_eq {P : Program R ι ρ} {o : ρ} {f : (ι → R) → R}
    (h : ∀ (x : ι → R) (τ : ρ → R), P.exec x τ = Function.update τ o (τ o + f x)) :
    P.Computes o f :=
  h

/-- `P.ComputesScaled o c f` means `P` transparently adds `c * f x` to register `o`. -/
def ComputesScaled (P : Program R ι ρ) (o : ρ) (c : R) (f : (ι → R) → R) : Prop :=
  P.Computes o (fun x ↦ c * f x)

/-- Definitional unfolding of `Program.ComputesScaled`. -/
lemma computesScaled_def (P : Program R ι ρ) (o : ρ) (c : R) (f : (ι → R) → R) :
    P.ComputesScaled o c f = P.Computes o (fun x ↦ c * f x) := by rfl

/-- If `P` transparently computes `f` into `o`, then every auxiliary register `r ≠ o` is restored
exactly to `τ r`. -/
theorem Computes.restore_aux {P : Program R ι ρ} {o : ρ} {f : (ι → R) → R}
    (hP : P.Computes o f) (x : ι → R) (τ : ρ → R) {r : ρ} (hr : r ≠ o) :
    P.exec x τ r = τ r := by
  rw [hP x τ, Function.update_of_ne hr]

/-- If `P` transparently computes `f` into `o`, then the output register becomes `τ o + f x`. -/
theorem Computes.output_eq {P : Program R ι ρ} {o : ρ} {f : (ι → R) → R}
    (hP : P.Computes o f) (x : ι → R) (τ : ρ → R) :
    P.exec x τ o = τ o + f x := by
  rw [hP x τ, Function.update_self]

/-- Starting from the zero state, `P.exec x 0 o = f x`. -/
theorem Computes.eval_zero {P : Program R ι ρ} {o : ρ} {f : (ι → R) → R}
    (hP : P.Computes o f) (x : ι → R) :
    P.exec x 0 o = f x := by
  rw [hP.output_eq, Pi.zero_apply, zero_add]

/-- The empty program transparently computes the zero function into any register `o`. -/
theorem Computes.zero (o : ρ) :
    (Program.nil : Program R ι ρ).Computes o (fun _ ↦ 0) := by
  intro x τ
  simp [Function.update_eq_self]

/-- `constProg o c` transparently computes the constant function `fun _ ↦ c` into `o`. -/
theorem Computes.const (o : ρ) (c : R) :
    (constProg (ι := ι) o c).Computes o (fun _ ↦ c) := by
  intro x τ
  rfl

/-- `inputProg o c k` transparently computes `fun x ↦ c * x k` into `o`. -/
theorem Computes.input (o : ρ) (c : R) (k : ι) :
    (inputProg (ρ := ρ) o c k).Computes o (fun x ↦ c * x k) := by
  intro x τ
  rfl

/-- Function extensionality congruence for `Program.Computes`. -/
theorem Computes.congr {P : Program R ι ρ} {o : ρ} {f g : (ι → R) → R}
    (hP : P.Computes o f) (hfg : ∀ x, f x = g x) : P.Computes o g := by
  intro x τ
  rw [← hfg x, hP x τ]

/-- Syntactic inversion negates the transparently computed function. -/
theorem Computes.inv {P : Program R ι ρ} {o : ρ} {f : (ι → R) → R}
    (hP : P.Computes o f) : P.inv.Computes o (fun x ↦ -f x) := by
  intro x τ
  let τ' : ρ → R := Function.update τ o (τ o + -f x)
  have hfwd : P.exec x τ' = τ := by
    rw [hP x τ', Function.update_idem]
    simp only [τ', Function.update_self, neg_add_cancel_right, Function.update_eq_self]
  calc
    P.inv.exec x τ = P.inv.exec x (P.exec x τ') := by rw [hfwd]
    _ = τ' := exec_inv_left P x τ'

/-- Sequential concatenation adds transparently computed functions targeting the same register. -/
theorem Computes.add {P Q : Program R ι ρ} {o : ρ} {f g : (ι → R) → R}
    (hP : P.Computes o f) (hQ : Q.Computes o g) :
    (P.append Q).Computes o (fun x ↦ f x + g x) := by
  intro x τ
  rw [exec_append, hP x τ, hQ x, Function.update_idem, Function.update_self, add_assoc]

/-- Concatenating `P` with `Q.inv` subtracts transparently computed functions. -/
theorem Computes.sub {P Q : Program R ι ρ} {o : ρ} {f g : (ι → R) → R}
    (hP : P.Computes o f) (hQ : Q.Computes o g) :
    (P.append Q.inv).Computes o (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hP.add hQ.inv

/-- Concatenating a list of transparent programs computes the sum of their target functions. -/
theorem Computes.sumList {o : ρ} (entries : List (Program R ι ρ × ((ι → R) → R)))
    (h : ∀ e ∈ entries, e.1.Computes o e.2) :
    (concatList (entries.map Prod.fst)).Computes o
      (fun x ↦ (entries.map (fun e ↦ e.2 x)).sum) := by
  induction entries with
  | nil => exact Computes.zero o
  | cons e rest ih =>
    simp only [List.map_cons, concatList_cons, List.sum_cons]
    exact (h e (by simp)).add (ih (fun e' he' ↦ h e' (by simp [he'])))

/-- Injective register renaming preserves transparent computation. -/
theorem Computes.mapReg [DecidableEq ρ'] (σ : ρ → ρ') (hσ : Function.Injective σ)
    {P : Program R ι ρ} {o : ρ} {f : (ι → R) → R} (hP : P.Computes o f) :
    (P.mapReg σ hσ).Computes (σ o) f := by
  intro x τ
  obtain ⟨h1, h2⟩ := Program.exec_mapReg σ hσ P x τ
  funext r'
  by_cases hr : r' = σ o
  · subst hr
    rw [h1 o, hP x (τ ∘ σ), Function.update_self, Function.update_self]; rfl
  · rw [Function.update_of_ne hr]
    by_cases hmem : ∃ r : ρ, σ r = r'
    · obtain ⟨r, rfl⟩ := hmem
      have hro : r ≠ o := fun h ↦ hr (congrArg σ h)
      rw [h1 r, hP x (τ ∘ σ), Function.update_of_ne hro]; rfl
    · push Not at hmem
      exact h2 r' hmem

/-- Input reindexing pulls back the transparently computed function along `φ`. -/
theorem Computes.mapInput (φ : ι → ι') {P : Program R ι ρ} {o : ρ} {f : (ι → R) → R}
    (hP : P.Computes o f) :
    (P.mapInput φ).Computes o (fun x ↦ f (x ∘ φ)) := by
  intro x τ
  rw [exec_mapInput, hP (x ∘ φ) τ]

/-- Ring homomorphism pushforward for a program computing a function `f` that commutes with `φ`. -/
theorem Computes.mapRing [CommRing S] (φ : R →+* S) {P : Program R ι ρ} {o : ρ}
    {f : (ι → R) → R} (hP : P.Computes o f) (x : ι → R) (τ : ρ → R) :
    (P.mapRing φ).exec (φ ∘ x) (φ ∘ τ) =
      Function.update (φ ∘ τ) o (φ (τ o) + φ (f x)) := by
  rw [exec_mapRing, hP x τ]
  funext r
  by_cases h : r = o
  · subst h; simp
  · simp [Function.update_of_ne h]

end Computes

end Program

/-! ### Non-Vacuity Examples -/

private example :
    let P : Program ℤ (Fin 2) (Fin 3) :=
      (Program.inputProg 0 2 0).append (Program.inputProg 0 3 1)
    P.Computes 0 (fun x ↦ 2 * x 0 + 3 * x 1) ∧ P.length = 2 := by
  refine ⟨?_, rfl⟩
  exact (Program.Computes.input 0 2 0).add (Program.Computes.input 0 3 1)

private example (m : ℕ) (x : Fin 1 → ZMod m) (τ : Fin 2 → ZMod m) :
    let I : Instr (ZMod m) (Fin 1) (Fin 2) := .addReg 0 5 1 (by decide)
    I.inv.exec x (I.exec x τ) = τ :=
  Instr.exec_inv_left _ x τ

end PaperLib.Computability.Catalytic

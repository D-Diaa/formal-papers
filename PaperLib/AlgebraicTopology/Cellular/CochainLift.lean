/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cellular.CubicLattice

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Integer Lifts and Coboundary-Fixing Cochains on the Cubic Lattice

This module develops the universe-polymorphic theory of mod-`k` reduction, canonical integer
lifts `ℤ/kℤ → {0, ..., k - 1} ⊂ ℤ` for cochains and finitely supported chains, the sum-fixing
`2`-cocycle `Σ(a, b)`, and the cellular coboundary-fixing cochains `Δ_d(a)` on the
three-dimensional cubic lattice `AlgebraicTopology.CubicLattice`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.AlgebraicTopology.CubicLattice.modReduce`,
  `PaperLib.AlgebraicTopology.CubicLattice.modReduceHom`,
  `PaperLib.AlgebraicTopology.CubicLattice.modReduceFinsupp`,
  `PaperLib.AlgebraicTopology.CubicLattice.modReduceFinsuppHom`: pointwise mod-`k` reduction maps
  and additive homomorphisms on integer cochains and finitely supported integer chains.
- `PaperLib.AlgebraicTopology.CubicLattice.valLift`,
  `PaperLib.AlgebraicTopology.CubicLattice.valLiftFinsupp`: canonical integer lifts
  `ZMod k → {0, ..., k - 1} ⊂ ℤ` on cochains and finitely supported chains.
- `PaperLib.AlgebraicTopology.CubicLattice.sumFix`: sum-fixing `2`-cocycle `Σ(a, b)` measuring
  the carry failure of `valLift` under addition in `ZMod k`.
- `PaperLib.AlgebraicTopology.CubicLattice.cobdryFix0`,
  `PaperLib.AlgebraicTopology.CubicLattice.cobdryFix1`,
  `PaperLib.AlgebraicTopology.CubicLattice.cobdryFix2`: degree-`0`, degree-`1`, and degree-`2`
  coboundary-fixing integer cochains `Δ_d(a)` on the cubic lattice.

## Main results

- `PaperLib.AlgebraicTopology.CubicLattice.modReduce_valLift`,
  `PaperLib.AlgebraicTopology.CubicLattice.modReduceFinsupp_valLiftFinsupp`,
  `PaperLib.AlgebraicTopology.CubicLattice.modReduce_pairing`,
  `PaperLib.AlgebraicTopology.CubicLattice.pairing_valLift_cast`: reduction-lift cancellation and
  pairing compatibility.
- `PaperLib.AlgebraicTopology.CubicLattice.valLift_nonneg`,
  `PaperLib.AlgebraicTopology.CubicLattice.valLift_lt`,
  `PaperLib.AlgebraicTopology.CubicLattice.support_valLift`,
  `PaperLib.AlgebraicTopology.CubicLattice.finite_support_valLift`,
  `PaperLib.AlgebraicTopology.CubicLattice.support_valLiftFinsupp`: range bounds and support
  preservation for canonical integer lifts.
- `PaperLib.AlgebraicTopology.CubicLattice.dvd_valLift_sub_of_modReduce_eq`,
  `PaperLib.AlgebraicTopology.CubicLattice.dvd_valLift_add_sub`,
  `PaperLib.AlgebraicTopology.CubicLattice.valLift_add_eq`,
  `PaperLib.AlgebraicTopology.CubicLattice.sumFix_eq_zero_or_neg_one`,
  `PaperLib.AlgebraicTopology.CubicLattice.sumFix_comm`,
  `PaperLib.AlgebraicTopology.CubicLattice.sumFix_cocycle`,
  `PaperLib.AlgebraicTopology.CubicLattice.finite_support_sumFix`: divisibility, addition
  decomposition, range dichotomy, symmetry, `2`-cocycle identity, and finite-support closure for
  `sumFix`.
- `PaperLib.AlgebraicTopology.CubicLattice.modReduce_cobdry0`,
  `PaperLib.AlgebraicTopology.CubicLattice.modReduce_cobdry1`,
  `PaperLib.AlgebraicTopology.CubicLattice.modReduce_cobdry2`,
  `PaperLib.AlgebraicTopology.CubicLattice.modReduceFinsupp_bdryChain1`,
  `PaperLib.AlgebraicTopology.CubicLattice.modReduceFinsupp_bdryChain2`,
  `PaperLib.AlgebraicTopology.CubicLattice.modReduceFinsupp_bdryChain3`: mod-`k` compatibility
  with cellular boundaries and coboundaries.
- `PaperLib.AlgebraicTopology.CubicLattice.valLift_cobdry0_eq`,
  `PaperLib.AlgebraicTopology.CubicLattice.valLift_cobdry1_eq`,
  `PaperLib.AlgebraicTopology.CubicLattice.valLift_cobdry2_eq`,
  `PaperLib.AlgebraicTopology.CubicLattice.valLift_add_cobdry0_eq`,
  `PaperLib.AlgebraicTopology.CubicLattice.valLift_add_cobdry1_eq`,
  `PaperLib.AlgebraicTopology.CubicLattice.valLift_add_cobdry2_eq`,
  `PaperLib.AlgebraicTopology.CubicLattice.cobdryFix0_eq_zero_or_one`,
  `PaperLib.AlgebraicTopology.CubicLattice.cobdry1_cobdryFix0`,
  `PaperLib.AlgebraicTopology.CubicLattice.cobdry2_cobdryFix1`: coboundary-lift decompositions,
  gauge-shift identities, `{0, 1}` dichotomy for `Δ₀`, and coboundary relations.
- `PaperLib.AlgebraicTopology.CubicLattice.finite_support_cobdry0`,
  `PaperLib.AlgebraicTopology.CubicLattice.finite_support_cobdry1`,
  `PaperLib.AlgebraicTopology.CubicLattice.finite_support_cobdry2`,
  `PaperLib.AlgebraicTopology.CubicLattice.finite_support_cobdryFix0`,
  `PaperLib.AlgebraicTopology.CubicLattice.finite_support_cobdryFix1`,
  `PaperLib.AlgebraicTopology.CubicLattice.finite_support_cobdryFix2`: finite-support closure for
  coboundaries and coboundary-fixing cochains.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press, Ch.
  3, §§3.1, 3.E, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

cubic lattice, cellular cochains, integer lift, Bockstein, modular reduction, finite support
-/

public section

universe u v

namespace PaperLib.AlgebraicTopology.CubicLattice

open _root_.AlgebraicTopology.CubicLattice

/-! ### 1. Cochain Reduction, Canonical Integer Lifts, and Sum-Fixing Cocycle -/

section CochainReduction

variable {α : Type u}

/-- Pointwise reduction modulo `k` of an integer-valued cochain. -/
def modReduce (k : ℕ) (A : α → ℤ) : α → ZMod k := fun x ↦ (A x : ZMod k)

/-- Definitional expansion of `PaperLib.AlgebraicTopology.CubicLattice.modReduce`. -/
theorem modReduce_def (k : ℕ) (A : α → ℤ) :
    modReduce k A = fun x ↦ (A x : ZMod k) := by rfl

/-- Pointwise evaluation of `PaperLib.AlgebraicTopology.CubicLattice.modReduce`. -/
theorem modReduce_apply (k : ℕ) (A : α → ℤ) (x : α) :
    modReduce k A x = (A x : ZMod k) := by rfl

/-- Pointwise mod-`k` reduction of the zero cochain is zero. -/
@[simp] theorem modReduce_zero (k : ℕ) : modReduce k (0 : α → ℤ) = 0 := by
  funext x; simp [modReduce_apply]

/-- Pointwise mod-`k` reduction preserves addition of cochains. -/
@[simp] theorem modReduce_add (k : ℕ) (A B : α → ℤ) :
    modReduce k (A + B) = modReduce k A + modReduce k B := by
  funext x; simp [modReduce_apply]

/-- Pointwise mod-`k` reduction preserves subtraction of cochains. -/
@[simp] theorem modReduce_sub (k : ℕ) (A B : α → ℤ) :
    modReduce k (A - B) = modReduce k A - modReduce k B := by
  funext x; simp [modReduce_apply]

/-- Pointwise mod-`k` reduction preserves negation of cochains. -/
@[simp] theorem modReduce_neg (k : ℕ) (A : α → ℤ) :
    modReduce k (-A) = -modReduce k A := by
  funext x; simp [modReduce_apply]

/-- Pointwise mod-`k` reduction preserves `ℤ`-scalar multiplication. -/
theorem modReduce_zsmul (k : ℕ) (n : ℤ) (A : α → ℤ) :
    modReduce k (n • A) = n • modReduce k A := by
  funext x; simp [modReduce_apply]

/-- Pointwise mod-`k` reduction annihilates multiples of `k`. -/
theorem modReduce_natCast_smul (k : ℕ) (A : α → ℤ) :
    modReduce k ((k : ℤ) • A) = 0 := by
  funext x; simp [modReduce_apply]

/-- Pointwise reduction modulo `k` as an additive group homomorphism `(α → ℤ) →+ (α → ZMod k)`. -/
def modReduceHom (k : ℕ) : (α → ℤ) →+ (α → ZMod k) :=
  (Int.castAddHom (ZMod k)).compLeft α

/-- Definitional expansion of `PaperLib.AlgebraicTopology.CubicLattice.modReduceHom`. -/
theorem modReduceHom_def (k : ℕ) :
    (modReduceHom k : (α → ℤ) →+ (α → ZMod k)) =
      ⟨⟨modReduce k, modReduce_zero k⟩, modReduce_add k⟩ := by rfl

/-- Evaluation of `modReduceHom k` agrees with `modReduce k`. -/
@[simp] theorem modReduceHom_apply (k : ℕ) (A : α → ℤ) :
    modReduceHom k A = modReduce k A := by rfl

/-- Reduction modulo `k` on finitely supported integer chains `α →₀ ℤ`. -/
noncomputable def modReduceFinsupp (k : ℕ) (x : α →₀ ℤ) : α →₀ ZMod k :=
  Finsupp.mapRange (fun z : ℤ ↦ (z : ZMod k)) (by simp) x

/-- Definitional expansion of `PaperLib.AlgebraicTopology.CubicLattice.modReduceFinsupp`. -/
theorem modReduceFinsupp_def (k : ℕ) (x : α →₀ ℤ) :
    modReduceFinsupp k x = Finsupp.mapRange (fun z : ℤ ↦ (z : ZMod k)) (by simp) x := by rfl

/-- Pointwise evaluation of `PaperLib.AlgebraicTopology.CubicLattice.modReduceFinsupp`. -/
theorem modReduceFinsupp_apply (k : ℕ) (x : α →₀ ℤ) (i : α) :
    modReduceFinsupp k x i = (x i : ZMod k) := by
  rw [modReduceFinsupp_def, Finsupp.mapRange_apply]

/-- Reduction modulo `k` on finitely supported chains as an additive homomorphism. -/
noncomputable def modReduceFinsuppHom (k : ℕ) : (α →₀ ℤ) →+ (α →₀ ZMod k) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod k))

/-- Definitional expansion of `PaperLib.AlgebraicTopology.CubicLattice.modReduceFinsuppHom`. -/
theorem modReduceFinsuppHom_def (k : ℕ) :
    (modReduceFinsuppHom k : (α →₀ ℤ) →+ (α →₀ ZMod k)) =
      ⟨⟨modReduceFinsupp k, by ext i; simp [modReduceFinsupp_apply]⟩,
        by intro x y; ext i; simp [modReduceFinsupp_apply]⟩ := by rfl

/-- Evaluation of `modReduceFinsuppHom k` agrees with `modReduceFinsupp k`. -/
@[simp] theorem modReduceFinsuppHom_apply (k : ℕ) (x : α →₀ ℤ) :
    modReduceFinsuppHom k x = modReduceFinsupp k x := by rfl

/-- Reduction modulo `k` maps the zero chain to zero. -/
@[simp] theorem modReduceFinsupp_zero (k : ℕ) :
    modReduceFinsupp k (0 : α →₀ ℤ) = 0 :=
  (modReduceFinsuppHom k).map_zero

/-- Reduction modulo `k` preserves addition of finitely supported chains. -/
@[simp] theorem modReduceFinsupp_add (k : ℕ) (x y : α →₀ ℤ) :
    modReduceFinsupp k (x + y) = modReduceFinsupp k x + modReduceFinsupp k y :=
  (modReduceFinsuppHom k).map_add x y

/-- Reduction modulo `k` preserves subtraction of finitely supported chains. -/
@[simp] theorem modReduceFinsupp_sub (k : ℕ) (x y : α →₀ ℤ) :
    modReduceFinsupp k (x - y) = modReduceFinsupp k x - modReduceFinsupp k y :=
  (modReduceFinsuppHom k).map_sub x y

/-- Reduction modulo `k` preserves negation of finitely supported chains. -/
@[simp] theorem modReduceFinsupp_neg (k : ℕ) (x : α →₀ ℤ) :
    modReduceFinsupp k (-x) = -modReduceFinsupp k x :=
  (modReduceFinsuppHom k).map_neg x

/-- Reduction modulo `k` preserves `ℤ`-scalar multiplication on finitely supported chains. -/
@[simp] theorem modReduceFinsupp_zsmul (k : ℕ) (n : ℤ) (x : α →₀ ℤ) :
    modReduceFinsupp k (n • x) = n • modReduceFinsupp k x :=
  (modReduceFinsuppHom k).map_zsmul n x

/-- Reduction modulo `k` of a single generator `Finsupp.single i z`. -/
@[simp] theorem modReduceFinsupp_single (k : ℕ) (i : α) (z : ℤ) :
    modReduceFinsupp k (Finsupp.single i z) = Finsupp.single i (z : ZMod k) := by
  rw [modReduceFinsupp_def, Finsupp.mapRange_single]

/-- `modReduceFinsupp` commutes with `Finsupp.linearCombination` whenever it maps basis values
`b i` to `b' i`. -/
theorem modReduceFinsupp_linearCombination {β : Type*} {γ : Type*} (k : ℕ)
    (b : β → γ →₀ ℤ) (b' : β → γ →₀ ZMod k)
    (hb : ∀ i, modReduceFinsupp k (b i) = b' i) (x : β →₀ ℤ) :
    modReduceFinsupp k (Finsupp.linearCombination ℤ b x) =
      Finsupp.linearCombination (ZMod k) b' (modReduceFinsupp k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i z =>
    rw [Finsupp.linearCombination_single, modReduceFinsupp_zsmul, modReduceFinsupp_single,
      Finsupp.linearCombination_single, hb i]
    ext v
    simp [Finsupp.smul_apply]

/-- Canonical pairing commutes with mod-`k` reduction of cochains and chains. -/
theorem modReduce_pairing (k : ℕ) (A : α → ℤ) (x : α →₀ ℤ) :
    ((pairing A x : ℤ) : ZMod k) = pairing (modReduce k A) (modReduceFinsupp k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i z => simp [modReduce_apply]

/-- Canonical integer lift `ZMod k → {0, ..., k - 1} ⊂ ℤ` applied pointwise to a cochain. -/
def valLift (k : ℕ) (a : α → ZMod k) : α → ℤ := fun x ↦ ((a x).val : ℤ)

/-- Definitional expansion of `PaperLib.AlgebraicTopology.CubicLattice.valLift`. -/
theorem valLift_def (k : ℕ) (a : α → ZMod k) :
    valLift k a = fun x ↦ ((a x).val : ℤ) := by rfl

/-- Pointwise evaluation of `PaperLib.AlgebraicTopology.CubicLattice.valLift`. -/
theorem valLift_apply (k : ℕ) (a : α → ZMod k) (x : α) :
    valLift k a x = ((a x).val : ℤ) := by rfl

/-- Pointwise mod-`k` reduction is a left inverse to `valLift k` when `k ≠ 0`. -/
@[simp] theorem modReduce_valLift (k : ℕ) [NeZero k] (a : α → ZMod k) :
    modReduce k (valLift k a) = a := by
  funext x
  simp [modReduce_apply, valLift_apply]

/-- Casting a lifted entry `valLift k a x` back to `ZMod k` recovers `a x` when `k ≠ 0`. -/
@[simp] theorem intCast_valLift (k : ℕ) [NeZero k] (a : α → ZMod k) (x : α) :
    ((valLift k a x : ℤ) : ZMod k) = a x :=
  congrFun (modReduce_valLift k a) x

/-- Every entry of `valLift k a` is nonnegative. -/
theorem valLift_nonneg (k : ℕ) (a : α → ZMod k) (x : α) : 0 ≤ valLift k a x := by
  rw [valLift_apply]
  exact Int.natCast_nonneg _

/-- Every entry of `valLift k a` is strictly less than `k` when `k ≠ 0`. -/
theorem valLift_lt (k : ℕ) [NeZero k] (a : α → ZMod k) (x : α) : valLift k a x < k := by
  rw [valLift_apply]
  exact_mod_cast ZMod.val_lt (a x)

/-- Canonical lift of the zero cochain is zero. -/
@[simp] theorem valLift_zero (k : ℕ) : valLift k (0 : α → ZMod k) = 0 := by
  funext x; simp [valLift_apply]

/-- `valLift k a x = 0` holds if and only if `a x = 0`. -/
@[simp] theorem valLift_eq_zero_iff (k : ℕ) (a : α → ZMod k) (x : α) :
    valLift k a x = 0 ↔ a x = 0 := by
  simp [valLift_apply, ZMod.val_eq_zero]

/-- Support of `valLift k a` equals the support of `a`. -/
@[simp] theorem support_valLift (k : ℕ) (a : α → ZMod k) :
    Function.support (valLift k a) = Function.support a := by
  ext x
  simp [Function.mem_support]

/-- Finite support is preserved by `valLift`. -/
theorem finite_support_valLift (k : ℕ) {a : α → ZMod k} (ha : (Function.support a).Finite) :
    (Function.support (valLift k a)).Finite := by
  simpa [support_valLift] using ha

/-- Canonical integer lift of a finitely supported `ZMod k`-valued chain. -/
noncomputable def valLiftFinsupp (k : ℕ) (a : α →₀ ZMod k) : α →₀ ℤ :=
  Finsupp.mapRange (fun z : ZMod k ↦ (z.val : ℤ)) (by simp) a

/-- Definitional expansion of `PaperLib.AlgebraicTopology.CubicLattice.valLiftFinsupp`. -/
theorem valLiftFinsupp_def (k : ℕ) (a : α →₀ ZMod k) :
    valLiftFinsupp k a =
      Finsupp.mapRange (fun z : ZMod k ↦ (z.val : ℤ)) (by simp) a := by rfl

/-- Pointwise evaluation of `PaperLib.AlgebraicTopology.CubicLattice.valLiftFinsupp`. -/
theorem valLiftFinsupp_apply (k : ℕ) (a : α →₀ ZMod k) (x : α) :
    valLiftFinsupp k a x = ((a x).val : ℤ) := by
  rw [valLiftFinsupp_def, Finsupp.mapRange_apply]

/-- Casting a lifted coefficient `valLiftFinsupp k a x` back to `ZMod k` recovers `a x` when
`k ≠ 0`. -/
@[simp] theorem intCast_valLiftFinsupp (k : ℕ) [NeZero k] (a : α →₀ ZMod k) (x : α) :
    ((valLiftFinsupp k a x : ℤ) : ZMod k) = a x := by
  simp [valLiftFinsupp_apply]

/-- Coercing `valLiftFinsupp k a` to a function yields `valLift k a`. -/
@[norm_cast] theorem coe_valLiftFinsupp (k : ℕ) (a : α →₀ ZMod k) :
    (valLiftFinsupp k a : α → ℤ) = valLift k a := by
  funext x; simp [valLiftFinsupp_apply, valLift_apply]

/-- Canonical lift of the zero finitely supported chain is zero. -/
@[simp] theorem valLiftFinsupp_zero (k : ℕ) : valLiftFinsupp k (0 : α →₀ ZMod k) = 0 := by
  rw [valLiftFinsupp_def, Finsupp.mapRange_zero]

/-- Canonical lift of a single generator `Finsupp.single x z`. -/
@[simp] theorem valLiftFinsupp_single (k : ℕ) (x : α) (z : ZMod k) :
    valLiftFinsupp k (Finsupp.single x z) = Finsupp.single x (z.val : ℤ) := by
  rw [valLiftFinsupp_def, Finsupp.mapRange_single]

/-- Support of `valLiftFinsupp k a` equals the support of `a`. -/
@[simp] theorem support_valLiftFinsupp (k : ℕ) (a : α →₀ ZMod k) :
    (valLiftFinsupp k a).support = a.support := by
  ext x
  simp [valLiftFinsupp_apply, Finsupp.mem_support_iff, ZMod.val_eq_zero]

/-- Every entry of `valLiftFinsupp k a` is nonnegative. -/
theorem valLiftFinsupp_nonneg (k : ℕ) (a : α →₀ ZMod k) (x : α) :
    0 ≤ valLiftFinsupp k a x := by
  rw [valLiftFinsupp_apply]
  exact Int.natCast_nonneg _

/-- Every entry of `valLiftFinsupp k a` is strictly less than `k` when `k ≠ 0`. -/
theorem valLiftFinsupp_lt (k : ℕ) [NeZero k] (a : α →₀ ZMod k) (x : α) :
    valLiftFinsupp k a x < k := by
  rw [valLiftFinsupp_apply]
  exact_mod_cast ZMod.val_lt (a x)

/-- Reduction modulo `k` is a left inverse to `valLiftFinsupp k` when `k ≠ 0`. -/
@[simp] theorem modReduceFinsupp_valLiftFinsupp (k : ℕ) [NeZero k] (a : α →₀ ZMod k) :
    modReduceFinsupp k (valLiftFinsupp k a) = a := by
  ext x
  simp [modReduceFinsupp_apply]

/-- Pairing canonical integer lifts reduces modulo `k` to the `ZMod k` pairing. -/
theorem pairing_valLift_cast (k : ℕ) [NeZero k] (a : α → ZMod k) (x : α →₀ ZMod k) :
    ((pairing (valLift k a) (valLiftFinsupp k x) : ℤ) : ZMod k) = pairing a x := by
  rw [modReduce_pairing, modReduce_valLift, modReduceFinsupp_valLiftFinsupp]

/-- Sum-fixing `2`-cocycle `Σ(a, b)` measuring the carry failure of `valLift` under
pointwise addition in `ZMod k`. -/
def sumFix (k : ℕ) (a b : α → ZMod k) : α → ℤ :=
  fun x ↦ (valLift k (a + b) x - valLift k a x - valLift k b x) / (k : ℤ)

/-- Definitional expansion of `PaperLib.AlgebraicTopology.CubicLattice.sumFix`. -/
theorem sumFix_def (k : ℕ) (a b : α → ZMod k) :
    sumFix k a b =
      fun x ↦ (valLift k (a + b) x - valLift k a x - valLift k b x) / (k : ℤ) := by rfl

/-- Pointwise evaluation of `PaperLib.AlgebraicTopology.CubicLattice.sumFix`. -/
theorem sumFix_apply (k : ℕ) (a b : α → ZMod k) (x : α) :
    sumFix k a b x = (valLift k (a + b) x - valLift k a x - valLift k b x) / (k : ℤ) := by rfl

/-- Whenever `modReduce k A = a`, `k` divides the pointwise lift discrepancy `valLift k a x - A x`
for `k ≠ 0`. -/
theorem dvd_valLift_sub_of_modReduce_eq (k : ℕ) [NeZero k] {a : α → ZMod k} {A : α → ℤ}
    (h : modReduce k A = a) (x : α) : (k : ℤ) ∣ valLift k a x - A x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hA : ((A x : ℤ) : ZMod k) = a x := congrFun h x
  push_cast
  rw [intCast_valLift, hA, sub_self]

/-- The carry discrepancy `valLift k (a + b) x - valLift k a x - valLift k b x` is divisible by
`k` when `k ≠ 0`. -/
theorem dvd_valLift_add_sub (k : ℕ) [NeZero k] (a b : α → ZMod k) (x : α) :
    (k : ℤ) ∣ valLift k (a + b) x - valLift k a x - valLift k b x := by
  rw [sub_sub]
  exact dvd_valLift_sub_of_modReduce_eq k (a := a + b) (A := valLift k a + valLift k b)
    (by rw [modReduce_add, modReduce_valLift, modReduce_valLift]) x

/-- Pointwise decomposition of `valLift k (a + b)` via `sumFix k a b`. -/
theorem valLift_add_apply (k : ℕ) [NeZero k] (a b : α → ZMod k) (x : α) :
    valLift k (a + b) x = valLift k a x + valLift k b x + (k : ℤ) * sumFix k a b x := by
  rw [sumFix_apply, Int.mul_ediv_cancel' (dvd_valLift_add_sub k a b x)]
  ring

/-- Fundamental addition decomposition of `valLift` via the sum-fixing cocycle `sumFix`. -/
theorem valLift_add_eq (k : ℕ) [NeZero k] (a b : α → ZMod k) :
    valLift k (a + b) = valLift k a + valLift k b + (k : ℤ) • sumFix k a b := by
  funext x
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using valLift_add_apply k a b x

/-- Every entry of `sumFix k a b` equals `0` or `-1` when `k ≠ 0`. -/
theorem sumFix_eq_zero_or_neg_one (k : ℕ) [NeZero k] (a b : α → ZMod k) (x : α) :
    sumFix k a b x = 0 ∨ sumFix k a b x = -1 := by
  have hk : (0 : ℤ) < k := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have ha0 : 0 ≤ valLift k a x := valLift_nonneg k a x
  have ha1 : valLift k a x < k := valLift_lt k a x
  have hb0 : 0 ≤ valLift k b x := valLift_nonneg k b x
  have hb1 : valLift k b x < k := valLift_lt k b x
  have hab0 : 0 ≤ valLift k (a + b) x := valLift_nonneg k (a + b) x
  have hab1 : valLift k (a + b) x < k := valLift_lt k (a + b) x
  have heq := valLift_add_apply k a b x
  have hlow : -(2 : ℤ) * k < (k : ℤ) * sumFix k a b x := by linarith
  have hhigh : (k : ℤ) * sumFix k a b x < k := by linarith
  have hq_low : -(2 : ℤ) < sumFix k a b x := by nlinarith
  have hq_high : sumFix k a b x < 1 := by nlinarith
  omega

/-- `sumFix` is symmetric in its two cochain arguments. -/
theorem sumFix_comm (k : ℕ) (a b : α → ZMod k) : sumFix k a b = sumFix k b a := by
  funext x
  simp only [sumFix_apply, add_comm a b, sub_right_comm]

/-- `sumFix` vanishes when its first argument is zero. -/
@[simp] theorem sumFix_zero_left (k : ℕ) (b : α → ZMod k) : sumFix k 0 b = 0 := by
  funext x; simp [sumFix_apply]

/-- `sumFix` vanishes when its second argument is zero. -/
@[simp] theorem sumFix_zero_right (k : ℕ) (a : α → ZMod k) : sumFix k a 0 = 0 := by
  funext x; simp [sumFix_apply]

/-- `2`-cocycle identity for `sumFix`: `Σ(a, b) + Σ(a + b, c) = Σ(b, c) + Σ(a, b + c)`. -/
theorem sumFix_cocycle (k : ℕ) [NeZero k] (a b c : α → ZMod k) :
    sumFix k a b + sumFix k (a + b) c = sumFix k b c + sumFix k a (b + c) := by
  funext x
  have hk : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne k)
  apply mul_left_cancel₀ hk
  have h1 := valLift_add_apply k a b x
  have h2 := valLift_add_apply k (a + b) c x
  have h3 := valLift_add_apply k b c x
  have h4 := valLift_add_apply k a (b + c) x
  rw [add_assoc a b c] at h2
  simp only [Pi.add_apply]
  linarith

/-- Support of `sumFix k a b` is contained in `Function.support a ∪ Function.support b`. -/
theorem support_sumFix_subset (k : ℕ) (a b : α → ZMod k) :
    Function.support (sumFix k a b) ⊆ Function.support a ∪ Function.support b := by
  intro x hx
  by_contra hmem
  simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hmem
  rcases hmem with ⟨ha, hb⟩
  apply hx
  simp [sumFix_apply, valLift_apply, ha, hb]

/-- Finite support is preserved by `sumFix`. -/
theorem finite_support_sumFix (k : ℕ) {a b : α → ZMod k}
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite) :
    (Function.support (sumFix k a b)).Finite :=
  (ha.union hb).subset (support_sumFix_subset k a b)

end CochainReduction

/-! ### 2. Cubic Lattice Coboundary Reduction, Coboundary-Fixing Maps, and Finite Support -/

section CubicLatticeLift

variable {R : Type u} [AddCommGroup R] [One R]

/-- Mod-`k` reduction commutes with `cobdry0`. -/
theorem modReduce_cobdry0 (k : ℕ) (A : Cochain0 R ℤ) :
    modReduce k (cobdry0 A) = cobdry0 (modReduce k A) := by
  funext e; simp [modReduce_apply, cobdry0_apply]

/-- Mod-`k` reduction commutes with `cobdry1`. -/
theorem modReduce_cobdry1 (k : ℕ) (A : Cochain1 R ℤ) :
    modReduce k (cobdry1 A) = cobdry1 (modReduce k A) := by
  funext f; simp [modReduce_apply, cobdry1_apply]

/-- Mod-`k` reduction commutes with `cobdry2`. -/
theorem modReduce_cobdry2 (k : ℕ) (A : Cochain2 R ℤ) :
    modReduce k (cobdry2 A) = cobdry2 (modReduce k A) := by
  funext c; simp [modReduce_apply, cobdry2_apply]

/-- Mod-`k` reduction of finitely supported chains commutes with `bdryEdge`. -/
theorem modReduceFinsupp_bdryEdge (k : ℕ) (e : Edge R) :
    modReduceFinsupp k (bdryEdge ℤ e) = bdryEdge (ZMod k) e := by
  simp [bdryEdge_def]

/-- Mod-`k` reduction of finitely supported chains commutes with `bdryFace`. -/
theorem modReduceFinsupp_bdryFace (k : ℕ) (f : Face R) :
    modReduceFinsupp k (bdryFace ℤ f) = bdryFace (ZMod k) f := by
  simp [bdryFace_def]

/-- Mod-`k` reduction of finitely supported chains commutes with `bdryCube`. -/
theorem modReduceFinsupp_bdryCube (k : ℕ) (c : Cube R) :
    modReduceFinsupp k (bdryCube ℤ c) = bdryCube (ZMod k) c := by
  simp [bdryCube_def]

/-- Mod-`k` reduction commutes with the cellular boundary map `bdryChain1`. -/
theorem modReduceFinsupp_bdryChain1 (k : ℕ) (x : Edge R →₀ ℤ) :
    modReduceFinsupp k (bdryChain1 x) = bdryChain1 (modReduceFinsupp k x) := by
  rw [bdryChain1_def, bdryChain1_def]
  exact modReduceFinsupp_linearCombination k (bdryEdge ℤ) (bdryEdge (ZMod k))
    (modReduceFinsupp_bdryEdge k) x

/-- Mod-`k` reduction commutes with the cellular boundary map `bdryChain2`. -/
theorem modReduceFinsupp_bdryChain2 (k : ℕ) (y : Face R →₀ ℤ) :
    modReduceFinsupp k (bdryChain2 y) = bdryChain2 (modReduceFinsupp k y) := by
  rw [bdryChain2_def, bdryChain2_def]
  exact modReduceFinsupp_linearCombination k (bdryFace ℤ) (bdryFace (ZMod k))
    (modReduceFinsupp_bdryFace k) y

/-- Mod-`k` reduction commutes with the cellular boundary map `bdryChain3`. -/
theorem modReduceFinsupp_bdryChain3 (k : ℕ) (z : Cube R →₀ ℤ) :
    modReduceFinsupp k (bdryChain3 z) = bdryChain3 (modReduceFinsupp k z) := by
  rw [bdryChain3_def, bdryChain3_def]
  exact modReduceFinsupp_linearCombination k (bdryCube ℤ) (bdryCube (ZMod k))
    (modReduceFinsupp_bdryCube k) z

/-- Degree-`0` coboundary-fixing cochain `Δ₀(a) ∈ C¹(R; ℤ)`. -/
def cobdryFix0 (k : ℕ) (a : Cochain0 R (ZMod k)) : Cochain1 R ℤ :=
  fun e ↦ (valLift k (cobdry0 a) e - cobdry0 (valLift k a) e) / (k : ℤ)

/-- Definitional expansion of `PaperLib.AlgebraicTopology.CubicLattice.cobdryFix0`. -/
theorem cobdryFix0_def (k : ℕ) (a : Cochain0 R (ZMod k)) :
    cobdryFix0 k a =
      fun e ↦ (valLift k (cobdry0 a) e - cobdry0 (valLift k a) e) / (k : ℤ) := by rfl

/-- Pointwise evaluation of `PaperLib.AlgebraicTopology.CubicLattice.cobdryFix0`. -/
theorem cobdryFix0_apply (k : ℕ) (a : Cochain0 R (ZMod k)) (e : Edge R) :
    cobdryFix0 k a e = (valLift k (cobdry0 a) e - cobdry0 (valLift k a) e) / (k : ℤ) := by rfl

/-- `cobdryFix0` vanishes on the zero `0`-cochain. -/
@[simp] theorem cobdryFix0_zero (k : ℕ) :
    cobdryFix0 k (0 : Cochain0 R (ZMod k)) = 0 := by
  funext e; simp [cobdryFix0_apply, valLift_apply, cobdry0_apply]

/-- Degree-`1` coboundary-fixing cochain `Δ₁(a) ∈ C²(R; ℤ)`. -/
def cobdryFix1 (k : ℕ) (a : Cochain1 R (ZMod k)) : Cochain2 R ℤ :=
  fun f ↦ (valLift k (cobdry1 a) f - cobdry1 (valLift k a) f) / (k : ℤ)

/-- Definitional expansion of `PaperLib.AlgebraicTopology.CubicLattice.cobdryFix1`. -/
theorem cobdryFix1_def (k : ℕ) (a : Cochain1 R (ZMod k)) :
    cobdryFix1 k a =
      fun f ↦ (valLift k (cobdry1 a) f - cobdry1 (valLift k a) f) / (k : ℤ) := by rfl

/-- Pointwise evaluation of `PaperLib.AlgebraicTopology.CubicLattice.cobdryFix1`. -/
theorem cobdryFix1_apply (k : ℕ) (a : Cochain1 R (ZMod k)) (f : Face R) :
    cobdryFix1 k a f = (valLift k (cobdry1 a) f - cobdry1 (valLift k a) f) / (k : ℤ) := by rfl

/-- `cobdryFix1` vanishes on the zero `1`-cochain. -/
@[simp] theorem cobdryFix1_zero (k : ℕ) :
    cobdryFix1 k (0 : Cochain1 R (ZMod k)) = 0 := by
  funext f; simp [cobdryFix1_apply, valLift_apply, cobdry1_apply]

/-- Degree-`2` coboundary-fixing cochain `Δ₂(a) ∈ C³(R; ℤ)`. -/
def cobdryFix2 (k : ℕ) (a : Cochain2 R (ZMod k)) : Cochain3 R ℤ :=
  fun c ↦ (valLift k (cobdry2 a) c - cobdry2 (valLift k a) c) / (k : ℤ)

/-- Definitional expansion of `PaperLib.AlgebraicTopology.CubicLattice.cobdryFix2`. -/
theorem cobdryFix2_def (k : ℕ) (a : Cochain2 R (ZMod k)) :
    cobdryFix2 k a =
      fun c ↦ (valLift k (cobdry2 a) c - cobdry2 (valLift k a) c) / (k : ℤ) := by rfl

/-- Pointwise evaluation of `PaperLib.AlgebraicTopology.CubicLattice.cobdryFix2`. -/
theorem cobdryFix2_apply (k : ℕ) (a : Cochain2 R (ZMod k)) (c : Cube R) :
    cobdryFix2 k a c = (valLift k (cobdry2 a) c - cobdry2 (valLift k a) c) / (k : ℤ) := by rfl

/-- `cobdryFix2` vanishes on the zero `2`-cochain. -/
@[simp] theorem cobdryFix2_zero (k : ℕ) :
    cobdryFix2 k (0 : Cochain2 R (ZMod k)) = 0 := by
  funext c; simp [cobdryFix2_apply, valLift_apply, cobdry2_apply]

/-- `k` divides `valLift k (cobdry0 a) e - cobdry0 (valLift k a) e` when `k ≠ 0`. -/
theorem dvd_valLift_cobdry0_sub (k : ℕ) [NeZero k] (a : Cochain0 R (ZMod k)) (e : Edge R) :
    (k : ℤ) ∣ valLift k (cobdry0 a) e - cobdry0 (valLift k a) e :=
  dvd_valLift_sub_of_modReduce_eq k (by rw [modReduce_cobdry0, modReduce_valLift]) e

/-- `k` divides `valLift k (cobdry1 a) f - cobdry1 (valLift k a) f` when `k ≠ 0`. -/
theorem dvd_valLift_cobdry1_sub (k : ℕ) [NeZero k] (a : Cochain1 R (ZMod k)) (f : Face R) :
    (k : ℤ) ∣ valLift k (cobdry1 a) f - cobdry1 (valLift k a) f :=
  dvd_valLift_sub_of_modReduce_eq k (by rw [modReduce_cobdry1, modReduce_valLift]) f

/-- `k` divides `valLift k (cobdry2 a) c - cobdry2 (valLift k a) c` when `k ≠ 0`. -/
theorem dvd_valLift_cobdry2_sub (k : ℕ) [NeZero k] (a : Cochain2 R (ZMod k)) (c : Cube R) :
    (k : ℤ) ∣ valLift k (cobdry2 a) c - cobdry2 (valLift k a) c :=
  dvd_valLift_sub_of_modReduce_eq k (by rw [modReduce_cobdry2, modReduce_valLift]) c

/-- Pointwise decomposition of `valLift k (cobdry0 a)` via `cobdryFix0 k a`. -/
theorem valLift_cobdry0_apply (k : ℕ) [NeZero k] (a : Cochain0 R (ZMod k)) (e : Edge R) :
    valLift k (cobdry0 a) e = cobdry0 (valLift k a) e + (k : ℤ) * cobdryFix0 k a e := by
  rw [cobdryFix0_apply, Int.mul_ediv_cancel' (dvd_valLift_cobdry0_sub k a e)]
  ring

/-- Fundamental decomposition
`valLift k (cobdry0 a) = cobdry0 (valLift k a) + (k : ℤ) • cobdryFix0 k a`. -/
theorem valLift_cobdry0_eq (k : ℕ) [NeZero k] (a : Cochain0 R (ZMod k)) :
    valLift k (cobdry0 a) = cobdry0 (valLift k a) + (k : ℤ) • cobdryFix0 k a := by
  funext e
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using valLift_cobdry0_apply k a e

/-- Pointwise decomposition of `valLift k (cobdry1 a)` via `cobdryFix1 k a`. -/
theorem valLift_cobdry1_apply (k : ℕ) [NeZero k] (a : Cochain1 R (ZMod k)) (f : Face R) :
    valLift k (cobdry1 a) f = cobdry1 (valLift k a) f + (k : ℤ) * cobdryFix1 k a f := by
  rw [cobdryFix1_apply, Int.mul_ediv_cancel' (dvd_valLift_cobdry1_sub k a f)]
  ring

/-- Fundamental decomposition
`valLift k (cobdry1 a) = cobdry1 (valLift k a) + (k : ℤ) • cobdryFix1 k a`. -/
theorem valLift_cobdry1_eq (k : ℕ) [NeZero k] (a : Cochain1 R (ZMod k)) :
    valLift k (cobdry1 a) = cobdry1 (valLift k a) + (k : ℤ) • cobdryFix1 k a := by
  funext f
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using valLift_cobdry1_apply k a f

/-- Pointwise decomposition of `valLift k (cobdry2 a)` via `cobdryFix2 k a`. -/
theorem valLift_cobdry2_apply (k : ℕ) [NeZero k] (a : Cochain2 R (ZMod k)) (c : Cube R) :
    valLift k (cobdry2 a) c = cobdry2 (valLift k a) c + (k : ℤ) * cobdryFix2 k a c := by
  rw [cobdryFix2_apply, Int.mul_ediv_cancel' (dvd_valLift_cobdry2_sub k a c)]
  ring

/-- Fundamental decomposition
`valLift k (cobdry2 a) = cobdry2 (valLift k a) + (k : ℤ) • cobdryFix2 k a`. -/
theorem valLift_cobdry2_eq (k : ℕ) [NeZero k] (a : Cochain2 R (ZMod k)) :
    valLift k (cobdry2 a) = cobdry2 (valLift k a) + (k : ℤ) • cobdryFix2 k a := by
  funext c
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using valLift_cobdry2_apply k a c

/-- Gauge-shift lift decomposition in degree `1`:
`valLift k (a + δ s) = valLift k a + δ(valLift k s) + k • (Δ₀(s) + Σ(a, δ s))`. -/
theorem valLift_add_cobdry0_eq (k : ℕ) [NeZero k]
    (a : Cochain1 R (ZMod k)) (s : Cochain0 R (ZMod k)) :
    valLift k (a + cobdry0 s) =
      valLift k a + cobdry0 (valLift k s) +
        (k : ℤ) • (cobdryFix0 k s + sumFix k a (cobdry0 s)) := by
  rw [valLift_add_eq, valLift_cobdry0_eq, smul_add]
  funext e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Gauge-shift lift decomposition in degree `2`:
`valLift k (a + δ s) = valLift k a + δ(valLift k s) + k • (Δ₁(s) + Σ(a, δ s))`. -/
theorem valLift_add_cobdry1_eq (k : ℕ) [NeZero k]
    (a : Cochain2 R (ZMod k)) (s : Cochain1 R (ZMod k)) :
    valLift k (a + cobdry1 s) =
      valLift k a + cobdry1 (valLift k s) +
        (k : ℤ) • (cobdryFix1 k s + sumFix k a (cobdry1 s)) := by
  rw [valLift_add_eq, valLift_cobdry1_eq, smul_add]
  funext f
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Gauge-shift lift decomposition in degree `3`:
`valLift k (a + δ s) = valLift k a + δ(valLift k s) + k • (Δ₂(s) + Σ(a, δ s))`. -/
theorem valLift_add_cobdry2_eq (k : ℕ) [NeZero k]
    (a : Cochain3 R (ZMod k)) (s : Cochain2 R (ZMod k)) :
    valLift k (a + cobdry2 s) =
      valLift k a + cobdry2 (valLift k s) +
        (k : ℤ) • (cobdryFix2 k s + sumFix k a (cobdry2 s)) := by
  rw [valLift_add_eq, valLift_cobdry2_eq, smul_add]
  funext c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Every entry of `cobdryFix0 k a` equals `0` or `1` when `k ≠ 0`. -/
theorem cobdryFix0_eq_zero_or_one (k : ℕ) [NeZero k] (a : Cochain0 R (ZMod k)) (e : Edge R) :
    cobdryFix0 k a e = 0 ∨ cobdryFix0 k a e = 1 := by
  have hk : (0 : ℤ) < k := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have h1 : 0 ≤ valLift k a (e.base + basisDir e.dir) := valLift_nonneg k a _
  have h2 : valLift k a (e.base + basisDir e.dir) < k := valLift_lt k a _
  have h3 : 0 ≤ valLift k a e.base := valLift_nonneg k a _
  have h4 : valLift k a e.base < k := valLift_lt k a _
  have h5 : 0 ≤ valLift k (cobdry0 a) e := valLift_nonneg k (cobdry0 a) e
  have h6 : valLift k (cobdry0 a) e < k := valLift_lt k (cobdry0 a) e
  have heq := valLift_cobdry0_apply k a e
  rw [cobdry0_apply] at heq
  have hlow : -(k : ℤ) < (k : ℤ) * cobdryFix0 k a e := by linarith
  have hhigh : (k : ℤ) * cobdryFix0 k a e < 2 * (k : ℤ) := by linarith
  have hq_low : -(1 : ℤ) < cobdryFix0 k a e := by nlinarith
  have hq_high : cobdryFix0 k a e < 2 := by nlinarith
  omega

private theorem cobdry_cobdryFix_aux {α₁ α₂ : Type*} (k : ℕ) [NeZero k]
    (dInt : (α₁ → ℤ) → α₂ → ℤ) (d0Val : α₁ → ℤ) (fix0 : α₁ → ℤ)
    (liftedD0 : α₁ → ℤ) (fix1 : α₂ → ℤ)
    (hZero : dInt d0Val = 0)
    (hLin : ∀ c, dInt (d0Val + (k : ℤ) • fix0) c = dInt d0Val c + (k : ℤ) * dInt fix0 c)
    (hLift0 : liftedD0 = d0Val + (k : ℤ) • fix0)
    (hLift1 : ∀ c, 0 = dInt liftedD0 c + (k : ℤ) * fix1 c) :
    dInt fix0 = -fix1 := by
  funext c
  have hk : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne k)
  apply mul_left_cancel₀ hk
  have h1 := hLift1 c
  rw [hLift0, hLin, hZero, Pi.zero_apply, zero_add] at h1
  simp only [Pi.neg_apply]
  linarith

/-- Coboundary relation `cobdry1 (cobdryFix0 k a) = -cobdryFix1 k (cobdry0 a)` when `k ≠ 0`. -/
theorem cobdry1_cobdryFix0 (k : ℕ) [NeZero k] (a : Cochain0 R (ZMod k)) :
    cobdry1 (cobdryFix0 k a) = -cobdryFix1 k (cobdry0 a) :=
  cobdry_cobdryFix_aux k cobdry1 (cobdry0 (valLift k a)) (cobdryFix0 k a)
    (valLift k (cobdry0 a)) (cobdryFix1 k (cobdry0 a))
    (cobdry1_cobdry0_eq_zero (valLift k a))
    (fun f ↦ by simp only [cobdry1_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    (valLift_cobdry0_eq k a)
    (fun f ↦ by simpa [cobdry1_cobdry0_eq_zero, valLift_zero] using
      valLift_cobdry1_apply k (cobdry0 a) f)

/-- Coboundary relation `cobdry2 (cobdryFix1 k a) = -cobdryFix2 k (cobdry1 a)` when `k ≠ 0`. -/
theorem cobdry2_cobdryFix1 (k : ℕ) [NeZero k] (a : Cochain1 R (ZMod k)) :
    cobdry2 (cobdryFix1 k a) = -cobdryFix2 k (cobdry1 a) :=
  cobdry_cobdryFix_aux k cobdry2 (cobdry1 (valLift k a)) (cobdryFix1 k a)
    (valLift k (cobdry1 a)) (cobdryFix2 k (cobdry1 a))
    (cobdry2_cobdry1_eq_zero (valLift k a))
    (fun c ↦ by simp only [cobdry2_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
    (valLift_cobdry1_eq k a)
    (fun c ↦ by simpa [cobdry2_cobdry1_eq_zero, valLift_zero] using
      valLift_cobdry2_apply k (cobdry1 a) c)

/-- Finite support is preserved by `cobdry0`. -/
theorem finite_support_cobdry0 {K : Type v} [CommRing K] {a : Cochain0 R K}
    (ha : (Function.support a).Finite) :
    (Function.support (cobdry0 a)).Finite := by
  let S : Set (Edge R) :=
    (⋃ d : Fin 3, (fun v ↦ (⟨d, v⟩ : Edge R)) '' Function.support a) ∪
      (⋃ d : Fin 3, (fun v ↦ (⟨d, v - basisDir d⟩ : Edge R)) '' Function.support a)
  have hS : S.Finite :=
    (Set.finite_iUnion fun _ ↦ ha.image _).union (Set.finite_iUnion fun _ ↦ ha.image _)
  refine hS.subset fun e he ↦ ?_
  by_contra hmem
  simp only [S, Set.mem_union, Set.mem_iUnion, Set.mem_image, Function.mem_support, ne_eq,
    not_or, not_exists, not_and] at hmem
  have h0 : a e.base = 0 := by
    by_contra hne
    exact hmem.1 e.dir e.base hne rfl
  have h1 : a (e.base + basisDir e.dir) = 0 := by
    by_contra hne
    exact hmem.2 e.dir (e.base + basisDir e.dir) hne (by simp)
  exact he (by simp [cobdry0_apply, h0, h1])

/-- Finite support is preserved by `cobdry1`. -/
theorem finite_support_cobdry1 {K : Type v} [CommRing K] {a : Cochain1 R K}
    (ha : (Function.support a).Finite) :
    (Function.support (cobdry1 a)).Finite := by
  let S : Set (Face R) :=
    (⋃ n : Fin 3, (fun e : Edge R ↦ (⟨n, e.base⟩ : Face R)) '' Function.support a) ∪
      (⋃ n : Fin 3,
        (fun e : Edge R ↦ (⟨n, e.base - basisDir (faceAxis1 n)⟩ : Face R)) ''
          Function.support a) ∪
      (⋃ n : Fin 3,
        (fun e : Edge R ↦ (⟨n, e.base - basisDir (faceAxis2 n)⟩ : Face R)) ''
          Function.support a)
  have hS : S.Finite :=
    ((Set.finite_iUnion fun _ ↦ ha.image _).union (Set.finite_iUnion fun _ ↦ ha.image _)).union
      (Set.finite_iUnion fun _ ↦ ha.image _)
  refine hS.subset fun f hf ↦ ?_
  by_contra hmem
  simp only [S, Set.mem_union, Set.mem_iUnion, Set.mem_image, Function.mem_support, ne_eq,
    not_or, not_exists, not_and] at hmem
  have h1 : a ⟨faceAxis2 f.normal, f.base + basisDir (faceAxis1 f.normal)⟩ = 0 := by
    by_contra hne
    exact hmem.1.2 f.normal ⟨faceAxis2 f.normal, f.base + basisDir (faceAxis1 f.normal)⟩ hne
      (by simp)
  have h2 : a ⟨faceAxis2 f.normal, f.base⟩ = 0 := by
    by_contra hne
    exact hmem.1.1 f.normal ⟨faceAxis2 f.normal, f.base⟩ hne rfl
  have h3 : a ⟨faceAxis1 f.normal, f.base + basisDir (faceAxis2 f.normal)⟩ = 0 := by
    by_contra hne
    exact hmem.2 f.normal ⟨faceAxis1 f.normal, f.base + basisDir (faceAxis2 f.normal)⟩ hne
      (by simp)
  have h4 : a ⟨faceAxis1 f.normal, f.base⟩ = 0 := by
    by_contra hne
    exact hmem.1.1 f.normal ⟨faceAxis1 f.normal, f.base⟩ hne rfl
  exact hf (by simp [cobdry1_apply, h1, h2, h3, h4])

/-- Finite support is preserved by `cobdry2`. -/
theorem finite_support_cobdry2 {K : Type v} [CommRing K] {a : Cochain2 R K}
    (ha : (Function.support a).Finite) :
    (Function.support (cobdry2 a)).Finite := by
  let S : Set (Cube R) :=
    ((fun f : Face R ↦ f.base) '' Function.support a) ∪
      ((fun f : Face R ↦ f.base - basisDir f.normal) '' Function.support a)
  have hS : S.Finite := (ha.image _).union (ha.image _)
  refine hS.subset fun c hc ↦ ?_
  by_contra hmem
  simp only [S, Set.mem_union, Set.mem_image, Function.mem_support, ne_eq, not_or, not_exists,
    not_and] at hmem
  have hbase : ∀ d : Fin 3, a ⟨d, c⟩ = 0 := fun d ↦ by
    by_contra hne
    exact hmem.1 ⟨d, c⟩ hne rfl
  have hshift : ∀ d : Fin 3, a ⟨d, c + basisDir d⟩ = 0 := fun d ↦ by
    by_contra hne
    exact hmem.2 ⟨d, c + basisDir d⟩ hne (by simp)
  rw [Function.mem_support, cobdry2_eq_sum] at hc
  exact hc (Finset.sum_eq_zero fun d _ ↦ by simp [hbase d, hshift d])

private theorem finite_support_div_sub {β : Type*} (k : ℕ) {f g : β → ℤ}
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    (Function.support (fun x ↦ (f x - g x) / (k : ℤ))).Finite := by
  refine (hf.union hg).subset fun x hx ↦ ?_
  by_contra hmem
  simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hmem
  rcases hmem with ⟨hfx, hgx⟩
  apply hx
  simp [hfx, hgx]

/-- Finite support is preserved by `cobdryFix0`. -/
theorem finite_support_cobdryFix0 (k : ℕ) {a : Cochain0 R (ZMod k)}
    (ha : (Function.support a).Finite) :
    (Function.support (cobdryFix0 k a)).Finite :=
  finite_support_div_sub k
    (finite_support_valLift k (finite_support_cobdry0 ha))
    (finite_support_cobdry0 (finite_support_valLift k ha))

/-- Finite support is preserved by `cobdryFix1`. -/
theorem finite_support_cobdryFix1 (k : ℕ) {a : Cochain1 R (ZMod k)}
    (ha : (Function.support a).Finite) :
    (Function.support (cobdryFix1 k a)).Finite :=
  finite_support_div_sub k
    (finite_support_valLift k (finite_support_cobdry1 ha))
    (finite_support_cobdry1 (finite_support_valLift k ha))

/-- Finite support is preserved by `cobdryFix2`. -/
theorem finite_support_cobdryFix2 (k : ℕ) {a : Cochain2 R (ZMod k)}
    (ha : (Function.support a).Finite) :
    (Function.support (cobdryFix2 k a)).Finite :=
  finite_support_div_sub k
    (finite_support_valLift k (finite_support_cobdry2 ha))
    (finite_support_cobdry2 (finite_support_valLift k ha))

end CubicLatticeLift

/-! ### 3. Non-Vacuity and Sharpness Examples -/

section Examples

-- Base-case example on `(ZMod 2)^3` showing `sumFix` attains `-1 ≠ 0`.
example :
    let a : Cochain0 (ZMod 2) (ZMod 2) := indVertex 0
    sumFix 2 a a 0 = -1 ∧ sumFix 2 a a 0 ≠ 0 := by
  dsimp only
  have hv : sumFix 2 (indVertex (0 : Vertex (ZMod 2)) : Cochain0 (ZMod 2) (ZMod 2))
      (indVertex 0) 0 = -1 := by
    simp only [sumFix_apply, valLift_apply, Pi.add_apply, indVertex_apply, ↓reduceIte]
    decide
  exact ⟨hv, by omega⟩

-- Base-case example on `(ZMod 2)^3` showing `cobdryFix0` attains `1 ≠ 0`.
example :
    let a : Cochain0 (ZMod 2) (ZMod 2) := indVertex 0
    let e : Edge (ZMod 2) := ⟨0, 0⟩
    cobdryFix0 2 a e = 1 ∧ cobdryFix0 2 a e ≠ 0 := by
  dsimp only
  have hne : (basisDir 0 : Vertex (ZMod 2)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hv : cobdryFix0 2 (indVertex (0 : Vertex (ZMod 2)) : Cochain0 (ZMod 2) (ZMod 2))
      ⟨0, 0⟩ = 1 := by
    simp only [cobdryFix0_apply, valLift_apply, cobdry0_apply, indVertex_apply, zero_add,
      hne, ↓reduceIte]
    decide
  exact ⟨hv, by omega⟩

end Examples

end PaperLib.AlgebraicTopology.CubicLattice

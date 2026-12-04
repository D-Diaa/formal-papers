module

public import PaperLib.Algebra.Superalgebra.Exterior
public import TauCeti.Algebra.Vertex.Axioms
public import TauCeti.Algebra.Vertex.FormalDistribution
public import TauCeti.Algebra.Vertex.NormalOrder
public import TauCeti.Algebra.Vertex.ResidueProduct

import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.Module
import TauCeti.Data.Nat.Choose.Sum

/-!
# Super-Locality, Super-Normal Ordering, and Formal Vertex Superalgebras

This module develops the parity-graded formal distribution calculus of vertex operators and the
axiomatic foundations of formal vertex superalgebras over arbitrary commutative rings, bridging
`TauCeti.Algebra.Vertex` with `PaperLib.Algebra.Superalgebra`:
1. **Koszul-signed field supercommutator and super-locality**: `superCommutatorDistribution` and
   `IsSuperLocalOfOrder`, purely-even bridges to `commutatorDistribution` and `IsLocalOfOrder`,
   `(1, 1)` anticommutator forms, formal delta expansion, and closure under monotonicity, graded
   symmetry, linear combinations, and iterated formal derivatives.
2. **Super-residue products and super-normal ordering**: bilinear nonnegative super-residue products
   `superResidueProduct` (`Res_z (z - w) ^ n [A(z), B(w)]_s`) and Koszul-signed normal ordering
   `superNormalOrder` (`superNormalOrderₗ`), bridging at `p = 0` or `q = 0` to
   `nonnegResidueProduct` and `normalOrder`.
3. **Formal vertex superalgebras and Goddard's super-uniqueness**: `Superalgebra.VertexSuperalgebra`
   on an internally `ZMod 2`-decomposed `R`-superspace `V`, Taylor creation identities, purely-even
   equivalence with `TauCeti.FormalVertexAxioms`, Goddard's super-uniqueness theorem, and zero-
   translation supercommutative vertex superalgebras `VertexSuperalgebra.ofSuperCommutative`.
4. **Non-vacuity and separation witnesses**: constant-mode fields `VertexOperator.constField`,
   explicit odd fields on `ℚ × ℚ` separating `IsSuperLocalOfOrder 1 1` from `IsLocalOfOrder` at all
   orders `N : ℕ`, a negative witness for `IsSuperLocalOfOrder 1 1`, and the concrete Grassmann
   vertex superalgebra `Superalgebra.exteriorVertexSuperalgebra ℚ ℚ` with `ℳ 1 ≠ ⊥`.

## Main declarations

- `VertexOperator.superCommutatorDistribution`, `VertexOperator.IsSuperLocalOfOrder`,
  `VertexOperator.IsSuperLocalOfOrder.superCommutatorDistribution_eq_sum_deltaTerm`
- `VertexOperator.superResidueProduct`, `VertexOperator.superNormalOrderCoeff`,
  `VertexOperator.superNormalOrder`, `VertexOperator.superNormalOrderₗ`, `VertexOperator.constField`
- `Superalgebra.VertexSuperalgebra`, `Superalgebra.VertexSuperalgebra.ofFormalVertexAxioms`,
  `Superalgebra.VertexSuperalgebra.toFormalVertexAxiomsOfOddEqBot`,
  `Superalgebra.VertexSuperalgebra.equivFormalVertexAxioms`
- `Superalgebra.VertexSuperalgebra.eq_of_ncoeff_apply_vacuum_eq`,
  `Superalgebra.VertexSuperalgebra.eq_field_of_ncoeff_apply_vacuum_eq`
- `Superalgebra.VertexSuperalgebra.ofSuperCommutative`, `Superalgebra.exteriorVertexSuperalgebra`
-/

public section

noncomputable section

open Finset Filter
open scoped VertexOperator

namespace VertexOperator

section SuperLocality
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The Koszul-signed field supercommutator `[A(z), B(w)]_s` of parities `p, q : ZMod 2`, viewed as
a two-variable formal distribution `(m, n) ↦ Superalgebra.supercommutator p q (A[[m]]) (B[[n]])`. -/
def superCommutatorDistribution (p q : ZMod 2) (A B : VertexOperator R V) :
    TauCeti.FormalDistribution (Module.End R V) :=
  fun m n ↦ Superalgebra.supercommutator p q (A[[m]]) (B[[n]])

/-- Unfolding identity for `superCommutatorDistribution`. -/
theorem superCommutatorDistribution_def (p q : ZMod 2) (A B : VertexOperator R V) :
    A.superCommutatorDistribution p q B =
      fun m n ↦ Superalgebra.supercommutator p q (A[[m]]) (B[[n]]) := (rfl)

/-- Mode evaluation of `superCommutatorDistribution p q A B` at `(m, n)`. -/
@[simp, grind =] theorem superCommutatorDistribution_apply (p q : ZMod 2)
    (A B : VertexOperator R V) (m n : ℤ) :
    A.superCommutatorDistribution p q B m n =
      Superalgebra.supercommutator p q (A[[m]]) (B[[n]]) := (rfl)

/-- When the first parity is even (`0`), `superCommutatorDistribution` reduces to the ordinary
commutator distribution. -/
@[simp, grind =] theorem superCommutatorDistribution_zero_left (q : ZMod 2)
    (A B : VertexOperator R V) :
    A.superCommutatorDistribution 0 q B = A.commutatorDistribution B := by ext m n; simp

/-- When the second parity is even (`0`), `superCommutatorDistribution` reduces to the ordinary
commutator distribution. -/
@[simp, grind =] theorem superCommutatorDistribution_zero_right (p : ZMod 2)
    (A B : VertexOperator R V) :
    A.superCommutatorDistribution p 0 B = A.commutatorDistribution B := by ext m n; simp

/-- At odd parities `(1, 1)`, `superCommutatorDistribution` evaluates modewise to the
anticommutator `A[[m]] * B[[n]] + B[[n]] * A[[m]]`. -/
theorem superCommutatorDistribution_one_one_apply (A B : VertexOperator R V) (m n : ℤ) :
    A.superCommutatorDistribution 1 1 B m n = A[[m]] * B[[n]] + B[[n]] * A[[m]] := by simp

/-- Function-level anticommutator presentation of `superCommutatorDistribution 1 1 A B`. -/
theorem superCommutatorDistribution_one_one (A B : VertexOperator R V) :
    A.superCommutatorDistribution 1 1 B = fun m n ↦ A[[m]] * B[[n]] + B[[n]] * A[[m]] := by
  ext m n; simp

/-- The field supercommutator distribution vanishes when the first field is zero. -/
@[simp, grind =] theorem superCommutatorDistribution_zero_arg_left (p q : ZMod 2)
    (B : VertexOperator R V) :
    (0 : VertexOperator R V).superCommutatorDistribution p q B = 0 := by ext m n; simp

/-- The field supercommutator distribution vanishes when the second field is zero. -/
@[simp, grind =] theorem superCommutatorDistribution_zero_arg_right (p q : ZMod 2)
    (A : VertexOperator R V) :
    A.superCommutatorDistribution p q 0 = 0 := by ext m n; simp

/-- Additivity of `superCommutatorDistribution` in the first field. -/
@[simp] theorem superCommutatorDistribution_add_left (p q : ZMod 2)
    (A₁ A₂ B : VertexOperator R V) :
    (A₁ + A₂).superCommutatorDistribution p q B =
      A₁.superCommutatorDistribution p q B + A₂.superCommutatorDistribution p q B := by
  ext m n; simp [Superalgebra.supercommutator_add_left]

/-- Additivity of `superCommutatorDistribution` in the second field. -/
@[simp] theorem superCommutatorDistribution_add_right (p q : ZMod 2)
    (A B₁ B₂ : VertexOperator R V) :
    A.superCommutatorDistribution p q (B₁ + B₂) =
      A.superCommutatorDistribution p q B₁ + A.superCommutatorDistribution p q B₂ := by
  ext m n; simp [Superalgebra.supercommutator_add_right]

/-- `R`-homogeneity of `superCommutatorDistribution` in the first field. -/
@[simp] theorem superCommutatorDistribution_smul_left (p q : ZMod 2) (r : R)
    (A B : VertexOperator R V) :
    (r • A).superCommutatorDistribution p q B = r • A.superCommutatorDistribution p q B := by
  ext m n; simp [Superalgebra.supercommutator_smul_left]

/-- `R`-homogeneity of `superCommutatorDistribution` in the second field. -/
@[simp] theorem superCommutatorDistribution_smul_right (p q : ZMod 2) (r : R)
    (A B : VertexOperator R V) :
    A.superCommutatorDistribution p q (r • B) = r • A.superCommutatorDistribution p q B := by
  ext m n; simp [Superalgebra.supercommutator_smul_right]

/-- Graded skew-symmetry of the field supercommutator distribution upon swapping fields and
modes. -/
theorem superCommutatorDistribution_skew (p q : ZMod 2) (A B : VertexOperator R V) (m n : ℤ) :
    A.superCommutatorDistribution p q B m n =
      -(Superalgebra.koszulSign p q • B.superCommutatorDistribution q p A n m) :=
  Superalgebra.supercommutator_skew p q (A[[m]]) (B[[n]])

/-- Two fields `A` and `B` assigned parities `p, q : ZMod 2` are **super-local of order at most
`N`** if `(z - w) ^ N [A(z), B(w)]_s = 0` as a formal distribution, i.e., for all `m, n : ℤ`,
`∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
  Superalgebra.supercommutator p q (A[[m + ij.1]]) (B[[n + ij.2]]) = 0`. -/
def IsSuperLocalOfOrder (p q : ZMod 2) (A B : VertexOperator R V) (N : ℕ) : Prop :=
  ∀ m n : ℤ, ∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
    Superalgebra.supercommutator p q (A[[m + ij.1]]) (B[[n + ij.2]]) = 0

/-- Definitional unfolding of `IsSuperLocalOfOrder`. -/
theorem isSuperLocalOfOrder_def (p q : ZMod 2) (A B : VertexOperator R V) (N : ℕ) :
    A.IsSuperLocalOfOrder p q B N =
      (∀ m n : ℤ, ∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        Superalgebra.supercommutator p q (A[[m + ij.1]]) (B[[n + ij.2]]) = 0) := (rfl)

/-- Coefficientwise characterization of `(p, q)`-super-locality of order at most `N`. -/
theorem isSuperLocalOfOrder_iff {p q : ZMod 2} {A B : VertexOperator R V} {N : ℕ} :
    A.IsSuperLocalOfOrder p q B N ↔
      ∀ m n : ℤ, ∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        Superalgebra.supercommutator p q (A[[m + ij.1]]) (B[[n + ij.2]]) = 0 := Iff.rfl

/-- When the first parity is even (`0`), super-locality of order `N` reduces to ordinary locality
of order `N`. -/
@[simp, grind =] theorem isSuperLocalOfOrder_zero_left_iff {q : ZMod 2}
    {A B : VertexOperator R V} {N : ℕ} :
    A.IsSuperLocalOfOrder 0 q B N ↔ A.IsLocalOfOrder B N := by
  simp only [isSuperLocalOfOrder_iff, isLocalOfOrder_iff, Superalgebra.supercommutator_zero_left]

/-- When the second parity is even (`0`), super-locality of order `N` reduces to ordinary locality
of order `N`. -/
@[simp, grind =] theorem isSuperLocalOfOrder_zero_right_iff {p : ZMod 2}
    {A B : VertexOperator R V} {N : ℕ} :
    A.IsSuperLocalOfOrder p 0 B N ↔ A.IsLocalOfOrder B N := by
  simp only [isSuperLocalOfOrder_iff, isLocalOfOrder_iff, Superalgebra.supercommutator_zero_right]

/-- At odd parities `(1, 1)`, super-locality of order `N` is the vanishing of the binomially
weighted mode anticommutator sum. -/
theorem isSuperLocalOfOrder_one_one_iff {A B : VertexOperator R V} {N : ℕ} :
    A.IsSuperLocalOfOrder 1 1 B N ↔
      ∀ m n : ℤ, ∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (A[[m + ij.1]] * B[[n + ij.2]] + B[[n + ij.2]] * A[[m + ij.1]]) = 0 := by
  simp only [isSuperLocalOfOrder_iff, Superalgebra.supercommutator_one_one]

/-- Coefficientwise `(p, q)`-super-locality of order `N` is equivalent to annihilation of
`superCommutatorDistribution p q A B` by `(FormalDistribution.mulSub) ^ N`. -/
theorem isSuperLocalOfOrder_iff_mulSub_pow_eq_zero (p q : ZMod 2)
    (A B : VertexOperator R V) (N : ℕ) :
    A.IsSuperLocalOfOrder p q B N ↔
      (TauCeti.FormalDistribution.mulSub ^ N) (A.superCommutatorDistribution p q B) = 0 := by
  rw [isSuperLocalOfOrder_iff, funext_iff]
  simp only [funext_iff, TauCeti.FormalDistribution.mulSub_pow_apply,
    superCommutatorDistribution_apply, Pi.zero_apply]

/-- **Formal delta expansion.** If `A` and `B` are `(p, q)`-super-local of order `N`, their field
supercommutator distribution expands uniquely as a finite sum of divided-power formal delta
derivatives weighted by its successive residues. -/
theorem IsSuperLocalOfOrder.superCommutatorDistribution_eq_sum_deltaTerm
    {p q : ZMod 2} {A B : VertexOperator R V} {N : ℕ} (h : A.IsSuperLocalOfOrder p q B N) :
    A.superCommutatorDistribution p q B = ∑ j ∈ range N,
      TauCeti.FormalDistribution.deltaTerm j (TauCeti.FormalDistribution.residue
        ((TauCeti.FormalDistribution.mulSub ^ j) (A.superCommutatorDistribution p q B))) :=
  TauCeti.FormalDistribution.eq_sum_deltaTerm
    ((isSuperLocalOfOrder_iff_mulSub_pow_eq_zero p q A B N).mp h)

namespace IsSuperLocalOfOrder
variable {p q : ZMod 2} {A A₁ A₂ B B₁ B₂ : VertexOperator R V} {N : ℕ}

/-- The zero field is `(p, q)`-super-local of any order `N` to every field `B`. -/
@[simp] theorem zero_left (p q : ZMod 2) (B : VertexOperator R V) (N : ℕ) :
    (0 : VertexOperator R V).IsSuperLocalOfOrder p q B N := by
  rw [isSuperLocalOfOrder_iff_mulSub_pow_eq_zero]; simp

/-- Every field `A` is `(p, q)`-super-local of any order `N` to the zero field. -/
@[simp] theorem zero_right (p q : ZMod 2) (A : VertexOperator R V) (N : ℕ) :
    A.IsSuperLocalOfOrder p q 0 N := by
  rw [isSuperLocalOfOrder_iff_mulSub_pow_eq_zero]; simp

/-- Super-locality of order `N` implies super-locality of order `N + 1`. -/
theorem succ (h : A.IsSuperLocalOfOrder p q B N) : A.IsSuperLocalOfOrder p q B (N + 1) := by
  rw [isSuperLocalOfOrder_iff_mulSub_pow_eq_zero] at h ⊢
  rw [pow_succ', AddMonoid.End.coe_mul, Function.comp_apply, h, map_zero]

/-- Super-locality is monotone in the locality order bound. -/
theorem mono (h : A.IsSuperLocalOfOrder p q B N) {N' : ℕ} (hN : N ≤ N') :
    A.IsSuperLocalOfOrder p q B N' := by
  induction hN with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- Graded symmetry of super-locality: if `A` is `(p, q)`-super-local to `B` of order `N`, then
`B` is `(q, p)`-super-local to `A` of the same order `N`. -/
theorem symm (h : A.IsSuperLocalOfOrder p q B N) : B.IsSuperLocalOfOrder q p A N := by
  rw [isSuperLocalOfOrder_iff]; intro n m; rw [← Nat.sum_antidiagonal_swap]
  have e : ∀ ij ∈ antidiagonal N,
      N.choose ij.swap.1 • (-1 : ℤ) ^ ij.swap.2 •
        Superalgebra.supercommutator q p (B[[n + ij.swap.1]]) (A[[m + ij.swap.2]]) =
      (-((-1 : ℤ) ^ N * (Superalgebra.koszulSign q p : ℤ))) •
        (N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
          Superalgebra.supercommutator p q (A[[m + ij.1]]) (B[[n + ij.2]])) := fun ij hij ↦ by
    have hpow : (-1 : ℤ) ^ ij.1 = (-1 : ℤ) ^ N * (-1 : ℤ) ^ ij.2 := by
      rw [← mem_antidiagonal.mp hij]; simp [pow_add, mul_assoc, ← mul_pow]
    rw [Prod.fst_swap, Prod.snd_swap, Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm,
      hpow, Superalgebra.supercommutator_skew q p, Units.smul_def]
    module
  rw [sum_congr rfl e, ← smul_sum, isSuperLocalOfOrder_iff.mp h m n, smul_zero]

/-- Super-locality of order `N` is closed under addition in the first field. -/
theorem add_left (h₁ : A₁.IsSuperLocalOfOrder p q B N) (h₂ : A₂.IsSuperLocalOfOrder p q B N) :
    (A₁ + A₂).IsSuperLocalOfOrder p q B N := by
  rw [isSuperLocalOfOrder_iff_mulSub_pow_eq_zero] at h₁ h₂ ⊢
  rw [superCommutatorDistribution_add_left, map_add, h₁, h₂, add_zero]

/-- Super-locality of order `N` is closed under addition in the second field. -/
theorem add_right (h₁ : A.IsSuperLocalOfOrder p q B₁ N) (h₂ : A.IsSuperLocalOfOrder p q B₂ N) :
    A.IsSuperLocalOfOrder p q (B₁ + B₂) N := (h₁.symm.add_left h₂.symm).symm

/-- Super-locality of order `N` is preserved by `R`-scalar multiplication in the first field. -/
theorem smul_left (r : R) (h : A.IsSuperLocalOfOrder p q B N) :
    (r • A).IsSuperLocalOfOrder p q B N := by
  rw [isSuperLocalOfOrder_iff]
  intro m n
  have e : ∀ ij ∈ antidiagonal N,
      N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        Superalgebra.supercommutator p q ((r • A)[[m + ij.1]]) (B[[n + ij.2]]) =
      r • (N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        Superalgebra.supercommutator p q (A[[m + ij.1]]) (B[[n + ij.2]])) := fun ij _ ↦ by
    simp only [map_smul, Pi.smul_apply, Superalgebra.supercommutator_smul_left]
    rw [smul_comm ((-1 : ℤ) ^ ij.2) r, smul_comm (N.choose ij.1) r]
  rw [sum_congr rfl e, ← smul_sum, isSuperLocalOfOrder_iff.mp h m n, smul_zero]

/-- Super-locality of order `N` is preserved by `R`-scalar multiplication in the second field. -/
theorem smul_right (r : R) (h : A.IsSuperLocalOfOrder p q B N) :
    A.IsSuperLocalOfOrder p q (r • B) N := (h.symm.smul_left r).symm

/-- Differentiating the first field increases a `(p, q)`-super-locality bound by one. -/
theorem derivative_left (h : A.IsSuperLocalOfOrder p q B N) :
    (derivative A).IsSuperLocalOfOrder p q B (N + 1) := by
  rw [isSuperLocalOfOrder_iff]; intro m n
  have hweighted : ∑ ij ∈ antidiagonal (N + 1), (N + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 •
      (ij.1 : ℤ) • Superalgebra.supercommutator p q (A[[m + ij.1 - 1]]) (B[[n + ij.2]]) = 0 := by
    simp_rw [natCast_zsmul, smul_comm ((-1 : ℤ) ^ _) (_ : ℕ)]
    rw [sum_antidiagonal_choose_succ_nsmul_nsmul (fun i j ↦ (-1 : ℤ) ^ j •
      Superalgebra.supercommutator p q (A[[m + i - 1]]) (B[[n + j]])) N]
    simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right, smul_zero] using
      congrArg (fun x ↦ (N + 1) • x) (isSuperLocalOfOrder_iff.mp h m n)
  have e : ∀ ij ∈ antidiagonal (N + 1),
      (N + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 •
        Superalgebra.supercommutator p q ((derivative A)[[m + ij.1]]) (B[[n + ij.2]]) =
      (-m) • ((N + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 •
        Superalgebra.supercommutator p q (A[[(m - 1) + ij.1]]) (B[[n + ij.2]])) -
      (N + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 • (ij.1 : ℤ) •
        Superalgebra.supercommutator p q (A[[m + ij.1 - 1]]) (B[[n + ij.2]]) := fun ij _ ↦ by
    have hi : m - 1 + ↑ij.1 = m + ↑ij.1 - 1 := by omega
    have hneg : -(m + (ij.1 : ℤ)) = (-m) + -(ij.1 : ℤ) := by omega
    rw [ncoeff_derivative, hi, hneg, add_zsmul, Superalgebra.supercommutator_add_left,
      neg_zsmul, Superalgebra.supercommutator_neg_left,
      Superalgebra.supercommutator_smul_left, Superalgebra.supercommutator_smul_left]
    module
  rw [sum_congr rfl e, sum_sub_distrib, ← smul_sum,
    isSuperLocalOfOrder_iff.mp h.succ (m - 1) n, hweighted, smul_zero, sub_zero]

/-- Differentiating the second field increases a `(p, q)`-super-locality bound by one. -/
theorem derivative_right (h : A.IsSuperLocalOfOrder p q B N) :
    A.IsSuperLocalOfOrder p q (derivative B) (N + 1) := h.symm.derivative_left.symm

/-- Iterated differentiation of order `k` in the first field increases a `(p, q)`-super-locality
bound by `k`. -/
theorem iterate_derivative_left (h : A.IsSuperLocalOfOrder p q B N) (k : ℕ) :
    ((derivative (R := R) (V := V))^[k] A).IsSuperLocalOfOrder p q B (N + k) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa [Function.iterate_succ_apply', Nat.add_assoc] using ih.derivative_left

/-- Iterated formal derivatives of orders `k` and `l` of `(p, q)`-super-local fields of order `N`
are `(p, q)`-super-local of order at most `N + k + l`. -/
theorem iterate_derivative (h : A.IsSuperLocalOfOrder p q B N) (k l : ℕ) :
    ((derivative (R := R) (V := V))^[k] A).IsSuperLocalOfOrder p q
      ((derivative (R := R) (V := V))^[l] B) (N + k + l) :=
  ((h.iterate_derivative_left k).symm.iterate_derivative_left l).symm

end IsSuperLocalOfOrder
end SuperLocality

/-! ### Super-residue products and super-normal ordering -/

section SuperResidueProduct
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private theorem bddBelow_support_superResidueProduct (p q : ZMod 2) (n : ℕ)
    (A B : VertexOperator R V) (v : V) :
    BddBelow (Function.support fun k : ℤ ↦
      (∑ ij ∈ antidiagonal n, n.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        Superalgebra.supercommutator p q (A[[(ij.1 : ℤ)]]) (B[[-k - 1 + ij.2]])) v) := by
  have hB (w : V) : ∀ᶠ (m : ℤ) in atTop, (B[[m]]) w = 0 :=
    (eventually_ge_atTop (-((HahnModule.of R).symm (B w)).order)).mono fun m hm ↦
      ncoeff_eq_zero_of_lt_order B m w (by omega)
  have h : ∀ᶠ (m : ℤ) in atTop, ∀ ij ∈ antidiagonal n,
      (B[[m + ij.2]]) v = 0 ∧ (B[[m + ij.2]]) ((A[[(ij.1 : ℤ)]]) v) = 0 := by
    rw [eventually_all_finset]
    exact fun ij _ ↦ (tendsto_atTop_add_const_right atTop (ij.2 : ℤ) tendsto_id).eventually
      ((hB v).and (hB ((A[[(ij.1 : ℤ)]]) v)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨-N, fun k hk ↦ ?_⟩; by_contra! hlt; apply hk; simp only [LinearMap.sum_apply]
  refine sum_eq_zero fun ij hij ↦ ?_
  obtain ⟨h₁, h₂⟩ := hN (-k - 1) (by omega) ij hij
  simp [Superalgebra.supercommutator_linearMap_apply, h₁, h₂]

/-- The bilinear nonnegative super-residue product `(A, B) ↦ Res_z (z - w) ^ n [A(z), B(w)]_s`
for parities `p, q : ZMod 2` and `n : ℕ`, defined without any super-locality hypothesis. -/
def superResidueProduct (p q : ZMod 2) (n : ℕ) :
    VertexOperator R V →ₗ[R] VertexOperator R V →ₗ[R] VertexOperator R V where
  toFun A :=
    { toFun := fun B ↦ of_coeff (fun k ↦
        ∑ ij ∈ antidiagonal n, n.choose ij.1 • (-1 : ℤ) ^ ij.2 •
          Superalgebra.supercommutator p q (A[[(ij.1 : ℤ)]]) (B[[-k - 1 + ij.2]]))
        (bddBelow_support_superResidueProduct p q n A B)
      map_add' := fun B C ↦ ext_ncoeff fun m ↦ by
        simp only [ncoeff_of_coeff, map_add, Pi.add_apply]; rw [← sum_add_distrib]
        exact sum_congr rfl fun ij _ ↦ by
          simp only [Superalgebra.supercommutator_add_right, smul_add]
      map_smul' := fun r B ↦ ext_ncoeff fun m ↦ by
        simp only [ncoeff_of_coeff, map_smul, RingHom.id_apply, Pi.smul_apply, smul_sum]
        exact sum_congr rfl fun ij _ ↦ by
          rw [Superalgebra.supercommutator_smul_right,
            smul_comm ((-1 : ℤ) ^ ij.2) r, smul_comm (n.choose ij.1) r] }
  map_add' A B := LinearMap.ext fun C ↦ ext_ncoeff fun m ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ncoeff_of_coeff, map_add, LinearMap.add_apply,
      Pi.add_apply]; rw [← sum_add_distrib]
    exact sum_congr rfl fun ij _ ↦ by simp only [Superalgebra.supercommutator_add_left, smul_add]
  map_smul' r A := LinearMap.ext fun B ↦ ext_ncoeff fun m ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ncoeff_of_coeff, map_smul, RingHom.id_apply,
      LinearMap.smul_apply, Pi.smul_apply, smul_sum]
    exact sum_congr rfl fun ij _ ↦ by
      rw [Superalgebra.supercommutator_smul_left,
        smul_comm ((-1 : ℤ) ^ ij.2) r, smul_comm (n.choose ij.1) r]

/-- Coefficient unfolding for `superResidueProduct`. -/
theorem superResidueProduct_def (p q : ZMod 2) (n : ℕ) (A B : VertexOperator R V) (k : ℤ) :
    HVertexOperator.coeff (superResidueProduct p q n A B) k =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        Superalgebra.supercommutator p q (A[[(ij.1 : ℤ)]]) (B[[-k - 1 + ij.2]]) := by
  simp [superResidueProduct]

/-- Formula for the `m`-th normalized mode of `superResidueProduct p q n A B`. -/
@[simp, grind =] theorem ncoeff_superResidueProduct (p q : ZMod 2) (n : ℕ)
    (A B : VertexOperator R V) (m : ℤ) :
    (superResidueProduct p q n A B)[[m]] =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        Superalgebra.supercommutator p q (A[[(ij.1 : ℤ)]]) (B[[m + ij.2]]) := by
  simp [superResidueProduct]

/-- When the first parity is even (`0`), `superResidueProduct` agrees with
`nonnegResidueProduct`. -/
@[simp, grind =] theorem superResidueProduct_zero_left (q : ZMod 2) (n : ℕ) :
    superResidueProduct (R := R) (V := V) 0 q n = nonnegResidueProduct n :=
  LinearMap.ext fun A ↦ LinearMap.ext fun B ↦ ext_ncoeff fun m ↦ by simp

/-- When the second parity is even (`0`), `superResidueProduct` agrees with
`nonnegResidueProduct`. -/
@[simp, grind =] theorem superResidueProduct_zero_right (p : ZMod 2) (n : ℕ) :
    superResidueProduct (R := R) (V := V) p 0 n = nonnegResidueProduct n :=
  LinearMap.ext fun A ↦ LinearMap.ext fun B ↦ ext_ncoeff fun m ↦ by simp

/-- The normalized modes of `superResidueProduct p q n A B` coincide with the formal residue of
`(z - w) ^ n [A(z), B(w)]_s`. -/
theorem ncoeff_superResidueProduct_eq_residue (p q : ZMod 2) (n : ℕ)
    (A B : VertexOperator R V) (m : ℤ) :
    (superResidueProduct p q n A B)[[m]] =
      TauCeti.FormalDistribution.residue
        ((TauCeti.FormalDistribution.mulSub ^ n) (A.superCommutatorDistribution p q B)) m := by
  rw [ncoeff_superResidueProduct, TauCeti.FormalDistribution.residue_apply,
    TauCeti.FormalDistribution.mulSub_pow_apply]
  exact sum_congr rfl fun ij _ ↦ by rw [zero_add, superCommutatorDistribution_apply]

/-- `(p, q)`-super-locality of order `N` kills all super-residue products of index `n ≥ N`. -/
theorem IsSuperLocalOfOrder.superResidueProduct_eq_zero {p q : ZMod 2}
    {A B : VertexOperator R V} {N : ℕ} (h : A.IsSuperLocalOfOrder p q B N)
    {n : ℕ} (hn : N ≤ n) : superResidueProduct p q n A B = 0 :=
  ext_ncoeff fun m ↦ by simpa using isSuperLocalOfOrder_iff.mp (h.mono hn) 0 m

end SuperResidueProduct

section SuperNormalOrder
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private theorem support_superNormalOrder_left_subset (A B : VertexOperator R V) (n : ℤ) (v : V)
    {P : ℕ} (hP : ∀ i : ℕ, P ≤ i → (B[[n + i]]) v = 0) :
    (Function.support fun i : ℕ ↦ (A[[-(i : ℤ) - 1]]) ((B[[n + i]]) v)) ⊆ range P := fun i hi ↦ by
  simp only [mem_coe, mem_range]; by_contra! h; exact hi (by simp only [hP i h, map_zero])

private theorem support_superNormalOrder_right_subset (A B : VertexOperator R V) (n : ℤ) (v : V)
    {Q : ℕ} (hQ : ∀ i : ℕ, Q ≤ i → (A[[(i : ℤ)]]) v = 0) :
    (Function.support fun i : ℕ ↦ (B[[n - i - 1]]) ((A[[(i : ℤ)]]) v)) ⊆ range Q := fun i hi ↦ by
  simp only [mem_coe, mem_range]; by_contra! h; exact hi (by simp only [hQ i h, map_zero])

private theorem finite_support_superNormalOrder_left (A B : VertexOperator R V) (n : ℤ) (v : V) :
    (Function.support fun i : ℕ ↦ (A[[-(i : ℤ) - 1]]) ((B[[n + i]]) v)).Finite := by
  obtain ⟨N, hN⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  exact (finite_toSet (range (N + n.natAbs))).subset
    (support_superNormalOrder_left_subset A B n v fun i hi ↦ hN _ (by omega))

private theorem finite_support_superNormalOrder_right (A B : VertexOperator R V) (n : ℤ) (v : V) :
    (Function.support fun i : ℕ ↦ (B[[n - i - 1]]) ((A[[(i : ℤ)]]) v)).Finite := by
  obtain ⟨N, hN⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  exact (finite_toSet (range N)).subset
    (support_superNormalOrder_right_subset A B n v fun i hi ↦ hN _ (by omega))

private theorem smul_koszulSign_comm (r : R) (p q : ZMod 2) (v : V) :
    r • Superalgebra.koszulSign p q • v = Superalgebra.koszulSign p q • r • v := by
  rcases Int.units_eq_one_or (Superalgebra.koszulSign p q) with h | h <;> simp [h]

private theorem superNormalOrder_sums_add (p q : ZMod 2) (A B C D : VertexOperator R V)
    (n : ℤ) (v w : V) :
    (∑ᶠ i : ℕ, ((A[[-(i : ℤ) - 1]]) ((B[[n + i]]) v) + (C[[-(i : ℤ) - 1]]) ((D[[n + i]]) w))) +
      Superalgebra.koszulSign p q •
        (∑ᶠ i : ℕ, ((B[[n - i - 1]]) ((A[[(i : ℤ)]]) v) + (D[[n - i - 1]]) ((C[[(i : ℤ)]]) w))) =
    ((∑ᶠ i : ℕ, (A[[-(i : ℤ) - 1]]) ((B[[n + i]]) v)) +
      Superalgebra.koszulSign p q • ∑ᶠ i : ℕ, (B[[n - i - 1]]) ((A[[(i : ℤ)]]) v)) +
    ((∑ᶠ i : ℕ, (C[[-(i : ℤ) - 1]]) ((D[[n + i]]) w)) +
      Superalgebra.koszulSign p q • ∑ᶠ i : ℕ, (D[[n - i - 1]]) ((C[[(i : ℤ)]]) w)) := by
  rw [finsum_add_distrib (finite_support_superNormalOrder_left A B n v)
      (finite_support_superNormalOrder_left C D n w),
    finsum_add_distrib (finite_support_superNormalOrder_right A B n v)
      (finite_support_superNormalOrder_right C D n w), smul_add]
  abel

private theorem superNormalOrder_sums_smul (p q : ZMod 2) (r : R) (A B : VertexOperator R V)
    (n : ℤ) (v : V) :
    (∑ᶠ i : ℕ, r • (A[[-(i : ℤ) - 1]]) ((B[[n + i]]) v)) +
      Superalgebra.koszulSign p q • (∑ᶠ i : ℕ, r • (B[[n - i - 1]]) ((A[[(i : ℤ)]]) v)) =
    r • ((∑ᶠ i : ℕ, (A[[-(i : ℤ) - 1]]) ((B[[n + i]]) v)) +
      Superalgebra.koszulSign p q • ∑ᶠ i : ℕ, (B[[n - i - 1]]) ((A[[(i : ℤ)]]) v)) := by
  rw [← smul_finsum' r (finite_support_superNormalOrder_left A B n v),
    ← smul_finsum' r (finite_support_superNormalOrder_right A B n v),
    smul_add, smul_koszulSign_comm]

/-- The `n`-th normalized coefficient of the Koszul-signed normal-ordered product `:A(z) B(z):_s`
for parities `p, q : ZMod 2`, placing negative modes of `A` on the left and nonnegative modes of
`A` on the right weighted by `Superalgebra.koszulSign p q`. -/
def superNormalOrderCoeff (p q : ZMod 2) (A B : VertexOperator R V) (n : ℤ) : Module.End R V where
  toFun v := (∑ᶠ i : ℕ, (A[[-(i : ℤ) - 1]]) ((B[[n + i]]) v)) +
    Superalgebra.koszulSign p q • ∑ᶠ i : ℕ, (B[[n - i - 1]]) ((A[[(i : ℤ)]]) v)
  map_add' v w := by simpa only [map_add] using superNormalOrder_sums_add p q A B A B n v w
  map_smul' r v := by
    simpa only [map_smul, RingHom.id_apply] using superNormalOrder_sums_smul p q r A B n v

/-- Unfolding identity for `superNormalOrderCoeff` as a function on `V`. -/
theorem superNormalOrderCoeff_def (p q : ZMod 2) (A B : VertexOperator R V) (n : ℤ) :
    ⇑(superNormalOrderCoeff p q A B n) = fun v ↦
      (∑ᶠ i : ℕ, (A[[-(i : ℤ) - 1]]) ((B[[n + i]]) v)) +
        Superalgebra.koszulSign p q • ∑ᶠ i : ℕ, (B[[n - i - 1]]) ((A[[(i : ℤ)]]) v) := (rfl)

/-- Pointwise evaluation of `superNormalOrderCoeff p q A B n` on a vector `v : V`. -/
@[simp, grind =] theorem superNormalOrderCoeff_apply (p q : ZMod 2)
    (A B : VertexOperator R V) (n : ℤ) (v : V) :
    superNormalOrderCoeff p q A B n v =
      (∑ᶠ i : ℕ, (A[[-(i : ℤ) - 1]]) ((B[[n + i]]) v)) +
        Superalgebra.koszulSign p q • ∑ᶠ i : ℕ, (B[[n - i - 1]]) ((A[[(i : ℤ)]]) v) := (rfl)

/-- Given truncation cutoffs `P` for `B[[n + i]] v` and `Q` for `A[[i]] v`,
`superNormalOrderCoeff p q A B n v` reduces to two explicit finite sums. -/
theorem superNormalOrderCoeff_eq_sum (p q : ZMod 2) (A B : VertexOperator R V) (n : ℤ) (v : V)
    {P Q : ℕ} (hP : ∀ i : ℕ, P ≤ i → (B[[n + i]]) v = 0)
    (hQ : ∀ i : ℕ, Q ≤ i → (A[[(i : ℤ)]]) v = 0) :
    superNormalOrderCoeff p q A B n v =
      (∑ i ∈ range P, (A[[-(i : ℤ) - 1]]) ((B[[n + i]]) v)) +
        Superalgebra.koszulSign p q • ∑ i ∈ range Q, (B[[n - i - 1]]) ((A[[(i : ℤ)]]) v) := by
  rw [superNormalOrderCoeff_apply,
    finsum_eq_sum_of_support_subset _ (support_superNormalOrder_left_subset A B n v hP),
    finsum_eq_sum_of_support_subset _ (support_superNormalOrder_right_subset A B n v hQ)]

/-- When the first parity is even (`0`), `superNormalOrderCoeff` reduces to `normalOrderCoeff`. -/
@[simp, grind =] theorem superNormalOrderCoeff_zero_left (q : ZMod 2)
    (A B : VertexOperator R V) (n : ℤ) :
    superNormalOrderCoeff 0 q A B n = normalOrderCoeff A B n := by ext v; simp

/-- When the second parity is even (`0`), `superNormalOrderCoeff` reduces to `normalOrderCoeff`. -/
@[simp, grind =] theorem superNormalOrderCoeff_zero_right (p : ZMod 2)
    (A B : VertexOperator R V) (n : ℤ) :
    superNormalOrderCoeff p 0 A B n = normalOrderCoeff A B n := by ext v; simp

private theorem exists_forall_superNormalOrderCoeff_eq_zero (p q : ZMod 2)
    (A B : VertexOperator R V) (v : V) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → superNormalOrderCoeff p q A B n v = 0 := by
  obtain ⟨P, hP⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q, hQ⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  choose C hC using fun i : ℕ ↦ B.exists_forall_ncoeff_apply_eq_zero ((A[[(i : ℤ)]]) v)
  refine ⟨max P (Q + ∑ i ∈ range Q, C i), fun n hn ↦ ?_⟩
  rw [superNormalOrderCoeff_eq_sum p q A B n v (P := 0) (Q := Q)
    (fun i _ ↦ hP _ (by omega)) (fun i hi ↦ hQ _ (by omega))]
  simp only [range_zero, sum_empty, zero_add]
  suffices ∑ i ∈ range Q, (B[[n - i - 1]]) ((A[[(i : ℤ)]]) v) = 0 by rw [this, smul_zero]
  refine sum_eq_zero fun i hi ↦ hC i _ ?_
  have := single_le_sum (f := C) (fun j _ ↦ Nat.zero_le (C j)) hi
  have := mem_range.mp hi
  omega

/-- The Koszul-signed normal-ordered product `:A(z) B(z):_s` of two vertex operators for parities
`p, q : ZMod 2`, defined without any super-locality assumption. -/
def superNormalOrder (p q : ZMod 2) (A B : VertexOperator R V) : VertexOperator R V :=
  of_coeff (fun k ↦ superNormalOrderCoeff p q A B (-k - 1)) fun v ↦ by
    obtain ⟨N, hN⟩ := exists_forall_superNormalOrderCoeff_eq_zero p q A B v
    refine ⟨-(N : ℤ), fun k hk ↦ ?_⟩; by_contra! h; exact hk (hN _ (by omega))

/-- Unnormalized coefficient formula for `superNormalOrder p q A B`. -/
theorem superNormalOrder_def (p q : ZMod 2) (A B : VertexOperator R V) (k : ℤ) :
    HVertexOperator.coeff (superNormalOrder p q A B) k =
      superNormalOrderCoeff p q A B (-k - 1) := by simp [superNormalOrder]

/-- The `n`-th normalized mode of `superNormalOrder p q A B` equals
`superNormalOrderCoeff p q A B n`. -/
@[simp, grind =] theorem ncoeff_superNormalOrder (p q : ZMod 2)
    (A B : VertexOperator R V) (n : ℤ) :
    (superNormalOrder p q A B)[[n]] = superNormalOrderCoeff p q A B n := by simp [superNormalOrder]

/-- When the first parity is even (`0`), `superNormalOrder` reduces to `normalOrder`. -/
@[simp, grind =] theorem superNormalOrder_zero_left (q : ZMod 2) (A B : VertexOperator R V) :
    superNormalOrder 0 q A B = normalOrder A B := ext_ncoeff fun n ↦ by simp

/-- When the second parity is even (`0`), `superNormalOrder` reduces to `normalOrder`. -/
@[simp, grind =] theorem superNormalOrder_zero_right (p : ZMod 2) (A B : VertexOperator R V) :
    superNormalOrder p 0 A B = normalOrder A B := ext_ncoeff fun n ↦ by simp

/-- Additivity of `superNormalOrderCoeff` in the first field. -/
@[simp] theorem superNormalOrderCoeff_add_left (p q : ZMod 2)
    (A B C : VertexOperator R V) (n : ℤ) :
    superNormalOrderCoeff p q (A + B) C n =
      superNormalOrderCoeff p q A C n + superNormalOrderCoeff p q B C n :=
  LinearMap.ext fun v ↦ by
    simpa only [map_add, Pi.add_apply, LinearMap.add_apply, superNormalOrderCoeff_apply] using
      superNormalOrder_sums_add p q A C B C n v v

/-- Additivity of `superNormalOrderCoeff` in the second field. -/
@[simp] theorem superNormalOrderCoeff_add_right (p q : ZMod 2)
    (A B C : VertexOperator R V) (n : ℤ) :
    superNormalOrderCoeff p q A (B + C) n =
      superNormalOrderCoeff p q A B n + superNormalOrderCoeff p q A C n :=
  LinearMap.ext fun v ↦ by
    simpa only [map_add, Pi.add_apply, LinearMap.add_apply, superNormalOrderCoeff_apply] using
      superNormalOrder_sums_add p q A B A C n v v

/-- `R`-homogeneity of `superNormalOrderCoeff` in the first field. -/
@[simp] theorem superNormalOrderCoeff_smul_left (p q : ZMod 2) (r : R)
    (A B : VertexOperator R V) (n : ℤ) :
    superNormalOrderCoeff p q (r • A) B n = r • superNormalOrderCoeff p q A B n :=
  LinearMap.ext fun v ↦ by
    simpa only [map_smul, Pi.smul_apply, LinearMap.smul_apply, superNormalOrderCoeff_apply] using
      superNormalOrder_sums_smul p q r A B n v

/-- `R`-homogeneity of `superNormalOrderCoeff` in the second field. -/
@[simp] theorem superNormalOrderCoeff_smul_right (p q : ZMod 2) (r : R)
    (A B : VertexOperator R V) (n : ℤ) :
    superNormalOrderCoeff p q A (r • B) n = r • superNormalOrderCoeff p q A B n :=
  LinearMap.ext fun v ↦ by
    simpa only [map_smul, Pi.smul_apply, LinearMap.smul_apply, superNormalOrderCoeff_apply] using
      superNormalOrder_sums_smul p q r A B n v

/-- Additivity of `superNormalOrder` in the first field. -/
@[simp] theorem superNormalOrder_add_left (p q : ZMod 2) (A B C : VertexOperator R V) :
    superNormalOrder p q (A + B) C = superNormalOrder p q A C + superNormalOrder p q B C :=
  ext_ncoeff fun n ↦ by simp

/-- Additivity of `superNormalOrder` in the second field. -/
@[simp] theorem superNormalOrder_add_right (p q : ZMod 2) (A B C : VertexOperator R V) :
    superNormalOrder p q A (B + C) = superNormalOrder p q A B + superNormalOrder p q A C :=
  ext_ncoeff fun n ↦ by simp

/-- `R`-homogeneity of `superNormalOrder` in the first field. -/
@[simp] theorem superNormalOrder_smul_left (p q : ZMod 2) (r : R) (A B : VertexOperator R V) :
    superNormalOrder p q (r • A) B = r • superNormalOrder p q A B := ext_ncoeff fun n ↦ by simp

/-- `R`-homogeneity of `superNormalOrder` in the second field. -/
@[simp] theorem superNormalOrder_smul_right (p q : ZMod 2) (r : R) (A B : VertexOperator R V) :
    superNormalOrder p q A (r • B) = r • superNormalOrder p q A B := ext_ncoeff fun n ↦ by simp

/-- Koszul-signed super-normal ordering bundled as an `R`-bilinear map on vertex operators. -/
def superNormalOrderₗ (p q : ZMod 2) :
    VertexOperator R V →ₗ[R] VertexOperator R V →ₗ[R] VertexOperator R V where
  toFun A := { toFun := superNormalOrder p q A, map_add' := superNormalOrder_add_right p q A,
               map_smul' := fun r B ↦ superNormalOrder_smul_right p q r A B }
  map_add' A B := LinearMap.ext fun C ↦ superNormalOrder_add_left p q A B C
  map_smul' r A := LinearMap.ext fun B ↦ superNormalOrder_smul_left p q r A B

/-- Unfolding identity for `superNormalOrderₗ` applied to its first argument. -/
theorem superNormalOrderₗ_def (p q : ZMod 2) (A : VertexOperator R V) :
    ⇑(superNormalOrderₗ p q A) = superNormalOrder p q A := (rfl)

/-- Application of the bilinear map `superNormalOrderₗ` reduces to `superNormalOrder`. -/
@[simp, grind =] theorem superNormalOrderₗ_apply (p q : ZMod 2) (A B : VertexOperator R V) :
    superNormalOrderₗ p q A B = superNormalOrder p q A B := (rfl)

/-- When the first parity is even (`0`), `superNormalOrderₗ` reduces to `normalOrderₗ`. -/
@[simp, grind =] theorem superNormalOrderₗ_zero_left (q : ZMod 2) :
    superNormalOrderₗ (R := R) (V := V) 0 q = normalOrderₗ :=
  LinearMap.ext fun A ↦ LinearMap.ext fun B ↦ by simp

/-- When the second parity is even (`0`), `superNormalOrderₗ` reduces to `normalOrderₗ`. -/
@[simp, grind =] theorem superNormalOrderₗ_zero_right (p : ZMod 2) :
    superNormalOrderₗ (R := R) (V := V) p 0 = normalOrderₗ :=
  LinearMap.ext fun A ↦ LinearMap.ext fun B ↦ by simp

/-- Left zero absorption for `superNormalOrder`. -/
@[simp, grind =] theorem superNormalOrder_zero_arg_left (p q : ZMod 2) (B : VertexOperator R V) :
    superNormalOrder p q 0 B = 0 := LinearMap.map_zero₂ (superNormalOrderₗ p q) B

/-- Right zero absorption for `superNormalOrder`. -/
@[simp, grind =] theorem superNormalOrder_zero_arg_right (p q : ZMod 2) (A : VertexOperator R V) :
    superNormalOrder p q A 0 = 0 := map_zero (superNormalOrderₗ p q A)

/-- Left negation compatibility for `superNormalOrder`. -/
@[simp] theorem superNormalOrder_neg_left (p q : ZMod 2) (A B : VertexOperator R V) :
    superNormalOrder p q (-A) B = -superNormalOrder p q A B :=
  LinearMap.map_neg₂ (superNormalOrderₗ p q) A B

/-- Right negation compatibility for `superNormalOrder`. -/
@[simp] theorem superNormalOrder_neg_right (p q : ZMod 2) (A B : VertexOperator R V) :
    superNormalOrder p q A (-B) = -superNormalOrder p q A B := map_neg (superNormalOrderₗ p q A) B

/-- Left subtraction compatibility for `superNormalOrder`. -/
@[simp] theorem superNormalOrder_sub_left (p q : ZMod 2) (A B C : VertexOperator R V) :
    superNormalOrder p q (A - B) C = superNormalOrder p q A C - superNormalOrder p q B C :=
  LinearMap.map_sub₂ (superNormalOrderₗ p q) A B C

/-- Right subtraction compatibility for `superNormalOrder`. -/
@[simp] theorem superNormalOrder_sub_right (p q : ZMod 2) (A B C : VertexOperator R V) :
    superNormalOrder p q A (B - C) = superNormalOrder p q A B - superNormalOrder p q A C :=
  map_sub (superNormalOrderₗ p q A) B C

/-- Finite-sum linearity of `superNormalOrder` in the first field. -/
@[simp] theorem superNormalOrder_sum_left {ι : Type*} (p q : ZMod 2) (s : Finset ι)
    (A : ι → VertexOperator R V) (B : VertexOperator R V) :
    superNormalOrder p q (∑ i ∈ s, A i) B = ∑ i ∈ s, superNormalOrder p q (A i) B :=
  LinearMap.map_sum₂ (superNormalOrderₗ p q) s A B

/-- Finite-sum linearity of `superNormalOrder` in the second field. -/
@[simp] theorem superNormalOrder_sum_right {ι : Type*} (p q : ZMod 2) (A : VertexOperator R V)
    (s : Finset ι) (B : ι → VertexOperator R V) :
    superNormalOrder p q A (∑ i ∈ s, B i) = ∑ i ∈ s, superNormalOrder p q A (B i) :=
  map_sum (superNormalOrderₗ p q A) B s

end SuperNormalOrder

/-! ### Constant-mode (`z ^ 0`) vertex operators -/

section ConstField
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private theorem bddBelow_support_constField (f : Module.End R V) (v : V) :
    BddBelow (Function.support fun k : ℤ ↦ (if k = 0 then f else 0) v) :=
  ⟨0, fun _ hk ↦ not_lt.mp fun hlt ↦ hk (by simp [ne_of_lt hlt])⟩

/-- The `R`-linear embedding `f ↦ f · z ^ 0` sending an endomorphism `f : Module.End R V` to the
constant-mode vertex operator with `(constField f)[[-1]] = f` and `(constField f)[[n]] = 0` for
`n ≠ -1`. -/
def constField : Module.End R V →ₗ[R] VertexOperator R V where
  toFun f := of_coeff (fun k ↦ if k = 0 then f else 0) (bddBelow_support_constField f)
  map_add' f g := ext_ncoeff fun n ↦ by
    simp only [ncoeff_of_coeff, map_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' r f := ext_ncoeff fun n ↦ by
    simp only [ncoeff_of_coeff, map_smul, RingHom.id_apply, Pi.smul_apply]; split_ifs <;> simp

/-- Unnormalized coefficient formula for `constField f`. -/
theorem constField_def (f : Module.End R V) (k : ℤ) :
    HVertexOperator.coeff (constField f) k = if k = 0 then f else 0 := by simp [constField]

/-- Normalized coefficients of `constField f`: equal to `f` at mode `-1` and `0` elsewhere. -/
theorem ncoeff_constField (f : Module.End R V) (n : ℤ) :
    (constField f)[[n]] = if n = -1 then f else 0 := by
  simp only [constField, LinearMap.coe_mk, AddHom.coe_mk, ncoeff_of_coeff]
  simp [show (-n - 1 = 0 ↔ n = -1) by omega]

/-- The `(-1)`-mode of `constField f` recovers `f`. -/
@[simp, grind =] theorem ncoeff_neg_one_constField (f : Module.End R V) :
    (constField f)[[-1]] = f := by simp [ncoeff_constField]

/-- All normalized modes of `constField f` away from `-1` vanish. -/
@[simp, grind =] theorem ncoeff_constField_of_ne (f : Module.End R V) {n : ℤ} (hn : n ≠ -1) :
    (constField f)[[n]] = 0 := by simp [ncoeff_constField, hn]

/-- The formal derivative of any constant-mode field `constField f` vanishes. -/
@[simp, grind =] theorem derivative_constField (f : Module.End R V) :
    derivative (constField f) = 0 :=
  ext_ncoeff fun n ↦ by
    rw [ncoeff_derivative, ncoeff_constField]
    split_ifs with h
    · obtain rfl : n = 0 := by omega
      simp
    · simp

/-- Two constant-mode fields `constField f` and `constField g` are `(p, q)`-super-local of order
`N` if and only if `Superalgebra.supercommutator p q f g = 0`, independently of `N : ℕ`. -/
@[simp, grind =] theorem isSuperLocalOfOrder_constField_iff (p q : ZMod 2)
    (f g : Module.End R V) (N : ℕ) :
    (constField f).IsSuperLocalOfOrder p q (constField g) N ↔
      Superalgebra.supercommutator p q f g = 0 := by
  rw [isSuperLocalOfOrder_iff]
  refine ⟨fun h ↦ ?_, fun hfg m n ↦ sum_eq_zero fun ij _ ↦ ?_⟩
  · have h0 := h (-1 - N) (-1)
    rw [sum_eq_single (N, 0) (fun ij hij hne ↦ ?_) (by simp)] at h0
    · simpa [show -1 - (N : ℤ) + (N : ℤ) = -1 by omega] using h0
    · have hj : ij.2 ≠ 0 := fun hj ↦
        hne (Prod.ext (by simpa [hj] using mem_antidiagonal.mp hij) hj)
      rw [ncoeff_constField_of_ne g (by omega : -1 + (ij.2 : ℤ) ≠ -1),
        Superalgebra.supercommutator_zero_arg_right, smul_zero, smul_zero]
  · rw [ncoeff_constField, ncoeff_constField]; split_ifs <;> simp [hfg]

/-- Ordinary `(0, 0)`-locality of order `N` between `constField f` and `constField g` is
equivalent to commutation `f * g - g * f = 0`, independently of `N : ℕ`. -/
@[simp, grind =] theorem isLocalOfOrder_constField_iff (f g : Module.End R V) (N : ℕ) :
    (constField f).IsLocalOfOrder (constField g) N ↔ f * g - g * f = 0 := by
  rw [← isSuperLocalOfOrder_zero_left_iff (q := 0), isSuperLocalOfOrder_constField_iff,
    Superalgebra.supercommutator_zero_left]

end ConstField
end VertexOperator

/-! ### Formal vertex superalgebras and Goddard's super-uniqueness theorem -/

namespace Superalgebra

/-- A **formal vertex superalgebra** on an `R`-module `V` equipped with an internal `ZMod 2`
direct-sum decomposition `ℳ`: a linear state-field map `field : V →ₗ[R] VertexOperator R V`, an
even vacuum vector `vacuum ∈ ℳ 0`, and an even translation endomorphism `translation` preserving
`ℳ`, such that mode operators shift parity additively and satisfy the vacuum, creation,
state-derivative, translation-covariance, and homogeneous Koszul super-locality axioms. -/
structure VertexSuperalgebra (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    (ℳ : ZMod 2 → Submodule R V) [DirectSum.Decomposition ℳ] where
  /-- The linear state-field map `a ↦ Y(a, z)`. -/
  field : V →ₗ[R] VertexOperator R V
  /-- The vacuum vector `|0⟩`. -/
  vacuum : V
  /-- The infinitesimal translation endomorphism `T`. -/
  translation : Module.End R V
  /-- The vacuum vector belongs to the even sector `ℳ 0`. -/
  vacuum_mem : vacuum ∈ ℳ 0
  /-- The translation endomorphism preserves each parity sector `ℳ p`. -/
  translation_mem : ∀ (p : ZMod 2) {a : V}, a ∈ ℳ p → translation a ∈ ℳ p
  /-- Every normalized mode `(field a)[[n]]` of `a ∈ ℳ p` maps `ℳ q` into `ℳ (p + q)`. -/
  ncoeff_field_mem :
    ∀ (p q : ZMod 2) {a b : V} (n : ℤ), a ∈ ℳ p → b ∈ ℳ q → ((field a)[[n]]) b ∈ ℳ (p + q)
  /-- The translation operator annihilates the vacuum vector. -/
  translation_vacuum : translation vacuum = 0
  /-- The field of the vacuum is the identity vertex operator `|0⟩[[n]] = δ_{n, -1}`. -/
  ncoeff_field_vacuum : ∀ n : ℤ, (field vacuum)[[n]] = if n = -1 then 1 else 0
  /-- Creation axiom: nonnegative modes of every state annihilate the vacuum. -/
  ncoeff_field_apply_vacuum_of_nonneg : ∀ (a : V) (n : ℤ), 0 ≤ n → ((field a)[[n]]) vacuum = 0
  /-- Creation axiom: the `(-1)`-mode of `Y(a, z)` maps the vacuum to `a`. -/
  ncoeff_neg_one_field_apply_vacuum : ∀ a : V, ((field a)[[-1]]) vacuum = a
  /-- State-derivative identity `Y(T a, z) = ∂_z Y(a, z)`. -/
  field_translation : ∀ a : V, field (translation a) = VertexOperator.derivative (field a)
  /-- Translation covariance `[T, (field a)[[n]]] = (∂_z Y(a, z))[[n]]`. -/
  lie_translation_ncoeff :
    ∀ (a : V) (n : ℤ), ⁅translation, (field a)[[n]]⁆ = (VertexOperator.derivative (field a))[[n]]
  /-- Super-locality: for homogeneous `a ∈ ℳ p` and `b ∈ ℳ q`, `field a` and `field b` are
  `(p, q)`-super-local of some finite order `N : ℕ`. -/
  exists_isSuperLocalOfOrder :
    ∀ (p q : ZMod 2) {a b : V}, a ∈ ℳ p → b ∈ ℳ q →
      ∃ N : ℕ, (field a).IsSuperLocalOfOrder p q (field b) N

namespace VertexSuperalgebra

section Basic
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {ℳ : ZMod 2 → Submodule R V} [DirectSum.Decomposition ℳ]
variable (A : VertexSuperalgebra R V ℳ)

attribute [simp] translation_vacuum ncoeff_field_apply_vacuum_of_nonneg
  ncoeff_neg_one_field_apply_vacuum

/-- The `(-1)`-mode of the vacuum field is the identity endomorphism. -/
@[simp, grind =] theorem ncoeff_neg_one_field_vacuum : (A.field A.vacuum)[[-1]] = 1 := by
  simp [A.ncoeff_field_vacuum]

/-- All normalized modes of the vacuum field away from `-1` vanish. -/
@[simp, grind =] theorem ncoeff_field_vacuum_of_ne {n : ℤ} (hn : n ≠ -1) :
    (A.field A.vacuum)[[n]] = 0 := by simp [A.ncoeff_field_vacuum, hn]

/-- The translation operator of a vertex superalgebra is homogeneous of even degree `0`. -/
theorem isHomogeneous_translation : TauCeti.LinearMap.IsHomogeneous A.translation ℳ ℳ 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun p _ ha ↦ by
    simpa only [add_zero] using A.translation_mem p ha

/-- Every mode `(A.field a)[[n]]` of a homogeneous state `a ∈ ℳ p` is a homogeneous linear
endomorphism of degree `p`. -/
theorem isHomogeneous_ncoeff_field {p : ZMod 2} {a : V} (ha : a ∈ ℳ p) (n : ℤ) :
    TauCeti.LinearMap.IsHomogeneous ((A.field a)[[n]]) ℳ ℳ p :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun q _ hb ↦ add_comm q p ▸ A.ncoeff_field_mem p q n ha hb

/-- The state-field map of a formal vertex superalgebra is injective. -/
theorem field_injective : Function.Injective A.field := fun a b h ↦ by
  rw [← A.ncoeff_neg_one_field_apply_vacuum a, h, A.ncoeff_neg_one_field_apply_vacuum]

/-- Modewise state-derivative identity: the `n`-th mode of `Y(T a, z)` equals
`(-n) • a[[n - 1]]`. -/
@[simp, grind =] theorem ncoeff_field_translation (a : V) (n : ℤ) :
    (A.field (A.translation a))[[n]] = (-n) • (A.field a)[[n - 1]] := by
  rw [A.field_translation, VertexOperator.ncoeff_derivative]

/-- Translation acts as an even derivation of every mode product:
`T (a[[n]] b) = (T a)[[n]] b + a[[n]] (T b)`. -/
theorem translation_ncoeff_apply (a b : V) (n : ℤ) :
    A.translation (((A.field a)[[n]]) b) =
      ((A.field (A.translation a))[[n]]) b + ((A.field a)[[n]]) (A.translation b) := by
  have h := LinearMap.congr_fun (A.lie_translation_ncoeff a n) b
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    ← A.field_translation, sub_eq_iff_eq_add] at h
  rw [h, add_comm]

/-- Creation recursion on the vacuum: `T (a[[n]] |0⟩) = (-n) • a[[n - 1]] |0⟩`. -/
theorem translation_ncoeff_apply_vacuum (a : V) (n : ℤ) :
    A.translation (((A.field a)[[n]]) A.vacuum) = (-n) • ((A.field a)[[n - 1]]) A.vacuum := by
  simp [A.translation_ncoeff_apply]

/-- The translation operator is uniquely recovered from the state-field map and vacuum via
`T a = a[[-2]] |0⟩`. -/
theorem translation_apply (a : V) : A.translation a = ((A.field a)[[-2]]) A.vacuum := by
  simpa using A.translation_ncoeff_apply_vacuum a (-1)

/-- Division-free Taylor creation identity `k! • a[[-k - 1]] |0⟩ = (T ^ k) a`. -/
theorem factorial_smul_ncoeff_field_apply_vacuum (a : V) (k : ℕ) :
    k.factorial • ((A.field a)[[-k - 1]]) A.vacuum = (A.translation ^ k) a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := A.translation_ncoeff_apply_vacuum a (-k - 1)
    rw [show -(-(k : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      show -(k : ℤ) - 1 - 1 = -((k + 1 : ℕ) : ℤ) - 1 by push_cast; ring, natCast_zsmul] at h
    rw [pow_succ', mul_apply_eq_comp, ← ih, map_nsmul, h, Nat.factorial_succ, mul_nsmul,
      smul_comm]

/-- Rational Taylor creation identity `a[[-k - 1]] |0⟩ = (k! : ℚ)⁻¹ • (T ^ k) a` when `V` carries
a `ℚ`-module structure. -/
theorem ncoeff_field_apply_vacuum_neg [Module ℚ V] (a : V) (k : ℕ) :
    ((A.field a)[[-k - 1]]) A.vacuum = (k.factorial : ℚ)⁻¹ • (A.translation ^ k) a := by
  rw [← A.factorial_smul_ncoeff_field_apply_vacuum, ← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ (by exact_mod_cast k.factorial_ne_zero)]

/-- A formal vertex superalgebra is uniquely determined by its state-field map `field`. -/
@[ext] theorem ext {A B : VertexSuperalgebra R V ℳ} (h : A.field = B.field) : A = B := by
  have hvac : A.vacuum = B.vacuum := by
    conv_rhs => rw [← A.ncoeff_neg_one_field_apply_vacuum B.vacuum, h,
      B.ncoeff_neg_one_field_vacuum, one_apply_eq_self]
  have hT : A.translation = B.translation := LinearMap.ext fun a ↦ by
    rw [A.translation_apply, B.translation_apply, h, hvac]
  cases A; cases B; simp_all

/-! ### Goddard's super-uniqueness theorem -/

private theorem ncoeff_add_apply_eq_sum {p q : ZMod 2} {B : VertexOperator R V} {a : V} {N : ℕ}
    (h : B.IsSuperLocalOfOrder p q (A.field a) N) (m : ℤ) :
    (B[[m + N]]) a = ∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
      koszulSign p q • ((A.field a)[[-1 + ij.2]]) ((B[[m + ij.1]]) A.vacuum) := by
  have h₀ := LinearMap.congr_fun (VertexOperator.isSuperLocalOfOrder_iff.mp h m (-1)) A.vacuum
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, supercommutator_linearMap_apply,
    LinearMap.zero_apply, smul_sub, sum_sub_distrib] at h₀
  rw [sum_eq_single (N, 0) (fun ij hij hne ↦ ?_) (by simp), sub_eq_zero] at h₀
  · simpa using h₀
  · have hj : ij.2 ≠ 0 := fun hj ↦
      hne (Prod.ext (by simpa [hj] using mem_antidiagonal.mp hij) hj)
    rw [A.ncoeff_field_apply_vacuum_of_nonneg a _ (by omega), map_zero, smul_zero, smul_zero]

/-- **Goddard's super-uniqueness theorem.** If two fields `B, C : VertexOperator R V` of parity
`p : ZMod 2` are `(p, q)`-super-local to `A.field a` for every parity `q : ZMod 2` and every
homogeneous state `a ∈ ℳ q`, and agree on the vacuum vector in every mode, then `B = C`. -/
theorem eq_of_ncoeff_apply_vacuum_eq {p : ZMod 2} {B C : VertexOperator R V}
    (hB : ∀ (q : ZMod 2) {a : V}, a ∈ ℳ q → ∃ N : ℕ, B.IsSuperLocalOfOrder p q (A.field a) N)
    (hC : ∀ (q : ZMod 2) {a : V}, a ∈ ℳ q → ∃ N : ℕ, C.IsSuperLocalOfOrder p q (A.field a) N)
    (h : ∀ n : ℤ, (B[[n]]) A.vacuum = (C[[n]]) A.vacuum) : B = C := by
  refine VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun a ↦ ?_
  induction a using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous q x =>
    obtain ⟨N₁, h₁⟩ := hB q x.2
    obtain ⟨N₂, h₂⟩ := hC q x.2
    rw [show n = n - (max N₁ N₂ : ℕ) + (max N₁ N₂ : ℕ) by ring,
      A.ncoeff_add_apply_eq_sum (h₁.mono (le_max_left N₁ N₂)),
      A.ncoeff_add_apply_eq_sum (h₂.mono (le_max_right N₁ N₂))]
    simp only [h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Goddard's super-uniqueness theorem**, state-field form: if `b ∈ ℳ p` is homogeneous of
parity `p`, and a field `B : VertexOperator R V` is `(p, q)`-super-local to `A.field a` for every
`q : ZMod 2` and `a ∈ ℳ q` and satisfies `(B[[n]]) |0⟩ = ((A.field b)[[n]]) |0⟩` for all `n : ℤ`,
then `B = A.field b`. -/
theorem eq_field_of_ncoeff_apply_vacuum_eq {p : ZMod 2} {B : VertexOperator R V} {b : V}
    (hb : b ∈ ℳ p)
    (hB : ∀ (q : ZMod 2) {a : V}, a ∈ ℳ q → ∃ N : ℕ, B.IsSuperLocalOfOrder p q (A.field a) N)
    (h : ∀ n : ℤ, (B[[n]]) A.vacuum = ((A.field b)[[n]]) A.vacuum) : B = A.field b :=
  A.eq_of_ncoeff_apply_vacuum_eq hB (fun q _ ha ↦ A.exists_isSuperLocalOfOrder p q hb ha) h

end Basic

/-! ### Bridges to `TauCeti.FormalVertexAxioms` -/

section PurelyEvenBridge
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Every `TauCeti.FormalVertexAxioms R V` canonically defines a formal vertex superalgebra on `V`
equipped with its purely even grading `purelyEvenGrading R V`. -/
def ofFormalVertexAxioms (A : TauCeti.FormalVertexAxioms R V) :
    VertexSuperalgebra R V (purelyEvenGrading R V) where
  field := A.field
  vacuum := A.vacuum
  translation := A.translation
  vacuum_mem := mem_purelyEvenGrading_zero R V A.vacuum
  translation_mem p {a} ha := by
    rcases eq_zero_or_eq_one p with rfl | rfl
    · exact mem_purelyEvenGrading_zero R V _
    · rw [mem_purelyEvenGrading_one_iff] at ha ⊢; rw [ha, map_zero]
  ncoeff_field_mem p q {a b} n ha hb := by
    rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl
    · exact mem_purelyEvenGrading_zero R V _
    · rw [mem_purelyEvenGrading_one_iff] at hb; rw [hb, map_zero]; exact Submodule.zero_mem _
    · rw [mem_purelyEvenGrading_one_iff] at ha
      rw [ha, map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply]; exact Submodule.zero_mem _
    · rw [mem_purelyEvenGrading_one_iff] at hb; rw [hb, map_zero]; exact Submodule.zero_mem _
  translation_vacuum := A.translation_vacuum
  ncoeff_field_vacuum := A.ncoeff_field_vacuum
  ncoeff_field_apply_vacuum_of_nonneg := A.ncoeff_field_apply_vacuum_of_nonneg
  ncoeff_neg_one_field_apply_vacuum := A.ncoeff_neg_one_field_apply_vacuum
  field_translation := A.field_translation
  lie_translation_ncoeff := A.lie_translation_ncoeff
  exists_isSuperLocalOfOrder p q {a b} ha _ := by
    rcases eq_zero_or_eq_one p with rfl | rfl
    · obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder a b
      exact ⟨N, VertexOperator.isSuperLocalOfOrder_zero_left_iff.mpr hN⟩
    · rw [mem_purelyEvenGrading_one_iff] at ha; subst ha; rw [map_zero]
      exact ⟨0, VertexOperator.IsSuperLocalOfOrder.zero_left 1 q (A.field b) 0⟩

/-- The state-field map of `ofFormalVertexAxioms A` coincides with `A.field`. -/
@[simp, grind =] theorem ofFormalVertexAxioms_field (A : TauCeti.FormalVertexAxioms R V) :
    (ofFormalVertexAxioms A).field = A.field := (rfl)

/-- The vacuum vector of `ofFormalVertexAxioms A` coincides with `A.vacuum`. -/
@[simp, grind =] theorem ofFormalVertexAxioms_vacuum (A : TauCeti.FormalVertexAxioms R V) :
    (ofFormalVertexAxioms A).vacuum = A.vacuum := (rfl)

/-- The translation operator of `ofFormalVertexAxioms A` coincides with `A.translation`. -/
@[simp, grind =] theorem ofFormalVertexAxioms_translation (A : TauCeti.FormalVertexAxioms R V) :
    (ofFormalVertexAxioms A).translation = A.translation := (rfl)

/-- Conversely, any formal vertex superalgebra whose odd sector vanishes (`ℳ 1 = ⊥`) forgets to an
ordinary formal vertex algebra `TauCeti.FormalVertexAxioms R V`. -/
def toFormalVertexAxiomsOfOddEqBot {ℳ : ZMod 2 → Submodule R V} [DirectSum.Decomposition ℳ]
    (A : VertexSuperalgebra R V ℳ) (hodd : ℳ 1 = ⊥) :
    TauCeti.FormalVertexAxioms R V where
  field := A.field
  vacuum := A.vacuum
  translation := A.translation
  translation_vacuum := A.translation_vacuum
  ncoeff_field_vacuum := A.ncoeff_field_vacuum
  ncoeff_field_apply_vacuum_of_nonneg := A.ncoeff_field_apply_vacuum_of_nonneg
  ncoeff_neg_one_field_apply_vacuum := A.ncoeff_neg_one_field_apply_vacuum
  field_translation := A.field_translation
  lie_translation_ncoeff := A.lie_translation_ncoeff
  exists_isLocalOfOrder a b := by
    have hmem0 (x : V) : x ∈ ℳ 0 := by
      have hp1 : proj ℳ 1 x = 0 := by have hm := proj_mem ℳ 1 x; rwa [hodd, Submodule.mem_bot] at hm
      have hx := proj_zero_add_proj_one ℳ x; rw [hp1, add_zero] at hx; exact hx ▸ proj_mem ℳ 0 x
    obtain ⟨N, hN⟩ := A.exists_isSuperLocalOfOrder 0 0 (hmem0 a) (hmem0 b)
    exact ⟨N, VertexOperator.isSuperLocalOfOrder_zero_left_iff.mp hN⟩

/-- The state-field map of `toFormalVertexAxiomsOfOddEqBot A hodd` coincides with `A.field`. -/
@[simp, grind =] theorem toFormalVertexAxiomsOfOddEqBot_field {ℳ : ZMod 2 → Submodule R V}
    [DirectSum.Decomposition ℳ] (A : VertexSuperalgebra R V ℳ) (hodd : ℳ 1 = ⊥) :
    (A.toFormalVertexAxiomsOfOddEqBot hodd).field = A.field := (rfl)

/-- The vacuum vector of `toFormalVertexAxiomsOfOddEqBot A hodd` coincides with `A.vacuum`. -/
@[simp, grind =] theorem toFormalVertexAxiomsOfOddEqBot_vacuum {ℳ : ZMod 2 → Submodule R V}
    [DirectSum.Decomposition ℳ] (A : VertexSuperalgebra R V ℳ) (hodd : ℳ 1 = ⊥) :
    (A.toFormalVertexAxiomsOfOddEqBot hodd).vacuum = A.vacuum := (rfl)

/-- The translation operator of `toFormalVertexAxiomsOfOddEqBot A hodd` coincides with
`A.translation`. -/
@[simp, grind =] theorem toFormalVertexAxiomsOfOddEqBot_translation {ℳ : ZMod 2 → Submodule R V}
    [DirectSum.Decomposition ℳ] (A : VertexSuperalgebra R V ℳ) (hodd : ℳ 1 = ⊥) :
    (A.toFormalVertexAxiomsOfOddEqBot hodd).translation = A.translation := (rfl)

/-- Canonical bijection between purely-even formal vertex superalgebras on `V` and
`TauCeti.FormalVertexAxioms R V`. -/
def equivFormalVertexAxioms :
    VertexSuperalgebra R V (purelyEvenGrading R V) ≃ TauCeti.FormalVertexAxioms R V where
  toFun A := A.toFormalVertexAxiomsOfOddEqBot (purelyEvenGrading_one R V)
  invFun := ofFormalVertexAxioms
  left_inv A := ext (ofFormalVertexAxioms_field (A.toFormalVertexAxiomsOfOddEqBot _))
  right_inv A := TauCeti.FormalVertexAxioms.ext
    (toFormalVertexAxiomsOfOddEqBot_field (ofFormalVertexAxioms A) _)

/-- Forward evaluation of `equivFormalVertexAxioms` forgets a purely-even vertex superalgebra via
`toFormalVertexAxiomsOfOddEqBot`. -/
@[simp, grind =] theorem equivFormalVertexAxioms_apply
    (A : VertexSuperalgebra R V (purelyEvenGrading R V)) :
    equivFormalVertexAxioms A =
      A.toFormalVertexAxiomsOfOddEqBot (purelyEvenGrading_one R V) := (rfl)

/-- Inverse evaluation of `equivFormalVertexAxioms` constructs a purely-even vertex superalgebra
via `ofFormalVertexAxioms`. -/
@[simp, grind =] theorem equivFormalVertexAxioms_symm_apply (A : TauCeti.FormalVertexAxioms R V) :
    equivFormalVertexAxioms.symm A = ofFormalVertexAxioms A := (rfl)

end PurelyEvenBridge

/-! ### Zero-translation supercommutative vertex superalgebras -/

section SuperCommutative
variable (R V : Type*) [CommRing R] [Ring V] [Algebra R V]
  (ℳ : ZMod 2 → Submodule R V) [DirectSum.Decomposition ℳ]
  [SetLike.GradedMonoid ℳ] [IsSuperCommutative ℳ]

/-- Any supercommutative `ZMod 2`-graded `R`-algebra `(V, ℳ)` forms a holomorphic zero-translation
formal vertex superalgebra with vacuum `1`, translation `0`, and constant-mode state-field map
`Y(a, z) = (LinearMap.mulLeft R a) · z ^ 0`. -/
def ofSuperCommutative : VertexSuperalgebra R V ℳ where
  field := VertexOperator.constField.comp (Algebra.lmul R V).toLinearMap
  vacuum := 1
  translation := 0
  vacuum_mem := SetLike.one_mem_graded ℳ
  translation_mem _ _ _ := Submodule.zero_mem _
  ncoeff_field_mem p q {a b} n ha hb := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, VertexOperator.ncoeff_constField]
    split_ifs
    · exact SetLike.mul_mem_graded ha hb
    · exact Submodule.zero_mem _
  translation_vacuum := rfl
  ncoeff_field_vacuum n := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, VertexOperator.ncoeff_constField]
    split_ifs
    · ext x; simp
    · rfl
  ncoeff_field_apply_vacuum_of_nonneg a n hn := by simp [show n ≠ -1 by omega]
  ncoeff_neg_one_field_apply_vacuum a := by simp
  field_translation a := by simp
  lie_translation_ncoeff a n := by simp [Ring.lie_def]
  exists_isSuperLocalOfOrder p q {a b} ha hb := by
    refine ⟨0, ?_⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      VertexOperator.isSuperLocalOfOrder_constField_iff]
    ext c
    have hsc : supercommutator p q a b = 0 := IsSuperCommutative.supercommutator_eq_zero ha hb
    have hmul : a * (b * c) - koszulSign p q • (b * (a * c)) =
        supercommutator p q a b * c := by
      rcases Int.units_eq_one_or (koszulSign p q) with h | h <;>
        simp [supercommutator_def, h, sub_mul, add_mul, mul_assoc]
    change a * (b * c) - koszulSign p q • (b * (a * c)) = 0
    rw [hmul, hsc, zero_mul]

/-- The vacuum of `ofSuperCommutative R V ℳ` is the multiplicative unit `1 : V`. -/
@[simp, grind =] theorem ofSuperCommutative_vacuum : (ofSuperCommutative R V ℳ).vacuum = 1 := (rfl)

/-- The translation operator of `ofSuperCommutative R V ℳ` is `0`. -/
@[simp, grind =] theorem ofSuperCommutative_translation :
    (ofSuperCommutative R V ℳ).translation = 0 := (rfl)

/-- The state-field map of `ofSuperCommutative R V ℳ` sends `a` to the constant-mode left
multiplication field. -/
@[simp, grind =] theorem ofSuperCommutative_field_apply (a : V) :
    (ofSuperCommutative R V ℳ).field a =
      VertexOperator.constField (LinearMap.mulLeft R a) := (rfl)

end SuperCommutative
end VertexSuperalgebra
end Superalgebra

/-! ### Non-vacuity and separation witnesses on `[Nontrivial]` carriers -/

namespace VertexOperator

/-- The odd skew-swap endomorphism `(x, y) ↦ (y, -x)` on `R × R`. -/
def oddSkewSwapProdMap (R : Type*) [Ring R] : (R × R) →ₗ[R] (R × R) :=
  (LinearMap.inl R R R).comp (LinearMap.snd R R R) -
    (LinearMap.inr R R R).comp (LinearMap.fst R R R)

/-- Unfolding identity for `oddSkewSwapProdMap R`. -/
theorem oddSkewSwapProdMap_def (R : Type*) [Ring R] :
    oddSkewSwapProdMap R =
      (LinearMap.inl R R R).comp (LinearMap.snd R R R) -
        (LinearMap.inr R R R).comp (LinearMap.fst R R R) := (rfl)

/-- Coordinate evaluation of `oddSkewSwapProdMap R` on a pair `x : R × R`. -/
@[simp, grind =] theorem oddSkewSwapProdMap_apply {R : Type*} [Ring R] (x : R × R) :
    oddSkewSwapProdMap R x = (x.2, -x.1) := by ext <;> simp [oddSkewSwapProdMap]

/-- `oddSkewSwapProdMap R` is homogeneous of odd parity `1` for `Superalgebra.prodGrading R R R`. -/
theorem isHomogeneous_one_oddSkewSwapProdMap (R : Type*) [Ring R] :
    TauCeti.LinearMap.IsHomogeneous (oddSkewSwapProdMap R)
      (Superalgebra.prodGrading R R R) (Superalgebra.prodGrading R R R) 1 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro i x hx
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · simp_all
  · change oddSkewSwapProdMap R x ∈ Superalgebra.prodGrading R R R 0; simp_all

/-- `LinearEquiv.prodComm R R R` is homogeneous of odd parity `1` for `prodGrading R R R`. -/
theorem isHomogeneous_one_prodComm (R : Type*) [Semiring R] :
    TauCeti.LinearMap.IsHomogeneous (LinearEquiv.prodComm R R R).toLinearMap
      (Superalgebra.prodGrading R R R) (Superalgebra.prodGrading R R R) 1 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro i x hx
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · simp_all
  · change (LinearEquiv.prodComm R R R).toLinearMap x ∈ Superalgebra.prodGrading R R R 0; simp_all

/-- Explicit odd constant-mode field `A(z) = oddSkewSwapProdMap ℚ · z ^ 0` on `ℚ × ℚ`. -/
def oddSkewSwapFieldRat : VertexOperator ℚ (ℚ × ℚ) := constField (oddSkewSwapProdMap ℚ)

/-- Unfolding identity for `oddSkewSwapFieldRat`. -/
theorem oddSkewSwapFieldRat_def : oddSkewSwapFieldRat = constField (oddSkewSwapProdMap ℚ) := (rfl)

/-- Explicit odd constant-mode field `B(z) = prodComm · z ^ 0` on `ℚ × ℚ`. -/
def oddSwapFieldRat : VertexOperator ℚ (ℚ × ℚ) :=
  constField (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap

/-- Unfolding identity for `oddSwapFieldRat`. -/
theorem oddSwapFieldRat_def :
    oddSwapFieldRat = constField (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap := (rfl)

/-- Explicit odd nilpotent constant-mode field `C(z) = oddNilpotentProdMap ℚ · z ^ 0` on `ℚ × ℚ`. -/
def oddNilpotentFieldRat : VertexOperator ℚ (ℚ × ℚ) :=
  constField (Superalgebra.oddNilpotentProdMap ℚ)

/-- Unfolding identity for `oddNilpotentFieldRat`. -/
theorem oddNilpotentFieldRat_def :
    oddNilpotentFieldRat = constField (Superalgebra.oddNilpotentProdMap ℚ) := (rfl)

/-- Every normalized mode of `oddSkewSwapFieldRat` is homogeneous of odd parity `1` on
`(ℚ × ℚ, prodGrading ℚ ℚ ℚ)`. -/
theorem isHomogeneous_one_ncoeff_oddSkewSwapFieldRat (n : ℤ) :
    TauCeti.LinearMap.IsHomogeneous (oddSkewSwapFieldRat[[n]])
      (Superalgebra.prodGrading ℚ ℚ ℚ) (Superalgebra.prodGrading ℚ ℚ ℚ) 1 := by
  rw [oddSkewSwapFieldRat_def, ncoeff_constField]; split_ifs
  · exact isHomogeneous_one_oddSkewSwapProdMap ℚ
  · exact TauCeti.LinearMap.isHomogeneous_zero _ _ 1

/-- Every normalized mode of `oddSwapFieldRat` is homogeneous of odd parity `1` on
`(ℚ × ℚ, prodGrading ℚ ℚ ℚ)`. -/
theorem isHomogeneous_one_ncoeff_oddSwapFieldRat (n : ℤ) :
    TauCeti.LinearMap.IsHomogeneous (oddSwapFieldRat[[n]])
      (Superalgebra.prodGrading ℚ ℚ ℚ) (Superalgebra.prodGrading ℚ ℚ ℚ) 1 := by
  rw [oddSwapFieldRat_def, ncoeff_constField]; split_ifs
  · exact isHomogeneous_one_prodComm ℚ
  · exact TauCeti.LinearMap.isHomogeneous_zero _ _ 1

/-- The `(-1)`-modes of `oddSkewSwapFieldRat` and `oddSwapFieldRat` have nonzero composite on
`ℚ × ℚ`. -/
theorem ncoeff_neg_one_oddSkewSwapFieldRat_mul_oddSwapFieldRat_ne_zero :
    oddSkewSwapFieldRat[[-1]] * oddSwapFieldRat[[-1]] ≠ 0 := by
  rw [oddSkewSwapFieldRat_def, oddSwapFieldRat_def, ncoeff_neg_one_constField,
    ncoeff_neg_one_constField]
  intro h; have h10 := congrArg Prod.fst (DFunLike.congr_fun h (1, 0)); norm_num at h10

/-- Positive super-locality witness: `oddSkewSwapFieldRat` and `oddSwapFieldRat` are `(1, 1)`-super-
local of order `0` on `ℚ × ℚ`. -/
theorem isSuperLocalOfOrder_zero_oddSkewSwapFieldRat_oddSwapFieldRat :
    oddSkewSwapFieldRat.IsSuperLocalOfOrder 1 1 oddSwapFieldRat 0 := by
  rw [oddSkewSwapFieldRat_def, oddSwapFieldRat_def, isSuperLocalOfOrder_constField_iff]
  exact LinearMap.ext fun x ↦ by ext <;> simp

/-- Order-`1` super-locality witness for `oddSkewSwapFieldRat` and `oddSwapFieldRat` on `ℚ × ℚ`. -/
theorem isSuperLocalOfOrder_one_oddSkewSwapFieldRat_oddSwapFieldRat :
    oddSkewSwapFieldRat.IsSuperLocalOfOrder 1 1 oddSwapFieldRat 1 :=
  isSuperLocalOfOrder_zero_oddSkewSwapFieldRat_oddSwapFieldRat.succ

/-- Strict separation from ordinary `(0, 0)`-locality: `oddSkewSwapFieldRat` and `oddSwapFieldRat`
fail `IsLocalOfOrder` at every order `N : ℕ`. -/
theorem not_isLocalOfOrder_oddSkewSwapFieldRat_oddSwapFieldRat (N : ℕ) :
    ¬ oddSkewSwapFieldRat.IsLocalOfOrder oddSwapFieldRat N := by
  rw [oddSkewSwapFieldRat_def, oddSwapFieldRat_def, isLocalOfOrder_constField_iff]
  intro h; have h10 := congrArg Prod.fst (DFunLike.congr_fun h (1, 0)); norm_num at h10

/-- Negative witness for `(1, 1)`-super-locality on `ℚ × ℚ`: `oddNilpotentFieldRat` and
`oddSwapFieldRat` are not `(1, 1)`-super-local of any order `N : ℕ`. -/
theorem not_isSuperLocalOfOrder_oddNilpotentFieldRat_oddSwapFieldRat (N : ℕ) :
    ¬ oddNilpotentFieldRat.IsSuperLocalOfOrder 1 1 oddSwapFieldRat N := by
  rw [oddNilpotentFieldRat_def, oddSwapFieldRat_def, isSuperLocalOfOrder_constField_iff]
  exact Superalgebra.supercommutator_oddNilpotentProdMap_prodComm_ne_zero ℚ

end VertexOperator

namespace Superalgebra

/-- Concrete holomorphic zero-translation formal vertex superalgebra structure on the exterior
algebra `ExteriorAlgebra R M` equipped with its canonical `ZMod 2`-grading
`CliffordAlgebra.evenOdd (0 : QuadraticForm R M)`. -/
def exteriorVertexSuperalgebra (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    VertexSuperalgebra R (ExteriorAlgebra R M)
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) :=
  VertexSuperalgebra.ofSuperCommutative R (ExteriorAlgebra R M)
    (CliffordAlgebra.evenOdd (0 : QuadraticForm R M))

/-- Unfolding identity for `exteriorVertexSuperalgebra R M`. -/
theorem exteriorVertexSuperalgebra_def (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    exteriorVertexSuperalgebra R M =
      VertexSuperalgebra.ofSuperCommutative R (ExteriorAlgebra R M)
        (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) := (rfl)

/-- The vacuum of `exteriorVertexSuperalgebra R M` is `1`. -/
@[simp, grind =] theorem exteriorVertexSuperalgebra_vacuum (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] : (exteriorVertexSuperalgebra R M).vacuum = 1 := (rfl)

/-- The translation operator of `exteriorVertexSuperalgebra R M` is `0`. -/
@[simp, grind =] theorem exteriorVertexSuperalgebra_translation (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] : (exteriorVertexSuperalgebra R M).translation = 0 := (rfl)

/-- The state-field map of `exteriorVertexSuperalgebra R M` sends `a` to the constant-mode left
multiplication field. -/
@[simp, grind =] theorem exteriorVertexSuperalgebra_field_apply (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] (a : ExteriorAlgebra R M) :
    (exteriorVertexSuperalgebra R M).field a =
      VertexOperator.constField (LinearMap.mulLeft R a) := (rfl)

/-- Over any nontrivial commutative ring `R`, the odd sector of `ExteriorAlgebra R R` is
nontrivial (`≠ ⊥`). -/
theorem odd_exteriorAlgebra_self_ne_bot (R : Type*) [CommRing R] [Nontrivial R] :
    CliffordAlgebra.evenOdd (0 : QuadraticForm R R) 1 ≠ ⊥ := by
  intro h
  have hmem : dualGrassmannGen R ∈ (⊥ : Submodule R (ExteriorAlgebra R R)) :=
    h ▸ dualGrassmannGen_mem_one R
  rw [Submodule.mem_bot] at hmem
  exact dualGrassmannGen_ne_zero R hmem

/-- Concrete non-vacuity witness on `ExteriorAlgebra ℚ ℚ`: `exteriorVertexSuperalgebra ℚ ℚ` is a
formal vertex superalgebra whose odd sector `ℳ 1` is nonzero and whose odd generator field acts
nontrivially on the vacuum. -/
theorem exteriorVertexSuperalgebra_rat_odd_ne_bot :
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ ℚ) 1 ≠ ⊥ ∧
      (((exteriorVertexSuperalgebra ℚ ℚ).field (dualGrassmannGen ℚ))[[-1]])
        (exteriorVertexSuperalgebra ℚ ℚ).vacuum ≠ 0 := by
  refine ⟨odd_exteriorAlgebra_self_ne_bot ℚ, ?_⟩
  rw [(exteriorVertexSuperalgebra ℚ ℚ).ncoeff_neg_one_field_apply_vacuum]
  exact dualGrassmannGen_ne_zero ℚ

end Superalgebra

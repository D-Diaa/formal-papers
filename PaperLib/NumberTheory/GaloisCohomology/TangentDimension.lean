module

public import PaperLib.NumberTheory.GaloisCohomology.Defs

import TauCeti.Data.Int.MulPred
import TauCeti.Data.Nat.Choose.Basic

/-!
# Local Smooth Tangent Dimensions and Global Euler–Poincaré Specializations

This module establishes closed-form low-degree cohomology and $1$-cocycle dimension formulas for
$k$-linear group representations `A : Rep k G` satisfying the Tate local duality, local
Euler–Poincaré, and global Euler–Poincaré conditions from
`PaperLib.NumberTheory.GaloisCohomology.Defs`, together with their local and global adjoint
specializations:

1. **Local smooth $1$-cocycle dimensions**: solving the local Euler–Poincaré relation for
   $\dim_k H^1(G, A)$ (`GaloisCohomology.natCast_finrank_groupCohomology_one_eq`), cancelling
   $\dim_k H^0(G, A)$ in $z^1(G, A) - \dim_k H^2(G, A) = (\dim_k A)(1 + d_v)$
   (`GaloisCohomology.cocycleOneFormula_sub_h2_eq`), vanishing of $H^2(G, A)$ when
   $(A_{\mathrm{dual}})^G = 0$, and the unobstructed $1$-cocycle dimension formula
   $\dim_k Z^1(G, A) = (\dim_k A)(1 + d_v)$
   (`GaloisCohomology.finrank_cocycles₁_eq_of_dual_invariants_eq_zero`,
   `GaloisCohomology.finrank_cocycles₁_eq_of_dual_invariants_eq_bot`).
2. **Local full and traceless adjoint specializations**: `GaloisCohomology.localAdjointZ1Dim` and
   `GaloisCohomology.localTracelessAdjointZ1Dim`, the determinant splitting identity
   `GaloisCohomology.localTracelessAdjointZ1Dim_add_one_add_eq`, truncation-free $\mathbb{Z}$-cast
   expansion `GaloisCohomology.natCast_localTracelessAdjointZ1Dim`, and $1$-cocycle dimension
   specializations for $\dim_k A = n^2$ and $\dim_k A = n^2 - 1$ ($n \ge 1$).
3. **Global Euler–Poincaré differences and polarized/Hilbert specializations**: vanishing-$H^0$
   difference formulas (`GaloisCohomology.h1_sub_h2_eq_of_h0_eq_zero`,
   `GaloisCohomology.h1_sub_h2_eq_signedArchimedeanDefect_of_h0_eq_zero`,
   `GaloisCohomology.h1_sub_h2_eq_archimedeanDefect_of_h0_eq_zero`), consecutive binomial and
   triangular sum identities (`Nat.choose_two_add_mul_succ_div_two`,
   `Nat.choose_two_add_choose_succ_two`, `Int.two_mul_mul_sub_one_ediv_two`,
   `Int.mul_sub_one_ediv_two_add_mul_add_one_ediv_two`), and the global Euler–Poincaré difference
   invariants `GaloisCohomology.polarizedAdjointEulerPoincareDiff` and
   `GaloisCohomology.hilbertAdjointEulerPoincareDiff` with their representation specializations.

## Main declarations

- `GaloisCohomology.natCast_finrank_groupCohomology_one_eq`,
  `GaloisCohomology.cocycleOneFormula_sub_h2_eq`,
  `GaloisCohomology.finrank_groupCohomology_two_eq_zero_of_dual_invariants_eq_zero`,
  `GaloisCohomology.subsingleton_groupCohomology_two_of_dual_invariants_eq_bot`,
  `GaloisCohomology.isZero_groupCohomology_two_of_dual_invariants_eq_bot`,
  `GaloisCohomology.natCast_finrank_cocycles₁_eq_of_dual_invariants_eq_zero`,
  `GaloisCohomology.finrank_cocycles₁_eq_of_dual_invariants_eq_bot`: local smooth $1$-cocycle
  dimension formulas.
- `GaloisCohomology.localAdjointZ1Dim`, `GaloisCohomology.localTracelessAdjointZ1Dim`,
  `GaloisCohomology.localTracelessAdjointZ1Dim_add_one_add_eq`,
  `GaloisCohomology.natCast_localTracelessAdjointZ1Dim`,
  `GaloisCohomology.finrank_cocycles₁_eq_localAdjointZ1Dim`,
  `GaloisCohomology.finrank_cocycles₁_eq_localTracelessAdjointZ1Dim`,
  `GaloisCohomology.natCast_finrank_cocycles₁_eq_localTracelessAdjointZ1Dim_int`: full and
  traceless adjoint local $1$-cocycle dimensions and specializations.
- `GaloisCohomology.h1_sub_h2_eq_of_h0_eq_zero`,
  `GaloisCohomology.h1_sub_h2_eq_signedArchimedeanDefect_of_h0_eq_zero`,
  `GaloisCohomology.h1_sub_h2_eq_archimedeanDefect_of_h0_eq_zero`: global Euler–Poincaré
  differences when $H^0(G, A) = 0$.
- `Nat.choose_two_add_choose_succ_two`,
  `Int.mul_sub_one_ediv_two_add_mul_add_one_ediv_two`: consecutive binomial and halved-product sum
  identities in $\mathbb{N}$ and $\mathbb{Z}$ extending `Nat.choose_two_add_mul_succ_div_two` and
  `Int.two_mul_mul_sub_one_ediv_two`.
- `GaloisCohomology.polarizedAdjointEulerPoincareDiff`,
  `GaloisCohomology.hilbertAdjointEulerPoincareDiff`,
  `GaloisCohomology.h1_sub_h2_eq_polarizedAdjointEulerPoincareDiff`,
  `GaloisCohomology.h1_sub_h2_eq_hilbertAdjointEulerPoincareDiff`: polarized and Hilbert modular
  adjoint global Euler–Poincaré differences and specializations.
-/

@[expose] public section

/-! ### Consecutive binomial and halved-product sum identities -/

namespace Nat

/-- The sum of two consecutive second binomial coefficients $\binom{n}{2} + \binom{n + 1}{2}$
equals $n^2$ for every $n \in \mathbb{N}$. -/
theorem choose_two_add_choose_succ_two (n : ℕ) :
    n.choose 2 + (n + 1).choose 2 = n ^ 2 :=
  calc
    n.choose 2 + (n + 1).choose 2
        = n.choose 2 + n * (n + 1) / 2 := by
          rw [choose_two_right (n + 1), Nat.add_sub_cancel, Nat.mul_comm (n + 1) n]
    _ = n * n := choose_two_add_mul_succ_div_two n
    _ = n ^ 2 := (sq n).symm

end Nat

namespace Int

/-- Over $\mathbb{Z}$, the sum of the two consecutive halved products $\frac{m(m - 1)}{2}$ and
$\frac{m(m + 1)}{2}$ (both exact quotients by $2$) equals $m^2$ for every $m \in \mathbb{Z}$. -/
theorem mul_sub_one_ediv_two_add_mul_add_one_ediv_two (m : ℤ) :
    m * (m - 1) / 2 + m * (m + 1) / 2 = m ^ 2 := by
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  have h2 : m * (m + 1) = (m + 1) * (m + 1 - 1) := by ring
  rw [mul_add, two_mul_mul_sub_one_ediv_two, h2, two_mul_mul_sub_one_ediv_two]
  ring

end Int

namespace GaloisCohomology

/-! ### Local smooth $1$-cocycle dimension formulas -/

section LocalSmoothTangentDim

universe u

open CategoryTheory groupCohomology

variable {k G : Type u} [Field k] [Group G]

/-- Under `SatisfiesLocalEulerPoincare A localDegree`, the integer-cast dimension of $H^1(G, A)$
equals `expectedLocalH1Dim A localDegree`. -/
theorem natCast_finrank_groupCohomology_one_eq (A : Rep.{u} k G) (localDegree : ℕ)
    [SatisfiesLocalEulerPoincare A localDegree] :
    (Module.finrank k (groupCohomology A 1) : ℤ) = expectedLocalH1Dim A localDegree := by
  have hEP := SatisfiesLocalEulerPoincare.h1_sub_h0_sub_h2_eq (A := A) (localDegree := localDegree)
  rw [expectedLocalH1Dim_apply]
  linarith

/-- Under `SatisfiesLocalEulerPoincare A localDegree`, the degree-$0$ invariant dimension cancels
between `cocycleOneFormula A` and the local Euler–Poincaré identity, giving
$z^1(G, A) - \dim_k H^2(G, A) = (\dim_k A)(1 + d_v)$ in $\mathbb{Z}$. -/
theorem cocycleOneFormula_sub_h2_eq (A : Rep.{u} k G) (localDegree : ℕ)
    [SatisfiesLocalEulerPoincare A localDegree] :
    cocycleOneFormula A - (Module.finrank k (groupCohomology A 2) : ℤ) =
      (Module.finrank k A.V : ℤ) * (1 + (localDegree : ℤ)) := by
  have hEP := SatisfiesLocalEulerPoincare.h1_sub_h0_sub_h2_eq (A := A) (localDegree := localDegree)
  rw [cocycleOneFormula_apply]
  linarith

/-- Under `SatisfiesTateLocalDuality A dualTwist`, the invariant submodule
$(A_{\mathrm{dual}})^G$ has $k$-dimension zero if and only if $(A_{\mathrm{dual}})^G = \bot$. -/
theorem finrank_invariants_dual_eq_zero_iff (A dualTwist : Rep.{u} k G)
    [SatisfiesTateLocalDuality A dualTwist] :
    Module.finrank k dualTwist.ρ.invariants = 0 ↔ dualTwist.ρ.invariants = ⊥ := by
  have : FiniteDimensional k dualTwist.ρ.invariants :=
    SatisfiesTateLocalDuality.finiteDimensional_invariants_dual (A := A)
  exact Submodule.finrank_eq_zero

/-- Under `SatisfiesTateLocalDuality A dualTwist`, if $\dim_k (A_{\mathrm{dual}})^G = 0$, then
$\dim_k H^2(G, A) = 0$. -/
theorem finrank_groupCohomology_two_eq_zero_of_dual_invariants_eq_zero
    (A dualTwist : Rep.{u} k G) [SatisfiesTateLocalDuality A dualTwist]
    (h0Dual : Module.finrank k dualTwist.ρ.invariants = 0) :
    Module.finrank k (groupCohomology A 2) = 0 := by
  rw [SatisfiesTateLocalDuality.finrank_h2_eq_finrank_h0_dual (A := A) (dualTwist := dualTwist),
    finrank_groupCohomology_zero_eq_finrank_invariants, h0Dual]

/-- Under `SatisfiesTateLocalDuality A dualTwist`, if $(A_{\mathrm{dual}})^G = \bot$, then
$\dim_k H^2(G, A) = 0$. -/
theorem finrank_groupCohomology_two_eq_zero_of_dual_invariants_eq_bot
    (A dualTwist : Rep.{u} k G) [SatisfiesTateLocalDuality A dualTwist]
    (h0Dual : dualTwist.ρ.invariants = ⊥) :
    Module.finrank k (groupCohomology A 2) = 0 :=
  finrank_groupCohomology_two_eq_zero_of_dual_invariants_eq_zero A dualTwist
    ((finrank_invariants_dual_eq_zero_iff A dualTwist).mpr h0Dual)

/-- Under `SatisfiesTateLocalDuality A dualTwist`, if $(A_{\mathrm{dual}})^G = \bot$, then
$H^2(G, A)$ is a subsingleton (the trivial $k$-vector space). -/
theorem subsingleton_groupCohomology_two_of_dual_invariants_eq_bot
    (A dualTwist : Rep.{u} k G) [SatisfiesTateLocalDuality A dualTwist]
    (h0Dual : dualTwist.ρ.invariants = ⊥) :
    Subsingleton (groupCohomology A 2) := by
  have : FiniteDimensional k (groupCohomology A 2) :=
    SatisfiesTateLocalDuality.finiteDimensional_h2 (A := A) (dualTwist := dualTwist)
  exact (Module.finrank_zero_iff (R := k) (M := groupCohomology A 2)).mp
    (finrank_groupCohomology_two_eq_zero_of_dual_invariants_eq_bot A dualTwist h0Dual)

/-- Under `SatisfiesTateLocalDuality A dualTwist`, if $(A_{\mathrm{dual}})^G = \bot$, then
$H^2(G, A)$ is a zero object in `ModuleCat k`. -/
theorem isZero_groupCohomology_two_of_dual_invariants_eq_bot
    (A dualTwist : Rep.{u} k G) [SatisfiesTateLocalDuality A dualTwist]
    (h0Dual : dualTwist.ρ.invariants = ⊥) :
    Limits.IsZero (groupCohomology A 2) := by
  have : Subsingleton (groupCohomology A 2) :=
    subsingleton_groupCohomology_two_of_dual_invariants_eq_bot A dualTwist h0Dual
  exact ModuleCat.isZero_of_subsingleton (groupCohomology A 2)

/-- Under Tate local duality and the local Euler–Poincaré formula, if
$\dim_k (A_{\mathrm{dual}})^G = 0$, then `cocycleOneFormula A` equals $(\dim_k A)(1 + d_v)$ in
$\mathbb{Z}$. -/
theorem cocycleOneFormula_eq_of_dual_invariants_eq_zero
    (A dualTwist : Rep.{u} k G) (localDegree : ℕ)
    [SatisfiesTateLocalDuality A dualTwist] [SatisfiesLocalEulerPoincare A localDegree]
    (h0Dual : Module.finrank k dualTwist.ρ.invariants = 0) :
    cocycleOneFormula A = (Module.finrank k A.V : ℤ) * (1 + (localDegree : ℤ)) := by
  have h2 := finrank_groupCohomology_two_eq_zero_of_dual_invariants_eq_zero A dualTwist h0Dual
  have hdiff := cocycleOneFormula_sub_h2_eq A localDegree
  rw [h2, Nat.cast_zero, sub_zero] at hdiff
  exact hdiff

/-- Under Tate local duality and the local Euler–Poincaré formula, if
$(A_{\mathrm{dual}})^G = \bot$, then `cocycleOneFormula A` equals $(\dim_k A)(1 + d_v)$ in
$\mathbb{Z}$. -/
theorem cocycleOneFormula_eq_of_dual_invariants_eq_bot
    (A dualTwist : Rep.{u} k G) (localDegree : ℕ)
    [SatisfiesTateLocalDuality A dualTwist] [SatisfiesLocalEulerPoincare A localDegree]
    (h0Dual : dualTwist.ρ.invariants = ⊥) :
    cocycleOneFormula A = (Module.finrank k A.V : ℤ) * (1 + (localDegree : ℤ)) :=
  cocycleOneFormula_eq_of_dual_invariants_eq_zero A dualTwist localDegree
    ((finrank_invariants_dual_eq_zero_iff A dualTwist).mpr h0Dual)

/-- Local smooth $1$-cocycle dimension formula in $\mathbb{Z}$: when `cocycles₁ A` is
finite-dimensional over $k$ and $A$ satisfies Tate local duality with `dualTwist` and the local
Euler–Poincaré formula at `localDegree`, $\dim_k (A_{\mathrm{dual}})^G = 0$ implies
$\dim_k Z^1(G, A) = (\dim_k A)(1 + d_v)$ in $\mathbb{Z}$. -/
theorem natCast_finrank_cocycles₁_eq_of_dual_invariants_eq_zero
    (A dualTwist : Rep.{u} k G) (localDegree : ℕ)
    [FiniteDimensional k (cocycles₁ A)]
    [SatisfiesTateLocalDuality A dualTwist]
    [SatisfiesLocalEulerPoincare A localDegree]
    (h0Dual : Module.finrank k dualTwist.ρ.invariants = 0) :
    (Module.finrank k (cocycles₁ A) : ℤ) =
      (Module.finrank k A.V : ℤ) * (1 + (localDegree : ℤ)) := by
  have : FiniteDimensional k A.V :=
    SatisfiesLocalEulerPoincare.finiteDimensional_V (A := A) (localDegree := localDegree)
  rw [natCast_finrank_cocycles₁_eq_cocycleOneFormula A,
    cocycleOneFormula_eq_of_dual_invariants_eq_zero A dualTwist localDegree h0Dual]

/-- Local smooth $1$-cocycle dimension formula in $\mathbb{N}$: when `cocycles₁ A` is
finite-dimensional over $k$ and $A$ satisfies Tate local duality with `dualTwist` and the local
Euler–Poincaré formula at `localDegree`, $\dim_k (A_{\mathrm{dual}})^G = 0$ implies
$\dim_k Z^1(G, A) = (\dim_k A)(1 + d_v)$. -/
theorem finrank_cocycles₁_eq_of_dual_invariants_eq_zero
    (A dualTwist : Rep.{u} k G) (localDegree : ℕ)
    [FiniteDimensional k (cocycles₁ A)]
    [SatisfiesTateLocalDuality A dualTwist]
    [SatisfiesLocalEulerPoincare A localDegree]
    (h0Dual : Module.finrank k dualTwist.ρ.invariants = 0) :
    Module.finrank k (cocycles₁ A) = Module.finrank k A.V * (1 + localDegree) := by
  apply Nat.cast_injective (R := ℤ)
  rw [natCast_finrank_cocycles₁_eq_of_dual_invariants_eq_zero A dualTwist localDegree h0Dual]
  push_cast
  ring

/-- Local smooth $1$-cocycle dimension formula in $\mathbb{Z}$ under
$(A_{\mathrm{dual}})^G = \bot$: when `cocycles₁ A` is finite-dimensional over $k$ and $A$
satisfies Tate local duality with `dualTwist` and the local Euler–Poincaré formula at
`localDegree`, $(\dim_k Z^1(G, A) : \mathbb{Z}) = (\dim_k A)(1 + d_v)$. -/
theorem natCast_finrank_cocycles₁_eq_of_dual_invariants_eq_bot
    (A dualTwist : Rep.{u} k G) (localDegree : ℕ)
    [FiniteDimensional k (cocycles₁ A)]
    [SatisfiesTateLocalDuality A dualTwist]
    [SatisfiesLocalEulerPoincare A localDegree]
    (h0Dual : dualTwist.ρ.invariants = ⊥) :
    (Module.finrank k (cocycles₁ A) : ℤ) =
      (Module.finrank k A.V : ℤ) * (1 + (localDegree : ℤ)) :=
  natCast_finrank_cocycles₁_eq_of_dual_invariants_eq_zero A dualTwist localDegree
    ((finrank_invariants_dual_eq_zero_iff A dualTwist).mpr h0Dual)

/-- Local smooth $1$-cocycle dimension formula in $\mathbb{N}$ under
$(A_{\mathrm{dual}})^G = \bot$: when `cocycles₁ A` is finite-dimensional over $k$ and $A$
satisfies Tate local duality with `dualTwist` and the local Euler–Poincaré formula at
`localDegree`, $\dim_k Z^1(G, A) = (\dim_k A)(1 + d_v)$. -/
theorem finrank_cocycles₁_eq_of_dual_invariants_eq_bot
    (A dualTwist : Rep.{u} k G) (localDegree : ℕ)
    [FiniteDimensional k (cocycles₁ A)]
    [SatisfiesTateLocalDuality A dualTwist]
    [SatisfiesLocalEulerPoincare A localDegree]
    (h0Dual : dualTwist.ρ.invariants = ⊥) :
    Module.finrank k (cocycles₁ A) = Module.finrank k A.V * (1 + localDegree) :=
  finrank_cocycles₁_eq_of_dual_invariants_eq_zero A dualTwist localDegree
    ((finrank_invariants_dual_eq_zero_iff A dualTwist).mpr h0Dual)

end LocalSmoothTangentDim

/-! ### Full and traceless adjoint local $1$-cocycle dimensions -/

section LocalAdjointCocycleSpecializations

universe u

open groupCohomology

/-- The full adjoint local $1$-cocycle dimension $z^1_{\mathrm{adj}}(n, d_v) := n^2 (1 + d_v)$
of rank $n \in \mathbb{N}$ at local degree $d_v \in \mathbb{N}$. -/
def localAdjointZ1Dim (n localDegree : ℕ) : ℕ := n ^ 2 * (1 + localDegree)

/-- Definitional unfolding of `GaloisCohomology.localAdjointZ1Dim`. -/
lemma localAdjointZ1Dim_def :
    localAdjointZ1Dim = fun n localDegree ↦ n ^ 2 * (1 + localDegree) := rfl

/-- Pointwise evaluation of `GaloisCohomology.localAdjointZ1Dim`. -/
@[simp, grind =]
lemma localAdjointZ1Dim_apply (n localDegree : ℕ) :
    localAdjointZ1Dim n localDegree = n ^ 2 * (1 + localDegree) := rfl

/-- The traceless adjoint local $1$-cocycle dimension
$z^1_{\mathrm{adj}^0}(n, d_v) := (n^2 - 1)(1 + d_v)$ of rank $n \in \mathbb{N}$ at local degree
$d_v \in \mathbb{N}$. Defined on $\mathbb{N}$ via `(n ^ 2 - 1) * (1 + localDegree)`, this matches
exact integer subtraction $((n : \mathbb{Z})^2 - 1)(1 + d_v)$ whenever $n \ge 1$ (see
`GaloisCohomology.natCast_localTracelessAdjointZ1Dim`). -/
def localTracelessAdjointZ1Dim (n localDegree : ℕ) : ℕ := (n ^ 2 - 1) * (1 + localDegree)

/-- Definitional unfolding of `GaloisCohomology.localTracelessAdjointZ1Dim`. -/
lemma localTracelessAdjointZ1Dim_def :
    localTracelessAdjointZ1Dim = fun n localDegree ↦ (n ^ 2 - 1) * (1 + localDegree) := rfl

/-- Pointwise evaluation of `GaloisCohomology.localTracelessAdjointZ1Dim`. -/
@[simp, grind =]
lemma localTracelessAdjointZ1Dim_apply (n localDegree : ℕ) :
    localTracelessAdjointZ1Dim n localDegree = (n ^ 2 - 1) * (1 + localDegree) := rfl

/-- For any $n \ge 1$ and $d_v \in \mathbb{N}$, adding $1 + d_v$ to
`localTracelessAdjointZ1Dim n localDegree` recovers `localAdjointZ1Dim n localDegree`. -/
theorem localTracelessAdjointZ1Dim_add_one_add_eq {n : ℕ} (hn : 1 ≤ n) (localDegree : ℕ) :
    localTracelessAdjointZ1Dim n localDegree + (1 + localDegree) =
      localAdjointZ1Dim n localDegree := by
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  rw [localTracelessAdjointZ1Dim_apply, localAdjointZ1Dim_apply]
  calc
    (n ^ 2 - 1) * (1 + localDegree) + (1 + localDegree) =
        (n ^ 2 - 1 + 1) * (1 + localDegree) := by ring
    _ = n ^ 2 * (1 + localDegree) := by rw [Nat.sub_add_cancel hn2]

/-- For any $n \ge 1$ and $d_v \in \mathbb{N}$, casting
`localTracelessAdjointZ1Dim n localDegree` to $\mathbb{Z}$ equals
$((n : \mathbb{Z})^2 - 1)(1 + d_v)$ without natural-number subtraction truncation. -/
theorem natCast_localTracelessAdjointZ1Dim {n : ℕ} (hn : 1 ≤ n) (localDegree : ℕ) :
    (localTracelessAdjointZ1Dim n localDegree : ℤ) =
      ((n : ℤ) ^ 2 - 1) * (1 + (localDegree : ℤ)) := by
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  rw [localTracelessAdjointZ1Dim_apply, Nat.cast_mul, Nat.cast_sub hn2]
  push_cast
  ring

variable {k G : Type u} [Field k] [Group G]

/-- Full adjoint local $1$-cocycle dimension specialization in $\mathbb{N}$: when `cocycles₁ A` is
finite-dimensional over $k$, $A$ satisfies Tate local duality with `dualTwist` and the local
Euler–Poincaré formula at `localDegree`, $\dim_k (A_{\mathrm{dual}})^G = 0$, and
$\dim_k A = n^2$, we have $\dim_k Z^1(G, A) = \mathrm{localAdjointZ1Dim}(n, d_v)$. -/
theorem finrank_cocycles₁_eq_localAdjointZ1Dim
    (A dualTwist : Rep.{u} k G) (n localDegree : ℕ)
    [FiniteDimensional k (cocycles₁ A)]
    [SatisfiesTateLocalDuality A dualTwist]
    [SatisfiesLocalEulerPoincare A localDegree]
    (h0Dual : Module.finrank k dualTwist.ρ.invariants = 0)
    (hmod : Module.finrank k A.V = n ^ 2) :
    Module.finrank k (cocycles₁ A) = localAdjointZ1Dim n localDegree := by
  rw [finrank_cocycles₁_eq_of_dual_invariants_eq_zero A dualTwist localDegree h0Dual,
    hmod, localAdjointZ1Dim_apply]

/-- Full adjoint local $1$-cocycle dimension specialization in $\mathbb{Z}$: under the hypotheses
of `finrank_cocycles₁_eq_localAdjointZ1Dim`,
$(\dim_k Z^1(G, A) : \mathbb{Z}) = (\mathrm{localAdjointZ1Dim}(n, d_v) : \mathbb{Z})$. -/
theorem natCast_finrank_cocycles₁_eq_localAdjointZ1Dim
    (A dualTwist : Rep.{u} k G) (n localDegree : ℕ)
    [FiniteDimensional k (cocycles₁ A)]
    [SatisfiesTateLocalDuality A dualTwist]
    [SatisfiesLocalEulerPoincare A localDegree]
    (h0Dual : Module.finrank k dualTwist.ρ.invariants = 0)
    (hmod : Module.finrank k A.V = n ^ 2) :
    (Module.finrank k (cocycles₁ A) : ℤ) = (localAdjointZ1Dim n localDegree : ℤ) :=
  congrArg Nat.cast
    (finrank_cocycles₁_eq_localAdjointZ1Dim A dualTwist n localDegree h0Dual hmod)

/-- Traceless adjoint local $1$-cocycle dimension specialization in $\mathbb{Z}$: for $n \ge 1$,
when `cocycles₁ A` is finite-dimensional over $k$, $A$ satisfies Tate local duality with
`dualTwist` and the local Euler–Poincaré formula at `localDegree`,
$\dim_k (A_{\mathrm{dual}})^G = 0$, and $(\dim_k A : \mathbb{Z}) = (n : \mathbb{Z})^2 - 1$, we
have $(\dim_k Z^1(G, A) : \mathbb{Z}) =
(\mathrm{localTracelessAdjointZ1Dim}(n, d_v) : \mathbb{Z})$. -/
theorem natCast_finrank_cocycles₁_eq_localTracelessAdjointZ1Dim
    (A dualTwist : Rep.{u} k G) {n : ℕ} (hn : 1 ≤ n) (localDegree : ℕ)
    [FiniteDimensional k (cocycles₁ A)]
    [SatisfiesTateLocalDuality A dualTwist]
    [SatisfiesLocalEulerPoincare A localDegree]
    (h0Dual : Module.finrank k dualTwist.ρ.invariants = 0)
    (hmod : (Module.finrank k A.V : ℤ) = (n : ℤ) ^ 2 - 1) :
    (Module.finrank k (cocycles₁ A) : ℤ) = (localTracelessAdjointZ1Dim n localDegree : ℤ) := by
  rw [natCast_finrank_cocycles₁_eq_of_dual_invariants_eq_zero A dualTwist localDegree h0Dual,
    hmod, natCast_localTracelessAdjointZ1Dim hn]

/-- Traceless adjoint local $1$-cocycle dimension specialization in $\mathbb{N}$: for $n \ge 1$,
when `cocycles₁ A` is finite-dimensional over $k$, $A$ satisfies Tate local duality with
`dualTwist` and the local Euler–Poincaré formula at `localDegree`,
$\dim_k (A_{\mathrm{dual}})^G = 0$, and $(\dim_k A : \mathbb{Z}) = (n : \mathbb{Z})^2 - 1$, we
have $\dim_k Z^1(G, A) = \mathrm{localTracelessAdjointZ1Dim}(n, d_v)$. -/
theorem finrank_cocycles₁_eq_localTracelessAdjointZ1Dim
    (A dualTwist : Rep.{u} k G) {n : ℕ} (hn : 1 ≤ n) (localDegree : ℕ)
    [FiniteDimensional k (cocycles₁ A)]
    [SatisfiesTateLocalDuality A dualTwist]
    [SatisfiesLocalEulerPoincare A localDegree]
    (h0Dual : Module.finrank k dualTwist.ρ.invariants = 0)
    (hmod : (Module.finrank k A.V : ℤ) = (n : ℤ) ^ 2 - 1) :
    Module.finrank k (cocycles₁ A) = localTracelessAdjointZ1Dim n localDegree :=
  Nat.cast_injective
    (natCast_finrank_cocycles₁_eq_localTracelessAdjointZ1Dim A dualTwist hn localDegree
      h0Dual hmod)

/-- Expanded integer traceless adjoint local $1$-cocycle dimension specialization: for $n \ge 1$,
when `cocycles₁ A` is finite-dimensional over $k$, $A$ satisfies Tate local duality with
`dualTwist` and the local Euler–Poincaré formula at `localDegree`,
$\dim_k (A_{\mathrm{dual}})^G = 0$, and $\dim_k A = n^2 - 1$, we have
$(\dim_k Z^1(G, A) : \mathbb{Z}) = ((n : \mathbb{Z})^2 - 1)(1 + d_v)$ without subtraction
truncation. -/
theorem natCast_finrank_cocycles₁_eq_localTracelessAdjointZ1Dim_int
    (A dualTwist : Rep.{u} k G) {n : ℕ} (hn : 1 ≤ n) (localDegree : ℕ)
    [FiniteDimensional k (cocycles₁ A)]
    [SatisfiesTateLocalDuality A dualTwist]
    [SatisfiesLocalEulerPoincare A localDegree]
    (h0Dual : Module.finrank k dualTwist.ρ.invariants = 0)
    (hmod : Module.finrank k A.V = n ^ 2 - 1) :
    (Module.finrank k (cocycles₁ A) : ℤ) =
      ((n : ℤ) ^ 2 - 1) * (1 + (localDegree : ℤ)) := by
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  rw [natCast_finrank_cocycles₁_eq_of_dual_invariants_eq_zero A dualTwist localDegree h0Dual,
    hmod, Nat.cast_sub hn2, Nat.cast_pow, Nat.cast_one]

end LocalAdjointCocycleSpecializations

/-! ### Global Euler–Poincaré differences under vanishing $H^0$ -/

section GlobalEulerPoincareDifferences

universe u

open CategoryTheory groupCohomology

variable {k G Gv : Type u} [Field k] [Group G] [Group Gv]

/-- For a finite-dimensional representation $A : \mathrm{Rep}\,k\,G$, $\dim_k H^0(G, A) = 0$ holds
if and only if the invariant submodule $A^G$ is $\bot$. -/
theorem finrank_groupCohomology_zero_eq_zero_iff_invariants_eq_bot (A : Rep.{u} k G)
    [FiniteDimensional k A.V] :
    Module.finrank k (groupCohomology A 0) = 0 ↔ A.ρ.invariants = ⊥ := by
  rw [finrank_groupCohomology_zero_eq_finrank_invariants]
  exact Submodule.finrank_eq_zero

/-- For a finite-dimensional representation $A : \mathrm{Rep}\,k\,G$, $\dim_k H^0(G, A) = 0$ holds
if and only if $H^0(G, A)$ is a subsingleton. -/
theorem finrank_groupCohomology_zero_eq_zero_iff_subsingleton (A : Rep.{u} k G)
    [FiniteDimensional k A.V] :
    Module.finrank k (groupCohomology A 0) = 0 ↔ Subsingleton (groupCohomology A 0) := by
  have := finiteDimensional_groupCohomology_zero_of_finiteDimensional A
  exact Module.finrank_zero_iff (R := k) (M := groupCohomology A 0)

/-- Under `SatisfiesGlobalEulerPoincare A f realPlaceCount`, if $\dim_k H^0(G, A) = 0$, then
$\dim_k H^1(G, A) - \dim_k H^2(G, A) = d_{F^+}(\dim_k A - \dim_k (f^* A)^{G_v})$ in
$\mathbb{Z}$. -/
theorem h1_sub_h2_eq_of_h0_eq_zero
    (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ)
    [SatisfiesGlobalEulerPoincare A f realPlaceCount]
    (h0 : Module.finrank k (groupCohomology A 0) = 0) :
    (Module.finrank k (groupCohomology A 1) : ℤ) -
      (Module.finrank k (groupCohomology A 2) : ℤ) =
      (realPlaceCount : ℤ) *
        ((Module.finrank k A.V : ℤ) -
          (Module.finrank k (Representation.invariants (A.ρ.comp f)) : ℤ)) := by
  have h := SatisfiesGlobalEulerPoincare.h1_sub_h2_sub_h0_eq
    (A := A) (f := f) (realPlaceCount := realPlaceCount)
  rw [h0, Nat.cast_zero, sub_zero] at h
  exact h

/-- Under `SatisfiesGlobalEulerPoincare A f realPlaceCount`, if $\dim_k H^0(G, A) = 0$, then
$\dim_k H^1(G, A) - \dim_k H^2(G, A)$ equals `signedArchimedeanDefect A f realPlaceCount`. -/
theorem h1_sub_h2_eq_signedArchimedeanDefect_of_h0_eq_zero
    (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ)
    [SatisfiesGlobalEulerPoincare A f realPlaceCount]
    (h0 : Module.finrank k (groupCohomology A 0) = 0) :
    (Module.finrank k (groupCohomology A 1) : ℤ) -
      (Module.finrank k (groupCohomology A 2) : ℤ) =
      signedArchimedeanDefect A f realPlaceCount := by
  rw [signedArchimedeanDefect_apply]
  exact h1_sub_h2_eq_of_h0_eq_zero A f realPlaceCount h0

/-- Under `SatisfiesGlobalEulerPoincare A f realPlaceCount`, if $\dim_k H^0(G, A) = 0$, then
$\dim_k H^1(G, A) - \dim_k H^2(G, A)$ equals `(archimedeanDefect A f realPlaceCount : ℤ)` without
natural-number subtraction truncation. -/
theorem h1_sub_h2_eq_archimedeanDefect_of_h0_eq_zero
    (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ)
    [SatisfiesGlobalEulerPoincare A f realPlaceCount]
    (h0 : Module.finrank k (groupCohomology A 0) = 0) :
    (Module.finrank k (groupCohomology A 1) : ℤ) -
      (Module.finrank k (groupCohomology A 2) : ℤ) =
      (archimedeanDefect A f realPlaceCount : ℤ) := by
  have : FiniteDimensional k A.V :=
    SatisfiesGlobalEulerPoincare.finiteDimensional_V (A := A) (f := f)
      (realPlaceCount := realPlaceCount)
  rw [natCast_archimedeanDefect]
  exact h1_sub_h2_eq_signedArchimedeanDefect_of_h0_eq_zero A f realPlaceCount h0

/-- Under `SatisfiesGlobalEulerPoincare A f realPlaceCount`, if $A^G = \bot$, then
$\dim_k H^1(G, A) - \dim_k H^2(G, A) = d_{F^+}(\dim_k A - \dim_k (f^* A)^{G_v})$ in
$\mathbb{Z}$. -/
theorem h1_sub_h2_eq_of_invariants_eq_bot
    (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ)
    [SatisfiesGlobalEulerPoincare A f realPlaceCount]
    (h0 : A.ρ.invariants = ⊥) :
    (Module.finrank k (groupCohomology A 1) : ℤ) -
      (Module.finrank k (groupCohomology A 2) : ℤ) =
      (realPlaceCount : ℤ) *
        ((Module.finrank k A.V : ℤ) -
          (Module.finrank k (Representation.invariants (A.ρ.comp f)) : ℤ)) := by
  have : FiniteDimensional k A.V :=
    SatisfiesGlobalEulerPoincare.finiteDimensional_V (A := A) (f := f)
      (realPlaceCount := realPlaceCount)
  exact h1_sub_h2_eq_of_h0_eq_zero A f realPlaceCount
    ((finrank_groupCohomology_zero_eq_zero_iff_invariants_eq_bot A).mpr h0)

/-- Under `SatisfiesGlobalEulerPoincare A f realPlaceCount`, if $A^G = \bot$, then
$\dim_k H^1(G, A) - \dim_k H^2(G, A)$ equals `signedArchimedeanDefect A f realPlaceCount`. -/
theorem h1_sub_h2_eq_signedArchimedeanDefect_of_invariants_eq_bot
    (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ)
    [SatisfiesGlobalEulerPoincare A f realPlaceCount]
    (h0 : A.ρ.invariants = ⊥) :
    (Module.finrank k (groupCohomology A 1) : ℤ) -
      (Module.finrank k (groupCohomology A 2) : ℤ) =
      signedArchimedeanDefect A f realPlaceCount := by
  have : FiniteDimensional k A.V :=
    SatisfiesGlobalEulerPoincare.finiteDimensional_V (A := A) (f := f)
      (realPlaceCount := realPlaceCount)
  exact h1_sub_h2_eq_signedArchimedeanDefect_of_h0_eq_zero A f realPlaceCount
    ((finrank_groupCohomology_zero_eq_zero_iff_invariants_eq_bot A).mpr h0)

/-- Under `SatisfiesGlobalEulerPoincare A f realPlaceCount`, if $A^G = \bot$, then
$\dim_k H^1(G, A) - \dim_k H^2(G, A)$ equals `(archimedeanDefect A f realPlaceCount : ℤ)`. -/
theorem h1_sub_h2_eq_archimedeanDefect_of_invariants_eq_bot
    (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ)
    [SatisfiesGlobalEulerPoincare A f realPlaceCount]
    (h0 : A.ρ.invariants = ⊥) :
    (Module.finrank k (groupCohomology A 1) : ℤ) -
      (Module.finrank k (groupCohomology A 2) : ℤ) =
      (archimedeanDefect A f realPlaceCount : ℤ) := by
  have : FiniteDimensional k A.V :=
    SatisfiesGlobalEulerPoincare.finiteDimensional_V (A := A) (f := f)
      (realPlaceCount := realPlaceCount)
  exact h1_sub_h2_eq_archimedeanDefect_of_h0_eq_zero A f realPlaceCount
    ((finrank_groupCohomology_zero_eq_zero_iff_invariants_eq_bot A).mpr h0)

end GlobalEulerPoincareDifferences

/-! ### Polarized and Hilbert modular global Euler–Poincaré specializations -/

section GlobalPolarizedAndHilbertSpecializations

universe u

open groupCohomology

/-- The polarized adjoint global Euler–Poincaré difference
$\Delta_{\mathrm{EP}}^{\mathrm{pol}}(n, d_{F^+}) := \frac{n(n + 1)}{2} d_{F^+}$ of rank
$n \in \mathbb{N}$ at real degree $d_{F^+} \in \mathbb{N}$ (where $2 \mid n(n + 1)$, so division
by $2$ is exact; see `GaloisCohomology.two_mul_polarizedAdjointEulerPoincareDiff`). -/
def polarizedAdjointEulerPoincareDiff (n realDegree : ℕ) : ℕ := (n * (n + 1) / 2) * realDegree

/-- Definitional unfolding of `GaloisCohomology.polarizedAdjointEulerPoincareDiff`. -/
lemma polarizedAdjointEulerPoincareDiff_def :
    polarizedAdjointEulerPoincareDiff = fun n realDegree ↦ (n * (n + 1) / 2) * realDegree := rfl

/-- Pointwise evaluation of `GaloisCohomology.polarizedAdjointEulerPoincareDiff`. -/
@[simp, grind =]
lemma polarizedAdjointEulerPoincareDiff_apply (n realDegree : ℕ) :
    polarizedAdjointEulerPoincareDiff n realDegree = (n * (n + 1) / 2) * realDegree := rfl

/-- Binomial-coefficient formulation of `polarizedAdjointEulerPoincareDiff`:
$\Delta_{\mathrm{EP}}^{\mathrm{pol}}(n, d_{F^+}) = \binom{n + 1}{2} d_{F^+}$. -/
theorem polarizedAdjointEulerPoincareDiff_eq_choose_two_mul (n realDegree : ℕ) :
    polarizedAdjointEulerPoincareDiff n realDegree = (n + 1).choose 2 * realDegree := by
  rw [polarizedAdjointEulerPoincareDiff_apply, Nat.choose_two_right, Nat.add_sub_cancel,
    Nat.mul_comm (n + 1) n]

/-- Adding the archimedean invariant contribution $\binom{n}{2} d_{F^+}$ to
`polarizedAdjointEulerPoincareDiff n realDegree` recovers the total rank contribution
$n^2 d_{F^+}$. -/
theorem polarizedAdjointEulerPoincareDiff_add_choose_two_mul (n realDegree : ℕ) :
    polarizedAdjointEulerPoincareDiff n realDegree + n.choose 2 * realDegree =
      n ^ 2 * realDegree := by
  rw [polarizedAdjointEulerPoincareDiff_apply, ← Nat.add_mul, Nat.add_comm,
    Nat.choose_two_add_mul_succ_div_two, ← sq]

/-- Twice `polarizedAdjointEulerPoincareDiff n realDegree` equals $n(n + 1) d_{F^+}$, witnessing
exactness of division by $2$. -/
theorem two_mul_polarizedAdjointEulerPoincareDiff (n realDegree : ℕ) :
    2 * polarizedAdjointEulerPoincareDiff n realDegree = n * (n + 1) * realDegree := by
  rw [polarizedAdjointEulerPoincareDiff_apply]
  have h_even : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  rw [← Nat.mul_assoc, Nat.mul_div_cancel' h_even]

/-- The Hilbert modular traceless adjoint global Euler–Poincaré difference
$\Delta_{\mathrm{EP}}^{\mathrm{Hilb}}(d_F) := 2 d_F$ at real degree $d_F \in \mathbb{N}$. -/
def hilbertAdjointEulerPoincareDiff (realDegree : ℕ) : ℕ := 2 * realDegree

/-- Definitional unfolding of `GaloisCohomology.hilbertAdjointEulerPoincareDiff`. -/
lemma hilbertAdjointEulerPoincareDiff_def :
    hilbertAdjointEulerPoincareDiff = fun realDegree ↦ 2 * realDegree := rfl

/-- Pointwise evaluation of `GaloisCohomology.hilbertAdjointEulerPoincareDiff`. -/
@[simp, grind =]
lemma hilbertAdjointEulerPoincareDiff_apply (realDegree : ℕ) :
    hilbertAdjointEulerPoincareDiff realDegree = 2 * realDegree := rfl

/-- Adding the $d_F$-dimensional archimedean determinant contribution relates
`hilbertAdjointEulerPoincareDiff realDegree` to the rank-$2$ polarized difference
`polarizedAdjointEulerPoincareDiff 2 realDegree`. -/
theorem hilbertAdjointEulerPoincareDiff_add_eq_polarized (realDegree : ℕ) :
    hilbertAdjointEulerPoincareDiff realDegree + realDegree =
      polarizedAdjointEulerPoincareDiff 2 realDegree := by
  rw [hilbertAdjointEulerPoincareDiff_apply, polarizedAdjointEulerPoincareDiff_apply]
  ring

variable {k G Gv : Type u} [Field k] [Group G] [Group Gv]

/-- Polarized adjoint global Euler–Poincaré specialization: under
`SatisfiesGlobalEulerPoincare A f realPlaceCount`, if $\dim_k H^0(G, A) = 0$, $\dim_k A = n^2$,
and $\dim_k (f^* A)^{G_v} = \binom{n}{2}$, then
$\dim_k H^1(G, A) - \dim_k H^2(G, A) = \Delta_{\mathrm{EP}}^{\mathrm{pol}}(n, d_{F^+})$ in
$\mathbb{Z}$. -/
theorem h1_sub_h2_eq_polarizedAdjointEulerPoincareDiff
    (A : Rep.{u} k G) (f : Gv →* G) (n realPlaceCount : ℕ)
    [SatisfiesGlobalEulerPoincare A f realPlaceCount]
    (h0 : Module.finrank k (groupCohomology A 0) = 0)
    (hmod : Module.finrank k A.V = n ^ 2)
    (harch : Module.finrank k (Representation.invariants (A.ρ.comp f)) = n.choose 2) :
    (Module.finrank k (groupCohomology A 1) : ℤ) -
      (Module.finrank k (groupCohomology A 2) : ℤ) =
      (polarizedAdjointEulerPoincareDiff n realPlaceCount : ℤ) := by
  rw [h1_sub_h2_eq_archimedeanDefect_of_h0_eq_zero A f realPlaceCount h0]
  have hsub : n ^ 2 - n.choose 2 = n * (n + 1) / 2 := by
    rw [sq, ← Nat.choose_two_add_mul_succ_div_two n, Nat.add_sub_cancel_left]
  rw [archimedeanDefect_apply, hmod, harch, hsub,
    polarizedAdjointEulerPoincareDiff_apply, Nat.mul_comm]

/-- Companion to `h1_sub_h2_eq_polarizedAdjointEulerPoincareDiff` with the archimedean invariant
dimension written as $\frac{n(n - 1)}{2}$. -/
theorem h1_sub_h2_eq_polarizedAdjointEulerPoincareDiff_of_half_mul_sub_one
    (A : Rep.{u} k G) (f : Gv →* G) (n realPlaceCount : ℕ)
    [SatisfiesGlobalEulerPoincare A f realPlaceCount]
    (h0 : Module.finrank k (groupCohomology A 0) = 0)
    (hmod : Module.finrank k A.V = n ^ 2)
    (harch : Module.finrank k (Representation.invariants (A.ρ.comp f)) = n * (n - 1) / 2) :
    (Module.finrank k (groupCohomology A 1) : ℤ) -
      (Module.finrank k (groupCohomology A 2) : ℤ) =
      (polarizedAdjointEulerPoincareDiff n realPlaceCount : ℤ) :=
  h1_sub_h2_eq_polarizedAdjointEulerPoincareDiff A f n realPlaceCount h0 hmod
    (harch.trans (Nat.choose_two_right n).symm)

/-- Hilbert modular traceless adjoint global Euler–Poincaré specialization: under
`SatisfiesGlobalEulerPoincare A f realPlaceCount`, if $\dim_k H^0(G, A) = 0$, $\dim_k A = 3$, and
$\dim_k (f^* A)^{G_v} = 1$, then
$\dim_k H^1(G, A) - \dim_k H^2(G, A) = \Delta_{\mathrm{EP}}^{\mathrm{Hilb}}(d_F)$ in
$\mathbb{Z}$. -/
theorem h1_sub_h2_eq_hilbertAdjointEulerPoincareDiff
    (A : Rep.{u} k G) (f : Gv →* G) (realPlaceCount : ℕ)
    [SatisfiesGlobalEulerPoincare A f realPlaceCount]
    (h0 : Module.finrank k (groupCohomology A 0) = 0)
    (hmod : Module.finrank k A.V = 3)
    (harch : Module.finrank k (Representation.invariants (A.ρ.comp f)) = 1) :
    (Module.finrank k (groupCohomology A 1) : ℤ) -
      (Module.finrank k (groupCohomology A 2) : ℤ) =
      (hilbertAdjointEulerPoincareDiff realPlaceCount : ℤ) := by
  rw [h1_sub_h2_eq_archimedeanDefect_of_h0_eq_zero A f realPlaceCount h0,
    archimedeanDefect_apply, hmod, harch, hilbertAdjointEulerPoincareDiff_apply, Nat.mul_comm]

end GlobalPolarizedAndHilbertSpecializations

end GaloisCohomology

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaMillsonTheta
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Fourier–Jacobi Expansions of Hermitian Theta Series, Lattice-Index Jacobi Forms, and Weil Laws

Develops the textbook Fourier–Jacobi theory for Hermitian theta series and Kudla–Millson forms on
unitary Shimura varieties of signature `(d, 1)`, lattice-index Jacobi forms, and the finite Weil
representation transformation laws of Fourier–Jacobi coefficients, following Martin Eichler and
Don Zagier (*The Theory of Jacobi Forms*, Progress in Mathematics **55**, Birkhäuser, 1985),
Richard E. Borcherds (*Automorphic forms with singularities on Grassmannians*, *Invent. Math.*
**132**, 1998, 491–562), Jan Hendrik Bruinier (*Borcherds Products on `O(2, l)` and Chern Classes
of Heegner Divisors*, LNM **1780**, Springer, 2002), Stephen S. Kudla and John J. Millson
(*Intersection numbers of cycles on locally symmetric spaces and Fourier coefficients of
holomorphic modular forms in several complex variables*, *Publ. Math. IHÉS* **71**, 1990,
121–172), and Jan Hendrik Bruinier, Benjamin Howard, Stephen S. Kudla, Michael Rapoport, and
Tonghai Yang (*Astérisque* **421**, 2020), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite Discriminant Forms and the Finite Weil Representation `ρ_L`**:
   Defines the additive exponential character `eChar t = exp(2π i t)` and finite discriminant forms
   `FiniteDiscForm D` with quadratic form `q : D → ℚ`, bilinear pairing `b : D → D → ℚ`, and
   signature `sig : ℤ`. Defines the Weil generators `weilT`, `weilS`, `weilNegI`, and the dual
   generators `dualWeilT`, `dualWeilS` on `D → ℂ`. Proves character orthogonality for
   non-degenerate discriminant forms, exact `ℓ²`-unitarity of `weilT` and `weilS`, the inversion
   identities `weilS² = weilNegI` and `weilS⁴ = e(-sig/2) · id`, exact dual pairing invariance
   `∑ γ, dualWeilS F u γ * weilS F v γ = ∑ γ, u γ * v γ`, and the exact `SL_2(ℤ)` braid relation
   `(weilS ∘ weilT)³ = weilS²` from the Milgram Gauss sum.
2. **Lattice-Index Jacobi Forms and Vector-Valued Theta Decompositions**:
   Defines the symmetric `ℂ`-bilinear lattice pairing `latticeBilin`, the quadratic form
   `latticeQuad`, the Heisenberg elliptic automorphy factor `jacobiEllipticFactor`, the modular
   Jacobi factor `jacobiModularFactor`, and the lattice-coset theta kernel `jacobiThetaTerm` and
   theta decomposition `jacobiThetaDecomp`. Proves the exact Heisenberg elliptic 1-cocycle law,
   exact index-shift elliptic invariance of lattice theta sums, and the Eichler–Zagier / Borcherds
   theta-decomposition transfer: combining a dual-Weil vector-valued modular form `h` with a
   Weil-covariant lattice theta vector `θ` yields a scalar Jacobi form satisfying exact elliptic,
   `T`-translation, and `S`-inversion transformation laws.
3. **Fourier–Jacobi Expansions of Hermitian Theta and Kudla–Millson Forms on `U(d, 1)`**:
   Defines Hermitian Fourier–Jacobi shell coefficients `hermFJCoeff`, the Kudla–Millson
   Fourier–Jacobi mode `kmFJMode` and `m`-th shell coefficient `kmFJCoeff`, and the analytic
   Fourier–Jacobi series `fjQSeries`. Proves exact shell regrouping of finite Hermitian theta sums,
   exact `U(d, 1)`-equivariance of every Kudla–Millson Fourier–Jacobi shell, exact unipotent Weil
   phase scaling `ω(n(b))` on norm-`m` shells, exact holomorphic factorization along special
   divisors `Z(x)`, and absolute convergence of `fjQSeries` for polynomial-growth Fourier–Jacobi
   coefficients.

## Main definitions

* `eChar`, `FiniteDiscForm`, `IsNondegenerateDisc`, `milgramGaussSum`: additive character and
  finite quadratic discriminant modules.
* `weilT`, `weilS`, `weilNegI`, `dualWeilT`, `dualWeilS`: finite Weil representation and dual
  Weil representation on `D → ℂ`.
* `latticeBilin`, `latticeQuad`, `jacobiEllipticFactor`, `jacobiModularFactor`,
  `jacobiThetaTerm`, `jacobiThetaDecomp`: lattice-index Jacobi automorphy factors and theta
  decompositions.
* `hermFJCoeff`, `kmFJMode`, `kmFJCoeff`, `fjQSeries`: Hermitian and Kudla–Millson Fourier–Jacobi
  coefficients on `U(d, 1)`.

## Main results

* `sum_eChar_bilin_eq_ite`, `weilT_unitary`, `weilS_unitary`, `weilS_sq_eq_weilNegI`,
  `weilS_fourth_eq_phase`, `sum_dualWeilS_mul_weilS`, `weilST_cube_eq_weilS_sq`.
* `jacobiEllipticFactor_cocycle`, `jacobiThetaTerm_elliptic_shift`, `jacobiThetaDecomp_elliptic`,
  `jacobiThetaDecomp_T_of_dualWeilT`, `jacobiThetaDecomp_S_of_dualWeilS`.
* `hermThetaSum_eq_sum_hermFJCoeff`, `kmFJCoeff_mulVec`, `kmFJCoeff_weilUnipotent`,
  `kmFJMode_on_divisor`, `summable_fjQSeries_of_poly_growth`.

## References

* M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Progress in Mathematics **55**,
  Birkhäuser, Boston (1985), doi:10.1007/978-1-4684-9162-3.
* R. E. Borcherds, *Automorphic forms with singularities on Grassmannians*, Invent. Math. **132**
  (1998), no. 3, 491–562, doi:10.1007/s002220050232.
* J. H. Bruinier, *Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
  Lecture Notes in Mathematics **1780**, Springer, Berlin (2002), doi:10.1007/b83278.
* S. S. Kudla and J. J. Millson, *Intersection numbers of cycles on locally symmetric spaces and
  Fourier coefficients of holomorphic modular forms in several complex variables*, Publ. Math.
  IHÉS **71** (1990), 121–172, doi:10.1007/bf02699880.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125,
  doi:10.24033/ast.1126.
-/

public noncomputable section

open Finset
open PaperLib.KudlaMillsonTheta
open scoped BigOperators ComplexConjugate Matrix

namespace PaperLib.FourierJacobiTheta

/-! ### Section 1: Finite Discriminant Forms and the Finite Weil Representation `ρ_L` -/

section DiscriminantWeil

/-- Standard additive exponential character `e(t) = exp(2π i t)` on `ℝ`. -/
@[expose]
def eChar (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

theorem eChar_apply (t : ℝ) :
    eChar t = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) :=
  rfl

@[simp]
theorem eChar_zero : eChar 0 = 1 := by
  simp [eChar]

theorem eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  rw [eChar, eChar, eChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem eChar_neg (x : ℝ) : eChar (-x) = (eChar x)⁻¹ := by
  rw [eChar, eChar, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem eChar_sub (x y : ℝ) : eChar (x - y) = eChar x * eChar (-y) := by
  rw [sub_eq_add_neg, eChar_add]

theorem eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  rw [eChar]
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem eChar_eq_of_int_diff {x y : ℝ} {k : ℤ} (h : x = y + (k : ℝ)) : eChar x = eChar y := by
  rw [h, eChar_add, eChar_int, mul_one]

theorem conj_eChar (x : ℝ) : conj (eChar x) = eChar (-x) := by
  rw [eChar, eChar, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  rw [eChar]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

theorem eChar_mul_eChar_neg (x : ℝ) : eChar x * eChar (-x) = 1 := by
  rw [← eChar_add, add_neg_cancel, eChar_zero]

/-- Finite quadratic discriminant module `(D, q, b, sig)` arising as `L' / L` for an even integral
lattice `L` of signature `(p, q)` (`sig = p - q`), with quadratic form `q : D → ℚ` (mod `ℤ`) and
associated symmetric bilinear pairing `b : D → D → ℚ` (mod `ℤ`). -/
structure FiniteDiscForm (D : Type*) [AddCommGroup D] [Fintype D] where
  /-- Quadratic form `q : D → ℚ` viewed modulo `ℤ`. -/
  q : D → ℚ
  /-- Associated symmetric bilinear pairing `b : D → D → ℚ` viewed modulo `ℤ`. -/
  b : D → D → ℚ
  /-- Vanishing at zero: `q(0) = 0`. -/
  q_zero : q 0 = 0
  /-- Evenness: `q(-γ) = q(γ)`. -/
  q_neg : ∀ γ : D, q (-γ) = q γ
  /-- Symmetry of `b`. -/
  b_symm : ∀ γ δ : D, b γ δ = b δ γ
  /-- Polarization identity modulo `ℤ`: `q(γ + δ) ≡ q(γ) + q(δ) + b(γ, δ) (mod ℤ)`. -/
  q_add_mod : ∀ γ δ : D, ∃ k : ℤ, q (γ + δ) = q γ + q δ + b γ δ + k
  /-- Biadditivity of `b` in the first argument modulo `ℤ`. -/
  b_add_left_mod : ∀ γ₁ γ₂ δ : D, ∃ k : ℤ, b (γ₁ + γ₂) δ = b γ₁ δ + b γ₂ δ + k
  /-- Signature `p - q` of the underlying lattice. -/
  sig : ℤ

/-- Non-degeneracy of a finite discriminant form `F`: every nonzero `γ ∈ D` pairs non-trivially
with some `δ ∈ D` under the character `e(b(γ, δ))`. -/
@[expose]
def IsNondegenerateDisc {D : Type*} [AddCommGroup D] [Fintype D] (F : FiniteDiscForm D) : Prop :=
  ∀ γ : D, γ ≠ 0 → ∃ δ : D, eChar (F.b γ δ : ℝ) ≠ 1

/-- Milgram Gauss sum `G(F) = ∑_{γ ∈ D} e(q(γ))` of a finite discriminant form. -/
@[expose]
def milgramGaussSum {D : Type*} [AddCommGroup D] [Fintype D] (F : FiniteDiscForm D) : ℂ :=
  ∑ γ : D, eChar (F.q γ : ℝ)

section DiscFormProps

variable {D : Type*} [AddCommGroup D] [Fintype D] (F : FiniteDiscForm D)

theorem eChar_q_add (γ δ : D) :
    eChar (F.q (γ + δ) : ℝ) = eChar (F.q γ : ℝ) * eChar (F.q δ : ℝ) * eChar (F.b γ δ : ℝ) := by
  obtain ⟨k, hk⟩ := F.q_add_mod γ δ
  have hr : (F.q (γ + δ) : ℝ) =
      ((F.q γ : ℝ) + (F.q δ : ℝ) + (F.b γ δ : ℝ)) + (k : ℝ) := by
    exact_mod_cast hk
  rw [eChar_eq_of_int_diff hr, eChar_add, eChar_add]

theorem eChar_b_add_left (γ₁ γ₂ δ : D) :
    eChar (F.b (γ₁ + γ₂) δ : ℝ) = eChar (F.b γ₁ δ : ℝ) * eChar (F.b γ₂ δ : ℝ) := by
  obtain ⟨k, hk⟩ := F.b_add_left_mod γ₁ γ₂ δ
  have hr : (F.b (γ₁ + γ₂) δ : ℝ) = ((F.b γ₁ δ : ℝ) + (F.b γ₂ δ : ℝ)) + (k : ℝ) := by
    exact_mod_cast hk
  rw [eChar_eq_of_int_diff hr, eChar_add]

theorem eChar_b_add_right (γ δ₁ δ₂ : D) :
    eChar (F.b γ (δ₁ + δ₂) : ℝ) = eChar (F.b γ δ₁ : ℝ) * eChar (F.b γ δ₂ : ℝ) := by
  rw [F.b_symm γ (δ₁ + δ₂), F.b_symm γ δ₁, F.b_symm γ δ₂]
  exact eChar_b_add_left F δ₁ δ₂ γ

theorem eChar_b_zero_left (δ : D) : eChar (F.b 0 δ : ℝ) = 1 := by
  have h := eChar_b_add_left F 0 0 δ
  rw [zero_add] at h
  have hne : eChar (F.b 0 δ : ℝ) ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (by simpa using h.symm)

theorem eChar_b_zero_right (γ : D) : eChar (F.b γ 0 : ℝ) = 1 := by
  rw [F.b_symm]
  exact eChar_b_zero_left F γ

theorem eChar_b_neg_left (γ δ : D) : eChar (F.b (-γ) δ : ℝ) = eChar (-(F.b γ δ : ℝ)) := by
  have h := eChar_b_add_left F (-γ) γ δ
  rw [neg_add_cancel, eChar_b_zero_left F] at h
  have h2 := eChar_mul_eChar_neg (F.b γ δ : ℝ)
  have hne : eChar (F.b γ δ : ℝ) ≠ 0 := Complex.exp_ne_zero _
  apply mul_right_cancel₀ hne
  rw [← h, mul_comm (eChar (-(F.b γ δ : ℝ))), h2]

theorem eChar_b_neg_right (γ δ : D) : eChar (F.b γ (-δ) : ℝ) = eChar (-(F.b γ δ : ℝ)) := by
  rw [F.b_symm γ (-δ), F.b_symm γ δ]
  exact eChar_b_neg_left F δ γ

theorem eChar_q_sub (γ δ : D) :
    eChar (F.q (γ - δ) : ℝ) = eChar (F.q γ : ℝ) * eChar (F.q δ : ℝ) * eChar (-(F.b γ δ : ℝ)) := by
  rw [sub_eq_add_neg, eChar_q_add F γ (-δ), F.q_neg, eChar_b_neg_right F]

/-- **Character Orthogonality for Non-Degenerate Finite Discriminant Forms**:
`∑_{δ ∈ D} e(b(γ, δ)) = |D|` if `γ = 0` and `0` otherwise. -/
theorem sum_eChar_bilin_eq_ite [DecidableEq D] (hnd : IsNondegenerateDisc F) (γ : D) :
    ∑ δ : D, eChar (F.b γ δ : ℝ) = if γ = 0 then (Fintype.card D : ℂ) else 0 := by
  by_cases hγ : γ = 0
  · subst hγ
    simp only [↓reduceIte, eChar_b_zero_left F, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  · simp only [hγ, ↓reduceIte]
    obtain ⟨δ₀, hδ₀⟩ := hnd γ hγ
    have hshift :
        eChar (F.b γ δ₀ : ℝ) * ∑ δ : D, eChar (F.b γ δ : ℝ) =
          ∑ δ : D, eChar (F.b γ δ : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ δ : D, eChar (F.b γ δ₀ : ℝ) * eChar (F.b γ δ : ℝ)
          = ∑ δ : D, eChar (F.b γ (δ₀ + δ) : ℝ) :=
            Finset.sum_congr rfl fun δ _ ↦ (eChar_b_add_right F γ δ₀ δ).symm
        _ = ∑ δ : D, eChar (F.b γ δ : ℝ) :=
            Fintype.sum_equiv (Equiv.addLeft δ₀) _ _ fun _ ↦ rfl
    have hfac : (eChar (F.b γ δ₀ : ℝ) - 1) * ∑ δ : D, eChar (F.b γ δ : ℝ) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hδ₀)

/-- Weil `T`-generator `(ρ_L(T) v)(γ) = e(q(γ)) v(γ)` on `D → ℂ`. -/
@[expose]
def weilT (v : D → ℂ) (γ : D) : ℂ :=
  eChar (F.q γ : ℝ) * v γ

/-- Weil `S`-generator `(ρ_L(S) v)(γ) = (e(-sig / 8) / √|D|) ∑_{δ ∈ D} e(-b(γ, δ)) v(δ)`. -/
@[expose]
def weilS (v : D → ℂ) (γ : D) : ℂ :=
  (eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ)) *
    ∑ δ : D, eChar (-(F.b γ δ : ℝ)) * v δ

/-- Weil central involution `(ρ_L(-I) v)(γ) = e(-sig / 4) v(-γ)`. -/
@[expose]
def weilNegI (v : D → ℂ) (γ : D) : ℂ :=
  eChar (-((F.sig : ℝ) / 4)) * v (-γ)

/-- Dual Weil `T`-generator `(ρ_L^*(T) v)(γ) = e(-q(γ)) v(γ)`. -/
@[expose]
def dualWeilT (v : D → ℂ) (γ : D) : ℂ :=
  eChar (-(F.q γ : ℝ)) * v γ

/-- Dual Weil `S`-generator `(ρ_L^*(S) v)(γ) = (e(sig / 8) / √|D|) ∑_{δ ∈ D} e(b(γ, δ)) v(δ)`. -/
@[expose]
def dualWeilS (v : D → ℂ) (γ : D) : ℂ :=
  (eChar ((F.sig : ℝ) / 8) / (Real.sqrt (Fintype.card D) : ℂ)) *
    ∑ δ : D, eChar (F.b γ δ : ℝ) * v δ

theorem weilT_apply (v : D → ℂ) (γ : D) :
    weilT F v γ = eChar (F.q γ : ℝ) * v γ :=
  rfl

@[simp]
theorem weilT_zero (γ : D) : weilT F (0 : D → ℂ) γ = 0 := by
  simp [weilT]

@[simp]
theorem weilS_zero (γ : D) : weilS F (0 : D → ℂ) γ = 0 := by
  simp [weilS]

theorem weilNegI_apply (v : D → ℂ) (γ : D) :
    weilNegI F v γ = eChar (-((F.sig : ℝ) / 4)) * v (-γ) :=
  rfl

theorem weilT_add (u v : D → ℂ) (γ : D) :
    weilT F (u + v) γ = weilT F u γ + weilT F v γ := by
  simp only [weilT, Pi.add_apply]
  ring

theorem weilT_smul (c : ℂ) (v : D → ℂ) (γ : D) :
    weilT F (c • v) γ = c * weilT F v γ := by
  simp only [weilT, Pi.smul_apply, smul_eq_mul]
  ring

theorem weilS_add (u v : D → ℂ) (γ : D) :
    weilS F (u + v) γ = weilS F u γ + weilS F v γ := by
  simp only [weilS, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem weilS_smul (c : ℂ) (v : D → ℂ) (γ : D) :
    weilS F (c • v) γ = c * weilS F v γ := by
  simp only [weilS, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ δ : D, eChar (-(F.b γ δ : ℝ)) * (c * v δ) =
      c * ∑ δ : D, eChar (-(F.b γ δ : ℝ)) * v δ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  ring

/-- `ℓ²`-unitarity of the Weil `T`-generator: `∑_γ conj(T u γ) * T v γ = ∑_γ conj(u γ) * v γ`. -/
theorem weilT_unitary (u v : D → ℂ) :
    ∑ γ : D, conj (weilT F u γ) * weilT F v γ = ∑ γ : D, conj (u γ) * v γ := by
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [weilT, weilT, map_mul, conj_eChar]
  have h1 : eChar (-(F.q γ : ℝ)) * eChar (F.q γ : ℝ) = 1 := by
    rw [mul_comm]
    exact eChar_mul_eChar_neg _
  calc eChar (-(F.q γ : ℝ)) * conj (u γ) * (eChar (F.q γ : ℝ) * v γ)
      = (eChar (-(F.q γ : ℝ)) * eChar (F.q γ : ℝ)) * (conj (u γ) * v γ) := by ring
    _ = conj (u γ) * v γ := by rw [h1, one_mul]

/-- **Exact Bilinear Invariance of the Dual and Primal Weil `T`-Action**:
`∑_γ dualWeilT F u γ * weilT F v γ = ∑_γ u γ * v γ`. -/
theorem sum_dualWeilT_mul_weilT (u v : D → ℂ) :
    ∑ γ : D, dualWeilT F u γ * weilT F v γ = ∑ γ : D, u γ * v γ := by
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [dualWeilT, weilT]
  have h1 : eChar (-(F.q γ : ℝ)) * eChar (F.q γ : ℝ) = 1 := by
    rw [mul_comm]
    exact eChar_mul_eChar_neg _
  calc eChar (-(F.q γ : ℝ)) * u γ * (eChar (F.q γ : ℝ) * v γ)
      = (eChar (-(F.q γ : ℝ)) * eChar (F.q γ : ℝ)) * (u γ * v γ) := by ring
    _ = u γ * v γ := by rw [h1, one_mul]

/-- **Exact `ℓ²`-Unitarity of the Weil `S`-Generator** for every non-degenerate discriminant form.
-/
theorem weilS_unitary (hnd : IsNondegenerateDisc F) (u v : D → ℂ) :
    ∑ γ : D, conj (weilS F u γ) * weilS F v γ = ∑ γ : D, conj (u γ) * v γ := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card D : ℝ) := by
    have : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨0⟩
    exact_mod_cast this
  have hcard_ne : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  have hsqrt_sq : (Real.sqrt (Fintype.card D) : ℂ) * (Real.sqrt (Fintype.card D) : ℂ) =
      (Fintype.card D : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hcard_pos.le, Complex.ofReal_natCast]
  have hphase : conj (eChar (-((F.sig : ℝ) / 8))) * eChar (-((F.sig : ℝ) / 8)) = 1 := by
    rw [conj_eChar, neg_neg, eChar_mul_eChar_neg]
  have hconst :
      conj (eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ)) *
        (eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ)) =
      (Fintype.card D : ℂ)⁻¹ := by
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, hphase, hsqrt_sq, one_div]
  have hexp :
      ∑ γ : D, conj (weilS F u γ) * weilS F v γ =
        (Fintype.card D : ℂ)⁻¹ *
          ∑ δ₁ : D, ∑ δ₂ : D,
            conj (u δ₁) * v δ₂ * ∑ γ : D, eChar (F.b (δ₁ - δ₂) γ : ℝ) := by
    calc ∑ γ : D, conj (weilS F u γ) * weilS F v γ
        = ∑ γ : D,
            (Fintype.card D : ℂ)⁻¹ *
              ((∑ δ₁ : D, eChar (F.b γ δ₁ : ℝ) * conj (u δ₁)) *
                (∑ δ₂ : D, eChar (-(F.b γ δ₂ : ℝ)) * v δ₂)) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [weilS, weilS, map_mul, map_sum]
          have hconj_sum :
              ∑ δ₁ : D, conj (eChar (-(F.b γ δ₁ : ℝ)) * u δ₁) =
                ∑ δ₁ : D, eChar (F.b γ δ₁ : ℝ) * conj (u δ₁) := by
            refine Finset.sum_congr rfl fun δ₁ _ ↦ ?_
            rw [map_mul, conj_eChar, neg_neg]
          rw [hconj_sum]
          calc conj (eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ)) *
                (∑ δ₁ : D, eChar (F.b γ δ₁ : ℝ) * conj (u δ₁)) *
                ((eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ)) *
                  (∑ δ₂ : D, eChar (-(F.b γ δ₂ : ℝ)) * v δ₂))
              = (conj (eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ)) *
                  (eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ))) *
                  ((∑ δ₁ : D, eChar (F.b γ δ₁ : ℝ) * conj (u δ₁)) *
                    (∑ δ₂ : D, eChar (-(F.b γ δ₂ : ℝ)) * v δ₂)) := by ring
            _ = _ := by rw [hconst]
      _ = (Fintype.card D : ℂ)⁻¹ *
            ∑ γ : D, ∑ δ₁ : D, ∑ δ₂ : D,
              conj (u δ₁) * v δ₂ * eChar (F.b (δ₁ - δ₂) γ : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun δ₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ₂ _ ↦ ?_
          have hb : eChar (F.b (δ₁ - δ₂) γ : ℝ) =
              eChar (F.b γ δ₁ : ℝ) * eChar (-(F.b γ δ₂ : ℝ)) := by
            rw [sub_eq_add_neg, eChar_b_add_left F, eChar_b_neg_left F,
              F.b_symm δ₁ γ, F.b_symm δ₂ γ]
          rw [hb]
          ring
      _ = (Fintype.card D : ℂ)⁻¹ *
            ∑ δ₁ : D, ∑ δ₂ : D,
              conj (u δ₁) * v δ₂ * ∑ γ : D, eChar (F.b (δ₁ - δ₂) γ : ℝ) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ₂ _ ↦ ?_
          rw [Finset.mul_sum]
  rw [hexp]
  have hcollapse :
      ∑ δ₁ : D, ∑ δ₂ : D,
          conj (u δ₁) * v δ₂ * ∑ γ : D, eChar (F.b (δ₁ - δ₂) γ : ℝ) =
        (Fintype.card D : ℂ) * ∑ δ₁ : D, conj (u δ₁) * v δ₁ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ₁ _ ↦ ?_
    rw [Finset.sum_eq_single δ₁]
    · rw [sub_self, sum_eChar_bilin_eq_ite F hnd 0]
      simp only [↓reduceIte]
      ring
    · intro δ₂ _ hne
      have hsub : δ₁ - δ₂ ≠ 0 := sub_ne_zero.mpr hne.symm
      rw [sum_eChar_bilin_eq_ite F hnd (δ₁ - δ₂)]
      simp [hsub]
    · intro hnot
      exact (hnot (Finset.mem_univ δ₁)).elim
  rw [hcollapse, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]

/-- **Exact Bilinear Invariance of the Dual and Primal Weil `S`-Action**:
`∑_γ dualWeilS F u γ * weilS F v γ = ∑_γ u γ * v γ`. -/
theorem sum_dualWeilS_mul_weilS (hnd : IsNondegenerateDisc F) (u v : D → ℂ) :
    ∑ γ : D, dualWeilS F u γ * weilS F v γ = ∑ γ : D, u γ * v γ := by
  have hdual : ∀ γ : D, dualWeilS F u γ = conj (weilS F (fun δ ↦ conj (u δ)) γ) := by
    intro γ
    rw [dualWeilS, weilS, map_mul, map_div₀, conj_eChar, neg_neg, Complex.conj_ofReal, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [map_mul, conj_eChar, neg_neg, Complex.conj_conj]
  have h1 := weilS_unitary F hnd (fun δ ↦ conj (u δ)) v
  simpa only [hdual, Complex.conj_conj] using h1

/-- **Weil Inversion Square Identity (`ρ_L(S)² = ρ_L(-I)`)**:
for every non-degenerate discriminant form `F`, `weilS F (weilS F v) = weilNegI F v`. -/
theorem weilS_sq_eq_weilNegI (hnd : IsNondegenerateDisc F) (v : D → ℂ) :
    weilS F (weilS F v) = weilNegI F v := by
  classical
  ext γ
  have hcard_pos : (0 : ℝ) < (Fintype.card D : ℝ) := by
    have : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨0⟩
    exact_mod_cast this
  have hcard_ne : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  have hsqrt_sq : (Real.sqrt (Fintype.card D) : ℂ) * (Real.sqrt (Fintype.card D) : ℂ) =
      (Fintype.card D : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hcard_pos.le, Complex.ofReal_natCast]
  have hphase : eChar (-((F.sig : ℝ) / 8)) * eChar (-((F.sig : ℝ) / 8)) =
      eChar (-((F.sig : ℝ) / 4)) := by
    rw [← eChar_add]
    congr 1
    ring
  rw [weilS, weilNegI]
  have hexp :
      (eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ)) *
          ∑ δ : D, eChar (-(F.b γ δ : ℝ)) * weilS F v δ =
        (eChar (-((F.sig : ℝ) / 4)) / (Fintype.card D : ℂ)) *
          ∑ α : D, v α * ∑ δ : D, eChar (F.b (-(γ + α)) δ : ℝ) := by
    have hinner :
        ∑ δ : D, eChar (-(F.b γ δ : ℝ)) * weilS F v δ =
          (eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ)) *
            ∑ α : D, v α * ∑ δ : D, eChar (F.b (-(γ + α)) δ : ℝ) := by
      calc ∑ δ : D, eChar (-(F.b γ δ : ℝ)) * weilS F v δ
          = (eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ)) *
              ∑ δ : D, ∑ α : D,
                v α * eChar (F.b (-(γ + α)) δ : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun δ _ ↦ ?_
            rw [weilS]
            have hmul :
                eChar (-(F.b γ δ : ℝ)) *
                    ((eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ)) *
                      ∑ α : D, eChar (-(F.b δ α : ℝ)) * v α) =
                  (eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ)) *
                    ∑ α : D, eChar (-(F.b γ δ : ℝ)) * (eChar (-(F.b δ α : ℝ)) * v α) := by
              rw [← mul_assoc, mul_comm (eChar (-(F.b γ δ : ℝ))), mul_assoc, Finset.mul_sum]
            rw [hmul]
            congr 1
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            have hb : eChar (F.b (-(γ + α)) δ : ℝ) =
                eChar (-(F.b γ δ : ℝ)) * eChar (-(F.b δ α : ℝ)) := by
              rw [neg_add_rev, add_comm, eChar_b_add_left F, eChar_b_neg_left F,
                eChar_b_neg_left F, F.b_symm α δ]
            rw [hb]
            ring
        _ = (eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ)) *
              ∑ α : D, v α * ∑ δ : D, eChar (F.b (-(γ + α)) δ : ℝ) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.mul_sum]
    rw [hinner, ← mul_assoc, div_mul_div_comm, hphase, hsqrt_sq]
  rw [hexp]
  have hcollapse :
      ∑ α : D, v α * ∑ δ : D, eChar (F.b (-(γ + α)) δ : ℝ) =
        v (-γ) * (Fintype.card D : ℂ) := by
    rw [Finset.sum_eq_single (-γ)]
    · rw [add_neg_cancel, neg_zero, sum_eChar_bilin_eq_ite F hnd 0]
      simp
    · intro α _ hne
      have hnz : -(γ + α) ≠ 0 := by
        intro h0
        have h1 : γ + α = 0 := neg_eq_zero.mp h0
        exact hne (eq_neg_of_add_eq_zero_right h1)
      rw [sum_eChar_bilin_eq_ite F hnd (-(γ + α))]
      simp only [hnz, ↓reduceIte, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_univ (-γ))).elim
  rw [hcollapse, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hcard_ne]

/-- **Fourth-Power Phase Identity (`ρ_L(S)⁴ = e(-sig/2) · id`)**:
in particular `ρ_L(S)⁴ = id` whenever `sig` is even (as for every unitary signature `(d, 1)`). -/
theorem weilS_fourth_eq_phase (hnd : IsNondegenerateDisc F) (v : D → ℂ) :
    weilS F (weilS F (weilS F (weilS F v))) =
      eChar (-((F.sig : ℝ) / 2)) • v := by
  rw [weilS_sq_eq_weilNegI F hnd, weilS_sq_eq_weilNegI F hnd]
  ext γ
  simp only [weilNegI, neg_neg, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← eChar_add]
  congr 2
  ring

/-- **Exact `SL_2(ℤ)` Weil Braid Relation (`(ρ_L(S) ∘ ρ_L(T))³ = ρ_L(S)²`)**:
whenever the Milgram Gauss sum formula `∑_γ e(q(γ)) = √|D| · e(sig / 8)` holds, the finite Weil
generators satisfy `(S T)³ = S²`. -/
theorem weilST_cube_eq_weilS_sq
    (hmilgram : milgramGaussSum F =
      (Real.sqrt (Fintype.card D) : ℂ) * eChar ((F.sig : ℝ) / 8))
    (v : D → ℂ) :
    weilS F (weilT F (weilS F (weilT F (weilS F (weilT F v))))) = weilS F (weilS F v) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card D : ℝ) := by
    have : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨0⟩
    exact_mod_cast this
  have hsqrt_ne : (Real.sqrt (Fintype.card D) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hcard_pos).ne'
  set c : ℂ := eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ)
  have hcG : c * milgramGaussSum F = 1 := by
    rw [hmilgram]
    dsimp only [c]
    have h1 : eChar (-((F.sig : ℝ) / 8)) * eChar ((F.sig : ℝ) / 8) = 1 := by
      rw [mul_comm]
      exact eChar_mul_eChar_neg _
    calc (eChar (-((F.sig : ℝ) / 8)) / (Real.sqrt (Fintype.card D) : ℂ)) *
          ((Real.sqrt (Fintype.card D) : ℂ) * eChar ((F.sig : ℝ) / 8))
        = ((Real.sqrt (Fintype.card D) : ℂ) / (Real.sqrt (Fintype.card D) : ℂ)) *
            (eChar (-((F.sig : ℝ) / 8)) * eChar ((F.sig : ℝ) / 8)) := by ring
      _ = 1 := by rw [div_self hsqrt_ne, h1, mul_one]
  -- Core step: `S (T (S (T w))) = dualWeilT (S w)` for any vector `w : D → ℂ`.
  have hSTST : ∀ w : D → ℂ,
      weilS F (weilT F (weilS F (weilT F w))) = dualWeilT F (weilS F w) := by
    intro w
    ext α
    have hTST : ∀ β : D,
        weilT F (weilS F (weilT F w)) β = c * ∑ δ : D, eChar (F.q (β - δ) : ℝ) * w δ := by
      intro β
      rw [weilT, weilS, ← mul_assoc, mul_comm (eChar (F.q β : ℝ)) c, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [weilT, eChar_q_sub F β δ]
      ring
    rw [weilS, dualWeilT, weilS]
    have hstep1 :
        ∑ β : D, eChar (-(F.b α β : ℝ)) * weilT F (weilS F (weilT F w)) β =
          c * ∑ δ : D, w δ * ∑ β : D, eChar (-(F.b α β : ℝ)) * eChar (F.q (β - δ) : ℝ) := by
      calc ∑ β : D, eChar (-(F.b α β : ℝ)) * weilT F (weilS F (weilT F w)) β
          = c * ∑ β : D, ∑ δ : D,
              w δ * (eChar (-(F.b α β : ℝ)) * eChar (F.q (β - δ) : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [hTST β, ← mul_assoc, mul_comm (eChar (-(F.b α β : ℝ))) c, mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun δ _ ↦ by ring
        _ = c * ∑ δ : D, w δ * ∑ β : D, eChar (-(F.b α β : ℝ)) * eChar (F.q (β - δ) : ℝ) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun δ _ ↦ ?_
            rw [Finset.mul_sum]
    have hgauss : ∀ δ : D,
        ∑ β : D, eChar (-(F.b α β : ℝ)) * eChar (F.q (β - δ) : ℝ) =
          eChar (-(F.q α : ℝ)) * eChar (-(F.b α δ : ℝ)) * milgramGaussSum F := by
      intro δ
      have hshift :
          ∑ β : D, eChar (-(F.b α β : ℝ)) * eChar (F.q (β - δ) : ℝ) =
            ∑ u : D, eChar (-(F.b α (u + δ) : ℝ)) * eChar (F.q u : ℝ) := by
        refine (Fintype.sum_equiv (Equiv.addRight δ) _ _ fun u ↦ ?_).symm
        change eChar (-(F.b α (u + δ) : ℝ)) * eChar (F.q u : ℝ) =
          eChar (-(F.b α (u + δ) : ℝ)) * eChar (F.q (u + δ - δ) : ℝ)
        rw [add_sub_cancel_right]
      rw [hshift]
      have hcomp : ∀ u : D,
          eChar (-(F.b α (u + δ) : ℝ)) * eChar (F.q u : ℝ) =
            eChar (-(F.q α : ℝ)) * eChar (-(F.b α δ : ℝ)) * eChar (F.q (u - α) : ℝ) := by
        intro u
        have hb1 : eChar (-(F.b α (u + δ) : ℝ)) =
            eChar (-(F.b α u : ℝ)) * eChar (-(F.b α δ : ℝ)) := by
          rw [← eChar_b_neg_right F, neg_add_rev, add_comm, eChar_b_add_right F,
            eChar_b_neg_right F, eChar_b_neg_right F]
        have hq : eChar (F.q (u - α) : ℝ) =
            eChar (F.q u : ℝ) * eChar (F.q α : ℝ) * eChar (-(F.b α u : ℝ)) := by
          rw [eChar_q_sub F u α, F.b_symm u α]
        have hinv : eChar (-(F.q α : ℝ)) * eChar (F.q α : ℝ) = 1 := by
          rw [mul_comm]
          exact eChar_mul_eChar_neg _
        rw [hb1, hq]
        calc eChar (-(F.b α u : ℝ)) * eChar (-(F.b α δ : ℝ)) * eChar (F.q u : ℝ)
            = (eChar (-(F.q α : ℝ)) * eChar (F.q α : ℝ)) *
                (eChar (-(F.b α u : ℝ)) * eChar (-(F.b α δ : ℝ)) * eChar (F.q u : ℝ)) := by
              rw [hinv, one_mul]
          _ = eChar (-(F.q α : ℝ)) * eChar (-(F.b α δ : ℝ)) *
                (eChar (F.q u : ℝ) * eChar (F.q α : ℝ) * eChar (-(F.b α u : ℝ))) := by ring
      have hsum_u :
          ∑ u : D, eChar (F.q (u - α) : ℝ) = milgramGaussSum F := by
        rw [milgramGaussSum]
        exact Fintype.sum_equiv (Equiv.subRight α) _ _ fun _ ↦ rfl
      calc ∑ u : D, eChar (-(F.b α (u + δ) : ℝ)) * eChar (F.q u : ℝ)
          = ∑ u : D, eChar (-(F.q α : ℝ)) * eChar (-(F.b α δ : ℝ)) * eChar (F.q (u - α) : ℝ) :=
            Finset.sum_congr rfl fun u _ ↦ hcomp u
        _ = eChar (-(F.q α : ℝ)) * eChar (-(F.b α δ : ℝ)) * ∑ u : D, eChar (F.q (u - α) : ℝ) := by
            rw [← Finset.mul_sum]
        _ = eChar (-(F.q α : ℝ)) * eChar (-(F.b α δ : ℝ)) * milgramGaussSum F := by
            rw [hsum_u]
    change c * ∑ β : D, eChar (-(F.b α β : ℝ)) * weilT F (weilS F (weilT F w)) β =
      eChar (-(F.q α : ℝ)) * (c * ∑ δ : D, eChar (-(F.b α δ : ℝ)) * w δ)
    rw [hstep1]
    have hfactor :
        ∑ δ : D, w δ * ∑ β : D, eChar (-(F.b α β : ℝ)) * eChar (F.q (β - δ) : ℝ) =
          eChar (-(F.q α : ℝ)) * milgramGaussSum F *
            ∑ δ : D, eChar (-(F.b α δ : ℝ)) * w δ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [hgauss δ]
      ring
    rw [hfactor]
    calc c * (c * (eChar (-(F.q α : ℝ)) * milgramGaussSum F *
            ∑ δ : D, eChar (-(F.b α δ : ℝ)) * w δ))
        = (c * milgramGaussSum F) *
            (eChar (-(F.q α : ℝ)) * (c * ∑ δ : D, eChar (-(F.b α δ : ℝ)) * w δ)) := by ring
      _ = eChar (-(F.q α : ℝ)) * (c * ∑ δ : D, eChar (-(F.b α δ : ℝ)) * w δ) := by
            rw [hcG, one_mul]
  have hT_cancel : ∀ w : D → ℂ, weilT F (dualWeilT F w) = w := by
    intro w
    ext γ
    rw [weilT, dualWeilT, ← mul_assoc, eChar_mul_eChar_neg, one_mul]
  have h_mid : weilT F (weilS F (weilT F (weilS F (weilT F v)))) = weilS F v := by
    rw [hSTST v, hT_cancel]
  rw [h_mid]

end DiscFormProps

end DiscriminantWeil

/-! ### Section 2: Lattice-Index Jacobi Forms and Vector-Valued Theta Decompositions -/

section JacobiLatticeIndex

/-- Symmetric `ℂ`-bilinear lattice pairing `B(x, y) = ∑_{i, j} M_{i j} x_i y_j` induced by a
symmetric matrix `M : Matrix (Fin d) (Fin d) ℂ`. -/
@[expose]
def latticeBilin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (x y : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d, M i j * x i * y j

/-- Quadratic form `Q(x) = B(x, x) / 2` associated to `M`. -/
@[expose]
def latticeQuad {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) : ℂ :=
  latticeBilin M x x / 2

theorem latticeBilin_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsSymm)
    (x y : Fin d → ℂ) :
    latticeBilin M x y = latticeBilin M y x := by
  rw [latticeBilin, latticeBilin, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : M i j = M j i := by
    have := congr_fun (congr_fun hM.eq j) i
    simpa [Matrix.transpose_apply] using this
  rw [hij]
  ring

theorem latticeBilin_add_left {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (x₁ x₂ y : Fin d → ℂ) :
    latticeBilin M (x₁ + x₂) y = latticeBilin M x₁ y + latticeBilin M x₂ y := by
  simp only [latticeBilin, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem latticeBilin_add_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (x y₁ y₂ : Fin d → ℂ) :
    latticeBilin M x (y₁ + y₂) = latticeBilin M x y₁ + latticeBilin M x y₂ := by
  simp only [latticeBilin, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem latticeBilin_smul_left {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (x y : Fin d → ℂ) :
    latticeBilin M (c • x) y = c * latticeBilin M x y := by
  simp only [latticeBilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem latticeBilin_smul_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (x y : Fin d → ℂ) :
    latticeBilin M x (c • y) = c * latticeBilin M x y := by
  simp only [latticeBilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem latticeQuad_add {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsSymm)
    (x y : Fin d → ℂ) :
    latticeQuad M (x + y) = latticeQuad M x + latticeQuad M y + latticeBilin M x y := by
  rw [latticeQuad, latticeQuad, latticeQuad, latticeBilin_add_left, latticeBilin_add_right,
    latticeBilin_add_right, latticeBilin_symm hM y x]
  ring

theorem latticeQuad_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (x : Fin d → ℂ) :
    latticeQuad M (c • x) = c ^ 2 * latticeQuad M x := by
  rw [latticeQuad, latticeQuad, latticeBilin_smul_left, latticeBilin_smul_right]
  ring

/-- Heisenberg elliptic automorphy factor `exp(-2π i (τ Q(lam) + B(lam, z)))` for lattice-index
Jacobi forms under the shift `z ↦ z + τ • lam + mu`. -/
@[expose]
def jacobiEllipticFactor {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (τ : ℂ)
    (z lam : Fin d → ℂ) : ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (τ * latticeQuad M lam + latticeBilin M lam z))

/-- Modular Jacobi automorphy factor `(c τ + d)^{-k} exp(-2π i c Q(z) / (c τ + d))` of integer
weight `k` for `(a b; c d) ∈ SL_2(ℤ)`. -/
@[expose]
def jacobiModularFactor {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (k : ℤ) (c d₀ : ℂ)
    (τ : ℂ) (z : Fin d → ℂ) : ℂ :=
  (c * τ + d₀) ^ (-k) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * c * latticeQuad M z / (c * τ + d₀))

/-- **Heisenberg Elliptic 1-Cocycle Identity**: composing shifts by `(lam₁, mu₁)` and `(lam₂, mu₂)`
satisfies exact multiplicative cocycle composition whenever `B(lam₂, mu₁) ∈ ℤ`. -/
theorem jacobiEllipticFactor_cocycle {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsSymm)
    (τ : ℂ) (z lam₁ mu₁ lam₂ : Fin d → ℂ) {n : ℤ}
    (hint : latticeBilin M lam₂ mu₁ = (n : ℂ)) :
    jacobiEllipticFactor M τ (z + τ • lam₁ + mu₁) lam₂ * jacobiEllipticFactor M τ z lam₁ =
      jacobiEllipticFactor M τ z (lam₁ + lam₂) := by
  rw [jacobiEllipticFactor, jacobiEllipticFactor, jacobiEllipticFactor, ← Complex.exp_add]
  have h1 : latticeBilin M lam₂ (z + τ • lam₁ + mu₁) =
      latticeBilin M lam₂ z + τ * latticeBilin M lam₁ lam₂ + (n : ℂ) := by
    rw [latticeBilin_add_right, latticeBilin_add_right, latticeBilin_smul_right,
      latticeBilin_symm hM lam₂ lam₁, hint]
  have hq : latticeQuad M (lam₁ + lam₂) =
      latticeQuad M lam₁ + latticeQuad M lam₂ + latticeBilin M lam₁ lam₂ :=
    latticeQuad_add hM lam₁ lam₂
  have hb : latticeBilin M (lam₁ + lam₂) z = latticeBilin M lam₁ z + latticeBilin M lam₂ z :=
    latticeBilin_add_left M lam₁ lam₂ z
  rw [h1, hq, hb]
  have hsplit :
      -2 * (Real.pi : ℂ) * Complex.I *
          (τ * latticeQuad M lam₂ + (latticeBilin M lam₂ z + τ * latticeBilin M lam₁ lam₂ + n)) +
        -2 * (Real.pi : ℂ) * Complex.I * (τ * latticeQuad M lam₁ + latticeBilin M lam₁ z) =
      -2 * (Real.pi : ℂ) * Complex.I *
          (τ * (latticeQuad M lam₁ + latticeQuad M lam₂ + latticeBilin M lam₁ lam₂) +
            (latticeBilin M lam₁ z + latticeBilin M lam₂ z)) +
        ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Modular Jacobi factor specialization at `T = (1 1; 0 1)` is `1`. -/
@[simp]
theorem jacobiModularFactor_T {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (k : ℤ)
    (τ : ℂ) (z : Fin d → ℂ) :
    jacobiModularFactor M k 0 1 τ z = 1 := by
  simp [jacobiModularFactor]

/-- Modular Jacobi factor specialization at `S = (0 -1; 1 0)`. -/
theorem jacobiModularFactor_S {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (k : ℤ)
    (τ : ℂ) (z : Fin d → ℂ) :
    jacobiModularFactor M k 1 0 τ z =
      τ ^ (-k) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * latticeQuad M z / τ) := by
  simp [jacobiModularFactor]

/-- Single lattice-index Jacobi theta term `exp(2π i (τ Q(v) + B(v, z)))`. -/
@[expose]
def jacobiThetaTerm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (τ : ℂ)
    (z v : Fin d → ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ * latticeQuad M v + latticeBilin M v z))

/-- **Exact Elliptic Shift Identity for Lattice Theta Terms**: shifting `z ↦ z + τ • lam + mu`
with `B(v, mu) ∈ ℤ` reproduces `jacobiEllipticFactor M τ z lam` times the shifted lattice mode
`v + lam`. -/
theorem jacobiThetaTerm_elliptic_shift {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsSymm)
    (τ : ℂ) (z v lam mu : Fin d → ℂ) {n : ℤ} (hint : latticeBilin M v mu = (n : ℂ)) :
    jacobiThetaTerm M τ (z + τ • lam + mu) v =
      jacobiEllipticFactor M τ z lam * jacobiThetaTerm M τ z (v + lam) := by
  rw [jacobiEllipticFactor, jacobiThetaTerm, jacobiThetaTerm, ← Complex.exp_add]
  have h1 : latticeBilin M v (z + τ • lam + mu) =
      latticeBilin M v z + τ * latticeBilin M v lam + (n : ℂ) := by
    rw [latticeBilin_add_right, latticeBilin_add_right, latticeBilin_smul_right, hint]
  have hq : latticeQuad M (v + lam) =
      latticeQuad M v + latticeQuad M lam + latticeBilin M v lam :=
    latticeQuad_add hM v lam
  have hb : latticeBilin M (v + lam) z = latticeBilin M v z + latticeBilin M lam z :=
    latticeBilin_add_left M v lam z
  rw [h1, hq, hb]
  have hsplit :
      2 * (Real.pi : ℂ) * Complex.I *
          (τ * latticeQuad M v + (latticeBilin M v z + τ * latticeBilin M v lam + n)) =
      (-2 * (Real.pi : ℂ) * Complex.I * (τ * latticeQuad M lam + latticeBilin M lam z) +
        2 * (Real.pi : ℂ) * Complex.I *
          (τ * (latticeQuad M v + latticeQuad M lam + latticeBilin M v lam) +
            (latticeBilin M v z + latticeBilin M lam z))) +
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Eichler–Zagier / Borcherds vector-valued theta decomposition
`φ(τ, z) = ∑_{γ ∈ D} h_γ(τ) θ_γ(τ, z)`. -/
@[expose]
def jacobiThetaDecomp {D : Type*} [Fintype D] {d : ℕ}
    (h : D → ℂ → ℂ) (θ : D → ℂ → (Fin d → ℂ) → ℂ) (τ : ℂ) (z : Fin d → ℂ) : ℂ :=
  ∑ γ : D, h γ τ * θ γ τ z

/-- **Elliptic Transformation Transfer for Theta Decompositions**: if every theta component `θ_γ`
satisfies the lattice-index elliptic law with factor `jacobiEllipticFactor M τ z lam`, then
`jacobiThetaDecomp h θ` satisfies the exact same elliptic transformation law. -/
theorem jacobiThetaDecomp_elliptic {D : Type*} [Fintype D] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) (h : D → ℂ → ℂ) (θ : D → ℂ → (Fin d → ℂ) → ℂ)
    (τ : ℂ) (z lam mu : Fin d → ℂ)
    (hθ : ∀ γ : D, θ γ τ (z + τ • lam + mu) =
      jacobiEllipticFactor M τ z lam * θ γ τ z) :
    jacobiThetaDecomp h θ τ (z + τ • lam + mu) =
      jacobiEllipticFactor M τ z lam * jacobiThetaDecomp h θ τ z := by
  rw [jacobiThetaDecomp, jacobiThetaDecomp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [hθ γ]
  ring

/-- **Weil `T`-Invariance Transfer for Theta Decompositions**: if `h` transforms under `dualWeilT`
and `θ` transforms under `weilT` as `τ ↦ τ + 1`, then `jacobiThetaDecomp h θ` is strictly
`1`-periodic in `τ`. -/
theorem jacobiThetaDecomp_T_of_dualWeilT {D : Type*} [AddCommGroup D] [Fintype D] {d : ℕ}
    (F : FiniteDiscForm D) (h : D → ℂ → ℂ) (θ : D → ℂ → (Fin d → ℂ) → ℂ)
    (τ : ℂ) (z : Fin d → ℂ)
    (hh : ∀ γ : D, h γ (τ + 1) = dualWeilT F (fun δ ↦ h δ τ) γ)
    (hθ : ∀ γ : D, θ γ (τ + 1) z = weilT F (fun δ ↦ θ δ τ z) γ) :
    jacobiThetaDecomp h θ (τ + 1) z = jacobiThetaDecomp h θ τ z := by
  rw [jacobiThetaDecomp, jacobiThetaDecomp]
  have hrew :
      ∑ γ : D, h γ (τ + 1) * θ γ (τ + 1) z =
        ∑ γ : D, dualWeilT F (fun δ ↦ h δ τ) γ * weilT F (fun δ ↦ θ δ τ z) γ :=
    Finset.sum_congr rfl fun γ _ ↦ by rw [hh γ, hθ γ]
  rw [hrew, sum_dualWeilT_mul_weilT]

/-- **Weil `S`-Inversion Transfer for Theta Decompositions (Eichler–Zagier / Borcherds)**:
if `h` transforms under `dualWeilS` with modular weight factor `w_h` and `θ` transforms under
`weilS` with factor `w_θ` at `(-1/τ, τ⁻¹ • z)`, then for every non-degenerate discriminant form
`F`, `jacobiThetaDecomp h θ (-1/τ) (τ⁻¹ • z) = (w_h * w_θ) * jacobiThetaDecomp h θ τ z`. -/
theorem jacobiThetaDecomp_S_of_dualWeilS {D : Type*} [AddCommGroup D] [Fintype D] {d : ℕ}
    (F : FiniteDiscForm D) (hnd : IsNondegenerateDisc F)
    (h : D → ℂ → ℂ) (θ : D → ℂ → (Fin d → ℂ) → ℂ) (τ : ℂ) (z : Fin d → ℂ) (w_h w_θ : ℂ)
    (hh : ∀ γ : D, h γ (-1 / τ) = w_h * dualWeilS F (fun δ ↦ h δ τ) γ)
    (hθ : ∀ γ : D, θ γ (-1 / τ) (τ⁻¹ • z) = w_θ * weilS F (fun δ ↦ θ δ τ z) γ) :
    jacobiThetaDecomp h θ (-1 / τ) (τ⁻¹ • z) = (w_h * w_θ) * jacobiThetaDecomp h θ τ z := by
  rw [jacobiThetaDecomp, jacobiThetaDecomp]
  have hrew :
      ∑ γ : D, h γ (-1 / τ) * θ γ (-1 / τ) (τ⁻¹ • z) =
        (w_h * w_θ) *
          ∑ γ : D, dualWeilS F (fun δ ↦ h δ τ) γ * weilS F (fun δ ↦ θ δ τ z) γ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [hh γ, hθ γ]
    ring
  rw [hrew, sum_dualWeilS_mul_weilS F hnd]

end JacobiLatticeIndex

/-! ### Section 3: Fourier–Jacobi Expansions of Hermitian Theta & Kudla–Millson Forms -/

section HermitianFourierJacobi

/-- Hermitian Fourier–Jacobi `m`-th shell coefficient grouping vectors `x ∈ S` of fixed integer
signature-`(d, 1)` norm `sigQuad x = (m : ℝ)`. -/
@[expose]
def hermFJCoeff {d : ℕ} (S : Finset (Fin (d + 1) → ℂ)) (m : ℤ)
    (w : (Fin (d + 1) → ℂ) → ℂ) : ℂ :=
  ∑ x ∈ S.filter (fun x ↦ sigQuad x = (m : ℝ)), w x

/-- **Exact Fourier–Jacobi Shell Regrouping Identity**: for any finite set `S` of integral-norm
vectors (`sigQuad x = (normVal x : ℝ)` with `normVal x ∈ M`) and any base multiplier `q : ℤ → ℂ`,
`∑ m ∈ M, q m * hermFJCoeff S m w = ∑ x ∈ S, q (normVal x) * w x`. -/
theorem hermThetaSum_eq_sum_hermFJCoeff {d : ℕ} (S : Finset (Fin (d + 1) → ℂ))
    (M : Finset ℤ) (normVal : (Fin (d + 1) → ℂ) → ℤ)
    (hnorm : ∀ x ∈ S, sigQuad x = (normVal x : ℝ))
    (hmem : ∀ x ∈ S, normVal x ∈ M)
    (q : ℤ → ℂ) (w : (Fin (d + 1) → ℂ) → ℂ) :
    ∑ m ∈ M, q m * hermFJCoeff S m w = ∑ x ∈ S, q (normVal x) * w x := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := normVal) hmem (fun x ↦ q (normVal x) * w x)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hermFJCoeff, Finset.mul_sum]
  have hfilt : S.filter (fun x ↦ sigQuad x = (m : ℝ)) = S.filter (fun x ↦ normVal x = m) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hq⟩
      refine ⟨hx, ?_⟩
      have hcast : (normVal x : ℝ) = (m : ℝ) := by rw [← hnorm x hx, hq]
      exact_mod_cast hcast
    · rintro ⟨hx, hm⟩
      exact ⟨hx, by rw [hnorm x hx, hm]⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [(Finset.mem_filter.mp hx).2]

/-- Exact unipotent Weil shift on a fixed norm-`m` Fourier–Jacobi shell:
`hermFJCoeff S m (weilUnipotent b φ) = exp(π i b m) * hermFJCoeff S m φ`. -/
theorem hermFJCoeff_weilUnipotent {d : ℕ} (S : Finset (Fin (d + 1) → ℂ)) (m : ℤ) (b : ℝ)
    (φ : (Fin (d + 1) → ℂ) → ℂ) :
    hermFJCoeff S m (weilUnipotent b φ) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ)) * hermFJCoeff S m φ := by
  rw [hermFJCoeff, hermFJCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hq : sigQuad x = (m : ℝ) := (Finset.mem_filter.mp hx).2
  change Complex.exp ((Real.pi : ℂ) * Complex.I * (b : ℂ) * (sigQuad x : ℂ)) * φ x = _
  rw [hq]
  norm_cast

/-- Periodicity of integral-norm Fourier–Jacobi shells under `weilUnipotent 2`. -/
theorem hermFJCoeff_weilUnipotent_two {d : ℕ} (S : Finset (Fin (d + 1) → ℂ)) (m : ℤ)
    (φ : (Fin (d + 1) → ℂ) → ℂ) :
    hermFJCoeff S m (weilUnipotent 2 φ) = hermFJCoeff S m φ := by
  rw [hermFJCoeff_weilUnipotent]
  have h1 : (Real.pi : ℂ) * Complex.I * (2 : ℂ) * (m : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, h1, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Kudla–Millson upper-half-plane mode `ω(n(u) a(√y)) (kmForm · z v₁ v₂) x`. -/
@[expose]
def kmFJMode {d : ℕ} (u y : ℝ) (z v₁ v₂ x : Fin (d + 1) → ℂ) : ℂ :=
  weilUpperHalf u y (fun w ↦ kmForm w z v₁ v₂) x

/-- Kudla–Millson `m`-th Fourier–Jacobi shell coefficient over a finite lattice set `S`. -/
@[expose]
def kmFJCoeff {d : ℕ} (S : Finset (Fin (d + 1) → ℂ)) (m : ℤ) (u y : ℝ)
    (z v₁ v₂ : Fin (d + 1) → ℂ) : ℂ :=
  hermFJCoeff S m (kmFJMode u y z v₁ v₂)

/-- Exact Fourier–Jacobi decomposition of `kmThetaFiniteSum` into norm-`m` shells. -/
theorem kmThetaFiniteSum_eq_sum_kmFJCoeff {d : ℕ} (S : Finset (Fin (d + 1) → ℂ))
    (M : Finset ℤ) (normVal : (Fin (d + 1) → ℂ) → ℤ)
    (hnorm : ∀ x ∈ S, sigQuad x = (normVal x : ℝ))
    (hmem : ∀ x ∈ S, normVal x ∈ M)
    (u y : ℝ) (z v₁ v₂ : Fin (d + 1) → ℂ) :
    kmThetaFiniteSum S u y z v₁ v₂ = ∑ m ∈ M, kmFJCoeff S m u y z v₁ v₂ := by
  have h := hermThetaSum_eq_sum_hermFJCoeff S M normVal hnorm hmem
    (fun _ ↦ (1 : ℂ)) (kmFJMode u y z v₁ v₂)
  simp only [one_mul] at h
  exact h.symm

/-- **Exact `U(d, 1)`-Equivariance of Kudla–Millson Fourier–Jacobi Shell Coefficients**:
simultaneous unitary transport `x ↦ g *ᵥ x`, `z ↦ g *ᵥ z`, `v_i ↦ g *ᵥ v_i` preserves every
`m`-th shell `kmFJCoeff`. -/
theorem kmFJCoeff_mulVec {d : ℕ} [DecidableEq (Fin (d + 1) → ℂ)]
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsSigUnitary d g)
    (hginj : Function.Injective (fun x : Fin (d + 1) → ℂ ↦ g *ᵥ x))
    (S : Finset (Fin (d + 1) → ℂ)) (m : ℤ) (u y : ℝ) (z v₁ v₂ : Fin (d + 1) → ℂ) :
    kmFJCoeff (S.image (fun x ↦ g *ᵥ x)) m u y (g *ᵥ z) (g *ᵥ v₁) (g *ᵥ v₂) =
      kmFJCoeff S m u y z v₁ v₂ := by
  have hfilt :
      (S.image (fun x ↦ g *ᵥ x)).filter (fun x ↦ sigQuad x = (m : ℝ)) =
        (S.filter (fun x ↦ sigQuad x = (m : ℝ))).image (fun x ↦ g *ᵥ x) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hq⟩
      rw [sigQuad_mulVec_of_isSigUnitary hg] at hq
      exact ⟨x, ⟨hx, hq⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hq⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by rw [sigQuad_mulVec_of_isSigUnitary hg, hq]⟩
  change kmThetaFiniteSum ((S.image (fun x ↦ g *ᵥ x)).filter (fun x ↦ sigQuad x = (m : ℝ)))
      u y (g *ᵥ z) (g *ᵥ v₁) (g *ᵥ v₂) =
    kmThetaFiniteSum (S.filter (fun x ↦ sigQuad x = (m : ℝ))) u y z v₁ v₂
  rw [hfilt]
  exact kmThetaFiniteSum_mulVec hg hginj _ u y z v₁ v₂

/-- Exact unipotent shift of `kmFJCoeff` along `u ↦ u + b`. -/
theorem kmFJCoeff_add_u {d : ℕ} (S : Finset (Fin (d + 1) → ℂ)) (m : ℤ) (b u y : ℝ)
    (z v₁ v₂ : Fin (d + 1) → ℂ) :
    kmFJCoeff S m (b + u) y z v₁ v₂ =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (b : ℂ) * (m : ℂ)) *
        kmFJCoeff S m u y z v₁ v₂ := by
  have hmode : kmFJMode (b + u) y z v₁ v₂ = weilUnipotent b (kmFJMode u y z v₁ v₂) := by
    ext x
    change weilUnipotent (b + u) (weilDilation (Real.sqrt y) (fun w ↦ kmForm w z v₁ v₂)) x =
      weilUnipotent b (weilUnipotent u (weilDilation (Real.sqrt y) (fun w ↦ kmForm w z v₁ v₂))) x
    rw [weilUnipotent_add]
  rw [kmFJCoeff, kmFJCoeff, hmode]
  exact hermFJCoeff_weilUnipotent S m b (kmFJMode u y z v₁ v₂)

/-- Along the special divisor `Z(x)` (`sigInner z x = 0`, `sigQuad x = m`), `kmFJMode` factors
into the holomorphic exponential `exp(π i (u + i y) m)` times the Kudla–Millson polynomial weight.
-/
theorem kmFJMode_on_divisor {d : ℕ} {u y : ℝ} (hy : 0 ≤ y) {x z : Fin (d + 1) → ℂ}
    (hz : sigQuad z ≠ 0) (horth : sigInner z x = 0) {m : ℤ} (hq : sigQuad x = (m : ℝ))
    (v₁ v₂ : Fin (d + 1) → ℂ) :
    kmFJMode u y z v₁ v₂ x =
      (Real.sqrt y : ℂ) ^ (d + 1) *
        ((2 * Real.pi : ℂ) * (y : ℂ) * sigInner v₁ x * sigInner x v₂ - sigInner v₁ v₂) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) * (m : ℂ)) := by
  rw [kmFJMode, weilUpperHalf_kmForm_on_divisor hy hz horth v₁ v₂, hq]
  norm_cast

/-- Analytic Fourier–Jacobi `q`-series `∑_{m ≥ 0} c(m) exp(2π i m τ)` on the upper half-plane. -/
@[expose]
def fjQSeries (c : ℕ → ℂ) (τ : ℂ) : ℂ :=
  ∑' m : ℕ, c m * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * τ)

theorem fjQSeries_eq_tsum (c : ℕ → ℂ) (τ : ℂ) :
    fjQSeries c τ =
      ∑' m : ℕ, c m * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * τ) :=
  rfl

@[simp]
theorem fjQSeries_zero (τ : ℂ) : fjQSeries (0 : ℕ → ℂ) τ = 0 := by
  simp [fjQSeries]

/-- Exact modulus `‖exp(2π i m τ)‖ = exp(-2π m Im τ)`. -/
theorem norm_cexp_two_pi_I_mul (m : ℕ) (τ : ℂ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * τ)‖ =
      Real.exp (-(2 * Real.pi * (m : ℝ) * τ.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- **Absolute Convergence of Fourier–Jacobi `q`-Series**: for any polynomial-growth coefficient
sequence (`‖c m‖ ≤ C * m^r` for `m ≥ 1`) and any `τ ∈ ℂ` with `0 < τ.im`, `fjQSeries c τ` is
absolutely summable. -/
theorem summable_fjQSeries_of_poly_growth {c : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (hc : ∀ m : ℕ, 1 ≤ m → ‖c m‖ ≤ C * (m : ℝ) ^ r) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun m : ℕ ↦ c m * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * τ)) := by
  have ha : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
  have hpoly : ∀ m : ℕ, (m : ℝ) ^ r * Real.exp (-(Real.pi * τ.im * (m : ℝ))) ≤
      (r.factorial : ℝ) / (Real.pi * τ.im) ^ r := by
    intro m
    have hpow_le : (Real.pi * τ.im * (m : ℝ)) ^ r / (r.factorial : ℝ) ≤
        Real.exp (Real.pi * τ.im * (m : ℝ)) :=
      Real.pow_div_factorial_le_exp (Real.pi * τ.im * (m : ℝ)) (by positivity) r
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hmul : (Real.pi * τ.im) ^ r * (m : ℝ) ^ r ≤
        (r.factorial : ℝ) * Real.exp (Real.pi * τ.im * (m : ℝ)) := by
      rw [← mul_pow]
      exact (div_le_iff₀ hfac_pos).mp hpow_le |>.trans_eq (mul_comm _ _)
    have h1 : (m : ℝ) ^ r ≤
        ((r.factorial : ℝ) / (Real.pi * τ.im) ^ r) * Real.exp (Real.pi * τ.im * (m : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha r)]
      linarith
    calc (m : ℝ) ^ r * Real.exp (-(Real.pi * τ.im * (m : ℝ)))
        ≤ (((r.factorial : ℝ) / (Real.pi * τ.im) ^ r) * Real.exp (Real.pi * τ.im * (m : ℝ))) *
            Real.exp (-(Real.pi * τ.im * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (r.factorial : ℝ) / (Real.pi * τ.im) ^ r := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  set B : ℝ := max ‖c 0‖ (max C 0 * ((r.factorial : ℝ) / (Real.pi * τ.im) ^ r))
  have hgeom : Summable (fun m : ℕ ↦ B * (Real.exp (-(Real.pi * τ.im))) ^ m) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left B
    rw [Real.exp_lt_one_iff]
    linarith
  refine Summable.of_norm_bounded hgeom fun m ↦ ?_
  rw [norm_mul, norm_cexp_two_pi_I_mul]
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, pow_zero]
    exact le_max_left _ _
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hsplit : Real.exp (-(2 * Real.pi * (m : ℝ) * τ.im)) =
        Real.exp (-(Real.pi * τ.im * (m : ℝ))) * (Real.exp (-(Real.pi * τ.im))) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hsplit, ← mul_assoc]
    have hcm : ‖c m‖ ≤ max C 0 * (m : ℝ) ^ r :=
      (hc m hm1).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    have hbd : ‖c m‖ * Real.exp (-(Real.pi * τ.im * (m : ℝ))) ≤ B := by
      calc ‖c m‖ * Real.exp (-(Real.pi * τ.im * (m : ℝ)))
          ≤ (max C 0 * (m : ℝ) ^ r) * Real.exp (-(Real.pi * τ.im * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hcm (Real.exp_pos _).le
        _ = max C 0 * ((m : ℝ) ^ r * Real.exp (-(Real.pi * τ.im * (m : ℝ)))) := by ring
        _ ≤ max C 0 * ((r.factorial : ℝ) / (Real.pi * τ.im) ^ r) :=
            mul_le_mul_of_nonneg_left (hpoly m) (le_max_right C 0)
        _ ≤ B := le_max_right _ _
    exact mul_le_mul_of_nonneg_right hbd (pow_nonneg (Real.exp_pos _).le m)

/-- Exact `1`-periodicity of `fjQSeries c` under `τ ↦ τ + 1`. -/
theorem fjQSeries_translate_one (c : ℕ → ℂ) (τ : ℂ) :
    fjQSeries c (τ + 1) = fjQSeries c τ := by
  rw [fjQSeries, fjQSeries]
  congr 1
  ext m
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (τ + 1) =
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * τ +
          (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem fjQSeries_add {c₁ c₂ : ℕ → ℂ} {τ : ℂ}
    (h₁ : Summable (fun m : ℕ ↦ c₁ m * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * τ)))
    (h₂ : Summable (fun m : ℕ ↦ c₂ m * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * τ))) :
    fjQSeries (fun m ↦ c₁ m + c₂ m) τ = fjQSeries c₁ τ + fjQSeries c₂ τ := by
  rw [fjQSeries, fjQSeries, fjQSeries, ← h₁.tsum_add h₂]
  congr 1
  ext m
  ring

theorem fjQSeries_smul (a : ℂ) (c : ℕ → ℂ) (τ : ℂ) :
    fjQSeries (fun m ↦ a * c m) τ = a * fjQSeries c τ := by
  rw [fjQSeries, fjQSeries, ← tsum_mul_left]
  congr 1
  ext m
  ring

end HermitianFourierJacobi

/-! ### Section 4: Non-Vacuity Witness (`A_1 ⊕ A_1` Discriminant Form & `U(2, 1)` FJ Shell) -/

/-- Explicit `A_1 ⊕ A_1` finite discriminant form on `ZMod 2 × ZMod 2` (`|D| = 4`, `sig = 2`,
`q(a, b) = (a.val + b.val) / 4`, `b((a₁, b₁), (a₂, b₂)) = (a₁.val * a₂.val + b₁.val * b₂.val) / 2`).
-/
private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private def z2Nat (a : ZMod 2) : ℕ :=
  if a = 0 then 0 else 1

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private def a1SqDiscForm : FiniteDiscForm (ZMod 2 × ZMod 2) where
  q x := ((z2Nat x.1 + z2Nat x.2 : ℕ) : ℚ) / 4
  b x y := ((z2Nat x.1 * z2Nat y.1 + z2Nat x.2 * z2Nat y.2 : ℕ) : ℚ) / 2
  q_zero := by simp [z2Nat]
  q_neg x := by
    rcases x with ⟨a, b⟩
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp
  b_symm x y := by
    rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩
    dsimp only
    rw [mul_comm (z2Nat a₁) (z2Nat a₂), mul_comm (z2Nat b₁) (z2Nat b₂)]
  q_add_mod x y := by
    rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩
    have hstep : ∀ u v : ZMod 2, ∃ k : ℤ,
        ((z2Nat (u + v) : ℕ) : ℚ) / 4 =
          ((z2Nat u : ℕ) : ℚ) / 4 + ((z2Nat v : ℕ) : ℚ) / 4 +
            ((z2Nat u * z2Nat v : ℕ) : ℚ) / 2 + k := by
      intro u v
      rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one v with rfl | rfl
      · exact ⟨0, by simp [z2Nat]⟩
      · exact ⟨0, by simp [z2Nat]⟩
      · exact ⟨0, by simp [z2Nat]⟩
      · exact ⟨-1, by rw [zmod2_one_add_one]; simp only [z2Nat, ↓reduceIte, one_ne_zero]; norm_num⟩
    rcases hstep a₁ a₂ with ⟨k₁, hk₁⟩; rcases hstep b₁ b₂ with ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    dsimp only [Prod.fst_add, Prod.snd_add]
    push_cast at hk₁ hk₂ ⊢
    linarith
  b_add_left_mod x₁ x₂ y := by
    rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩; rcases y with ⟨a₃, b₃⟩
    have hstep : ∀ u v w : ZMod 2, ∃ k : ℤ,
        ((z2Nat (u + v) * z2Nat w : ℕ) : ℚ) / 2 =
          ((z2Nat u * z2Nat w : ℕ) : ℚ) / 2 + ((z2Nat v * z2Nat w : ℕ) : ℚ) / 2 + k := by
      intro u v w
      rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one v with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one w with rfl | rfl
      · exact ⟨0, by simp [z2Nat]⟩
      · exact ⟨0, by simp [z2Nat]⟩
      · exact ⟨0, by simp [z2Nat]⟩
      · exact ⟨0, by simp [z2Nat]⟩
      · exact ⟨0, by simp [z2Nat]⟩
      · exact ⟨0, by simp [z2Nat]⟩
      · exact ⟨0, by rw [zmod2_one_add_one]; simp [z2Nat]⟩
      · exact ⟨-1, by rw [zmod2_one_add_one]; simp only [z2Nat, ↓reduceIte, one_ne_zero]; norm_num⟩
    rcases hstep a₁ a₂ a₃ with ⟨k₁, hk₁⟩; rcases hstep b₁ b₂ b₃ with ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    dsimp only [Prod.fst_add, Prod.snd_add]
    push_cast at hk₁ hk₂ ⊢
    linarith
  sig := 2

/-- Closed `0`-binder non-vacuity witness verifying on `A_1 ⊕ A_1` (`ZMod 2 × ZMod 2`, `sig = 2`):
non-degeneracy, exact Milgram Gauss sum `G = 2 i`, exact `SL_2(ℤ)` Weil relations `S² = -I`,
`S⁴ = id`, and `(S T)³ = S²`. -/
private theorem fourierJacobiTheta_witness :
    IsNondegenerateDisc a1SqDiscForm ∧
      milgramGaussSum a1SqDiscForm = 2 * Complex.I ∧
      weilS a1SqDiscForm (weilS a1SqDiscForm (weilS a1SqDiscForm (weilS a1SqDiscForm
        (fun x ↦ if x = (0, 0) then 1 else 0)))) =
        (fun x ↦ if x = (0, 0) then 1 else 0) ∧
      weilS a1SqDiscForm (weilT a1SqDiscForm (weilS a1SqDiscForm (weilT a1SqDiscForm
        (weilS a1SqDiscForm (weilT a1SqDiscForm (fun x ↦ if x = (0, 0) then 1 else 0)))))) =
        weilS a1SqDiscForm (weilS a1SqDiscForm (fun x ↦ if x = (0, 0) then 1 else 0)) := by
  have he_half : eChar ((1 : ℝ) / 2) = -1 := by
    rw [eChar]
    have h : 2 * (Real.pi : ℂ) * Complex.I * (((1 : ℝ) / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_pi_mul_I]
  have he_quarter : eChar ((1 : ℝ) / 4) = Complex.I := by
    rw [eChar]
    have h : 2 * (Real.pi : ℂ) * Complex.I * (((1 : ℝ) / 4 : ℝ) : ℂ) =
        (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_pi_div_two_mul_I]
  have hnd : IsNondegenerateDisc a1SqDiscForm := by
    rintro ⟨a, b⟩ hγ
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl
    · exact (hγ rfl).elim
    · refine ⟨(0, 1), ?_⟩
      have hb : (a1SqDiscForm.b (0, 1) (0, 1) : ℝ) = 1 / 2 := by
        simp [a1SqDiscForm, z2Nat]
      rw [hb, he_half]
      norm_num
    · refine ⟨(1, 0), ?_⟩
      have hb : (a1SqDiscForm.b (1, 0) (1, 0) : ℝ) = 1 / 2 := by
        simp [a1SqDiscForm, z2Nat]
      rw [hb, he_half]
      norm_num
    · refine ⟨(1, 0), ?_⟩
      have hb : (a1SqDiscForm.b (1, 1) (1, 0) : ℝ) = 1 / 2 := by
        simp [a1SqDiscForm, z2Nat]
      rw [hb, he_half]
      norm_num
  have hmil : milgramGaussSum a1SqDiscForm = 2 * Complex.I := by
    rw [milgramGaussSum, Fintype.sum_prod_type]
    have hz2_sum : ∀ f : ZMod 2 → ℂ, ∑ a : ZMod 2, f a = f 0 + f 1 := fun f ↦
      Fin.sum_univ_two f
    simp only [hz2_sum]
    have h00 : (a1SqDiscForm.q (0, 0) : ℝ) = 0 := by simp [a1SqDiscForm, z2Nat]
    have h01 : (a1SqDiscForm.q (0, 1) : ℝ) = 1 / 4 := by simp [a1SqDiscForm, z2Nat]
    have h10 : (a1SqDiscForm.q (1, 0) : ℝ) = 1 / 4 := by simp [a1SqDiscForm, z2Nat]
    have h11 : (a1SqDiscForm.q (1, 1) : ℝ) = 1 / 2 := by
      simp only [a1SqDiscForm, z2Nat, one_ne_zero, ↓reduceIte]
      norm_num
    rw [h00, h01, h10, h11, eChar_zero, he_quarter, he_half]
    ring
  have hmil_form :
      milgramGaussSum a1SqDiscForm =
        (Real.sqrt (Fintype.card (ZMod 2 × ZMod 2)) : ℂ) *
          eChar ((a1SqDiscForm.sig : ℝ) / 8) := by
    rw [hmil]
    have hcard : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
    have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsig : ((a1SqDiscForm.sig : ℝ) / 8) = 1 / 4 := by
      change ((2 : ℤ) : ℝ) / 8 = 1 / 4
      norm_num
    rw [hcard, Nat.cast_ofNat, hsqrt, hsig, he_quarter]
    norm_num
  have hS4 :
      weilS a1SqDiscForm (weilS a1SqDiscForm (weilS a1SqDiscForm (weilS a1SqDiscForm
        (fun x ↦ if x = (0, 0) then 1 else 0)))) =
        (fun x ↦ if x = (0, 0) then 1 else 0) := by
    rw [weilS_fourth_eq_phase a1SqDiscForm hnd]
    have hph : eChar (-((a1SqDiscForm.sig : ℝ) / 2)) = 1 := by
      have : -((a1SqDiscForm.sig : ℝ) / 2) = ((-1 : ℤ) : ℝ) := by
        change -(((2 : ℤ) : ℝ) / 2) = ((-1 : ℤ) : ℝ)
        norm_num
      rw [this, eChar_int]
    rw [hph, one_smul]
  have hbraid := weilST_cube_eq_weilS_sq a1SqDiscForm hmil_form
    (fun x ↦ if x = (0, 0) then 1 else 0)
  exact ⟨hnd, hmil, hS4, hbraid⟩

end PaperLib.FourierJacobiTheta


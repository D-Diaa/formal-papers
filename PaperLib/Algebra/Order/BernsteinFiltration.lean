/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Divided-Power Weyl Operators and the Bernstein Filtration on Polynomials

This module develops the algebra of divided-power polynomial differential operators
`PaperLib.Polynomial.dividedPowerWeylOp R a b` ($X^a \partial^{(b)} \in \mathrm{End}_R(R[X])$)
and its Bernstein filtration `PaperLib.Polynomial.bernsteinFiltration R n` over any commutative
ring `R`:

- Divided-power Weyl monomial operators `PaperLib.Polynomial.dividedPowerWeylOp`, the
  divided-power Weyl operator algebra `PaperLib.Polynomial.dividedPowerWeylSubalgebra` (and
  subring `PaperLib.Polynomial.dividedPowerWeylSubring`), and the Bernstein filtration
  `PaperLib.Polynomial.bernsteinFiltration`;
- Monomial action, the Vandermonde–Leibniz operator product formula
  `PaperLib.Polynomial.dividedPowerWeylOp_mul`, characteristic-free `R`-linear independence
  `PaperLib.Polynomial.linearIndependent_dividedPowerWeylOp`, and explicit `Module.Basis`
  constructions for `dividedPowerWeylSubalgebra R` and each filtration level
  `bernsteinFiltration R n` of cardinality `Nat.choose (n + 2) 2 = (n + 1) * (n + 2) / 2`;
- Exhaustive multiplicative filtration laws, junk-free `WithBot ℕ` polynomial degree bounds
  (`(P f).degree ≤ f.degree + n`), strict filtration growth over `[Nontrivial R]`,
  principal-symbol commutativity (`⁅P, Q⁆ ∈ bernsteinFiltration R (p + q - 2)` and vanishing
  when `p + q ≤ 1`), and the characteristic-zero Weyl algebra identification over `[Algebra ℚ R]`
  contrasted with its failure over `ZMod 2`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Polynomial.dividedPowerWeylOp`, `PaperLib.Polynomial.bernsteinFiltration`,
  `PaperLib.Polynomial.dividedPowerWeylSubalgebra`, `PaperLib.Polynomial.dividedPowerWeylSubring`:
  divided-power Weyl operators, Bernstein filtration submodules, and the divided-power Weyl
  operator algebra.
- `PaperLib.Polynomial.dividedPowerWeylSubalgebraBasis`, `PaperLib.Polynomial.bernsteinIndexFinset`,
  `PaperLib.Polynomial.instFintypeBernsteinIndex`, `PaperLib.Polynomial.bernsteinFiltrationBasis`:
  characteristic-free `R`-bases and triangular exponent index sets.

## Main results

- `PaperLib.Polynomial.dividedPowerWeylOp_monomial`, `PaperLib.Polynomial.dividedPowerWeylOp_mul`,
  `PaperLib.Polynomial.linearIndependent_dividedPowerWeylOp`,
  `PaperLib.Polynomial.card_bernsteinIndex`,
  `PaperLib.Polynomial.card_bernsteinIndex_eq_mul_div`,
  `PaperLib.Polynomial.finrank_bernsteinFiltration`:
  monomial action, Vandermonde–Leibniz product expansion, linear independence, and triangular rank
  formula.
- `PaperLib.Polynomial.iSup_bernsteinFiltration_eq`,
  `PaperLib.Polynomial.degree_apply_le_of_mem_bernsteinFiltration`,
  `PaperLib.Polynomial.not_mulLeft_X_pow_succ_mem_bernsteinFiltration`,
  `PaperLib.Polynomial.bernsteinFiltration_strictMono`: exhaustiveness, degree bounds, and strict
  monotonicity of the Bernstein filtration.
- `PaperLib.Polynomial.lie_dividedPowerWeylOp_mem_bernsteinFiltration`,
  `PaperLib.Polynomial.lie_mem_bernsteinFiltration_sub_two`,
  `PaperLib.Polynomial.lie_eq_zero_of_add_le_one`, `PaperLib.Polynomial.lie_derivative_mulLeft_X`:
  commutator weight drop by `2` and canonical Weyl commutator.
- `PaperLib.Polynomial.factorial_nsmul_dividedPowerWeylOp`,
  `PaperLib.Polynomial.dividedPowerWeylOp_eq_inv_factorial_smul`,
  `PaperLib.Polynomial.dividedPowerWeylSubalgebra_eq_adjoin`,
  `PaperLib.Polynomial.dividedPowerWeylSubalgebra_ne_adjoin_zmod_two`: rational Weyl algebra
  identification and characteristic-`2` separation.

## References

- [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Section 27, doi:10.1017/CBO9781139171762, ISBN 9781139171762.
- [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*][Eisenbud1995] (1995),
  Graduate Texts in Mathematics 150, Springer-Verlag, New York, Chapter 16,
  doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
- [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. IV,
  Sections 1–4, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

divided power, weyl algebra, bernstein filtration, hasse derivative, polynomial differential
operators
-/

public section

open Polynomial

namespace PaperLib.Polynomial

section DividedPowerWeylOperators

variable {R : Type*} [CommRing R]

variable (R) in
/-- Divided-power Weyl monomial operator $X^a \partial^{(b)} \in \mathrm{End}_R(R[X])$ sending
`f : R[X]` to `X ^ a * hasseDeriv b f`. -/
@[expose]
noncomputable def dividedPowerWeylOp (a b : ℕ) : Module.End R R[X] :=
  (LinearMap.mulLeft R (X ^ a)).comp (hasseDeriv b)

/-- Definitional formula for `PaperLib.Polynomial.dividedPowerWeylOp`. -/
theorem dividedPowerWeylOp_def (a b : ℕ) :
    dividedPowerWeylOp R a b = (LinearMap.mulLeft R (X ^ a)).comp (hasseDeriv b) := rfl

/-- Evaluation formula for `PaperLib.Polynomial.dividedPowerWeylOp` on a polynomial
`f : R[X]`. -/
@[simp, grind =]
theorem dividedPowerWeylOp_apply (a b : ℕ) (f : R[X]) :
    dividedPowerWeylOp R a b f = X ^ a * hasseDeriv b f := rfl

/-- `dividedPowerWeylOp R 0 0` is the identity operator `1` on `R[X]`. -/
@[simp, grind =]
theorem dividedPowerWeylOp_zero_zero :
    dividedPowerWeylOp R 0 0 = 1 :=
  LinearMap.ext fun f ↦ by simp

/-- `dividedPowerWeylOp R a 0` is left multiplication by `X ^ a`. -/
theorem dividedPowerWeylOp_zero_right (a : ℕ) :
    dividedPowerWeylOp R a 0 = LinearMap.mulLeft R (X ^ a) :=
  LinearMap.ext fun f ↦ by simp

/-- `dividedPowerWeylOp R 0 b` is `Polynomial.hasseDeriv b`. -/
theorem dividedPowerWeylOp_zero_left (b : ℕ) :
    dividedPowerWeylOp R 0 b = hasseDeriv b :=
  LinearMap.ext fun f ↦ by simp

/-- `dividedPowerWeylOp R 1 0` is coordinate multiplication `LinearMap.mulLeft R X`. -/
theorem dividedPowerWeylOp_one_zero :
    dividedPowerWeylOp R 1 0 = LinearMap.mulLeft R X := by
  rw [dividedPowerWeylOp_zero_right, pow_one]

/-- `dividedPowerWeylOp R 0 1` is formal differentiation `Polynomial.derivative`. -/
theorem dividedPowerWeylOp_zero_one :
    dividedPowerWeylOp R 0 1 = derivative := by
  rw [dividedPowerWeylOp_zero_left, hasseDeriv_one]

variable (R) in
/-- Level `n` of the **Bernstein filtration** on `Module.End R R[X]`, spanned over `R` by all
`dividedPowerWeylOp R a b` with total weight `a + b ≤ n`. -/
@[expose]
noncomputable def bernsteinFiltration (n : ℕ) : Submodule R (Module.End R R[X]) :=
  Submodule.span R {P | ∃ a b : ℕ, a + b ≤ n ∧ P = dividedPowerWeylOp R a b}

/-- Definitional formula for `PaperLib.Polynomial.bernsteinFiltration`. -/
theorem bernsteinFiltration_def (n : ℕ) :
    bernsteinFiltration R n =
      Submodule.span R {P | ∃ a b : ℕ, a + b ≤ n ∧ P = dividedPowerWeylOp R a b} := rfl

/-- If `a + b ≤ n`, then `dividedPowerWeylOp R a b ∈ bernsteinFiltration R n`. -/
theorem mem_bernsteinFiltration_of_add_le {a b n : ℕ} (h : a + b ≤ n) :
    dividedPowerWeylOp R a b ∈ bernsteinFiltration R n :=
  Submodule.subset_span ⟨a, b, h, rfl⟩

/-- Every `dividedPowerWeylOp R a b` belongs to `bernsteinFiltration R (a + b)`. -/
theorem dividedPowerWeylOp_mem_bernsteinFiltration (a b : ℕ) :
    dividedPowerWeylOp R a b ∈ bernsteinFiltration R (a + b) :=
  mem_bernsteinFiltration_of_add_le le_rfl

/-- Monotonicity of `PaperLib.Polynomial.bernsteinFiltration`: `m ≤ n → B_m(R) ≤ B_n(R)`. -/
@[gcongr, mono]
theorem bernsteinFiltration_mono {m n : ℕ} (h : m ≤ n) :
    bernsteinFiltration R m ≤ bernsteinFiltration R n :=
  Submodule.span_mono fun _ ⟨a, b, hab, hP⟩ ↦ ⟨a, b, hab.trans h, hP⟩

/-- `PaperLib.Polynomial.bernsteinFiltration R` is monotone in `n : ℕ`. -/
theorem monotone_bernsteinFiltration : Monotone (bernsteinFiltration R) :=
  fun _ _ h ↦ bernsteinFiltration_mono h

end DividedPowerWeylOperators

section ProductFormulaAndBasis

variable {R : Type*} [CommRing R]

/-- Action of `Polynomial.hasseDeriv k` on `X ^ m` in `R[X]`. -/
theorem hasseDeriv_X_pow_eq_nsmul (k m : ℕ) :
    hasseDeriv k (X ^ m : R[X]) = m.choose k • X ^ (m - k) := by
  have hm : (X ^ m : R[X]) = monomial m 1 := by simp [← C_mul_X_pow_eq_monomial]
  rw [hm, hasseDeriv_monomial, mul_one, ← C_mul_X_pow_eq_monomial, C_eq_natCast, nsmul_eq_mul]

/-- Action of `dividedPowerWeylOp R a b` on a monomial `monomial m r` (valid for all `m, b : ℕ`,
vanishing automatically when `m < b` via `m.choose b = 0`). -/
theorem dividedPowerWeylOp_monomial (a b m : ℕ) (r : R) :
    dividedPowerWeylOp R a b (monomial m r) = (m.choose b : R) • monomial (m - b + a) r := by
  rw [dividedPowerWeylOp_apply, hasseDeriv_monomial, smul_monomial, ← C_mul_X_pow_eq_monomial,
    ← C_mul_X_pow_eq_monomial, smul_eq_mul, map_mul, pow_add]
  ring

/-- When `m < b`, `dividedPowerWeylOp R a b (monomial m r) = 0`. -/
theorem dividedPowerWeylOp_monomial_of_lt (a : ℕ) {b m : ℕ} (h : m < b) (r : R) :
    dividedPowerWeylOp R a b (monomial m r) = 0 := by
  rw [dividedPowerWeylOp_monomial, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_smul]

/-- Action of `dividedPowerWeylOp R a b` on `X ^ m`. -/
theorem dividedPowerWeylOp_X_pow (a b m : ℕ) :
    dividedPowerWeylOp R a b (X ^ m) = (m.choose b : R) • X ^ (m - b + a) := by
  have hm : ∀ d : ℕ, (X ^ d : R[X]) = monomial d 1 := fun d ↦ by
    simp [← C_mul_X_pow_eq_monomial]
  rw [hm m, dividedPowerWeylOp_monomial, hm (m - b + a)]

/-- **Vandermonde–Leibniz Operator Product Formula**: composition of divided-power Weyl operators
expands as an explicit `R`-linear combination of `dividedPowerWeylOp R (a + c - k) (b + d - k)`
for `0 ≤ k ≤ min b c`. -/
theorem dividedPowerWeylOp_mul (a b c d : ℕ) :
    dividedPowerWeylOp R a b * dividedPowerWeylOp R c d =
      ∑ k ∈ Finset.range (min b c + 1),
        ((c.choose k * (b + d - k).choose d : ℕ) : R) •
          dividedPowerWeylOp R (a + c - k) (b + d - k) := by
  refine LinearMap.ext fun f ↦ ?_
  -- Step 1: Apply the Leibniz rule for `hasseDeriv b` to `X ^ c * hasseDeriv d f`.
  rw [mul_apply_eq_comp, dividedPowerWeylOp_apply, dividedPowerWeylOp_apply, hasseDeriv_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, LinearMap.sum_apply]
  have hsub : Finset.range (min b c + 1) ⊆ Finset.range (b + 1) :=
    Finset.range_mono (Nat.add_le_add_right (min_le_left b c) 1)
  -- Step 2: Truncate to `k ≤ min b c` and collapse composed Hasse derivatives.
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hk
    obtain ⟨hkb, hkc⟩ := hk
    have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := R) (b - k) d) f
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
    have hbd : b - k + d = b + d - k := (Nat.sub_add_comm hkb).symm
    have hchoose : (b - k + d).choose (b - k) = (b + d - k).choose d := by
      rw [Nat.choose_symm_add, hbd]
    have hac : a + (c - k) = a + c - k := (Nat.add_sub_assoc hkc a).symm
    rw [LinearMap.smul_apply, dividedPowerWeylOp_apply, hasseDeriv_X_pow_eq_nsmul, hcomp, hchoose,
      hbd, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, ← hac, pow_add]
    push_cast
    ring
  · intro k hkb hk
    have hkc : c < k := by
      rw [Finset.mem_range, Nat.lt_succ_iff] at hkb hk
      omega
    rw [hasseDeriv_X_pow_eq_nsmul, Nat.choose_eq_zero_of_lt hkc, zero_smul, zero_mul, mul_zero]

/-- Multiplicative closure of the `R`-linear span of all `dividedPowerWeylOp R a b`. -/
theorem mul_mem_span_dividedPowerWeylOp {P Q : Module.End R R[X]}
    (hP : P ∈ Submodule.span R (Set.range fun p : ℕ × ℕ ↦ dividedPowerWeylOp R p.1 p.2))
    (hQ : Q ∈ Submodule.span R (Set.range fun p : ℕ × ℕ ↦ dividedPowerWeylOp R p.1 p.2)) :
    P * Q ∈ Submodule.span R (Set.range fun p : ℕ × ℕ ↦ dividedPowerWeylOp R p.1 p.2) := by
  let S := Submodule.span R (Set.range fun p : ℕ × ℕ ↦ dividedPowerWeylOp R p.1 p.2)
  refine Submodule.span_induction (p := fun P' _ ↦ P' * Q ∈ S) ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    refine Submodule.span_induction
      (p := fun Q' _ ↦ dividedPowerWeylOp R a b * Q' ∈ S) ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨⟨c, d⟩, rfl⟩
      rw [dividedPowerWeylOp_mul]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(a + c - k, b + d - k), rfl⟩)
    · simp
    · intro Q₁ Q₂ _ _ h₁ h₂
      rw [mul_add]
      exact S.add_mem h₁ h₂
    · intro r Q' _ hQ'
      rw [Algebra.mul_smul_comm]
      exact S.smul_mem r hQ'
  · simp
  · intro P₁ P₂ _ _ h₁ h₂
    rw [add_mul]
    exact S.add_mem h₁ h₂
  · intro r P' _ hP'
    rw [Algebra.smul_mul_assoc]
    exact S.smul_mem r hP'

variable (R) in
/-- The **divided-power Weyl operator algebra** $\mathcal{D}(R[X]) \subseteq \mathrm{End}_R(R[X])$,
constructed as the `R`-linear span of all `dividedPowerWeylOp R a b` equipped with its induced
`R`-subalgebra structure. -/
@[expose]
noncomputable def dividedPowerWeylSubalgebra : Subalgebra R (Module.End R R[X]) :=
  (Submodule.span R (Set.range fun p : ℕ × ℕ ↦ dividedPowerWeylOp R p.1 p.2)).toSubalgebra
    (by rw [← dividedPowerWeylOp_zero_zero]; exact Submodule.subset_span ⟨(0, 0), rfl⟩)
    fun _ _ ↦ mul_mem_span_dividedPowerWeylOp

/-- Definitional formula for `PaperLib.Polynomial.dividedPowerWeylSubalgebra`. -/
theorem dividedPowerWeylSubalgebra_def :
    dividedPowerWeylSubalgebra R =
      (Submodule.span R (Set.range fun p : ℕ × ℕ ↦ dividedPowerWeylOp R p.1 p.2)).toSubalgebra
        (dividedPowerWeylSubalgebra R).one_mem'
        fun _ _ ↦ mul_mem_span_dividedPowerWeylOp := rfl

/-- The underlying `R`-submodule of `dividedPowerWeylSubalgebra R` is the span of all
`dividedPowerWeylOp R p.1 p.2`. -/
@[simp]
theorem toSubmodule_dividedPowerWeylSubalgebra :
    Subalgebra.toSubmodule (dividedPowerWeylSubalgebra R) =
      Submodule.span R (Set.range fun p : ℕ × ℕ ↦ dividedPowerWeylOp R p.1 p.2) :=
  Submodule.toSubalgebra_toSubmodule _ _ _

/-- Every `dividedPowerWeylOp R a b` belongs to `dividedPowerWeylSubalgebra R`. -/
theorem dividedPowerWeylOp_mem_dividedPowerWeylSubalgebra (a b : ℕ) :
    dividedPowerWeylOp R a b ∈ dividedPowerWeylSubalgebra R :=
  Submodule.subset_span ⟨(a, b), rfl⟩

variable (R) in
/-- Underlying `Subring (Module.End R R[X])` of `dividedPowerWeylSubalgebra R`. -/
@[expose]
noncomputable def dividedPowerWeylSubring : Subring (Module.End R R[X]) :=
  (dividedPowerWeylSubalgebra R).toSubring

/-- Definitional formula for `PaperLib.Polynomial.dividedPowerWeylSubring`. -/
theorem dividedPowerWeylSubring_def :
    dividedPowerWeylSubring R = (dividedPowerWeylSubalgebra R).toSubring := rfl

/-- Membership characterization of `PaperLib.Polynomial.dividedPowerWeylSubring`. -/
@[simp, grind =]
theorem mem_dividedPowerWeylSubring_iff {P : Module.End R R[X]} :
    P ∈ dividedPowerWeylSubring R ↔ P ∈ dividedPowerWeylSubalgebra R := Iff.rfl

/-- Characteristic-free `R`-linear independence of the family
`fun p : ℕ × ℕ ↦ dividedPowerWeylOp R p.1 p.2` in `Module.End R R[X]`. -/
theorem linearIndependent_dividedPowerWeylOp :
    LinearIndependent R (fun p : ℕ × ℕ ↦ dividedPowerWeylOp R p.1 p.2) := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  by_contra hl0
  -- Step 1: Pick `(a₀, b₀)` in `l.support` minimizing the derivative order `b₀`.
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl0
  let B : Finset ℕ := l.support.image Prod.snd
  let b₀ : ℕ := B.min' (hsupp.image Prod.snd)
  obtain ⟨⟨a₀, b₁⟩, hp₀, hb₁⟩ := Finset.mem_image.mp (Finset.min'_mem B (hsupp.image Prod.snd))
  dsimp only at hb₁
  subst hb₁
  -- Step 2: Evaluate the combination on `X ^ b₀` and extract the `X ^ a₀` coefficient.
  have heval : (Finsupp.linearCombination R
      (fun p : ℕ × ℕ ↦ dividedPowerWeylOp R p.1 p.2) l (X ^ b₀)).coeff a₀ = 0 := by
    simp [hl]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, finsetSum_coeff] at heval
  have hsingle : ∑ p ∈ l.support,
      ((l p • dividedPowerWeylOp R p.1 p.2) (X ^ b₀)).coeff a₀ = l (a₀, b₀) := by
    rw [Finset.sum_eq_single (a₀, b₀)]
    · rw [LinearMap.smul_apply, dividedPowerWeylOp_X_pow, Nat.choose_self, Nat.sub_self, zero_add,
        Nat.cast_one, one_smul, AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow]
      simp
    · intro p hp hne
      rw [LinearMap.smul_apply]
      have hbp : b₀ ≤ p.2 := Finset.min'_le B p.2 (Finset.mem_image_of_mem Prod.snd hp)
      rcases lt_or_eq_of_le hbp with hlt | heq
      · rw [dividedPowerWeylOp_X_pow, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul,
          smul_zero, coeff_zero]
      · have hpa : a₀ ≠ p.1 := fun ha ↦ hne (Prod.ext ha.symm heq.symm)
        rw [← heq, dividedPowerWeylOp_X_pow, Nat.choose_self, Nat.sub_self, zero_add,
          Nat.cast_one, one_smul, AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow,
          ite_eq_right hpa, smul_zero]
    · intro hnot
      exact False.elim (hnot hp₀)
  exact (Finsupp.mem_support_iff.mp hp₀) (hsingle.symm.trans heval)

/-- Over `[Nontrivial R]`, `(a, b) ↦ dividedPowerWeylOp R a b` is injective. -/
theorem dividedPowerWeylOp_injective [Nontrivial R] :
    Function.Injective (fun p : ℕ × ℕ ↦ dividedPowerWeylOp R p.1 p.2) :=
  linearIndependent_dividedPowerWeylOp.injective

variable (R) in
/-- Global `R`-basis of `dividedPowerWeylSubalgebra R` indexed by `ℕ × ℕ`. -/
noncomputable def dividedPowerWeylSubalgebraBasis :
    Module.Basis (ℕ × ℕ) R (dividedPowerWeylSubalgebra R) :=
  let v : ℕ × ℕ → dividedPowerWeylSubalgebra R := fun p ↦
    ⟨dividedPowerWeylOp R p.1 p.2, dividedPowerWeylOp_mem_dividedPowerWeylSubalgebra p.1 p.2⟩
  Module.Basis.mk (v := v)
    (by
      have hcomp : (Subalgebra.toSubmodule (dividedPowerWeylSubalgebra R)).subtype ∘ v =
          fun p : ℕ × ℕ ↦ dividedPowerWeylOp R p.1 p.2 := rfl
      exact LinearIndependent.of_comp
        (Subalgebra.toSubmodule (dividedPowerWeylSubalgebra R)).subtype
        (hcomp ▸ linearIndependent_dividedPowerWeylOp (R := R)))
    (fun ⟨P, hP⟩ _ ↦ by
      have hP' : P ∈ Submodule.span R (Set.range fun p : ℕ × ℕ ↦ dividedPowerWeylOp R p.1 p.2) := by
        rw [← toSubmodule_dividedPowerWeylSubalgebra]
        exact hP
      refine Submodule.span_induction
        (p := fun Q hQ ↦ (⟨Q, hQ⟩ :
          dividedPowerWeylSubalgebra R) ∈ Submodule.span R (Set.range v)) ?_ ?_ ?_ ?_ hP'
      · rintro _ ⟨p, rfl⟩
        exact Submodule.subset_span ⟨p, rfl⟩
      · exact Submodule.zero_mem _
      · intro _ _ _ _ ih₁ ih₂
        exact Submodule.add_mem _ ih₁ ih₂
      · intro r _ _ ih
        exact Submodule.smul_mem _ r ih)

/-- Basis vector evaluation for `PaperLib.Polynomial.dividedPowerWeylSubalgebraBasis`. -/
@[simp, grind =]
theorem coe_dividedPowerWeylSubalgebraBasis_apply (p : ℕ × ℕ) :
    ((dividedPowerWeylSubalgebraBasis R p : dividedPowerWeylSubalgebra R) : Module.End R R[X]) =
      dividedPowerWeylOp R p.1 p.2 := by
  simp [dividedPowerWeylSubalgebraBasis]

/-- Explicit `Finset (ℕ × ℕ)` of exponent pairs `(a, b)` of Bernstein weight `a + b ≤ n`. -/
@[expose]
def bernsteinIndexFinset (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1)).biUnion Finset.antidiagonal

/-- Definitional formula for `PaperLib.Polynomial.bernsteinIndexFinset`. -/
theorem bernsteinIndexFinset_def (n : ℕ) :
    bernsteinIndexFinset n = (Finset.range (n + 1)).biUnion Finset.antidiagonal := rfl

/-- Membership characterization of `PaperLib.Polynomial.bernsteinIndexFinset`. -/
@[simp, grind =]
theorem mem_bernsteinIndexFinset {n : ℕ} {p : ℕ × ℕ} :
    p ∈ bernsteinIndexFinset n ↔ p.1 + p.2 ≤ n := by
  simp only [bernsteinIndexFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal,
    Nat.lt_succ_iff]
  exact ⟨fun ⟨k, hk, hp⟩ ↦ hp.trans_le hk, fun h ↦ ⟨p.1 + p.2, h, rfl⟩⟩

/-- Canonical scoped `Fintype` instance on `{p : ℕ × ℕ // p.1 + p.2 ≤ n}` (activated by
`open PaperLib`). -/
@[expose, instance_reducible]
def instFintypeBernsteinIndex (n : ℕ) : Fintype {p : ℕ × ℕ // p.1 + p.2 ≤ n} :=
  Fintype.ofEquiv {p : ℕ × ℕ // p ∈ bernsteinIndexFinset n}
    (Equiv.subtypeEquivRight fun _ ↦ mem_bernsteinIndexFinset)

scoped[PaperLib] attribute [instance] PaperLib.Polynomial.instFintypeBernsteinIndex

section ScopedFintype

open scoped PaperLib

/-- Cardinality of `{p : ℕ × ℕ // p.1 + p.2 ≤ n}` equals `(n + 2).choose 2`. -/
theorem card_bernsteinIndex (n : ℕ) :
    Fintype.card {p : ℕ × ℕ // p.1 + p.2 ≤ n} = (n + 2).choose 2 := by
  rw [← Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_bernsteinIndexFinset),
    Fintype.card_coe, bernsteinIndexFinset, Finset.card_biUnion]
  · simp only [Finset.Nat.card_antidiagonal]
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      calc (k + 2).choose 2 + (k + 1 + 1)
          = (k + 2).choose 1 + (k + 2).choose 2 := by rw [Nat.choose_one_right, add_comm]
        _ = (k + 1 + 2).choose 2 := by
            rw [show k + 1 + 2 = k + 2 + 1 by omega]
            exact (Nat.choose_succ_succ (k + 2) 1).symm
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun p hi hj ↦
      hij ((Finset.mem_antidiagonal.mp hi).symm.trans (Finset.mem_antidiagonal.mp hj))

scoped[PaperLib] attribute [simp] PaperLib.Polynomial.card_bernsteinIndex

/-- Triangular-number form of the cardinality of `{p : ℕ × ℕ // p.1 + p.2 ≤ n}`. -/
theorem card_bernsteinIndex_eq_mul_div (n : ℕ) :
    Fintype.card {p : ℕ × ℕ // p.1 + p.2 ≤ n} = (n + 1) * (n + 2) / 2 := by
  rw [card_bernsteinIndex, Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega, mul_comm]

variable (R) in
/-- Explicit `R`-basis of `bernsteinFiltration R n` indexed by `{p : ℕ × ℕ // p.1 + p.2 ≤ n}`. -/
noncomputable def bernsteinFiltrationBasis (n : ℕ) :
    Module.Basis {p : ℕ × ℕ // p.1 + p.2 ≤ n} R (bernsteinFiltration R n) :=
  let v : {p : ℕ × ℕ // p.1 + p.2 ≤ n} → bernsteinFiltration R n := fun p ↦
    ⟨dividedPowerWeylOp R p.1.1 p.1.2, mem_bernsteinFiltration_of_add_le p.2⟩
  Module.Basis.mk (v := v)
    (by
      have hcomp : (bernsteinFiltration R n).subtype ∘ v =
          (fun p : ℕ × ℕ ↦ dividedPowerWeylOp R p.1 p.2) ∘
            (Subtype.val : {p : ℕ × ℕ // p.1 + p.2 ≤ n} → ℕ × ℕ) := rfl
      have hli := (linearIndependent_dividedPowerWeylOp (R := R)).comp
        (Subtype.val : {p : ℕ × ℕ // p.1 + p.2 ≤ n} → ℕ × ℕ) Subtype.val_injective
      exact LinearIndependent.of_comp (bernsteinFiltration R n).subtype (hcomp.symm ▸ hli))
    (fun ⟨P, hP⟩ _ ↦ by
      refine Submodule.span_induction
        (p := fun Q hQ ↦ (⟨Q, hQ⟩ : bernsteinFiltration R n) ∈ Submodule.span R (Set.range v))
        ?_ ?_ ?_ ?_ hP
      · rintro _ ⟨a, b, hab, rfl⟩
        exact Submodule.subset_span ⟨⟨(a, b), hab⟩, rfl⟩
      · exact Submodule.zero_mem _
      · intro _ _ _ _ ih₁ ih₂
        exact Submodule.add_mem _ ih₁ ih₂
      · intro r _ _ ih
        exact Submodule.smul_mem _ r ih)

/-- Basis vector evaluation for `PaperLib.Polynomial.bernsteinFiltrationBasis`. -/
@[simp, grind =]
theorem coe_bernsteinFiltrationBasis_apply (n : ℕ)
    (p : {p : ℕ × ℕ // p.1 + p.2 ≤ n}) :
    ((bernsteinFiltrationBasis R n p : bernsteinFiltration R n) : Module.End R R[X]) =
      dividedPowerWeylOp R p.1.1 p.1.2 := by
  simp [bernsteinFiltrationBasis]

/-- Over a nontrivial commutative ring `R`, `bernsteinFiltration R n` has `R`-finrank
`(n + 2).choose 2`. -/
@[simp]
theorem finrank_bernsteinFiltration [Nontrivial R] (n : ℕ) :
    Module.finrank R (bernsteinFiltration R n) = (n + 2).choose 2 := by
  rw [Module.finrank_eq_card_basis (bernsteinFiltrationBasis R n), card_bernsteinIndex]

end ScopedFintype

end ProductFormulaAndBasis

section PrincipalSymbolAndWeylIdentification

variable {R : Type*} [CommRing R]

/-- The identity operator `1` belongs to `bernsteinFiltration R 0`. -/
theorem one_mem_bernsteinFiltration_zero :
    (1 : Module.End R R[X]) ∈ bernsteinFiltration R 0 := by
  rw [← dividedPowerWeylOp_zero_zero]
  exact mem_bernsteinFiltration_of_add_le le_rfl

/-- Level `0` of the Bernstein filtration is the scalar identity submodule `1`. -/
@[simp]
theorem bernsteinFiltration_zero : bernsteinFiltration R 0 = 1 := by
  refine le_antisymm ?_ (Submodule.one_le.mpr one_mem_bernsteinFiltration_zero)
  rw [bernsteinFiltration_def, Submodule.span_le]
  rintro P ⟨a, b, hab, rfl⟩
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
  rw [dividedPowerWeylOp_zero_zero]
  exact Submodule.one_le.mp le_rfl

/-- Submultiplicativity of the Bernstein filtration:
`bernsteinFiltration R p * bernsteinFiltration R q ≤ bernsteinFiltration R (p + q)`. -/
theorem bernsteinFiltration_mul_le (p q : ℕ) :
    bernsteinFiltration R p * bernsteinFiltration R q ≤ bernsteinFiltration R (p + q) := by
  rw [Submodule.mul_le]
  intro P hP Q hQ
  refine Submodule.span_induction
    (p := fun P' _ ↦ P' * Q ∈ bernsteinFiltration R (p + q)) ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨a, b, hab, rfl⟩
    refine Submodule.span_induction
      (p := fun Q' _ ↦ dividedPowerWeylOp R a b * Q' ∈ bernsteinFiltration R (p + q))
      ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨c, d, hcd, rfl⟩
      rw [dividedPowerWeylOp_mul]
      refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hk
      exact mem_bernsteinFiltration_of_add_le (by omega)
    · simp
    · intro Q₁ Q₂ _ _ h₁ h₂
      rw [mul_add]
      exact Submodule.add_mem _ h₁ h₂
    · intro r Q' _ hQ'
      rw [Algebra.mul_smul_comm]
      exact Submodule.smul_mem _ r hQ'
  · simp
  · intro P₁ P₂ _ _ h₁ h₂
    rw [add_mul]
    exact Submodule.add_mem _ h₁ h₂
  · intro r P' _ hP'
    rw [Algebra.smul_mul_assoc]
    exact Submodule.smul_mem _ r hP'

/-- If `P ∈ bernsteinFiltration R p` and `Q ∈ bernsteinFiltration R q`, then
`P * Q ∈ bernsteinFiltration R (p + q)`. -/
theorem mul_mem_bernsteinFiltration {p q : ℕ} {P Q : Module.End R R[X]}
    (hP : P ∈ bernsteinFiltration R p) (hQ : Q ∈ bernsteinFiltration R q) :
    P * Q ∈ bernsteinFiltration R (p + q) :=
  bernsteinFiltration_mul_le p q (Submodule.mul_mem_mul hP hQ)

/-- The Bernstein filtration exhausts `dividedPowerWeylSubalgebra R`. -/
@[simp]
theorem iSup_bernsteinFiltration_eq :
    (⨆ n : ℕ, bernsteinFiltration R n) = Subalgebra.toSubmodule (dividedPowerWeylSubalgebra R) := by
  rw [toSubmodule_dividedPowerWeylSubalgebra]
  refine le_antisymm (iSup_le fun n ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [bernsteinFiltration_def, Submodule.span_le]
    rintro _ ⟨a, b, _, rfl⟩
    exact Submodule.subset_span ⟨(a, b), rfl⟩
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem (a + b) (dividedPowerWeylOp_mem_bernsteinFiltration a b)

/-- Membership in `dividedPowerWeylSubalgebra R` is equivalent to membership in some filtration
level `bernsteinFiltration R n`. -/
theorem mem_dividedPowerWeylSubalgebra_iff {P : Module.End R R[X]} :
    P ∈ dividedPowerWeylSubalgebra R ↔ ∃ n : ℕ, P ∈ bernsteinFiltration R n := by
  rw [← Subalgebra.mem_toSubmodule, ← iSup_bernsteinFiltration_eq,
    Submodule.mem_iSup_of_directed _ monotone_bernsteinFiltration.directed_le]

/-- Junk-free `WithBot ℕ` degree bound: every `P ∈ bernsteinFiltration R n` satisfies
`(P f).degree ≤ f.degree + n` for all `f : R[X]` (including `f = 0`). -/
theorem degree_apply_le_of_mem_bernsteinFiltration {n : ℕ} {P : Module.End R R[X]}
    (hP : P ∈ bernsteinFiltration R n) (f : R[X]) :
    (P f).degree ≤ f.degree + n := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · refine Submodule.span_induction
      (p := fun Q _ ↦ (Q f).degree ≤ f.degree + n) ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨a, b, hab, rfl⟩
      rw [dividedPowerWeylOp_apply, degree_eq_natDegree hf]
      have hhd : (hasseDeriv b f).degree ≤ (f.natDegree : WithBot ℕ) :=
        degree_le_natDegree.trans
          (Nat.cast_le.mpr ((natDegree_hasseDeriv_le f b).trans (Nat.sub_le _ _)))
      calc (X ^ a * hasseDeriv b f).degree
          ≤ (X ^ a).degree + (hasseDeriv b f).degree := degree_mul_le _ _
        _ ≤ (a : WithBot ℕ) + (f.natDegree : WithBot ℕ) := add_le_add (degree_X_pow_le a) hhd
        _ ≤ (f.natDegree : WithBot ℕ) + (n : WithBot ℕ) := by
            rw [add_comm]
            exact add_le_add_right (Nat.cast_le.mpr (by omega)) _
    · simp
    · intro Q₁ Q₂ _ _ h₁ h₂
      rw [LinearMap.add_apply]
      exact (degree_add_le _ _).trans (max_le h₁ h₂)
    · intro r Q _ hQ
      rw [LinearMap.smul_apply]
      exact (degree_smul_le r (Q f)).trans hQ

/-- Over `[Nontrivial R]`, `LinearMap.mulLeft R (X ^ (n + 1)) ∉ bernsteinFiltration R n`. -/
theorem not_mulLeft_X_pow_succ_mem_bernsteinFiltration [Nontrivial R] (n : ℕ) :
    LinearMap.mulLeft R (X ^ (n + 1)) ∉ bernsteinFiltration R n := by
  intro hmem
  have hdeg := degree_apply_le_of_mem_bernsteinFiltration hmem (1 : R[X])
  rw [LinearMap.mulLeft_apply, mul_one, degree_X_pow, degree_one, zero_add] at hdeg
  have hle : n + 1 ≤ n := WithBot.coe_le_coe.mp hdeg
  omega

/-- Over `[Nontrivial R]`, `PaperLib.Polynomial.bernsteinFiltration R` is strictly monotone. -/
theorem bernsteinFiltration_strictMono [Nontrivial R] : StrictMono (bernsteinFiltration R) :=
  strictMono_nat_of_lt_succ fun n ↦ lt_of_le_not_ge (bernsteinFiltration_mono (Nat.le_succ n))
    fun hle ↦ not_mulLeft_X_pow_succ_mem_bernsteinFiltration n (hle (by
      rw [← dividedPowerWeylOp_zero_right]
      exact mem_bernsteinFiltration_of_add_le (by omega)))

/-- Factorial recovery for `dividedPowerWeylOp`: `b! • (X^a ∂^{(b)}) = μ_{X^a} * ∂^b`. -/
theorem factorial_nsmul_dividedPowerWeylOp (a b : ℕ) :
    b.factorial • dividedPowerWeylOp R a b =
      LinearMap.mulLeft R (X ^ a) * (derivative : Module.End R R[X]) ^ b := by
  refine LinearMap.ext fun f ↦ ?_
  have hfac := congr_fun (factorial_smul_hasseDeriv (R := R) b) f
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, pow_apply_eq_iterate,
    dividedPowerWeylOp_apply, LinearMap.mulLeft_apply, ← hfac, Algebra.mul_smul_comm]

private lemma dividedPowerWeylOp_mul_split (a b c d : ℕ) :
    dividedPowerWeylOp R a b * dividedPowerWeylOp R c d =
      ((b + d).choose b : R) • dividedPowerWeylOp R (a + c) (b + d) +
        ∑ k ∈ Finset.range (min b c),
          ((c.choose (k + 1) * (b + d - (k + 1)).choose d : ℕ) : R) •
            dividedPowerWeylOp R (a + c - (k + 1)) (b + d - (k + 1)) := by
  rw [dividedPowerWeylOp_mul, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, add_comm]
  rw [Nat.choose_symm_add]

private lemma dividedPowerWeylOp_mul_tail_mem (a b c d n : ℕ) (h : a + b + (c + d) - 2 ≤ n) :
    ∑ k ∈ Finset.range (min b c),
      ((c.choose (k + 1) * (b + d - (k + 1)).choose d : ℕ) : R) •
        dividedPowerWeylOp R (a + c - (k + 1)) (b + d - (k + 1)) ∈ bernsteinFiltration R n := by
  refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
  rw [Finset.mem_range, lt_min_iff] at hk
  exact mem_bernsteinFiltration_of_add_le (by omega)

/-- Commutator weight drop on generators: `⁅E_{a,b}, E_{c,d}⁆ ∈ B_{a + b + c + d - 2}(R)`. -/
theorem lie_dividedPowerWeylOp_mem_bernsteinFiltration (a b c d : ℕ) :
    ⁅dividedPowerWeylOp R a b, dividedPowerWeylOp R c d⁆ ∈
      bernsteinFiltration R (a + b + (c + d) - 2) := by
  rw [Ring.lie_def, dividedPowerWeylOp_mul_split a b c d, dividedPowerWeylOp_mul_split c d a b]
  have hlead : ((d + b).choose d : R) • dividedPowerWeylOp R (c + a) (d + b) =
      ((b + d).choose b : R) • dividedPowerWeylOp R (a + c) (b + d) := by
    rw [add_comm c a, add_comm d b, Nat.choose_symm_add]
  rw [hlead, add_sub_add_left_eq_sub]
  exact Submodule.sub_mem _
    (dividedPowerWeylOp_mul_tail_mem a b c d _ le_rfl)
    (dividedPowerWeylOp_mul_tail_mem c d a b _ (by omega))

/-- **Principal-Symbol Commutativity (Bernstein Weight Drop by 2)**: for any
`P ∈ bernsteinFiltration R p` and `Q ∈ bernsteinFiltration R q`, the commutator `⁅P, Q⁆` lies in
`bernsteinFiltration R (p + q - 2)`. -/
theorem lie_mem_bernsteinFiltration_sub_two {p q : ℕ} {P Q : Module.End R R[X]}
    (hP : P ∈ bernsteinFiltration R p) (hQ : Q ∈ bernsteinFiltration R q) :
    ⁅P, Q⁆ ∈ bernsteinFiltration R (p + q - 2) := by
  -- Reduce by `R`-bilinearity to pairs of generator operators `dividedPowerWeylOp`.
  refine Submodule.span_induction
    (p := fun P' _ ↦ ⁅P', Q⁆ ∈ bernsteinFiltration R (p + q - 2)) ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨a, b, hab, rfl⟩
    refine Submodule.span_induction
      (p := fun Q' _ ↦ ⁅dividedPowerWeylOp R a b, Q'⁆ ∈ bernsteinFiltration R (p + q - 2))
      ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨c, d, hcd, rfl⟩
      exact bernsteinFiltration_mono (by omega)
        (lie_dividedPowerWeylOp_mem_bernsteinFiltration a b c d)
    · simp [Ring.lie_def]
    · intro Q₁ Q₂ _ _ h₁ h₂
      have heq : ⁅dividedPowerWeylOp R a b, Q₁ + Q₂⁆ =
          ⁅dividedPowerWeylOp R a b, Q₁⁆ + ⁅dividedPowerWeylOp R a b, Q₂⁆ := by
        simp only [Ring.lie_def, mul_add, add_mul]
        abel
      rw [heq]
      exact Submodule.add_mem _ h₁ h₂
    · intro r Q' _ hQ'
      have heq : ⁅dividedPowerWeylOp R a b, r • Q'⁆ = r • ⁅dividedPowerWeylOp R a b, Q'⁆ := by
        simp only [Ring.lie_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
      rw [heq]
      exact Submodule.smul_mem _ r hQ'
  · simp [Ring.lie_def]
  · intro P₁ P₂ _ _ h₁ h₂
    have heq : ⁅P₁ + P₂, Q⁆ = ⁅P₁, Q⁆ + ⁅P₂, Q⁆ := by
      simp only [Ring.lie_def, add_mul, mul_add]
      abel
    rw [heq]
    exact Submodule.add_mem _ h₁ h₂
  · intro r P' _ hP'
    have heq : ⁅r • P', Q⁆ = r • ⁅P', Q⁆ := by
      simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
    rw [heq]
    exact Submodule.smul_mem _ r hP'

/-- Commutativity of the associated graded algebra: `P ∈ bernsteinFiltration R p` and
`Q ∈ bernsteinFiltration R q` imply `⁅P, Q⁆ ∈ bernsteinFiltration R (p + q - 1)`. -/
theorem lie_mem_bernsteinFiltration_sub_one {p q : ℕ} {P Q : Module.End R R[X]}
    (hP : P ∈ bernsteinFiltration R p) (hQ : Q ∈ bernsteinFiltration R q) :
    ⁅P, Q⁆ ∈ bernsteinFiltration R (p + q - 1) :=
  bernsteinFiltration_mono (by omega) (lie_mem_bernsteinFiltration_sub_two hP hQ)

/-- Low-weight commutator vanishing: if `p = 0 ∨ q = 0 ∨ p + q ≤ 1`, then any
`P ∈ bernsteinFiltration R p` and `Q ∈ bernsteinFiltration R q` commute (`⁅P, Q⁆ = 0`). -/
theorem lie_eq_zero_of_add_le_one {p q : ℕ} (h : p = 0 ∨ q = 0 ∨ p + q ≤ 1)
    {P Q : Module.End R R[X]} (hP : P ∈ bernsteinFiltration R p)
    (hQ : Q ∈ bernsteinFiltration R q) : ⁅P, Q⁆ = 0 := by
  have hpq : p = 0 ∨ q = 0 := by omega
  rcases hpq with rfl | rfl
  · rw [bernsteinFiltration_zero, Submodule.mem_one] at hP
    obtain ⟨r, rfl⟩ := hP
    rw [Ring.lie_def, ← Algebra.commutes r Q, sub_self]
  · rw [bernsteinFiltration_zero, Submodule.mem_one] at hQ
    obtain ⟨r, rfl⟩ := hQ
    rw [Ring.lie_def, Algebra.commutes r P, sub_self]

/-- Canonical Weyl commutator `⁅derivative, LinearMap.mulLeft R X⁆ = 1` in `Module.End R R[X]`.
Marked `@[simp]` under `scoped[PaperLib]`. -/
theorem lie_derivative_mulLeft_X :
    ⁅(derivative : Module.End R R[X]), LinearMap.mulLeft R (X : R[X])⁆ = 1 := by
  refine LinearMap.ext fun f ↦ ?_
  simp [Ring.lie_def, derivative_mul, add_sub_cancel_right]

scoped[PaperLib] attribute [simp] PaperLib.Polynomial.lie_derivative_mulLeft_X

section RationalWeylAlgebra

variable [Algebra ℚ R]

/-- Over a `ℚ`-algebra `R`, `dividedPowerWeylOp R a b = (b!)⁻¹ • (μ_{X^a} * ∂^b)`. -/
theorem dividedPowerWeylOp_eq_inv_factorial_smul (a b : ℕ) :
    dividedPowerWeylOp R a b =
      algebraMap ℚ R ((b.factorial : ℚ)⁻¹) •
        (LinearMap.mulLeft R (X ^ a) * (derivative : Module.End R R[X]) ^ b) := by
  have hne : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hfac : LinearMap.mulLeft R (X ^ a) * (derivative : Module.End R R[X]) ^ b =
      algebraMap ℚ R (b.factorial : ℚ) • dividedPowerWeylOp R a b := by
    rw [← factorial_nsmul_dividedPowerWeylOp, ← Nat.cast_smul_eq_nsmul R, map_natCast]
  rw [hfac, ← smul_assoc, smul_eq_mul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul]

/-- **Characteristic-Zero Weyl Algebra Identification**: over any commutative `ℚ`-algebra `R`,
`dividedPowerWeylSubalgebra R` coincides with the `R`-subalgebra of `Module.End R R[X]` generated
by coordinate multiplication `LinearMap.mulLeft R X` and formal differentiation `derivative`. -/
theorem dividedPowerWeylSubalgebra_eq_adjoin :
    dividedPowerWeylSubalgebra R =
      Algebra.adjoin R {LinearMap.mulLeft R (X : R[X]), (derivative : Module.End R R[X])} := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · change Subalgebra.toSubmodule (dividedPowerWeylSubalgebra R) ≤
      Subalgebra.toSubmodule (Algebra.adjoin R
        {LinearMap.mulLeft R (X : R[X]), (derivative : Module.End R R[X])})
    rw [toSubmodule_dividedPowerWeylSubalgebra, Submodule.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule, dividedPowerWeylOp_eq_inv_factorial_smul]
    have hmulX : LinearMap.mulLeft R (X ^ a) = (LinearMap.mulLeft R (X : R[X])) ^ a :=
      map_pow (Algebra.lmul R R[X]) X a
    rw [hmulX]
    exact Subalgebra.smul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) a)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)) b)) _
  · rintro P (rfl | hp)
    · rw [SetLike.mem_coe, ← dividedPowerWeylOp_one_zero]
      exact dividedPowerWeylOp_mem_dividedPowerWeylSubalgebra 1 0
    · rw [Set.mem_singleton_iff.mp hp, SetLike.mem_coe, ← dividedPowerWeylOp_zero_one]
      exact dividedPowerWeylOp_mem_dividedPowerWeylSubalgebra 0 1

end RationalWeylAlgebra

/-- Over `ZMod 2`, `dividedPowerWeylSubalgebra (ZMod 2)` is strictly larger than
`Algebra.adjoin (ZMod 2) {LinearMap.mulLeft (ZMod 2) X, derivative}`, witnessing sharpness of the
characteristic-zero hypothesis in `dividedPowerWeylSubalgebra_eq_adjoin`. -/
theorem dividedPowerWeylSubalgebra_ne_adjoin_zmod_two :
    dividedPowerWeylSubalgebra (ZMod 2) ≠
      Algebra.adjoin (ZMod 2)
        {LinearMap.mulLeft (ZMod 2) (X : (ZMod 2)[X]),
          (derivative : Module.End (ZMod 2) (ZMod 2)[X])} := by
  intro heq
  -- Step 1: Build the subalgebra `S` preserving vanishing of degree-0 and degree-1 coefficients.
  let S : Subalgebra (ZMod 2) (Module.End (ZMod 2) (ZMod 2)[X]) :=
    { carrier := {P | ∀ f : (ZMod 2)[X],
        f.coeff 0 = 0 ∧ f.coeff 1 = 0 → (P f).coeff 0 = 0 ∧ (P f).coeff 1 = 0}
      mul_mem' := fun {A B} hA hB f hf ↦ hA (B f) (hB f hf)
      one_mem' := fun _ hf ↦ hf
      add_mem' := fun {A B} hA hB f hf ↦ by
        simp [(hA f hf).1, (hB f hf).1, (hA f hf).2, (hB f hf).2]
      zero_mem' := fun _ _ ↦ by simp
      algebraMap_mem' := fun r f hf ↦ by
        simp [Algebra.algebraMap_eq_smul_one, hf.1, hf.2] }
  -- Step 2: Show both `μ_X` and `∂` lie in `S` over `ZMod 2`, while `E_{0, 2}` maps `X^2` to `1`.
  have hadj : Algebra.adjoin (ZMod 2)
      {LinearMap.mulLeft (ZMod 2) (X : (ZMod 2)[X]),
        (derivative : Module.End (ZMod 2) (ZMod 2)[X])} ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro P (rfl | hp)
    · intro f hf
      simp [coeff_X_mul, hf.1]
    · rw [Set.mem_singleton_iff.mp hp]
      intro f hf
      refine ⟨by simp [coeff_derivative, hf.2], ?_⟩
      rw [coeff_derivative]
      have h2 : ((1 : ZMod 2) + 1) = 0 := by decide
      simp [h2]
  have hmem : dividedPowerWeylOp (ZMod 2) 0 2 ∈ S :=
    hadj (heq ▸ dividedPowerWeylOp_mem_dividedPowerWeylSubalgebra 0 2)
  have hX2 : ((X ^ 2 : (ZMod 2)[X]).coeff 0 = 0) ∧ ((X ^ 2 : (ZMod 2)[X]).coeff 1 = 0) := by
    simp [coeff_X_pow]
  have h0 := (hmem (X ^ 2) hX2).1
  rw [dividedPowerWeylOp_X_pow, Nat.choose_self, Nat.sub_self, add_zero, Nat.cast_one, one_smul,
    pow_zero, AddMonoidAlgebra.coeff_one_zero (M := ℕ)] at h0
  exact one_ne_zero h0

end PrincipalSymbolAndWeylIdentification

section SanityCheck

open scoped PaperLib

example :
    LinearMap.mulLeft ℤ (X : ℤ[X]) ∈ bernsteinFiltration ℤ 1 ∧
      Module.finrank ℤ (bernsteinFiltration ℤ 2) = 6 ∧
      ⁅(derivative : Module.End ℤ ℤ[X]), LinearMap.mulLeft ℤ (X : ℤ[X])⁆ = 1 :=
  ⟨dividedPowerWeylOp_one_zero (R := ℤ) ▸ mem_bernsteinFiltration_of_add_le (by omega),
    by rw [finrank_bernsteinFiltration]; decide,
    by simp⟩

end SanityCheck

end PaperLib.Polynomial

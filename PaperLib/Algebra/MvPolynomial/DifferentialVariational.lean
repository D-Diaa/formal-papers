/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.Algebra.Rat

/-!
# Differential Polynomials, Variational Derivatives, and Hydrodynamic Brackets

This module develops the formal variational calculus on the algebra of differential polynomials
`MvPolynomial (ι × ℕ) R`, where the indeterminate `X (α, p)` represents the `p`-th formal
derivative $u_\alpha^{(p)}$ of a field component indexed by `α : ι`.

1. **Jet derivation and differential gradings (`PaperLib.MvPolynomial.jetDeriv`,
   `PaperLib.MvPolynomial.diffDegree`, `PaperLib.MvPolynomial.conformalWeight`,
   `PaperLib.MvPolynomial.jetOrder`)**:
   - The total jet derivation `jetDeriv R ι` sending `X (α, p) ↦ X (α, p + 1)` via
     `MvPolynomial.mkDerivation`, its basic Leibniz/power/monomial rules, and its exact commutation
     relations with partial derivatives `pderiv (α, 0)` and `pderiv (α, p + 1)`.
   - Multi-index differential degree `diffDegree`, conformal weight `conformalWeight`, and
     polynomial jet order `jetOrder`, together with preservation of polynomial homogeneity
     (`jetDeriv_isHomogeneous`, `jetDeriv_homogeneousComponent`).
   - Characterization of the kernel of `jetDeriv` over commutative `ℚ`-algebras as the scalar
     subalgebra (`jetDeriv_eq_zero_iff`, `ker_jetDeriv_eq_range_C`).
   - Explicit integration-by-parts boundary formula and membership modulo `im(∂)`
     (`iter_jetDeriv_mul_sub_eq_jetDeriv`, `iter_jetDeriv_mul_sub_mem_range_jetDeriv`).
2. **Variational derivative and Euler homotopy exactness (`PaperLib.MvPolynomial.variationalDeriv`,
   `PaperLib.MvPolynomial.eulerScalingOp`)**:
   - The `R`-linear Euler–Lagrange variational derivative
     `δ_α f = ∑ᶠ p, (-∂)^p (∂f / ∂u_α^{(p)})`, agreeing with any finite truncation above
     `jetOrder f`, vanishing identically on total derivatives (`variationalDeriv_jetDeriv`), and
     shifting total degree down by one (`variationalDeriv_homogeneousComponent`).
   - The Euler scaling derivation `eulerScalingOp R ι` (`X p ↦ X p`), the Euler homotopy formula
     modulo `im(∂)` (`eulerScalingOp_sub_sum_variationalDeriv_mem_range_jetDeriv`), and exactness
     of the Euler–Lagrange complex over commutative `ℚ`-algebras
     (`forall_variationalDeriv_eq_zero_iff`).
3. **Local functionals and hydrodynamic brackets (`PaperLib.MvPolynomial.LocalFunctional`,
   `PaperLib.MvPolynomial.localFunctionalMk`, `PaperLib.MvPolynomial.variationalDerivLocal`,
   `PaperLib.MvPolynomial.hydrodynamicBracket`, `PaperLib.MvPolynomial.hydrodynamicDeriv`)**:
   - The `R`-module of local functionals `MvPolynomial (ι × ℕ) R ⧸ im(∂)`, the descended
     variational derivative `variationalDerivLocal`, the bilinear hydrodynamic bracket associated
     to a constant metric `η : ι → ι → R`, the associated evolutionary Hamiltonian derivation
     `hydrodynamicDeriv` satisfying `∫ (D_F g) = {∫ g, F}`, and skew-symmetry and vanishing on the
     diagonal for symmetric `η`.
4. **Non-vacuity and sharpness witnesses over `ℚ`**:
   - Positive witnesses exhibiting nonvanishing `jetDeriv`, `variationalDeriv`, `localFunctionalMk`,
     and `hydrodynamicBracket`, together with negative witnesses showing vanishing of
     `variationalDeriv` and `localFunctionalMk` on total derivatives.

## Main declarations

* `PaperLib.MvPolynomial.jetDeriv`, `PaperLib.MvPolynomial.jetDeriv_def`,
  `PaperLib.MvPolynomial.jetDeriv_X`, `PaperLib.MvPolynomial.jetDeriv_C`,
  `PaperLib.MvPolynomial.jetDeriv_mul`, `PaperLib.MvPolynomial.jetDeriv_pow`,
  `PaperLib.MvPolynomial.jetDeriv_monomial`: the total jet derivation on `MvPolynomial (ι × ℕ) R`.
* `PaperLib.MvPolynomial.pderiv_zero_jetDeriv`, `PaperLib.MvPolynomial.pderiv_succ_jetDeriv`:
  commutation identities between `pderiv` and `jetDeriv`.
* `PaperLib.MvPolynomial.diffDegree`, `PaperLib.MvPolynomial.diffDegree_def`,
  `PaperLib.MvPolynomial.diffDegree_zero`, `PaperLib.MvPolynomial.diffDegree_single`,
  `PaperLib.MvPolynomial.diffDegree_add`, `PaperLib.MvPolynomial.conformalWeight`,
  `PaperLib.MvPolynomial.conformalWeight_def`, `PaperLib.MvPolynomial.conformalWeight_zero`,
  `PaperLib.MvPolynomial.conformalWeight_single`, `PaperLib.MvPolynomial.conformalWeight_add`,
  `PaperLib.MvPolynomial.conformalWeight_eq_diffDegree_add_degree`,
  `PaperLib.MvPolynomial.jetOrder`, `PaperLib.MvPolynomial.jetOrder_def`,
  `PaperLib.MvPolynomial.pderiv_eq_zero_of_jetOrder_lt`,
  `PaperLib.MvPolynomial.jetDeriv_isHomogeneous`,
  `PaperLib.MvPolynomial.jetDeriv_homogeneousComponent`: differential gradings, jet order, and
  homogeneity.
* `PaperLib.MvPolynomial.jetDeriv_eq_zero_iff`, `PaperLib.MvPolynomial.ker_jetDeriv_eq_range_C`:
  kernel of `jetDeriv` over commutative `ℚ`-algebras.
* `PaperLib.MvPolynomial.iter_jetDeriv_mul_sub_eq_jetDeriv`,
  `PaperLib.MvPolynomial.iter_jetDeriv_mul_sub_mem_range_jetDeriv`: integration by parts.
* `PaperLib.MvPolynomial.variationalDeriv`, `PaperLib.MvPolynomial.variationalDeriv_def`,
  `PaperLib.MvPolynomial.variationalDeriv_eq_sum_of_jetOrder_le`,
  `PaperLib.MvPolynomial.variationalDeriv_eq_finsum`, `PaperLib.MvPolynomial.variationalDeriv_C`,
  `PaperLib.MvPolynomial.variationalDeriv_X`, `PaperLib.MvPolynomial.variationalDeriv_jetDeriv`,
  `PaperLib.MvPolynomial.variationalDeriv_homogeneousComponent`: the Euler–Lagrange variational
  derivative.
* `PaperLib.MvPolynomial.eulerScalingOp`, `PaperLib.MvPolynomial.eulerScalingOp_def`,
  `PaperLib.MvPolynomial.eulerScalingOp_X`,
  `PaperLib.MvPolynomial.eulerScalingOp_of_isHomogeneous`,
  `PaperLib.MvPolynomial.eulerScalingOp_sub_sum_variationalDeriv_mem_range_jetDeriv`,
  `PaperLib.MvPolynomial.forall_variationalDeriv_eq_zero_iff`: Euler scaling homotopy and exactness
  of the Euler–Lagrange complex.
* `PaperLib.MvPolynomial.LocalFunctional`, `PaperLib.MvPolynomial.localFunctionalMk`,
  `PaperLib.MvPolynomial.localFunctionalMk_def`, `PaperLib.MvPolynomial.variationalDerivLocal`,
  `PaperLib.MvPolynomial.variationalDerivLocal_mk`, `PaperLib.MvPolynomial.hydrodynamicBracket`,
  `PaperLib.MvPolynomial.hydrodynamicBracket_mk`, `PaperLib.MvPolynomial.hydrodynamicDeriv`,
  `PaperLib.MvPolynomial.hydrodynamicDeriv_X`,
  `PaperLib.MvPolynomial.localFunctionalMk_hydrodynamicDeriv`,
  `PaperLib.MvPolynomial.hydrodynamicBracket_skew`,
  `PaperLib.MvPolynomial.hydrodynamicBracket_self`: local functionals and the hydrodynamic bracket.
* `PaperLib.MvPolynomial.jetDeriv_X_zero_ne_zero_rat`,
  `PaperLib.MvPolynomial.variationalDeriv_X_sq_ne_zero_rat`,
  `PaperLib.MvPolynomial.localFunctionalMk_X_zero_ne_zero_rat`,
  `PaperLib.MvPolynomial.hydrodynamicBracket_ne_zero_rat`,
  `PaperLib.MvPolynomial.variationalDeriv_X_one_eq_zero_rat`,
  `PaperLib.MvPolynomial.localFunctionalMk_X_one_eq_zero_rat`: non-vacuity and sharpness witnesses
  over `ℚ`.
-/

public section

open Finsupp

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### Section 1: Jet derivation, commutation with `pderiv`, and differential gradings -/

section JetDeriv

variable (R : Type*) (ι : Type*) [CommRing R]

/-- The total jet derivation $\partial$ on the differential polynomial algebra
`MvPolynomial (ι × ℕ) R`, determined by $\partial(u_\alpha^{(p)}) = u_\alpha^{(p + 1)}$. -/
noncomputable def jetDeriv :
    Derivation R (MvPolynomial (ι × ℕ) R) (MvPolynomial (ι × ℕ) R) :=
  mkDerivation R fun p ↦ X (p.1, p.2 + 1)

/-- Definitional equation for `PaperLib.MvPolynomial.jetDeriv`. -/
theorem jetDeriv_def :
    jetDeriv R ι = mkDerivation R (fun p : ι × ℕ ↦ X (p.1, p.2 + 1)) := by
  rfl

variable {R ι}

@[simp, grind =]
theorem jetDeriv_X (α : ι) (p : ℕ) :
    jetDeriv R ι (X (α, p)) = X (α, p + 1) :=
  mkDerivation_X R (fun q : ι × ℕ ↦ X (q.1, q.2 + 1)) (α, p)

@[grind =]
theorem jetDeriv_C (c : R) :
    jetDeriv R ι (C c) = 0 :=
  derivation_C (jetDeriv R ι) c

/-- Leibniz product rule for the total jet derivation `jetDeriv`. -/
theorem jetDeriv_mul (f g : MvPolynomial (ι × ℕ) R) :
    jetDeriv R ι (f * g) = f * jetDeriv R ι g + g * jetDeriv R ι f := by
  simp only [(jetDeriv R ι).leibniz f g, smul_eq_mul]

/-- Power rule for the total jet derivation `jetDeriv`. -/
theorem jetDeriv_pow (f : MvPolynomial (ι × ℕ) R) (n : ℕ) :
    jetDeriv R ι (f ^ n) = (n : R) • (f ^ (n - 1) * jetDeriv R ι f) := by
  rw [(jetDeriv R ι).leibniz_pow f n, smul_eq_mul, Nat.cast_smul_eq_nsmul]

/-- Action of `jetDeriv` on a monomial `monomial s r`. -/
theorem jetDeriv_monomial (s : (ι × ℕ) →₀ ℕ) (r : R) :
    jetDeriv R ι (monomial s r) =
      r • s.sum fun q k ↦ monomial (s - single q 1) (k : R) * X (q.1, q.2 + 1) := by
  rw [jetDeriv_def, mkDerivation_monomial]
  simp only [smul_eq_mul]

/-- Commutation of the zeroth-order partial derivative with `jetDeriv`:
$\frac{\partial}{\partial u_\alpha^{(0)}} \circ \partial =
\partial \circ \frac{\partial}{\partial u_\alpha^{(0)}}$. -/
theorem pderiv_zero_jetDeriv (α : ι) (f : MvPolynomial (ι × ℕ) R) :
    pderiv (α, 0) (jetDeriv R ι f) = jetDeriv R ι (pderiv (α, 0) f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f q hf =>
    rcases q with ⟨β, n⟩
    simp only [jetDeriv_mul, pderiv_mul, map_add, jetDeriv_X, pderiv_X, hf]
    have h1 : Pi.single (M := fun _ ↦ MvPolynomial (ι × ℕ) R) (α, 0) 1 (β, n + 1) = 0 := by
      apply Pi.single_eq_of_ne
      intro h
      exact Nat.succ_ne_zero n (congrArg Prod.snd h)
    rw [h1, mul_zero, add_zero]
    by_cases hq : (β, n) = (α, 0)
    · rw [hq, Pi.single_eq_same, Derivation.map_one_eq_zero]
      ring
    · rw [Pi.single_eq_of_ne hq, map_zero]
      ring

/-- Commutation of a positive-order partial derivative with `jetDeriv`:
$\frac{\partial}{\partial u_\alpha^{(p+1)}} \circ \partial =
\partial \circ \frac{\partial}{\partial u_\alpha^{(p+1)}} +
\frac{\partial}{\partial u_\alpha^{(p)}}$. -/
theorem pderiv_succ_jetDeriv (α : ι) (p : ℕ) (f : MvPolynomial (ι × ℕ) R) :
    pderiv (α, p + 1) (jetDeriv R ι f) =
      jetDeriv R ι (pderiv (α, p + 1) f) + pderiv (α, p) f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg =>
    simp only [map_add, hf, hg]
    abel
  | mul_X f q hf =>
    rcases q with ⟨β, n⟩
    simp only [jetDeriv_mul, pderiv_mul, map_add, jetDeriv_X, pderiv_X, hf]
    by_cases h1 : (β, n) = (α, p)
    · have h1' : (β, n + 1) = (α, p + 1) := by
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rfl
      have hne : (α, p) ≠ (α, p + 1) := by
        intro h
        have hs := congrArg Prod.snd h
        dsimp only at hs
        omega
      rw [h1', h1, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hne, map_zero]
      ring
    · have h1' : (β, n + 1) ≠ (α, p + 1) := by
        intro h
        apply h1
        rcases Prod.mk.inj h with ⟨hβ, hn⟩
        exact Prod.ext hβ (Nat.succ.inj hn)
      rw [Pi.single_eq_of_ne h1', Pi.single_eq_of_ne h1]
      by_cases h2 : (β, n) = (α, p + 1)
      · rw [h2, Pi.single_eq_same, Derivation.map_one_eq_zero]
        ring
      · rw [Pi.single_eq_of_ne h2, map_zero]
        ring

end JetDeriv

section Gradings

variable {ι : Type*}

/-- The differential degree $\sum_{\alpha, p} p \cdot m(\alpha, p)$ of a multi-index
`m : (ι × ℕ) →₀ ℕ`. -/
def diffDegree (m : (ι × ℕ) →₀ ℕ) : ℕ :=
  m.sum fun p k ↦ p.2 * k

/-- Definitional equation for `PaperLib.MvPolynomial.diffDegree`. -/
theorem diffDegree_def (m : (ι × ℕ) →₀ ℕ) :
    diffDegree m = m.sum fun p k ↦ p.2 * k := by
  rfl

@[simp, grind =]
theorem diffDegree_zero : diffDegree (0 : (ι × ℕ) →₀ ℕ) = 0 := by
  rw [diffDegree_def, Finsupp.sum_zero_index]

@[simp, grind =]
theorem diffDegree_single (α : ι) (p k : ℕ) :
    diffDegree (single (α, p) k) = p * k := by
  rw [diffDegree_def]
  exact Finsupp.sum_single_index (mul_zero p)

@[simp, grind =]
theorem diffDegree_add (m n : (ι × ℕ) →₀ ℕ) :
    diffDegree (m + n) = diffDegree m + diffDegree n := by
  rw [diffDegree_def, diffDegree_def, diffDegree_def]
  exact Finsupp.sum_add_index' (fun p ↦ mul_zero p.2) (fun p a b ↦ mul_add p.2 a b)

/-- The conformal weight $\sum_{\alpha, p} (p + 1) \cdot m(\alpha, p)$ of a multi-index
`m : (ι × ℕ) →₀ ℕ`. -/
def conformalWeight (m : (ι × ℕ) →₀ ℕ) : ℕ :=
  m.sum fun p k ↦ (p.2 + 1) * k

/-- Definitional equation for `PaperLib.MvPolynomial.conformalWeight`. -/
theorem conformalWeight_def (m : (ι × ℕ) →₀ ℕ) :
    conformalWeight m = m.sum fun p k ↦ (p.2 + 1) * k := by
  rfl

@[simp, grind =]
theorem conformalWeight_zero : conformalWeight (0 : (ι × ℕ) →₀ ℕ) = 0 := by
  rw [conformalWeight_def, Finsupp.sum_zero_index]

@[simp, grind =]
theorem conformalWeight_single (α : ι) (p k : ℕ) :
    conformalWeight (single (α, p) k) = (p + 1) * k := by
  rw [conformalWeight_def]
  exact Finsupp.sum_single_index (mul_zero (p + 1))

@[simp, grind =]
theorem conformalWeight_add (m n : (ι × ℕ) →₀ ℕ) :
    conformalWeight (m + n) = conformalWeight m + conformalWeight n := by
  rw [conformalWeight_def, conformalWeight_def, conformalWeight_def]
  exact Finsupp.sum_add_index' (fun p ↦ mul_zero (p.2 + 1)) (fun p a b ↦ mul_add (p.2 + 1) a b)

/-- The conformal weight decomposes as the sum of differential degree and total degree. -/
theorem conformalWeight_eq_diffDegree_add_degree (m : (ι × ℕ) →₀ ℕ) :
    conformalWeight m = diffDegree m + m.degree := by
  rw [conformalWeight_def, diffDegree_def, Finsupp.degree_apply, Finsupp.sum, Finsupp.sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

variable {R : Type*} [CommSemiring R]

/-- The maximum jet order $p$ among all variables `X (α, p)` occurring in `f`, defaulting to `0`
when `f.vars` is empty. -/
noncomputable def jetOrder (f : MvPolynomial (ι × ℕ) R) : ℕ :=
  f.vars.sup Prod.snd

/-- Definitional equation for `PaperLib.MvPolynomial.jetOrder`. -/
theorem jetOrder_def (f : MvPolynomial (ι × ℕ) R) :
    jetOrder f = f.vars.sup Prod.snd := by
  rfl

@[simp, grind =]
theorem jetOrder_zero : jetOrder (0 : MvPolynomial (ι × ℕ) R) = 0 := by
  rw [jetOrder_def, vars_0, Finset.sup_empty, Nat.bot_eq_zero]

@[simp, grind =]
theorem jetOrder_C (c : R) : jetOrder (C c : MvPolynomial (ι × ℕ) R) = 0 := by
  rw [jetOrder_def, vars_C, Finset.sup_empty, Nat.bot_eq_zero]

@[simp, grind =]
theorem jetOrder_X [Nontrivial R] (α : ι) (p : ℕ) :
    jetOrder (X (α, p) : MvPolynomial (ι × ℕ) R) = p := by
  rw [jetOrder_def, vars_X, Finset.sup_singleton]

/-- Every variable `(α, p)` appearing in `f.vars` has jet order at most `jetOrder f`. -/
theorem le_jetOrder_of_mem_vars {f : MvPolynomial (ι × ℕ) R} {α : ι} {p : ℕ}
    (h : (α, p) ∈ f.vars) : p ≤ jetOrder f :=
  Finset.le_sup (f := Prod.snd) h

/-- Every partial derivative of order strictly greater than `jetOrder f` annihilates `f`. -/
theorem pderiv_eq_zero_of_jetOrder_lt {f : MvPolynomial (ι × ℕ) R} {α : ι} {p : ℕ}
    (hp : jetOrder f < p) : pderiv (α, p) f = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hmem
  exact not_le_of_gt hp (le_jetOrder_of_mem_vars hmem)

/-- `jetOrder` is subadditive under polynomial addition. -/
theorem jetOrder_add_le (f g : MvPolynomial (ι × ℕ) R) :
    jetOrder (f + g) ≤ max (jetOrder f) (jetOrder g) := by
  classical
  rw [jetOrder_def, jetOrder_def, jetOrder_def, ← Finset.sup_union]
  exact Finset.sup_mono (vars_add_subset f g)

end Gradings

section Homogeneity

variable {R ι : Type*} [CommRing R]

private theorem degree_sub_single_add_single {s : (ι × ℕ) →₀ ℕ} {q r : ι × ℕ}
    (hq : q ∈ s.support) :
    (s - single q 1 + single r 1).degree = s.degree := by
  have hle : single q 1 ≤ s := by
    rw [Finsupp.single_le_iff]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
  have h1 : (s - single q 1).degree + (single q 1).degree = s.degree := by
    rw [← map_add, tsub_add_cancel_of_le hle]
  rw [Finsupp.degree_single] at h1
  rw [map_add, Finsupp.degree_single]
  exact h1

/-- The total jet derivation preserves total polynomial degree homogeneity. -/
theorem jetDeriv_isHomogeneous {f : MvPolynomial (ι × ℕ) R} {d : ℕ}
    (hf : f.IsHomogeneous d) : (jetDeriv R ι f).IsHomogeneous d := by
  rw [← f.support_sum_monomial_coeff, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hdeg : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (MvPolynomial.mem_support_iff.mp hs)
  rw [jetDeriv_monomial, Finsupp.sum, Finset.smul_sum]
  refine IsHomogeneous.sum _ _ _ fun q hq ↦ ?_
  rw [X, monomial_mul_monomial, mul_one, smul_monomial]
  refine isHomogeneous_monomial _ ?_
  rw [degree_sub_single_add_single hq, hdeg]

/-- The total jet derivation commutes with projection onto homogeneous components of any degree. -/
theorem jetDeriv_homogeneousComponent (d : ℕ) (f : MvPolynomial (ι × ℕ) R) :
    homogeneousComponent d (jetDeriv R ι f) = jetDeriv R ι (homogeneousComponent d f) := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, map_sum]
  by_cases hd : d < f.totalDegree + 1
  · rw [Finset.sum_eq_single d]
    · exact homogeneousComponent_eq_self
        (jetDeriv_isHomogeneous (homogeneousComponent_isHomogeneous d f))
    · intro k _ hkd
      rw [homogeneousComponent_of_mem
        (jetDeriv_isHomogeneous (homogeneousComponent_isHomogeneous k f))]
      exact ite_eq_right (Ne.symm hkd)
    · intro hd'
      exact absurd (Finset.mem_range.mpr hd) hd'
  · have hlt : f.totalDegree < d := by omega
    rw [homogeneousComponent_eq_zero d f hlt, map_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [homogeneousComponent_of_mem
      (jetDeriv_isHomogeneous (homogeneousComponent_isHomogeneous k f))]
    have hkd : d ≠ k := by
      have hk' := Finset.mem_range.mp hk
      omega
    exact ite_eq_right hkd

private theorem neg_jetDeriv_pow_homogeneousComponent (d p : ℕ) (f : MvPolynomial (ι × ℕ) R) :
    homogeneousComponent d (((-(jetDeriv R ι).toLinearMap) ^ p) f) =
      ((-(jetDeriv R ι).toLinearMap) ^ p) (homogeneousComponent d f) := by
  induction p generalizing f with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.neg_apply, Derivation.coeFn_coe,
      mul_apply_eq_comp, LinearMap.neg_apply, Derivation.coeFn_coe,
      map_neg, jetDeriv_homogeneousComponent, ih]

/-- Each partial derivative lowers polynomial homogeneity degree by one. -/
theorem pderiv_isHomogeneous {f : MvPolynomial (ι × ℕ) R} {d : ℕ}
    (hf : f.IsHomogeneous (d + 1)) (q : ι × ℕ) :
    (pderiv q f).IsHomogeneous d := by
  rw [← f.support_sum_monomial_coeff, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [pderiv_monomial]
  by_cases hqs : s q = 0
  · rw [hqs, Nat.cast_zero, mul_zero, monomial_zero]
    exact isHomogeneous_zero (ι × ℕ) R d
  · refine isHomogeneous_monomial _ ?_
    have hle : single q 1 ≤ s := by
      rw [Finsupp.single_le_iff]
      exact Nat.pos_of_ne_zero hqs
    have hdeg : s.degree = d + 1 := by
      rw [Finsupp.degree_eq_weight_one]
      exact hf (MvPolynomial.mem_support_iff.mp hs)
    have h1 : (s - single q 1).degree + 1 = s.degree := by
      have h2 := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add, Finsupp.degree_single] at h2
      exact h2
    omega

/-- `pderiv q` commutes with `homogeneousComponent` with a degree shift of `1`. -/
theorem pderiv_homogeneousComponent (d : ℕ) (q : ι × ℕ) (f : MvPolynomial (ι × ℕ) R) :
    homogeneousComponent d (pderiv q f) = pderiv q (homogeneousComponent (d + 1) f) := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, map_sum]
  by_cases hd : d + 1 < f.totalDegree + 1
  · rw [Finset.sum_eq_single (d + 1)]
    · exact homogeneousComponent_eq_self
        (pderiv_isHomogeneous (homogeneousComponent_isHomogeneous (d + 1) f) q)
    · intro k _ hkd
      cases k with
      | zero =>
        rw [homogeneousComponent_zero, pderiv_C, map_zero]
      | succ k =>
        rw [homogeneousComponent_of_mem
          (pderiv_isHomogeneous (homogeneousComponent_isHomogeneous (k + 1) f) q)]
        exact ite_eq_right (fun h ↦ hkd (congrArg Nat.succ h.symm))
    · intro hd'
      exact absurd (Finset.mem_range.mpr hd) hd'
  · have hlt : f.totalDegree < d + 1 := by omega
    rw [homogeneousComponent_eq_zero (d + 1) f hlt, map_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    cases k with
    | zero => rw [homogeneousComponent_zero, pderiv_C, map_zero]
    | succ k =>
      rw [homogeneousComponent_of_mem
        (pderiv_isHomogeneous (homogeneousComponent_isHomogeneous (k + 1) f) q)]
      have hkd : d ≠ k := by
        have hk' := Finset.mem_range.mp hk
        omega
      exact ite_eq_right hkd

end Homogeneity

/-! ### Section 2: Kernel of `jetDeriv` and integration by parts -/

section KernelAndIBP

variable {R ι : Type*} [CommRing R]

private theorem pderiv_ne_zero_of_mem_vars [Algebra ℚ R] {f : MvPolynomial (ι × ℕ) R}
    {q : ι × ℕ} (hq : q ∈ f.vars) : pderiv q f ≠ 0 := by
  obtain ⟨s, hs, hsq⟩ := (mem_vars_iff_mem_support q).mp hq
  have hsq_pos : 0 < s q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsq)
  have hle : single q 1 ≤ s := Finsupp.single_le_iff.mpr hsq_pos
  set m : (ι × ℕ) →₀ ℕ := s - single q 1
  have hm : m + single q 1 = s := tsub_add_cancel_of_le hle
  have hcoeff : (pderiv q f).coeff m = f.coeff s * (s q : R) := by
    rw [coeff_pderiv, hm]
    congr 1
    have hmq : (m + single q 1 : (ι × ℕ) →₀ ℕ) q = s q :=
      congrArg (fun g : (ι × ℕ) →₀ ℕ ↦ g q) hm
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hmq
    rw [← Nat.cast_one, ← Nat.cast_add, hmq]
  intro hzero
  have h0 : f.coeff s * (s q : R) = 0 := by
    rw [← hcoeff, hzero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hq_unit : IsUnit ((s q : ℕ) : R) := by
    have hq_rat : IsUnit ((s q : ℕ) : ℚ) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsq_pos))
    simpa only [map_natCast] using hq_rat.map (algebraMap ℚ R)
  have hcs : f.coeff s = 0 := by
    obtain ⟨u, hu⟩ := hq_unit
    rw [← hu] at h0
    have h1 := congrArg (fun x : R ↦ x * (u⁻¹ : Rˣ).val) h0
    simpa [mul_assoc] using h1
  exact (MvPolynomial.mem_support_iff.mp hs) hcs

/-- Over any commutative `ℚ`-algebra, the kernel of `jetDeriv` consists precisely of the constant
polynomials. -/
theorem jetDeriv_eq_zero_iff [Algebra ℚ R] {f : MvPolynomial (ι × ℕ) R} :
    jetDeriv R ι f = 0 ↔ ∃ c : R, f = C c := by
  constructor
  · intro hf
    by_cases hvars : f.vars = ∅
    · exact ⟨f.coeff 0, vars_eq_empty_iff_eq_C.mp hvars⟩
    · have hne : f.vars.Nonempty := Finset.nonempty_iff_ne_empty.mpr hvars
      obtain ⟨q, hq_mem, hq_max⟩ := Finset.exists_max_image f.vars Prod.snd hne
      rcases q with ⟨α, M⟩
      have hord : jetOrder f = M := by
        apply le_antisymm
        · exact Finset.sup_le fun v hv ↦ hq_max v hv
        · exact le_jetOrder_of_mem_vars hq_mem
      have hcomm := pderiv_succ_jetDeriv α M f
      have hp1 : pderiv (α, M + 1) f = 0 :=
        pderiv_eq_zero_of_jetOrder_lt (by omega)
      rw [hf, map_zero, hp1, map_zero, zero_add] at hcomm
      exact absurd hcomm.symm (pderiv_ne_zero_of_mem_vars hq_mem)
  · rintro ⟨c, rfl⟩
    exact jetDeriv_C c

/-- The kernel of `jetDeriv R ι` as a linear map equals the range of `MvPolynomial.C`. -/
theorem ker_jetDeriv_eq_range_C [Algebra ℚ R] :
    LinearMap.ker (jetDeriv R ι).toLinearMap =
      LinearMap.range (Algebra.linearMap R (MvPolynomial (ι × ℕ) R)) := by
  ext f
  simp only [LinearMap.mem_ker, Derivation.coeFn_coe, LinearMap.mem_range, Algebra.linearMap_apply,
    algebraMap_eq, jetDeriv_eq_zero_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- Explicit integration-by-parts boundary formula:
$(\partial^p u) w - u (-\partial)^p w =
\partial\bigl(\sum_{j=0}^{p-1} (\partial^{p-1-j} u) (-\partial)^j w\bigr)$. -/
theorem iter_jetDeriv_mul_sub_eq_jetDeriv (p : ℕ) (u w : MvPolynomial (ι × ℕ) R) :
    ((jetDeriv R ι).toLinearMap ^ p) u * w - u * ((-(jetDeriv R ι).toLinearMap) ^ p) w =
      jetDeriv R ι (∑ j ∈ Finset.range p,
        ((jetDeriv R ι).toLinearMap ^ (p - 1 - j)) u *
          ((-(jetDeriv R ι).toLinearMap) ^ j) w) := by
  induction p generalizing u with
  | zero =>
    simp
  | succ p ih =>
    rw [Finset.sum_range_succ, map_add]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_apply_eq_self]
    have hfirst :
        ∑ j ∈ Finset.range p,
          ((jetDeriv R ι).toLinearMap ^ (p - j)) u *
            ((-(jetDeriv R ι).toLinearMap) ^ j) w =
        ∑ j ∈ Finset.range p,
          ((jetDeriv R ι).toLinearMap ^ (p - 1 - j)) (jetDeriv R ι u) *
            ((-(jetDeriv R ι).toLinearMap) ^ j) w := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hsub : p - j = (p - 1 - j) + 1 := by
        have := Finset.mem_range.mp hj
        omega
      rw [hsub, pow_succ, mul_apply_eq_comp, Derivation.coeFn_coe]
    rw [hfirst, ← ih (jetDeriv R ι u), pow_succ, mul_apply_eq_comp, Derivation.coeFn_coe,
      pow_succ', mul_apply_eq_comp, LinearMap.neg_apply, Derivation.coeFn_coe, jetDeriv_mul]
    ring

/-- Integration by parts modulo total derivatives:
$(\partial^p u) w - u (-\partial)^p w \in \mathrm{im}(\partial)$ for all $p \in \mathbb{N}$. -/
theorem iter_jetDeriv_mul_sub_mem_range_jetDeriv (p : ℕ) (u w : MvPolynomial (ι × ℕ) R) :
    ((jetDeriv R ι).toLinearMap ^ p) u * w - u * ((-(jetDeriv R ι).toLinearMap) ^ p) w ∈
      LinearMap.range (jetDeriv R ι).toLinearMap :=
  ⟨∑ j ∈ Finset.range p,
      ((jetDeriv R ι).toLinearMap ^ (p - 1 - j)) u *
        ((-(jetDeriv R ι).toLinearMap) ^ j) w,
    (iter_jetDeriv_mul_sub_eq_jetDeriv p u w).symm⟩

end KernelAndIBP

/-! ### Section 3: Variational derivative and Euler homotopy exactness -/

section VariationalDeriv

variable (R : Type*) {ι : Type*} [CommRing R]

private theorem support_variationalTerm_subset (α : ι) (f : MvPolynomial (ι × ℕ) R) :
    Function.support (fun p : ℕ ↦ ((-(jetDeriv R ι).toLinearMap) ^ p) (pderiv (α, p) f)) ⊆
      (Finset.range (jetOrder f + 1) : Set ℕ) := by
  intro p hp
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have hlt : jetOrder f < p := by omega
  apply hp
  dsimp only
  rw [pderiv_eq_zero_of_jetOrder_lt hlt, map_zero]

private theorem hasFiniteSupport_variationalTerm (α : ι) (f : MvPolynomial (ι × ℕ) R) :
    (Function.support
      (fun p : ℕ ↦ ((-(jetDeriv R ι).toLinearMap) ^ p) (pderiv (α, p) f))).Finite :=
  (Finset.finite_toSet (Finset.range (jetOrder f + 1))).subset
    (support_variationalTerm_subset R α f)

/-- The Euler–Lagrange variational derivative $\delta_\alpha f =
\sum_{p \ge 0} (-\partial)^p \frac{\partial f}{\partial u_\alpha^{(p)}}$ as an `R`-linear
endomorphism of `MvPolynomial (ι × ℕ) R`. -/
noncomputable def variationalDeriv (α : ι) :
    MvPolynomial (ι × ℕ) R →ₗ[R] MvPolynomial (ι × ℕ) R where
  toFun f := ∑ᶠ p : ℕ, ((-(jetDeriv R ι).toLinearMap) ^ p) (pderiv (α, p) f)
  map_add' f g := by
    simp only [map_add]
    exact finsum_add_distrib (hasFiniteSupport_variationalTerm R α f)
      (hasFiniteSupport_variationalTerm R α g)
  map_smul' r f := by
    simp only [RingHom.id_apply]
    have hterm : (fun p : ℕ ↦ ((-(jetDeriv R ι).toLinearMap) ^ p) (pderiv (α, p) (r • f))) =
        fun p : ℕ ↦ r • ((-(jetDeriv R ι).toLinearMap) ^ p) (pderiv (α, p) f) := by
      ext p
      rw [(pderiv (α, p)).map_smul, map_smul]
    rw [hterm]
    exact (smul_finsum' r (hasFiniteSupport_variationalTerm R α f)).symm

/-- Definitional equation for `PaperLib.MvPolynomial.variationalDeriv`. -/
theorem variationalDeriv_def (α : ι) (f : MvPolynomial (ι × ℕ) R) :
    variationalDeriv R α f =
      ∑ᶠ p : ℕ, ((-(jetDeriv R ι).toLinearMap) ^ p) (pderiv (α, p) f) := by
  rfl

/-- Explicit `finsum` formula for `PaperLib.MvPolynomial.variationalDeriv`. -/
theorem variationalDeriv_eq_finsum (α : ι) (f : MvPolynomial (ι × ℕ) R) :
    variationalDeriv R α f =
      ∑ᶠ p : ℕ, ((-(jetDeriv R ι).toLinearMap) ^ p) (pderiv (α, p) f) := by
  rfl

/-- Any finite truncation above `jetOrder f` computes `variationalDeriv R α f`. -/
theorem variationalDeriv_eq_sum_of_jetOrder_le (α : ι) {f : MvPolynomial (ι × ℕ) R} {N : ℕ}
    (hN : jetOrder f ≤ N) :
    variationalDeriv R α f =
      ∑ p ∈ Finset.range (N + 1), ((-(jetDeriv R ι).toLinearMap) ^ p) (pderiv (α, p) f) := by
  rw [variationalDeriv_def]
  apply finsum_eq_sum_of_support_subset
  intro p hp
  have hp' := support_variationalTerm_subset R α f hp
  rw [Finset.mem_coe, Finset.mem_range] at hp' ⊢
  omega

@[simp, grind =]
theorem variationalDeriv_C (α : ι) (c : R) :
    variationalDeriv R α (C c) = 0 := by
  rw [variationalDeriv_eq_sum_of_jetOrder_le R α (N := 0) (by simp)]
  simp

@[simp, grind =]
theorem variationalDeriv_X [DecidableEq ι] (α β : ι) (p : ℕ) :
    variationalDeriv R α (X (β, p)) = if α = β ∧ p = 0 then 1 else 0 := by
  have hord : jetOrder (X (β, p) : MvPolynomial (ι × ℕ) R) ≤ p := by
    rw [jetOrder_def]
    refine Finset.sup_le fun q hq ↦ ?_
    have hsub : (X (β, p) : MvPolynomial (ι × ℕ) R).vars ⊆ {(β, p)} := by
      rw [X]
      by_cases h1 : (1 : R) = 0
      · have : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
        simp [Subsingleton.elim (monomial (single (β, p) 1) (1 : R)) 0]
      · have : Nontrivial R := ⟨1, 0, h1⟩
        rw [← X, vars_X]
    have hq' := Finset.mem_singleton.mp (hsub hq)
    rw [hq']
  rw [variationalDeriv_eq_sum_of_jetOrder_le R α hord]
  by_cases hα : α = β
  · subst hα
    rw [Finset.sum_eq_single p]
    · rw [pderiv_X_self]
      cases p with
      | zero => simp
      | succ p =>
        rw [ite_eq_right (by intro h; exact Nat.succ_ne_zero p h.2), pow_succ,
          mul_apply_eq_comp, LinearMap.neg_apply, Derivation.coeFn_coe,
          Derivation.map_one_eq_zero, neg_zero, map_zero]
    · intro k _ hkp
      have hne : (α, p) ≠ (α, k) := fun h ↦ hkp (congrArg Prod.snd h).symm
      rw [pderiv_X_of_ne hne, map_zero]
    · intro hp
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self p)) hp
  · rw [ite_eq_right (fun h ↦ hα h.1)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : (β, p) ≠ (α, k) := fun h ↦ hα (congrArg Prod.fst h).symm
    rw [pderiv_X_of_ne hne, map_zero]

/-- The variational derivative annihilates every total derivative $\partial f$. -/
theorem variationalDeriv_jetDeriv (α : ι) (f : MvPolynomial (ι × ℕ) R) :
    variationalDeriv R α (jetDeriv R ι f) = 0 := by
  set N := max (jetOrder (jetDeriv R ι f)) (jetOrder f + 1)
  have hleN : jetOrder (jetDeriv R ι f) ≤ N := le_max_left _ _
  rw [variationalDeriv_eq_sum_of_jetOrder_le R α hleN]
  have hterm : ∀ p : ℕ,
      ((-(jetDeriv R ι).toLinearMap) ^ p) (pderiv (α, p) (jetDeriv R ι f)) =
        (if p = 0 then 0
          else ((-(jetDeriv R ι).toLinearMap) ^ p) (pderiv (α, p - 1) f)) -
        ((-(jetDeriv R ι).toLinearMap) ^ (p + 1)) (pderiv (α, p) f) := by
    intro p
    cases p with
    | zero =>
      simp only [↓reduceIte, pow_zero, one_apply_eq_self, pderiv_zero_jetDeriv, zero_sub,
        zero_add, pow_one, LinearMap.neg_apply, Derivation.coeFn_coe, neg_neg]
    | succ p =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pderiv_succ_jetDeriv, map_add]
      have hshift :
          ((-(jetDeriv R ι).toLinearMap) ^ (p + 1)) (jetDeriv R ι (pderiv (α, p + 1) f)) =
            -(((-(jetDeriv R ι).toLinearMap) ^ (p + 2)) (pderiv (α, p + 1) f)) := by
        conv_rhs =>
          rw [show p + 2 = (p + 1) + 1 from rfl, pow_succ, mul_apply_eq_comp,
            LinearMap.neg_apply, Derivation.coeFn_coe, map_neg, neg_neg]
      rw [hshift]
      abel
  have hsum : ∀ M : ℕ,
      ∑ p ∈ Finset.range (M + 1),
        ((-(jetDeriv R ι).toLinearMap) ^ p) (pderiv (α, p) (jetDeriv R ι f)) =
      -(((-(jetDeriv R ι).toLinearMap) ^ (M + 1)) (pderiv (α, M) f)) := by
    intro M
    induction M with
    | zero =>
      rw [Finset.sum_range_one, hterm 0]
      simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hterm (k + 1)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      abel
  rw [hsum N]
  have hlt : jetOrder f < N := by
    have : jetOrder f + 1 ≤ N := le_max_right _ _
    omega
  rw [pderiv_eq_zero_of_jetOrder_lt hlt, map_zero, neg_zero]

/-- The variational derivative lowers polynomial degree by `1`, intertwining
`homogeneousComponent d` with `homogeneousComponent (d + 1)`. -/
theorem variationalDeriv_homogeneousComponent (d : ℕ) (α : ι) (f : MvPolynomial (ι × ℕ) R) :
    homogeneousComponent d (variationalDeriv R α f) =
      variationalDeriv R α (homogeneousComponent (d + 1) f) := by
  set N := max (jetOrder f) (jetOrder (homogeneousComponent (d + 1) f))
  rw [variationalDeriv_eq_sum_of_jetOrder_le R α (le_max_left _ _),
    variationalDeriv_eq_sum_of_jetOrder_le R α (le_max_right _ _), map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [neg_jetDeriv_pow_homogeneousComponent, pderiv_homogeneousComponent]

end VariationalDeriv

section EulerScaling

variable (R : Type*) (ι : Type*) [CommRing R]

/-- The Euler scaling derivation
$E = \sum_{\alpha, p} u_\alpha^{(p)} \frac{\partial}{\partial u_\alpha^{(p)}}$
on `MvPolynomial (ι × ℕ) R`, determined by $E(u_\alpha^{(p)}) = u_\alpha^{(p)}$. -/
noncomputable def eulerScalingOp :
    Derivation R (MvPolynomial (ι × ℕ) R) (MvPolynomial (ι × ℕ) R) :=
  mkDerivation R fun p ↦ X p

/-- Definitional equation for `PaperLib.MvPolynomial.eulerScalingOp`. -/
theorem eulerScalingOp_def :
    eulerScalingOp R ι = mkDerivation R (fun p : ι × ℕ ↦ X p) := by
  rfl

variable {R ι}

@[simp, grind =]
theorem eulerScalingOp_X (α : ι) (p : ℕ) :
    eulerScalingOp R ι (X (α, p)) = X (α, p) :=
  mkDerivation_X R (fun q : ι × ℕ ↦ X q) (α, p)

private theorem eulerScalingOp_monomial (s : (ι × ℕ) →₀ ℕ) (r : R) :
    eulerScalingOp R ι (monomial s r) = s.degree • monomial s r := by
  rw [eulerScalingOp_def, mkDerivation_monomial, Finsupp.degree_apply, Finsupp.sum,
    Finset.smul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hle : single q 1 ≤ s :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq))
  rw [smul_eq_mul, X, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle,
    smul_monomial, smul_monomial, smul_eq_mul, nsmul_eq_mul, mul_comm r]

/-- Euler's homogeneous function identity: on a homogeneous polynomial of degree `d`,
`eulerScalingOp R ι f = d • f`. -/
theorem eulerScalingOp_of_isHomogeneous {f : MvPolynomial (ι × ℕ) R} {d : ℕ}
    (hf : f.IsHomogeneous d) : eulerScalingOp R ι f = d • f := by
  conv_lhs => rw [← f.support_sum_monomial_coeff]
  conv_rhs => rw [← f.support_sum_monomial_coeff]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (MvPolynomial.mem_support_iff.mp hs)
  rw [eulerScalingOp_monomial, hdeg]

private theorem eulerScalingOp_eq_sum_vars (f : MvPolynomial (ι × ℕ) R) :
    eulerScalingOp R ι f = ∑ q ∈ f.vars, X q * pderiv q f := by
  classical
  have hsupp : ∀ s ∈ f.support,
      eulerScalingOp R ι (monomial s (f.coeff s)) =
        ∑ q ∈ f.vars, X q * pderiv q (monomial s (f.coeff s)) := by
    intro s hs
    rw [eulerScalingOp_monomial, Finsupp.degree_apply, Finset.sum_smul]
    have hsub : s.support ⊆ f.vars := support_subset_vars_of_mem_support hs
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [X_mul_pderiv_monomial]
    · intro q _ hq
      have hqs : s q = 0 := Finsupp.notMem_support_iff.mp hq
      rw [X_mul_pderiv_monomial, hqs, zero_smul]
  conv_lhs => rw [← f.support_sum_monomial_coeff]
  rw [map_sum, Finset.sum_congr rfl hsupp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.mul_sum, ← map_sum, f.support_sum_monomial_coeff]

private theorem support_X_mul_variationalDeriv_subset [DecidableEq ι]
    (f : MvPolynomial (ι × ℕ) R) :
    Function.support (fun α : ι ↦ X (α, 0) * variationalDeriv R α f) ⊆
      (f.vars.image Prod.fst : Set ι) := by
  intro α hα
  rw [Finset.mem_coe, Finset.mem_image]
  by_contra hnot
  apply hα
  dsimp only
  have hv : variationalDeriv R α f = 0 := by
    rw [variationalDeriv_eq_sum_of_jetOrder_le R α le_rfl]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hnotmem : (α, p) ∉ f.vars := fun hm ↦ hnot ⟨(α, p), hm, rfl⟩
    rw [pderiv_eq_zero_of_notMem_vars hnotmem, map_zero]
  rw [hv, mul_zero]

/-- The Euler homotopy identity modulo total derivatives:
$E(f) - \sum_{\alpha} u_\alpha^{(0)} \delta_\alpha f \in \mathrm{im}(\partial)$. -/
theorem eulerScalingOp_sub_sum_variationalDeriv_mem_range_jetDeriv
    (f : MvPolynomial (ι × ℕ) R) :
    eulerScalingOp R ι f - ∑ᶠ α : ι, X (α, 0) * variationalDeriv R α f ∈
      LinearMap.range (jetDeriv R ι).toLinearMap := by
  classical
  set A := f.vars.image Prod.fst
  set N := jetOrder f
  have hfinsum :
      ∑ᶠ α : ι, X (α, 0) * variationalDeriv R α f =
        ∑ α ∈ A, X (α, 0) * variationalDeriv R α f :=
    finsum_eq_sum_of_support_subset _ (support_X_mul_variationalDeriv_subset f)
  have hE :
      eulerScalingOp R ι f =
        ∑ α ∈ A, ∑ p ∈ Finset.range (N + 1), X (α, p) * pderiv (α, p) f := by
    rw [eulerScalingOp_eq_sum_vars]
    have hsub : f.vars ⊆ A ×ˢ Finset.range (N + 1) := by
      intro q hq
      rw [Finset.mem_product, Finset.mem_range]
      exact ⟨Finset.mem_image.mpr ⟨q, hq, rfl⟩,
        Nat.lt_succ_of_le (le_jetOrder_of_mem_vars (α := q.1) (p := q.2) hq)⟩
    have hsum_eq :
        ∑ q ∈ f.vars, X q * pderiv q f =
          ∑ q ∈ A ×ˢ Finset.range (N + 1), X q * pderiv q f := by
      refine Finset.sum_subset hsub fun q _ hq ↦ ?_
      rw [pderiv_eq_zero_of_notMem_vars hq, mul_zero]
    rw [hsum_eq, Finset.sum_product]
  have hV :
      ∑ α ∈ A, X (α, 0) * variationalDeriv R α f =
        ∑ α ∈ A, ∑ p ∈ Finset.range (N + 1),
          X (α, 0) * ((-(jetDeriv R ι).toLinearMap) ^ p) (pderiv (α, p) f) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [variationalDeriv_eq_sum_of_jetOrder_le R α le_rfl, Finset.mul_sum]
  have hXpow : ∀ (α : ι) (p : ℕ),
      ((jetDeriv R ι).toLinearMap ^ p) (X (α, 0) : MvPolynomial (ι × ℕ) R) = X (α, p) := by
    intro α p
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ', mul_apply_eq_comp, Derivation.coeFn_coe, ih, jetDeriv_X]
  rw [hfinsum, hE, hV, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rw [← hXpow α p]
  exact iter_jetDeriv_mul_sub_mem_range_jetDeriv p (X (α, 0)) (pderiv (α, p) f)

/-- Exactness of the Euler–Lagrange complex over a commutative `ℚ`-algebra: a differential
polynomial lies in the kernel of all variational derivatives `variationalDeriv R α` if and only if
it differs from a scalar constant by a total derivative $\partial g$. -/
theorem forall_variationalDeriv_eq_zero_iff [Algebra ℚ R] {f : MvPolynomial (ι × ℕ) R} :
    (∀ α : ι, variationalDeriv R α f = 0) ↔
      ∃ c : R, f - C c ∈ LinearMap.range (jetDeriv R ι).toLinearMap := by
  constructor
  · intro hδ
    refine ⟨f.coeff 0, ?_⟩
    have hcomp : ∀ d : ℕ, 0 < d →
        homogeneousComponent d f ∈ LinearMap.range (jetDeriv R ι).toLinearMap := by
      intro d hd
      cases d with
      | zero => exact absurd hd (lt_irrefl 0)
      | succ k =>
        have hδk : ∀ α : ι, variationalDeriv R α (homogeneousComponent (k + 1) f) = 0 := by
          intro α
          rw [← variationalDeriv_homogeneousComponent R k α f, hδ α, map_zero]
        have hhom := eulerScalingOp_sub_sum_variationalDeriv_mem_range_jetDeriv
          (homogeneousComponent (k + 1) f)
        have hsum0 :
            (∑ᶠ α : ι, X (α, 0) * variationalDeriv R α (homogeneousComponent (k + 1) f)) = 0 := by
          simp only [hδk, mul_zero, finsum_zero]
        rw [hsum0, sub_zero,
          eulerScalingOp_of_isHomogeneous (homogeneousComponent_isHomogeneous (k + 1) f)] at hhom
        have hscale : ((k + 1 : ℕ) : R) • homogeneousComponent (k + 1) f ∈
            LinearMap.range (jetDeriv R ι).toLinearMap := by
          rwa [Nat.cast_smul_eq_nsmul]
        have hinv : IsUnit (((k + 1 : ℕ) : R)) := by
          have hq : IsUnit (((k + 1 : ℕ) : ℚ)) :=
            isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
          simpa only [map_natCast] using hq.map (algebraMap ℚ R)
        obtain ⟨u, hu⟩ := hinv
        have hmem := Submodule.smul_mem _ (u⁻¹ : Rˣ).val hscale
        rw [smul_smul, ← hu, Units.inv_mul, one_smul] at hmem
        exact hmem
    have hdecomp :
        f - C (f.coeff 0) =
          ∑ d ∈ (Finset.range (f.totalDegree + 1)).erase 0, homogeneousComponent d f := by
      have hsum := sum_homogeneousComponent f
      have h0mem : (0 : ℕ) ∈ Finset.range (f.totalDegree + 1) :=
        Finset.mem_range.mpr (Nat.succ_pos _)
      rw [← Finset.add_sum_erase _ _ h0mem, homogeneousComponent_zero] at hsum
      exact sub_eq_of_eq_add' hsum.symm
    rw [hdecomp]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    exact hcomp d (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hd))
  · rintro ⟨c, ⟨g, hg⟩⟩ α
    have hf : f = C c + jetDeriv R ι g := by
      rw [Derivation.coeFn_coe] at hg
      exact eq_add_of_sub_eq' hg.symm
    rw [hf, map_add, variationalDeriv_C, variationalDeriv_jetDeriv, zero_add]

end EulerScaling

/-! ### Section 4: Local functionals and hydrodynamic brackets -/

section LocalFunctional

variable (R : Type*) (ι : Type*) [CommRing R]

/-- The `R`-module of local functionals $\mathcal{F} = R[u_\alpha^{(p)}] / \mathrm{im}(\partial)$.
-/
abbrev LocalFunctional :=
  MvPolynomial (ι × ℕ) R ⧸ LinearMap.range (jetDeriv R ι).toLinearMap

/-- Canonical quotient projection $\int : R[u_\alpha^{(p)}] \to \mathcal{F}$ onto local
functionals. -/
noncomputable def localFunctionalMk :
    MvPolynomial (ι × ℕ) R →ₗ[R] LocalFunctional R ι :=
  (LinearMap.range (jetDeriv R ι).toLinearMap).mkQ

/-- Definitional equation for `PaperLib.MvPolynomial.localFunctionalMk`. -/
theorem localFunctionalMk_def :
    localFunctionalMk R ι = (LinearMap.range (jetDeriv R ι).toLinearMap).mkQ := by
  rfl

variable {ι}

@[simp, grind =]
theorem localFunctionalMk_jetDeriv (f : MvPolynomial (ι × ℕ) R) :
    localFunctionalMk R ι (jetDeriv R ι f) = 0 := by
  rw [localFunctionalMk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨f, rfl⟩

/-- Two differential polynomials define the same local functional if and only if their difference
is a total derivative. -/
theorem localFunctionalMk_eq_iff (f g : MvPolynomial (ι × ℕ) R) :
    localFunctionalMk R ι f = localFunctionalMk R ι g ↔
      f - g ∈ LinearMap.range (jetDeriv R ι).toLinearMap := by
  rw [localFunctionalMk_def, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]

/-- Integration by parts in the quotient module of local functionals:
$\int (\partial^p u) w = \int u (-\partial)^p w$. -/
theorem localFunctionalMk_iter_jetDeriv_mul (p : ℕ) (u w : MvPolynomial (ι × ℕ) R) :
    localFunctionalMk R ι (((jetDeriv R ι).toLinearMap ^ p) u * w) =
      localFunctionalMk R ι (u * ((-(jetDeriv R ι).toLinearMap) ^ p) w) :=
  (localFunctionalMk_eq_iff R _ _).mpr (iter_jetDeriv_mul_sub_mem_range_jetDeriv p u w)

/-- The Euler–Lagrange variational derivative descended to the module of local functionals
`LocalFunctional R ι`. -/
noncomputable def variationalDerivLocal (α : ι) :
    LocalFunctional R ι →ₗ[R] MvPolynomial (ι × ℕ) R :=
  Submodule.liftQ (LinearMap.range (jetDeriv R ι).toLinearMap) (variationalDeriv R α) <| by
    intro f hf
    obtain ⟨g, rfl⟩ := hf
    exact variationalDeriv_jetDeriv R α g

/-- Definitional equation for `PaperLib.MvPolynomial.variationalDerivLocal`. -/
theorem variationalDerivLocal_def (α : ι) :
    variationalDerivLocal R α =
      Submodule.liftQ (LinearMap.range (jetDeriv R ι).toLinearMap) (variationalDeriv R α)
        (fun _ ⟨g, hg⟩ ↦ hg ▸ variationalDeriv_jetDeriv R α g) := by
  rfl

@[simp, grind =]
theorem variationalDerivLocal_mk (α : ι) (f : MvPolynomial (ι × ℕ) R) :
    variationalDerivLocal R α (localFunctionalMk R ι f) = variationalDeriv R α f := by
  rfl

end LocalFunctional

section HydrodynamicBracket

variable {R ι : Type*} [CommRing R]

private theorem mkDerivation_eq_sum_pderiv (D : Derivation R (MvPolynomial (ι × ℕ) R)
    (MvPolynomial (ι × ℕ) R)) (g : MvPolynomial (ι × ℕ) R) :
    D g = ∑ q ∈ g.vars, D (X q) * pderiv q g := by
  classical
  have hmon : ∀ s ∈ g.support,
      D (monomial s (g.coeff s)) =
        ∑ q ∈ g.vars, D (X q) * pderiv q (monomial s (g.coeff s)) := by
    intro s hs
    have hD : D = mkDerivation R (fun q ↦ D (X q)) :=
      derivation_ext fun q ↦ (mkDerivation_X R (fun r ↦ D (X r)) q).symm
    conv_lhs => rw [hD, mkDerivation_monomial]
    have hsub : s.support ⊆ g.vars := support_subset_vars_of_mem_support hs
    rw [Finsupp.sum, Finset.smul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [pderiv_monomial, smul_eq_mul, ← smul_mul_assoc, smul_monomial, mul_comm (D (X q))]
      rfl
    · intro q _ hq
      have hqs : s q = 0 := Finsupp.notMem_support_iff.mp hq
      rw [pderiv_monomial, hqs, Nat.cast_zero, mul_zero, monomial_zero, mul_zero]
  conv_lhs => rw [← g.support_sum_monomial_coeff]
  rw [map_sum, Finset.sum_congr rfl hmon, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.mul_sum, ← map_sum, g.support_sum_monomial_coeff]

variable [Fintype ι]

/-- The hydrodynamic Poisson bracket associated to a constant matrix `η : ι → ι → R` on local
functionals:
$\{F, G\}_\eta = \int \sum_{\alpha, \beta} \eta_{\alpha\beta} \, \frac{\delta F}{\delta u_\alpha}
\, \partial \frac{\delta G}{\delta u_\beta}$. -/
noncomputable def hydrodynamicBracket (η : ι → ι → R) :
    LocalFunctional R ι →ₗ[R] LocalFunctional R ι →ₗ[R] LocalFunctional R ι :=
  LinearMap.mk₂ R
    (fun F G ↦ localFunctionalMk R ι
      (∑ α : ι, ∑ β : ι, η α β •
        (variationalDerivLocal R α F * jetDeriv R ι (variationalDerivLocal R β G))))
    (fun F₁ F₂ G ↦ by
      simp only [map_add, add_mul, smul_add, Finset.sum_add_distrib])
    (fun r F G ↦ by
      simp only [map_smul, smul_mul_assoc, smul_comm (η _ _) r, ← Finset.smul_sum])
    (fun F G₁ G₂ ↦ by
      simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib])
    (fun r F G ↦ by
      simp only [map_smul, Derivation.map_smul, mul_smul_comm, smul_comm (η _ _) r,
        ← Finset.smul_sum])

/-- Definitional evaluation formula for `PaperLib.MvPolynomial.hydrodynamicBracket`. -/
theorem hydrodynamicBracket_def (η : ι → ι → R) (F G : LocalFunctional R ι) :
    hydrodynamicBracket η F G =
      localFunctionalMk R ι
        (∑ α : ι, ∑ β : ι, η α β •
          (variationalDerivLocal R α F * jetDeriv R ι (variationalDerivLocal R β G))) := by
  rfl

@[simp, grind =]
theorem hydrodynamicBracket_mk (η : ι → ι → R) (f g : MvPolynomial (ι × ℕ) R) :
    hydrodynamicBracket η (localFunctionalMk R ι f) (localFunctionalMk R ι g) =
      localFunctionalMk R ι
        (∑ α : ι, ∑ β : ι, η α β •
          (variationalDeriv R α f * jetDeriv R ι (variationalDeriv R β g))) := by
  rfl

/-- The evolutionary Hamiltonian derivation associated to a constant matrix `η : ι → ι → R` and a
local functional `F : LocalFunctional R ι`, acting on generators by
$D_F(u_\alpha^{(n)}) =
\sum_\beta \eta_{\alpha\beta} \partial^{n+1} \frac{\delta F}{\delta u_\beta}$. -/
noncomputable def hydrodynamicDeriv (η : ι → ι → R) (F : LocalFunctional R ι) :
    Derivation R (MvPolynomial (ι × ℕ) R) (MvPolynomial (ι × ℕ) R) :=
  mkDerivation R fun q ↦
    ∑ β : ι, η q.1 β • ((jetDeriv R ι).toLinearMap ^ (q.2 + 1)) (variationalDerivLocal R β F)

/-- Definitional equation for `PaperLib.MvPolynomial.hydrodynamicDeriv`. -/
theorem hydrodynamicDeriv_def (η : ι → ι → R) (F : LocalFunctional R ι) :
    hydrodynamicDeriv η F =
      mkDerivation R (fun q : ι × ℕ ↦
        ∑ β : ι, η q.1 β •
          ((jetDeriv R ι).toLinearMap ^ (q.2 + 1)) (variationalDerivLocal R β F)) := by
  rfl

@[simp, grind =]
theorem hydrodynamicDeriv_X (η : ι → ι → R) (F : LocalFunctional R ι) (α : ι) (n : ℕ) :
    hydrodynamicDeriv η F (X (α, n)) =
      ∑ β : ι, η α β • ((jetDeriv R ι).toLinearMap ^ (n + 1)) (variationalDerivLocal R β F) :=
  mkDerivation_X R _ (α, n)

/-- The projection of the evolutionary derivation `hydrodynamicDeriv η F` applied to `g` into local
functionals coincides with the hydrodynamic bracket `{∫ g, F}_η`. -/
theorem localFunctionalMk_hydrodynamicDeriv (η : ι → ι → R) (F : LocalFunctional R ι)
    (g : MvPolynomial (ι × ℕ) R) :
    localFunctionalMk R ι (hydrodynamicDeriv η F g) =
      hydrodynamicBracket η (localFunctionalMk R ι g) F := by
  classical
  set N := jetOrder g
  have hsub : g.vars ⊆ Finset.univ ×ˢ Finset.range (N + 1) := by
    intro q hq
    rw [Finset.mem_product, Finset.mem_range]
    exact ⟨Finset.mem_univ q.1,
      Nat.lt_succ_of_le (le_jetOrder_of_mem_vars (α := q.1) (p := q.2) hq)⟩
  have hsum_eq :
      ∑ q ∈ g.vars, hydrodynamicDeriv η F (X q) * pderiv q g =
        ∑ q ∈ Finset.univ ×ˢ Finset.range (N + 1), hydrodynamicDeriv η F (X q) * pderiv q g := by
    refine Finset.sum_subset hsub fun q _ hq ↦ ?_
    rw [pderiv_eq_zero_of_notMem_vars hq, mul_zero]
  rw [mkDerivation_eq_sum_pderiv, hsum_eq, Finset.sum_product]
  simp only [map_sum, hydrodynamicDeriv_X, Finset.sum_mul, smul_mul_assoc, map_smul]
  rw [hydrodynamicBracket_def]
  simp only [variationalDerivLocal_mk, map_sum, map_smul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← Finset.smul_sum, variationalDeriv_eq_sum_of_jetOrder_le R α le_rfl, Finset.sum_mul,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hpow :
      ((jetDeriv R ι).toLinearMap ^ (n + 1)) (variationalDerivLocal R β F) =
        ((jetDeriv R ι).toLinearMap ^ n) (jetDeriv R ι (variationalDerivLocal R β F)) := by
    rw [pow_succ, mul_apply_eq_comp, Derivation.coeFn_coe]
  rw [hpow, localFunctionalMk_iter_jetDeriv_mul, mul_comm]

/-- For any symmetric constant matrix `η`, the hydrodynamic bracket is skew-symmetric:
$\{F, G\}_\eta = -\{G, F\}_\eta$. -/
theorem hydrodynamicBracket_skew {η : ι → ι → R} (hη : ∀ α β, η α β = η β α)
    (F G : LocalFunctional R ι) :
    hydrodynamicBracket η F G = -hydrodynamicBracket η G F := by
  rw [eq_neg_iff_add_eq_zero, hydrodynamicBracket_def, hydrodynamicBracket_def, ← map_add]
  have hswap :
      ∑ α : ι, ∑ β : ι,
        η α β • (variationalDerivLocal R α G * jetDeriv R ι (variationalDerivLocal R β F)) =
      ∑ α : ι, ∑ β : ι,
        η α β • (variationalDerivLocal R β G * jetDeriv R ι (variationalDerivLocal R α F)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hη α β]
  rw [hswap, ← Finset.sum_add_distrib]
  have hinner :
      ∑ α : ι,
        (∑ β : ι, η α β •
            (variationalDerivLocal R α F * jetDeriv R ι (variationalDerivLocal R β G)) +
          ∑ β : ι, η α β •
            (variationalDerivLocal R β G * jetDeriv R ι (variationalDerivLocal R α F))) =
      jetDeriv R ι
        (∑ α : ι, ∑ β : ι,
          η α β • (variationalDerivLocal R α F * variationalDerivLocal R β G)) := by
    simp only [map_sum, Derivation.map_smul, jetDeriv_mul, ← Finset.sum_add_distrib, ← smul_add]
  rw [hinner, localFunctionalMk_jetDeriv]

/-- Over a commutative `ℚ`-algebra, the hydrodynamic bracket of any symmetric constant matrix
vanishes identically on the diagonal: $\{F, F\}_\eta = 0$. -/
theorem hydrodynamicBracket_self [Algebra ℚ R] {η : ι → ι → R} (hη : ∀ α β, η α β = η β α)
    (F : LocalFunctional R ι) :
    hydrodynamicBracket η F F = 0 := by
  have hskew := hydrodynamicBracket_skew hη F F
  have h2 : (2 : R) • hydrodynamicBracket η F F = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hskew
  have h2_unit : IsUnit (2 : R) := by
    have hq : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using hq.map (algebraMap ℚ R)
  obtain ⟨u, hu⟩ := h2_unit
  have h3 := congrArg ((u⁻¹ : Rˣ).val • ·) h2
  simpa [smul_smul, ← hu] using h3

end HydrodynamicBracket

/-! ### Section 5: Non-vacuity and sharpness witnesses over `ℚ` -/

section Witnesses

private theorem jetOrder_X_pow_le {α : Unit} {p k : ℕ} :
    jetOrder (X (α, p) ^ k : MvPolynomial (Unit × ℕ) ℚ) ≤ p := by
  rw [jetOrder_def]
  refine Finset.sup_le fun q hq ↦ ?_
  have hq' := vars_pow (X (α, p) : MvPolynomial (Unit × ℕ) ℚ) k hq
  rw [vars_X, Finset.mem_singleton] at hq'
  rw [hq']

/-- Positive witness: `jetDeriv` is nontrivial on `MvPolynomial (Unit × ℕ) ℚ`. -/
theorem jetDeriv_X_zero_ne_zero_rat :
    jetDeriv ℚ Unit (X ((), 0)) ≠ 0 := by
  rw [jetDeriv_X]
  exact X_ne_zero ((), 1)

/-- Positive witness: the variational derivative of $(u^{(0)})^2$ is $2 u^{(0)} \neq 0$. -/
theorem variationalDeriv_X_sq_ne_zero_rat :
    variationalDeriv ℚ () (X ((), 0) ^ 2 : MvPolynomial (Unit × ℕ) ℚ) ≠ 0 := by
  rw [variationalDeriv_eq_sum_of_jetOrder_le ℚ () jetOrder_X_pow_le, Finset.sum_range_one]
  simp only [pow_zero, one_apply_eq_self, pderiv_pow, pderiv_X_self, mul_one, Nat.cast_ofNat,
    show 2 - 1 = 1 from rfl, pow_one]
  intro hzero
  have hcoeff := congrArg (fun p : MvPolynomial (Unit × ℕ) ℚ ↦ p.coeff (single ((), 0) 1)) hzero
  rw [show (2 : MvPolynomial (Unit × ℕ) ℚ) * X ((), 0) = C (2 : ℚ) * X ((), 0) by
    rw [map_ofNat]] at hcoeff
  simp [coeff_C_mul, coeff_X] at hcoeff

/-- Positive witness: the local functional $\int u^{(0)}$ is nonzero over `ℚ`. -/
theorem localFunctionalMk_X_zero_ne_zero_rat :
    localFunctionalMk ℚ Unit (X ((), 0)) ≠ 0 := by
  intro h
  have h0 := congrArg (variationalDerivLocal ℚ ()) h
  simp only [variationalDerivLocal_mk, variationalDeriv_X, map_zero] at h0
  exact one_ne_zero h0

/-- Positive witness: the hydrodynamic bracket of $\int (u^{(0)})^3$ and $\int (u^{(1)})^2$
with unit metric over `ℚ` is nonzero. -/
theorem hydrodynamicBracket_ne_zero_rat :
    hydrodynamicBracket (R := ℚ) (fun _ _ : Unit ↦ (1 : ℚ))
      (localFunctionalMk ℚ Unit (X ((), 0) ^ 3))
      (localFunctionalMk ℚ Unit (X ((), 1) ^ 2)) ≠ 0 := by
  have hδ3 : variationalDeriv ℚ () (X ((), 0) ^ 3 : MvPolynomial (Unit × ℕ) ℚ) =
      3 * X ((), 0) ^ 2 := by
    rw [variationalDeriv_eq_sum_of_jetOrder_le ℚ () jetOrder_X_pow_le]
    simp
  have hδ2 : variationalDeriv ℚ () (X ((), 1) ^ 2 : MvPolynomial (Unit × ℕ) ℚ) =
      -(2 * X ((), 2)) := by
    rw [variationalDeriv_eq_sum_of_jetOrder_le ℚ () jetOrder_X_pow_le,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, one_apply_eq_self, LinearMap.neg_apply, Derivation.coeFn_coe,
      pderiv_pow, pderiv_X_self, pderiv_X_of_ne (show ((), 1) ≠ ((), 0) by decide),
      mul_zero, mul_one, zero_add, Nat.cast_ofNat, show 2 - 1 = 1 from rfl]
    rw [show (2 : MvPolynomial (Unit × ℕ) ℚ) * X ((), 1) = (2 : ℚ) • X ((), 1) by
      rw [← C_mul', map_ofNat], (jetDeriv ℚ Unit).map_smul, jetDeriv_X, ← C_mul', map_ofNat]
  rw [hydrodynamicBracket_mk]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_smul, hδ3, hδ2]
  intro hzero
  have hδ := congrArg (variationalDerivLocal ℚ ()) hzero
  simp only [variationalDerivLocal_mk, map_zero] at hδ
  have hjd : jetDeriv ℚ Unit (-(2 * X ((), 2) : MvPolynomial (Unit × ℕ) ℚ)) = -(2 * X ((), 3)) := by
    rw [map_neg, show (2 : MvPolynomial (Unit × ℕ) ℚ) * X ((), 2) = (2 : ℚ) • X ((), 2) by
      rw [← C_mul', map_ofNat], (jetDeriv ℚ Unit).map_smul, jetDeriv_X, ← C_mul', map_ofNat]
  have hprod :
      (3 * X ((), 0) ^ 2) * (-(2 * X ((), 3)) : MvPolynomial (Unit × ℕ) ℚ) =
        (-6 : ℚ) • (X ((), 0) ^ 2 * X ((), 3)) := by
    rw [← C_mul', map_neg, map_ofNat]
    ring
  rw [hjd, hprod, map_smul] at hδ
  have hordp : jetOrder (X ((), 0) ^ 2 * X ((), 3) : MvPolynomial (Unit × ℕ) ℚ) ≤ 3 := by
    classical
    rw [jetOrder_def]
    refine Finset.sup_le fun q hq ↦ ?_
    rcases Finset.mem_union.mp (vars_mul _ _ hq) with hq1 | hq2
    · exact le_trans (le_jetOrder_of_mem_vars (α := q.1) (p := q.2) hq1)
        (le_trans jetOrder_X_pow_le (by omega))
    · rw [vars_X, Finset.mem_singleton] at hq2
      rw [hq2]
  have hδp :
      variationalDeriv ℚ () (X ((), 0) ^ 2 * X ((), 3) : MvPolynomial (Unit × ℕ) ℚ) =
        2 * X ((), 0) * X ((), 3) -
          ((jetDeriv ℚ Unit).toLinearMap ^ 3) (X ((), 0) ^ 2) := by
    rw [variationalDeriv_eq_sum_of_jetOrder_le ℚ () hordp,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hp0 : pderiv ((), 0) (X ((), 0) ^ 2 * X ((), 3) : MvPolynomial (Unit × ℕ) ℚ) =
        2 * X ((), 0) * X ((), 3) := by
      simp [pderiv_X_of_ne (show ((), 3) ≠ ((), 0) by decide)]
      ring
    have hp1 : pderiv ((), 1) (X ((), 0) ^ 2 * X ((), 3) : MvPolynomial (Unit × ℕ) ℚ) = 0 := by
      simp [pderiv_X_of_ne (show ((), 0) ≠ ((), 1) by decide),
        pderiv_X_of_ne (show ((), 3) ≠ ((), 1) by decide)]
    have hp2 : pderiv ((), 2) (X ((), 0) ^ 2 * X ((), 3) : MvPolynomial (Unit × ℕ) ℚ) = 0 := by
      simp [pderiv_X_of_ne (show ((), 0) ≠ ((), 2) by decide),
        pderiv_X_of_ne (show ((), 3) ≠ ((), 2) by decide)]
    have hp3 : pderiv ((), 3) (X ((), 0) ^ 2 * X ((), 3) : MvPolynomial (Unit × ℕ) ℚ) =
        X ((), 0) ^ 2 := by
      simp [pderiv_X_of_ne (show ((), 0) ≠ ((), 3) by decide)]
    have hneg3 : ((-(jetDeriv ℚ Unit).toLinearMap) ^ 3) (X ((), 0) ^ 2) =
        -(((jetDeriv ℚ Unit).toLinearMap ^ 3) (X ((), 0) ^ 2)) := by
      rw [neg_pow, show (-1 : Module.End ℚ (MvPolynomial (Unit × ℕ) ℚ)) ^ 3 = -1 by
        simp [pow_succ], neg_one_mul, LinearMap.neg_apply]
    rw [hp0, hp1, hp2, hp3, map_zero, map_zero, add_zero, add_zero, pow_zero, one_apply_eq_self,
      hneg3, sub_eq_add_neg]
  have hpow3 :
      ((jetDeriv ℚ Unit).toLinearMap ^ 3) (X ((), 0) ^ 2 : MvPolynomial (Unit × ℕ) ℚ) =
        2 * X ((), 0) * X ((), 3) + 6 * X ((), 1) * X ((), 2) := by
    have hD2 : ∀ a b : MvPolynomial (Unit × ℕ) ℚ,
        jetDeriv ℚ Unit (2 * a * b) = 2 * (a * jetDeriv ℚ Unit b + b * jetDeriv ℚ Unit a) := by
      intro a b
      rw [mul_assoc, show (2 : MvPolynomial (Unit × ℕ) ℚ) * (a * b) = (2 : ℚ) • (a * b) by
        rw [← C_mul', map_ofNat], (jetDeriv ℚ Unit).map_smul, jetDeriv_mul, ← C_mul', map_ofNat]
    have h1 : jetDeriv ℚ Unit (X ((), 0) ^ 2 : MvPolynomial (Unit × ℕ) ℚ) =
        2 * X ((), 0) * X ((), 1) := by
      rw [sq, jetDeriv_mul, jetDeriv_X]; ring
    have h2 : jetDeriv ℚ Unit (2 * X ((), 0) * X ((), 1) : MvPolynomial (Unit × ℕ) ℚ) =
        2 * X ((), 1) * X ((), 1) + 2 * X ((), 0) * X ((), 2) := by
      rw [hD2, jetDeriv_X, jetDeriv_X]; ring
    have h3 : jetDeriv ℚ Unit
        (2 * X ((), 1) * X ((), 1) + 2 * X ((), 0) * X ((), 2) : MvPolynomial (Unit × ℕ) ℚ) =
        2 * X ((), 0) * X ((), 3) + 6 * X ((), 1) * X ((), 2) := by
      rw [map_add, hD2, hD2, jetDeriv_X, jetDeriv_X, jetDeriv_X]; ring
    calc
      ((jetDeriv ℚ Unit).toLinearMap ^ 3) (X ((), 0) ^ 2)
          = jetDeriv ℚ Unit (jetDeriv ℚ Unit (jetDeriv ℚ Unit (X ((), 0) ^ 2))) := by
            simp [pow_succ']
      _ = 2 * X ((), 0) * X ((), 3) + 6 * X ((), 1) * X ((), 2) := by
            rw [h1, h2, h3]
  rw [hδp, hpow3] at hδ
  have hsimp :
      (-6 : ℚ) • (2 * X ((), 0) * X ((), 3) -
        (2 * X ((), 0) * X ((), 3) + 6 * X ((), 1) * X ((), 2))) =
      monomial (single ((), 1) 1 + single ((), 2) 1) (36 : ℚ) := by
    have hmon : C (36 : ℚ) * (X ((), 1) * X ((), 2) : MvPolynomial (Unit × ℕ) ℚ) =
        monomial (single ((), 1) 1 + single ((), 2) 1) (36 : ℚ) := by
      rw [X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
    rw [← hmon, ← C_mul', map_neg, map_ofNat, map_ofNat]
    ring
  rw [hsimp] at hδ
  have hcoeff := congrArg
    (fun p : MvPolynomial (Unit × ℕ) ℚ ↦ p.coeff (single ((), 1) 1 + single ((), 2) 1)) hδ
  rw [coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  norm_num at hcoeff

/-- Negative witness: `variationalDeriv` vanishes on the total derivative
$u^{(1)} = \partial u^{(0)}$. -/
theorem variationalDeriv_X_one_eq_zero_rat :
    variationalDeriv ℚ () (X ((), 1) : MvPolynomial (Unit × ℕ) ℚ) = 0 := by
  simp

/-- Negative witness: the local functional $\int u^{(1)}$ vanishes in `LocalFunctional ℚ Unit`. -/
theorem localFunctionalMk_X_one_eq_zero_rat :
    localFunctionalMk ℚ Unit (X ((), 1)) = 0 := by
  rw [← jetDeriv_X (R := ℚ) () 0, localFunctionalMk_jetDeriv]

end Witnesses

end PaperLib.MvPolynomial

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.Combinatorics.Young.Corner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Diagonal Derivation of Alternants and Schur Polynomials

The **diagonal derivation** $D = \sum_{i \in \sigma} \partial / \partial X_i$ on the multivariate
polynomial ring $R[X_i : i \in \sigma]$ differentiates along the diagonal direction $(1, \dots, 1)$
and acts naturally on alternants and Schur polynomials:

1. **Diagonal derivation**: `TauCeti.diagDeriv` bundles $\sum_{i \in \sigma} \partial_i$ as an
   $R$-derivation of `MvPolynomial σ R` over any commutative semiring `R`, satisfying the evaluation
   rules on generators and constants, naturality under coefficient ring homomorphisms and variable
   renamings, and the finite-product Leibniz rule.
2. **Action on alternants**: on any alternant $a_\alpha = \det(X_i^{\alpha_j})$, `diagDeriv`
   lowers one exponent at a time weighted by that exponent (`TauCeti.diagDeriv_alternant`). It
   annihilates the Vandermonde staircase alternant $a_\delta$
   (`TauCeti.diagDeriv_alternant_staircase`) and maps $a_{\mu + \delta}$ to
   $\sum_{c \in \mathrm{corners}(\mu)} (N + \mathrm{content}(c)) \, a_{(\mu \setminus c) + \delta}$
   (`TauCeti.diagDeriv_alternant_betaNumber`).
3. **Diagonal derivative of Schur polynomials**: combining Jacobi's bialternant identity with
   cancellation of the nonzero staircase alternant over $\mathbb{Z}$ and specializing along
   $\mathbb{Z} \to R$ gives the unconditional identity
   $D(s_\mu) = \sum_{c \in \mathrm{corners}(\mu)} (N + \mathrm{content}(c)) \, s_{\mu \setminus c}$
   for every Young diagram $\mu$ and every commutative ring $R$
   (`TauCeti.diagDeriv_diagramSchurPoly`), with no row-count restriction, together with its
   arbitrary-alphabet partition form (`TauCeti.diagDeriv_schurPoly`).
4. **Real directional derivative and translation positivity**: over $\mathbb{R}$,
   $\frac{d}{dt} f(x_1 + t, \dots, x_N + t) = (D f)(x_1 + t, \dots, x_N + t)$
   (`TauCeti.hasDerivAt_eval_add_const`), yielding an explicit corner-sum derivative formula for
   $t \mapsto s_\mu(x + t \mathbf{1})$
   (`TauCeti.hasDerivAt_eval_diagramSchurPoly_add_const`).
   By strong induction on $|\mu|$ and the mean value theorem, if $s_\nu(x) \ge 0$ for all
   $\nu \le \mu$, then $t \mapsto s_\mu(x + t \mathbf{1})$ is monotone on $[0, \infty)$
   (`TauCeti.monotoneOn_eval_diagramSchurPoly_add_const`), nonnegative for $t \ge 0$
   (`TauCeti.eval_diagramSchurPoly_add_const_nonneg`), and strictly positive for $t > 0$ whenever
   $\mu$ has at most $N$ rows (`TauCeti.eval_diagramSchurPoly_add_const_pos`).
5. **Concrete witness**: an explicit calculation on the hook shape $(3, 1)$ verifies its corners,
   cell contents, and the diagonal derivative formula in $N$ variables over any commutative ring.

## Main declarations

- `TauCeti.diagDeriv`, `TauCeti.diagDeriv_def`, `TauCeti.diagDeriv_apply`, `TauCeti.diagDeriv_X`,
  `TauCeti.diagDeriv_C`, `TauCeti.diagDeriv_map`, `TauCeti.diagDeriv_rename`,
  `TauCeti.diagDeriv_prod`: the diagonal derivation and its algebraic API.
- `TauCeti.diagDeriv_alternant`, `TauCeti.diagDeriv_alternant_staircase`,
  `TauCeti.diagDeriv_alternant_betaNumber`: action of `diagDeriv` on general, staircase, and
  beta-number alternants.
- `TauCeti.diagDeriv_diagramSchurPoly`, `TauCeti.diagDeriv_schurPoly`: unconditional diagonal
  derivative formulas for Young-diagram and partition Schur polynomials.
- `TauCeti.hasDerivAt_eval_add_const`, `TauCeti.hasDerivAt_eval_diagramSchurPoly_add_const`,
  `TauCeti.monotoneOn_eval_diagramSchurPoly_add_const`,
  `TauCeti.eval_diagramSchurPoly_add_const_ge`,
  `TauCeti.eval_diagramSchurPoly_add_const_nonneg`,
  `TauCeti.eval_diagramSchurPoly_add_const_pos`: real diagonal derivatives and positive-translation
  monotonicity/positivity of Schur polynomials.
- `TauCeti.diagDeriv_diagramSchurPoly_three_one`: non-vacuity concrete witness on $(3, 1)$.
-/

public section

namespace TauCeti

open Finset MvPolynomial

/-! ### Diagonal Derivation -/

section DiagDeriv

variable (σ R : Type*) [Fintype σ] [CommSemiring R]

/-- The **diagonal derivation** $D = \sum_{i \in \sigma} \partial / \partial X_i$ on
`MvPolynomial σ R`, differentiating along the all-ones direction. -/
noncomputable def diagDeriv : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  ∑ i : σ, MvPolynomial.pderiv i

/-- Definitional unfolding of `TauCeti.diagDeriv` as the sum of partial derivatives. -/
theorem diagDeriv_def : diagDeriv σ R = ∑ i : σ, MvPolynomial.pderiv i :=
  (rfl)

variable {σ R}

/-- Applying `TauCeti.diagDeriv` to a polynomial sums all of its partial derivatives. -/
theorem diagDeriv_apply (f : MvPolynomial σ R) :
    diagDeriv σ R f = ∑ i : σ, MvPolynomial.pderiv i f := by
  change ((∑ i : σ, MvPolynomial.pderiv (R := R) i :
      Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R) f = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

/-- The diagonal derivation sends every variable `X i` to `1`. -/
@[simp]
theorem diagDeriv_X (i : σ) : diagDeriv σ R (X i : MvPolynomial σ R) = 1 := by
  classical
  rw [diagDeriv_apply, Finset.sum_eq_single i]
  · exact MvPolynomial.pderiv_X_self i
  · intro j _ hji
    exact MvPolynomial.pderiv_X_of_ne hji.symm
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The diagonal derivation annihilates every constant polynomial `C r`. -/
theorem diagDeriv_C (r : R) : diagDeriv σ R (C r : MvPolynomial σ R) = 0 :=
  MvPolynomial.derivation_C (diagDeriv σ R) r

/-- The diagonal derivation commutes with pushing forward coefficients along a ring homomorphism. -/
theorem diagDeriv_map {S : Type*} [CommSemiring S] (φ : R →+* S) (f : MvPolynomial σ R) :
    diagDeriv σ S (MvPolynomial.map φ f) = MvPolynomial.map φ (diagDeriv σ R f) := by
  rw [diagDeriv_apply, diagDeriv_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ MvPolynomial.pderiv_map

/-- The diagonal derivation commutes with renaming variables along an equivalence of alphabets. -/
theorem diagDeriv_rename {τ : Type*} [Fintype τ] (e : σ ≃ τ) (f : MvPolynomial σ R) :
    diagDeriv τ R (MvPolynomial.rename e f) = MvPolynomial.rename e (diagDeriv σ R f) := by
  rw [diagDeriv_apply, diagDeriv_apply, map_sum, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun i _ ↦ MvPolynomial.pderiv_rename e.injective i f

/-- The finite-product Leibniz rule for the diagonal derivation. -/
theorem diagDeriv_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → MvPolynomial σ R) :
    diagDeriv σ R (∏ j ∈ s, g j) =
      ∑ j ∈ s, (∏ k ∈ s.erase j, g k) * diagDeriv σ R (g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, (diagDeriv σ R).leibniz, smul_eq_mul, smul_eq_mul, ih,
      Finset.mul_sum, Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
    have ha_er : a ∉ s.erase j := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert ha_er, mul_assoc]

end DiagDeriv

/-! ### Action of `diagDeriv` on Alternants -/

section Alternants

/-- **Action of the diagonal derivation on an alternant**: differentiating $a_\alpha$ along the
diagonal lowers each exponent $\alpha_j$ by one in turn, weighted by $\alpha_j$. -/
theorem diagDeriv_alternant {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] (α : σ → ℕ) :
    diagDeriv σ R (alternant σ R α) =
      ∑ j : σ, α j • alternant σ R (Function.update α j (α j - 1)) := by
  rw [alternant_eq_sum, map_sum]
  have hterm : ∀ τ : Equiv.Perm σ,
      diagDeriv σ R (Equiv.Perm.sign τ • ∏ i : σ, (X (τ i) : MvPolynomial σ R) ^ α i) =
        ∑ j : σ, α j • (Equiv.Perm.sign τ •
          ∏ i : σ, (X (τ i) : MvPolynomial σ R) ^ Function.update α j (α j - 1) i) := by
    intro τ
    rw [Units.smul_def, map_zsmul, diagDeriv_prod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(diagDeriv σ R).leibniz_pow, diagDeriv_X, smul_eq_mul, mul_one, mul_smul_comm,
      ← Units.smul_def, smul_comm (Equiv.Perm.sign τ) (α j)]
    congr 2
    rw [mul_comm, ← Finset.mul_prod_erase Finset.univ
      (fun k ↦ (X (τ k) : MvPolynomial σ R) ^ Function.update α j (α j - 1) k) (Finset.mem_univ j),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [alternant_eq_sum, Finset.smul_sum]

/-- The diagonal derivation annihilates the Vandermonde staircase alternant $a_\delta$. -/
theorem diagDeriv_alternant_staircase (N : ℕ) (R : Type*) [CommRing R] :
    diagDeriv (Fin N) R (alternant (Fin N) R (fun j ↦ N - 1 - (j : ℕ))) = 0 := by
  rw [diagDeriv_alternant]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hlast : (j : ℕ) + 1 = N
  · have hzero : N - 1 - (j : ℕ) = 0 := by omega
    rw [hzero, zero_smul]
  · have hlt : (j : ℕ) + 1 < N := by omega
    let j' : Fin N := ⟨(j : ℕ) + 1, hlt⟩
    have hne : j' ≠ j := by
      intro h
      have := congrArg Fin.val h
      dsimp only [j'] at this
      omega
    have hnotinj : ¬ Function.Injective
        (Function.update (fun k : Fin N ↦ N - 1 - (k : ℕ)) j (N - 1 - (j : ℕ) - 1)) := by
      intro hinj
      apply hne
      apply hinj
      rw [Function.update_of_ne hne, Function.update_self]
      dsimp only [j']
      omega
    rw [alternant_eq_zero_of_not_injective hnotinj, smul_zero]

/-- For a Young diagram `μ` with at most `N` rows, if row `j` does not end at a corner of `μ`, then
lowering the `j`-th beta-number by one either scales by zero or collides with the `(j + 1)`-st
beta-number, so its alternant term vanishes. -/
private theorem betaNumber_update_alternant_eq_zero {N : ℕ} {R : Type*} [CommRing R]
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N) {j : Fin N}
    (hj : ¬ ∃ c ∈ μ.corners, c.1 = (j : ℕ)) :
    μ.betaNumber N j •
      alternant (Fin N) R
        (Function.update (fun k : Fin N ↦ μ.betaNumber N k) j (μ.betaNumber N j - 1)) = 0 := by
  have hcollide : ∀ hlt : (j : ℕ) + 1 < N, μ.rowLen ((j : ℕ) + 1) = μ.rowLen j →
      alternant (Fin N) R
        (Function.update (fun k : Fin N ↦ μ.betaNumber N k) j (μ.betaNumber N j - 1)) = 0 := by
    intro hlt hrow
    let j' : Fin N := ⟨(j : ℕ) + 1, hlt⟩
    have hne : j' ≠ j := by
      intro h
      have := congrArg Fin.val h
      dsimp only [j'] at this
      omega
    refine alternant_eq_zero_of_not_injective fun hinj ↦ hne (hinj ?_)
    rw [Function.update_of_ne hne, Function.update_self]
    simp only [YoungDiagram.betaNumber_def, j', hrow]
    omega
  by_cases hrow0 : μ.rowLen j = 0
  · by_cases hlast : (j : ℕ) + 1 = N
    · have hb0 : μ.betaNumber N j = 0 := by
        simp only [YoungDiagram.betaNumber_def, hrow0]; omega
      rw [hb0, zero_smul]
    · have hlt : (j : ℕ) + 1 < N := by omega
      have hnext0 : μ.rowLen ((j : ℕ) + 1) = 0 :=
        Nat.eq_zero_of_le_zero (hrow0 ▸ μ.rowLen_anti j ((j : ℕ) + 1) (Nat.le_succ _))
      rw [hcollide hlt (hnext0.trans hrow0.symm), smul_zero]
  · have hpos : 0 < μ.rowLen j := Nat.pos_of_ne_zero hrow0
    let c : ℕ × ℕ := ((j : ℕ), μ.rowLen j - 1)
    have hc_mem : c ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hc_right : (c.1, c.2 + 1) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]; dsimp only [c]; omega
    have hc_not_corner : ¬ μ.IsCorner c := fun hc ↦
      hj ⟨c, YoungDiagram.mem_corners.mpr hc, rfl⟩
    have hc_below : (c.1 + 1, c.2) ∈ μ := by
      by_contra hnb
      exact hc_not_corner ((YoungDiagram.isCorner_def μ c).mpr ⟨hc_mem, hc_right, hnb⟩)
    have hrow_ge : μ.rowLen j ≤ μ.rowLen ((j : ℕ) + 1) := by
      have := YoungDiagram.mem_iff_lt_rowLen.mp hc_below; dsimp only [c] at this; omega
    have hrow_eq : μ.rowLen ((j : ℕ) + 1) = μ.rowLen j :=
      le_antisymm (μ.rowLen_anti j ((j : ℕ) + 1) (Nat.le_succ _)) hrow_ge
    have hlt : (j : ℕ) + 1 < N :=
      (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))).trans_le
        hμ
    rw [hcollide hlt hrow_eq, smul_zero]

/-- **Action of the diagonal derivation on a beta-number alternant**: for a Young diagram `μ` with
at most `N` rows, applying `diagDeriv` to the beta-number alternant $a_{\mu + \delta}$ sums
$(N + \mathrm{content}(c)) \, a_{(\mu \setminus c) + \delta}$ over all corners $c$ of $\mu$. -/
theorem diagDeriv_alternant_betaNumber (N : ℕ) (R : Type*) [CommRing R]
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ N) :
    diagDeriv (Fin N) R (alternant (Fin N) R (fun j ↦ μ.betaNumber N j)) =
      ∑ c ∈ μ.corners, ((N : ℤ) + YoungDiagram.cellContent c) •
        alternant (Fin N) R (fun j ↦ (μ.erase c).betaNumber N j) := by
  rw [diagDeriv_alternant]
  let P : Fin N → Prop := fun j ↦ ∃ c ∈ μ.corners, c.1 = (j : ℕ)
  classical
  have hfilt :
      ∑ j : Fin N,
          μ.betaNumber N j •
            alternant (Fin N) R
              (Function.update (fun k : Fin N ↦ μ.betaNumber N k) j (μ.betaNumber N j - 1)) =
        ∑ j ∈ Finset.univ.filter P,
          μ.betaNumber N j •
            alternant (Fin N) R
              (Function.update (fun k : Fin N ↦ μ.betaNumber N k) j (μ.betaNumber N j - 1)) := by
    refine (Finset.sum_filter_of_ne fun j _ hne ↦ ?_).symm
    by_contra hnotP
    exact hne (betaNumber_update_alternant_eq_zero hμ hnotP)
  rw [hfilt]
  symm
  refine Finset.sum_bij
    (fun c hc ↦ (⟨c.1, (YoungDiagram.mem_corners.mp hc).fst_lt_colLen_zero.trans_le hμ⟩ : Fin N))
    (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, rfl⟩)
    (fun c₁ hc₁ c₂ hc₂ heq ↦
      (YoungDiagram.mem_corners.mp hc₁).eq_of_fst_eq (YoungDiagram.mem_corners.mp hc₂)
        (congrArg Fin.val heq))
    (fun j hj ↦ by
      obtain ⟨c, hc, hcj⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨c, hc, Fin.ext hcj⟩)
    (fun c hc ↦ ?_)
  have hcor : μ.IsCorner c := YoungDiagram.mem_corners.mp hc
  have hc1_lt : c.1 < N := hcor.fst_lt_colLen_zero.trans_le hμ
  have hrow_c : μ.rowLen c.1 = c.2 + 1 := hcor.rowLen_eq_snd_add_one
  have hcoeff : ((N : ℤ) + YoungDiagram.cellContent c) = (μ.betaNumber N c.1 : ℤ) := by
    simp only [YoungDiagram.cellContent_def, YoungDiagram.betaNumber_def, hrow_c]; omega
  rw [hcoeff, natCast_zsmul]
  congr 2
  funext k
  by_cases hk : k = ⟨c.1, hc1_lt⟩
  · subst hk
    rw [Function.update_self]
    simp only [YoungDiagram.betaNumber_def, hcor.rowLen_erase, ite_true, hrow_c]; omega
  · have hkval : c.1 ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
    rw [Function.update_of_ne hk]
    simp only [YoungDiagram.betaNumber_def, hcor.rowLen_erase, hkval, ite_false]

end Alternants

/-! ### Diagonal Derivative of Schur Polynomials -/

section SchurDerivative

/-- Integer case of `TauCeti.diagDeriv_diagramSchurPoly`. -/
private theorem diagDeriv_diagramSchurPoly_int (N : ℕ) (μ : YoungDiagram) :
    diagDeriv (Fin N) ℤ (diagramSchurPoly N ℤ μ) =
      ∑ c ∈ μ.corners, ((N : ℤ) + YoungDiagram.cellContent c) •
        diagramSchurPoly N ℤ (μ.erase c) := by
  by_cases hμ : μ.colLen 0 ≤ N
  · have hbi := congrArg (diagDeriv (Fin N) ℤ) (diagramSchurPoly_mul_alternant (R := ℤ) N μ hμ)
    rw [(diagDeriv (Fin N) ℤ).leibniz, smul_eq_mul, smul_eq_mul,
      diagDeriv_alternant_staircase, mul_zero, zero_add,
      diagDeriv_alternant_betaNumber N ℤ μ hμ, mul_comm] at hbi
    have hrhs :
        ∑ c ∈ μ.corners, ((N : ℤ) + YoungDiagram.cellContent c) •
            alternant (Fin N) ℤ (fun j ↦ (μ.erase c).betaNumber N j) =
          (∑ c ∈ μ.corners, ((N : ℤ) + YoungDiagram.cellContent c) •
              diagramSchurPoly N ℤ (μ.erase c)) *
            alternant (Fin N) ℤ (fun j ↦ N - 1 - (j : ℕ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcor : μ.IsCorner c := YoungDiagram.mem_corners.mp hc
      have hcol : (μ.erase c).colLen 0 ≤ N := by rw [hcor.colLen_erase]; split_ifs <;> omega
      rw [← diagramSchurPoly_mul_alternant (R := ℤ) N (μ.erase c) hcol, smul_mul_assoc]
    rw [hrhs] at hbi
    exact mul_right_cancel₀ (alternant_ne_zero_of_injective (injective_staircase N)) hbi
  · have hlt : N < μ.colLen 0 := not_le.mp hμ
    rw [diagramSchurPoly_eq_zero_of_lt_colLen hlt, map_zero]
    symm
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hcor : μ.IsCorner c := YoungDiagram.mem_corners.mp hc
    by_cases hc2 : c.2 = 0
    · by_cases hgt : N + 1 < μ.colLen 0
      · have hcol : N < (μ.erase c).colLen 0 := by
          rw [hcor.colLen_erase, ite_eq_left_iff.mpr (fun h ↦ absurd hc2 h)]; omega
        rw [diagramSchurPoly_eq_zero_of_lt_colLen hcol, smul_zero]
      · have hc1 : c.1 = N := by
          have := hcor.colLen_eq_fst_add_one; rw [hc2] at this; omega
        have hzero : (N : ℤ) + YoungDiagram.cellContent c = 0 := by
          simp only [YoungDiagram.cellContent_def, hc1, hc2]; omega
        rw [hzero, zero_smul]
    · have hcol : N < (μ.erase c).colLen 0 := by
        rw [hcor.colLen_erase, ite_eq_right_iff.mpr (fun h ↦ absurd h hc2)]; exact hlt
      rw [diagramSchurPoly_eq_zero_of_lt_colLen hcol, smul_zero]

/-- **Unconditional diagonal derivative of a Schur polynomial**: over any commutative ring `R` and
for any Young diagram `μ` (without any row-count hypothesis),
$\sum_{i < N} \frac{\partial s_\mu}{\partial X_i} =
\sum_{c \in \mathrm{corners}(\mu)} (N + \mathrm{content}(c)) \, s_{\mu \setminus c}$. -/
theorem diagDeriv_diagramSchurPoly (N : ℕ) (R : Type*) [CommRing R] (μ : YoungDiagram) :
    diagDeriv (Fin N) R (diagramSchurPoly N R μ) =
      ∑ c ∈ μ.corners, ((N : ℤ) + YoungDiagram.cellContent c) •
        diagramSchurPoly N R (μ.erase c) := by
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom R))
    (diagDeriv_diagramSchurPoly_int N μ)
  rw [← diagDeriv_map, map_diagramSchurPoly, map_sum] at hmap
  refine hmap.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [map_zsmul, map_diagramSchurPoly]

/-- **Diagonal derivative of a partition Schur polynomial** in any finite alphabet `σ` over any
commutative ring `R`. -/
theorem diagDeriv_schurPoly (σ : Type*) [Fintype σ] (R : Type*) [CommRing R]
    {n : ℕ} (μ : n.Partition) :
    diagDeriv σ R (schurPoly σ R μ) =
      ∑ c ∈ (YoungDiagram.ofPartition μ).corners,
        ((Fintype.card σ : ℤ) + YoungDiagram.cellContent c) •
          schurPoly σ R (shapePartition ((YoungDiagram.ofPartition μ).erase c)) := by
  rw [schurPoly_eq_rename, diagDeriv_rename, diagDeriv_diagramSchurPoly, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_zsmul, schurPoly_eq_rename, ofPartition_shapePartition]

end SchurDerivative

/-! ### Real Directional Derivative and Translation Positivity -/

section RealPositivity

/-- Differentiating $s \mapsto f(x_1 + s, \dots, x_N + s)$ at `t` evaluates the diagonal
derivation `TauCeti.diagDeriv` of `f` at $x + t \mathbf{1}$. -/
theorem hasDerivAt_eval_add_const {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℝ)
    (x : σ → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (fun k ↦ x k + s) f)
      (MvPolynomial.eval (fun k ↦ x k + t) (diagDeriv σ ℝ f)) t := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C, diagDeriv_C, map_zero]
    exact hasDerivAt_const t r
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    convert hp.mul ((hasDerivAt_id t).const_add (x i)) using 1
    · funext s
      simp only [map_mul, MvPolynomial.eval_X, Pi.mul_apply, id_eq]
    · rw [(diagDeriv σ ℝ).leibniz, diagDeriv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul,
        map_mul, MvPolynomial.eval_X, map_one, id_eq]
      ring

/-- The derivative of the translated Schur polynomial $s \mapsto s_\mu(x + s \mathbf{1})$ at `t`
is $\sum_{c \in \mathrm{corners}(\mu)} (N + \mathrm{content}(c)) \,
s_{\mu \setminus c}(x + t \mathbf{1})$. -/
theorem hasDerivAt_eval_diagramSchurPoly_add_const (N : ℕ) (μ : YoungDiagram)
    (x : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (fun k ↦ x k + s) (diagramSchurPoly N ℝ μ))
      (∑ c ∈ μ.corners, ((N : ℝ) + YoungDiagram.cellContent c) *
        MvPolynomial.eval (fun k ↦ x k + t) (diagramSchurPoly N ℝ (μ.erase c))) t := by
  convert hasDerivAt_eval_add_const (diagramSchurPoly N ℝ μ) x t using 1
  rw [diagDeriv_diagramSchurPoly, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul, Int.cast_add, Int.cast_natCast]

/-- Simultaneous strong induction on `μ.card` establishing monotonicity on `[0, ∞)` and strict
positivity on `(0, ∞)` (when `μ.colLen 0 ≤ N`) of $s \mapsto s_\mu(x + s \mathbf{1})$. -/
private theorem eval_diagramSchurPoly_add_const_ind (N : ℕ) (x : Fin N → ℝ) :
    ∀ k : ℕ, ∀ μ : YoungDiagram, μ.card = k →
      (∀ ν ≤ μ, 0 ≤ MvPolynomial.eval x (diagramSchurPoly N ℝ ν)) →
      MonotoneOn (fun s : ℝ ↦ MvPolynomial.eval (fun i ↦ x i + s) (diagramSchurPoly N ℝ μ))
        (Set.Ici 0) ∧
      (μ.colLen 0 ≤ N → ∀ t : ℝ, 0 < t →
        0 < MvPolynomial.eval (fun i ↦ x i + t) (diagramSchurPoly N ℝ μ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro μ hcard hnonneg
    by_cases hμ : μ.colLen 0 ≤ N
    · have hcorner_pos : ∀ c ∈ μ.corners, (0 : ℝ) < (N : ℝ) + YoungDiagram.cellContent c := by
        intro c hc
        have hc1 : c.1 < N := (YoungDiagram.mem_corners.mp hc).fst_lt_colLen_zero.trans_le hμ
        have hz : (0 : ℤ) < (N : ℤ) + YoungDiagram.cellContent c := by
          simp only [YoungDiagram.cellContent_def]; omega
        exact_mod_cast hz
      have hsub : ∀ c ∈ μ.corners,
          MonotoneOn
            (fun s : ℝ ↦ MvPolynomial.eval (fun i ↦ x i + s) (diagramSchurPoly N ℝ (μ.erase c)))
            (Set.Ici 0) ∧
          (∀ t : ℝ, 0 < t →
            0 < MvPolynomial.eval (fun i ↦ x i + t) (diagramSchurPoly N ℝ (μ.erase c))) := by
        intro c hc
        have hcor : μ.IsCorner c := YoungDiagram.mem_corners.mp hc
        have hlt : (μ.erase c).card < k := by have := hcor.card_erase; omega
        have hcol : (μ.erase c).colLen 0 ≤ N := by rw [hcor.colLen_erase]; split_ifs <;> omega
        have hsub_nn : ∀ ν ≤ μ.erase c, 0 ≤ MvPolynomial.eval x (diagramSchurPoly N ℝ ν) :=
          fun ν hν ↦ hnonneg ν (hν.trans (YoungDiagram.erase_le μ c))
        obtain ⟨hm, hp⟩ := ih (μ.erase c).card hlt (μ.erase c) rfl hsub_nn
        exact ⟨hm, hp hcol⟩
      have hcont : ContinuousOn
          (fun s : ℝ ↦ MvPolynomial.eval (fun i ↦ x i + s) (diagramSchurPoly N ℝ μ))
          (Set.Ici 0) := fun s _ ↦
        (hasDerivAt_eval_diagramSchurPoly_add_const N μ x s).continuousAt.continuousWithinAt
      have hmono : MonotoneOn
          (fun s : ℝ ↦ MvPolynomial.eval (fun i ↦ x i + s) (diagramSchurPoly N ℝ μ))
          (Set.Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
          (fun s _ ↦ (hasDerivAt_eval_diagramSchurPoly_add_const N μ x s).hasDerivWithinAt)
          (fun s hs ↦ ?_)
        rw [interior_Ici] at hs
        exact Finset.sum_nonneg fun c hc ↦
          mul_nonneg (hcorner_pos c hc).le ((hsub c hc).2 s hs).le
      refine ⟨hmono, fun _ t ht ↦ ?_⟩
      rcases Nat.eq_zero_or_pos μ.card with h0 | hpos
      · have hbot : μ = ⊥ :=
          YoungDiagram.ext ((Finset.card_eq_zero.mp h0).trans YoungDiagram.cells_bot.symm)
        rw [hbot, diagramSchurPoly_bot, map_one]; exact zero_lt_one
      · have hsmono : StrictMonoOn
            (fun s : ℝ ↦ MvPolynomial.eval (fun i ↦ x i + s) (diagramSchurPoly N ℝ μ))
            (Set.Ici 0) := by
          refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hcont
            (fun s _ ↦ (hasDerivAt_eval_diagramSchurPoly_add_const N μ x s).hasDerivWithinAt)
            (fun s hs ↦ ?_)
          rw [interior_Ici] at hs
          exact Finset.sum_pos (fun c hc ↦ mul_pos (hcorner_pos c hc) ((hsub c hc).2 s hs))
            (YoungDiagram.corners_nonempty hpos)
        have h0_eq : MvPolynomial.eval (fun i ↦ x i + (0 : ℝ)) (diagramSchurPoly N ℝ μ) =
            MvPolynomial.eval x (diagramSchurPoly N ℝ μ) := by simp only [add_zero]
        exact lt_of_le_of_lt (hnonneg μ le_rfl) (h0_eq ▸ hsmono (Set.mem_Ici.mpr le_rfl) ht.le ht)
    · have hlt : N < μ.colLen 0 := not_le.mp hμ
      refine ⟨fun a _ b _ _ ↦ ?_, fun hle ↦ absurd hle hμ⟩
      simp only [diagramSchurPoly_eq_zero_of_lt_colLen hlt, map_zero, le_rfl]

/-- **Monotonicity under positive diagonal translation**: if $s_\nu(x) \ge 0$ for every subdiagram
$\nu \le \mu$, then $t \mapsto s_\mu(x + t \mathbf{1})$ is monotone on $[0, \infty)$. -/
theorem monotoneOn_eval_diagramSchurPoly_add_const {N : ℕ} {μ : YoungDiagram} {x : Fin N → ℝ}
    (hnonneg : ∀ ν ≤ μ, 0 ≤ MvPolynomial.eval x (diagramSchurPoly N ℝ ν)) :
    MonotoneOn (fun s : ℝ ↦ MvPolynomial.eval (fun i ↦ x i + s) (diagramSchurPoly N ℝ μ))
      (Set.Ici 0) :=
  (eval_diagramSchurPoly_add_const_ind N x μ.card μ rfl hnonneg).1

/-- **Lower bound under nonnegative diagonal translation**: if $s_\nu(x) \ge 0$ for every
subdiagram $\nu \le \mu$ and $t \ge 0$, then $s_\mu(x) \le s_\mu(x + t \mathbf{1})$. -/
theorem eval_diagramSchurPoly_add_const_ge {N : ℕ} {μ : YoungDiagram} {x : Fin N → ℝ} {t : ℝ}
    (hnonneg : ∀ ν ≤ μ, 0 ≤ MvPolynomial.eval x (diagramSchurPoly N ℝ ν)) (ht : 0 ≤ t) :
    MvPolynomial.eval x (diagramSchurPoly N ℝ μ) ≤
      MvPolynomial.eval (fun i ↦ x i + t) (diagramSchurPoly N ℝ μ) := by
  have h := monotoneOn_eval_diagramSchurPoly_add_const hnonneg (Set.mem_Ici.mpr le_rfl) ht ht
  simpa only [add_zero] using h

/-- **Nonnegativity under nonnegative diagonal translation**: if $s_\nu(x) \ge 0$ for every
subdiagram $\nu \le \mu$ and $t \ge 0$, then $0 \le s_\mu(x + t \mathbf{1})$. -/
theorem eval_diagramSchurPoly_add_const_nonneg {N : ℕ} {μ : YoungDiagram} {x : Fin N → ℝ} {t : ℝ}
    (hnonneg : ∀ ν ≤ μ, 0 ≤ MvPolynomial.eval x (diagramSchurPoly N ℝ ν)) (ht : 0 ≤ t) :
    0 ≤ MvPolynomial.eval (fun i ↦ x i + t) (diagramSchurPoly N ℝ μ) :=
  (hnonneg μ le_rfl).trans (eval_diagramSchurPoly_add_const_ge hnonneg ht)

/-- **Strict positivity under strictly positive diagonal translation**: if $\mu$ has at most `N`
rows, $s_\nu(x) \ge 0$ for every subdiagram $\nu \le \mu$, and $t > 0$, then
$0 < s_\mu(x + t \mathbf{1})$. -/
theorem eval_diagramSchurPoly_add_const_pos {N : ℕ} {μ : YoungDiagram} {x : Fin N → ℝ} {t : ℝ}
    (hμ : μ.colLen 0 ≤ N)
    (hnonneg : ∀ ν ≤ μ, 0 ≤ MvPolynomial.eval x (diagramSchurPoly N ℝ ν)) (ht : 0 < t) :
    0 < MvPolynomial.eval (fun i ↦ x i + t) (diagramSchurPoly N ℝ μ) :=
  (eval_diagramSchurPoly_add_const_ind N x μ.card μ rfl hnonneg).2 hμ t ht

end RealPositivity

/-! ### Non-Vacuity Concrete Witness -/

section ConcreteWitness

/-- Non-vacuity witness on the hook diagram $(3, 1)$: its corners are $(0, 2)$ and $(1, 0)$ with
contents $2$ and $-1$, and over every commutative ring `R` and alphabet size `N`,
$D(s_{(3,1)}) = (N + 2) s_{(2,1)} + (N - 1) s_{(3)}$. -/
theorem diagDeriv_diagramSchurPoly_three_one (N : ℕ) (R : Type*) [CommRing R] :
    let μ31 : YoungDiagram := YoungDiagram.ofRowLens [3, 1] (by decide)
    let μ21 : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)
    let μ3 : YoungDiagram := YoungDiagram.ofRowLens [3] (by decide)
    μ31.corners = {(0, 2), (1, 0)} ∧
      YoungDiagram.cellContent (0, 2) = 2 ∧
      YoungDiagram.cellContent (1, 0) = -1 ∧
      diagDeriv (Fin N) R (diagramSchurPoly N R μ31) =
        ((N : ℤ) + 2) • diagramSchurPoly N R μ21 +
        ((N : ℤ) - 1) • diagramSchurPoly N R μ3 := by
  intro μ31 μ21 μ3
  have hmem31 : ∀ c : ℕ × ℕ, c ∈ μ31 ↔ (c.1 = 0 ∧ c.2 < 3) ∨ (c.1 = 1 ∧ c.2 < 1) := by
    intro ⟨i, j⟩; simp only [μ31, YoungDiagram.mem_ofRowLens]; rcases i with _ | _ | i <;> simp
  have hmem21 : ∀ c : ℕ × ℕ, c ∈ μ21 ↔ (c.1 = 0 ∧ c.2 < 2) ∨ (c.1 = 1 ∧ c.2 < 1) := by
    intro ⟨i, j⟩; simp only [μ21, YoungDiagram.mem_ofRowLens]; rcases i with _ | _ | i <;> simp
  have hmem3 : ∀ c : ℕ × ℕ, c ∈ μ3 ↔ c.1 = 0 ∧ c.2 < 3 := by
    intro ⟨i, j⟩; simp only [μ3, YoungDiagram.mem_ofRowLens]; rcases i with _ | i <;> simp
  have hcorners : μ31.corners = {(0, 2), (1, 0)} := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, hmem31, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  have hc02 : YoungDiagram.cellContent (0, 2) = 2 := by rw [YoungDiagram.cellContent_def]; norm_num
  have hc10 : YoungDiagram.cellContent (1, 0) = -1 := by rw [YoungDiagram.cellContent_def]; norm_num
  have herase02 : μ31.erase (0, 2) = μ21 := SetLike.ext fun ⟨i, j⟩ ↦ by
    simp only [YoungDiagram.mem_erase, hmem31, hmem21, Prod.le_def]; omega
  have herase10 : μ31.erase (1, 0) = μ3 := SetLike.ext fun ⟨i, j⟩ ↦ by
    simp only [YoungDiagram.mem_erase, hmem31, hmem3, Prod.le_def]; omega
  refine ⟨hcorners, hc02, hc10, ?_⟩
  rw [diagDeriv_diagramSchurPoly, hcorners, Finset.sum_pair (by decide), hc02, hc10, herase02,
    herase10, sub_eq_add_neg]

end ConcreteWitness

end TauCeti

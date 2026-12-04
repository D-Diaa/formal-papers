/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Derivation.Basic
public import PaperLib.Analysis.MicrolocalRadialPropagation.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Polynomial

/-!
# Concrete Non-Commutative Laurent $\mathrm{b}$-Calculus Realization

Concrete non-commutative realization of Melrose's homogeneous $\mathrm{b}$-calculus
(`Microlocal.MelroseBCalculus`) on the Laurent polynomial module $\mathbb{C}[x, x^{-1}]$
(`ℤ →₀ ℂ`) over the two-dimensional phase space $\mathbb{R} \times \mathbb{R}$ under standard Lean
axioms:

- **Generators & operator algebra**: coordinate shift `PaperLib.Microlocal.laurentShift` ($x$) and
  radial Euler $\mathrm{b}$-derivative `PaperLib.Microlocal.laurentEuler` ($x D_x$) with
  $[x D_x, x] = -i x$, faithful quantization `PaperLib.Microlocal.laurentOpEval`, continuous symbol
  subalgebra `PaperLib.Microlocal.laurentSymAlg`, derivations `laurentDerivCoord` and
  `laurentDerivFreq`, and `PaperLib.Microlocal.laurentBPoissonBracket`.
- **Weighted $\mathrm{b}$-Sobolev seminorms & calculus**: `laurentWeightSeminorm` with
  shift/operator mapping bounds, `PaperLib.Microlocal.laurentBCalculus`, and boundary restriction
  homomorphism `PaperLib.Microlocal.laurentBdryHom`.

## References

- [R. B. Melrose, *The Atiyah–Patodi–Singer Index Theorem*][melrose_1993_aps] (1993), Research Notes
  in Mathematics, vol. 4, A K Peters, Chapters 4–5, doi:10.1201/9781439864609.
- A. Vasy, *Microlocal analysis of asymptotically hyperbolic and Kerr–de Sitter spaces (with an
  appendix by S. Dyatlov)*, Invent. Math. **194** (2013), 381–513, §§2–3.
-/

public section

open _root_.Microlocal (MelroseBCalculus SemiclassicalBCalculus)

namespace PaperLib.Microlocal

/-- Complex Laurent polynomial distribution carrier $\mathbb{C}[x, x^{-1}] \cong \mathbb{Z} \to_0
\mathbb{C}$. -/
abbrev LaurentDist := ℤ →₀ ℂ

/-- Two-dimensional conic $\mathrm{b}$-phase space $(x, \xi) \in \mathbb{R} \times \mathbb{R}$. -/
abbrev LaurentPhase := ℝ × ℝ

/-- Differential operator polynomials $\sum_j x^j a_j(\xi)$ with outer coordinate variable $x$ and
inner radial-frequency variable $\xi$. -/
abbrev LaurentOpPoly := Polynomial (Polynomial ℂ)

/-- Invertible multiplication by the coordinate $x$ on `LaurentDist`, shifting $e_n \mapsto
e_{n + 1}$. -/
def laurentShift : LaurentDist ≃ₗ[ℂ] LaurentDist where
  toFun u := Finsupp.equivMapDomain (Equiv.addRight (1 : ℤ)) u
  invFun u := Finsupp.equivMapDomain (Equiv.addRight (-1 : ℤ)) u
  map_add' _ _ := by ext n; simp [Finsupp.equivMapDomain_apply]
  map_smul' _ _ := by ext n; simp [Finsupp.equivMapDomain_apply]
  left_inv _ := by ext n; simp [Finsupp.equivMapDomain_apply]
  right_inv _ := by ext n; simp [Finsupp.equivMapDomain_apply]

/-- Pointwise evaluation of `laurentShift`. -/
@[simp] lemma laurentShift_apply (u : LaurentDist) (n : ℤ) : laurentShift u n = u (n - 1) := by
  simp [laurentShift, Finsupp.equivMapDomain_apply, sub_eq_add_neg]

/-- Pointwise evaluation of `laurentShift.symm`. -/
@[simp] lemma laurentShift_symm_apply (u : LaurentDist) (n : ℤ) :
    laurentShift.symm u n = u (n + 1) := by simp [laurentShift, Finsupp.equivMapDomain_apply]

private lemma laurentShift_pow_single (j : ℕ) (n : ℤ) :
    (laurentShift.toLinearMap ^ j) (Finsupp.single n (1 : ℂ)) =
      Finsupp.single (n + (j : ℤ)) (1 : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ']; change laurentShift _ = _; rw [ih]; ext k; simp [Finsupp.single_apply]; grind

/-- Radial Euler $\mathrm{b}$-derivative $x D_x = -i x \partial_x$ on `LaurentDist`, acting on
mode $e_n$ with eigenvalue $-i n$. -/
noncomputable def laurentEuler : LaurentDist →ₗ[ℂ] LaurentDist where
  toFun u := Finsupp.onFinset u.support (fun n ↦ (-Complex.I * (n : ℂ)) * u n) fun _ hn ↦ by
    simp only [ne_eq, mul_eq_zero, Finsupp.mem_support_iff] at hn ⊢; exact fun h ↦ hn (Or.inr h)
  map_add' _ _ := by ext n; simp [mul_add]
  map_smul' _ _ := by ext n; simp [mul_left_comm]

/-- Pointwise evaluation of `laurentEuler`. -/
@[simp] lemma laurentEuler_apply (u : LaurentDist) (n : ℤ) :
    laurentEuler u n = (-Complex.I * (n : ℂ)) * u n := by simp [laurentEuler]

private lemma aeval_laurentEuler_single (a : Polynomial ℂ) (n : ℤ) :
    Polynomial.aeval laurentEuler a (Finsupp.single n (1 : ℂ)) =
      a.eval (-Complex.I * (n : ℂ)) • Finsupp.single n (1 : ℂ) := by
  induction a using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial r c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have hpow : ∀ k : ℕ, (laurentEuler ^ k) (Finsupp.single n (1 : ℂ)) =
          ((-Complex.I * (n : ℂ)) ^ k) • Finsupp.single n (1 : ℂ) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ihk =>
            rw [pow_succ']
            change laurentEuler ((laurentEuler ^ k) (Finsupp.single n 1)) = _
            rw [ihk, map_smul]; ext m; simp [Finsupp.single_apply, pow_succ']; grind
      simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, LinearMap.smul_apply,
        one_apply_eq_self, hpow, smul_smul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]

/-- Quantization $\sum_j x^j a_j(\xi) \mapsto \sum_j x^j \circ a_j(x D_x)$ of
$\mathrm{b}$-differential operators on `LaurentDist`. -/
noncomputable def laurentOpEval : LaurentOpPoly →ₗ[ℂ] (LaurentDist →ₗ[ℂ] LaurentDist) where
  toFun p := p.sum fun j a ↦ (laurentShift.toLinearMap ^ j).comp (Polynomial.aeval laurentEuler a)
  map_add' p q := Polynomial.sum_add_index p q _ (fun _ ↦ by simp)
    fun _ _ _ ↦ by simp [map_add, LinearMap.comp_add]
  map_smul' c p := by
    change (c • p).sum _ = c • p.sum _
    rw [Polynomial.sum_def, Polynomial.sum_def, Finset.smul_sum]
    refine (Finset.sum_subset (Polynomial.support_smul c p) fun j _ hj ↦ ?_).trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    · have h0 : c • p.coeff j = 0 := by simpa using Polynomial.notMem_support_iff.mp hj
      rw [AddMonoidAlgebra.coeff_smul_apply, h0]; simp
    · simp only [AddMonoidAlgebra.coeff_smul_apply, LinearMap.comp_smul,
        show Polynomial.aeval laurentEuler (c • p.coeff j) =
          c • Polynomial.aeval laurentEuler (p.coeff j) from
            (Polynomial.aeval laurentEuler).toLinearMap.map_smul c (p.coeff j)]

private lemma laurentOpEval_single (p : LaurentOpPoly) (n : ℤ) :
    laurentOpEval p (Finsupp.single n (1 : ℂ)) =
      ∑ j ∈ p.support, ((p.coeff j).eval (-Complex.I * (n : ℂ))) •
        Finsupp.single (n + (j : ℤ)) (1 : ℂ) := by
  change (p.sum fun j a ↦ (laurentShift.toLinearMap ^ j).comp (Polynomial.aeval laurentEuler a))
    (Finsupp.single n 1) = _
  rw [Polynomial.sum_def, LinearMap.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [LinearMap.comp_apply, aeval_laurentEuler_single, map_smul, laurentShift_pow_single]

private lemma laurentOpEval_single_apply (p : LaurentOpPoly) (n : ℤ) (j : ℕ) :
    laurentOpEval p (Finsupp.single n (1 : ℂ)) (n + (j : ℤ)) =
      (p.coeff j).eval (-Complex.I * (n : ℂ)) := by
  rw [laurentOpEval_single,
    show (∑ k ∈ p.support, (p.coeff k).eval (-Complex.I * (n : ℂ)) •
        Finsupp.single (n + (k : ℤ)) (1 : ℂ)) (n + (j : ℤ)) =
      ∑ k ∈ p.support, ((p.coeff k).eval (-Complex.I * (n : ℂ)) •
        Finsupp.single (n + (k : ℤ)) (1 : ℂ)) (n + (j : ℤ)) from
      map_sum (Finsupp.applyAddHom (n + (j : ℤ)) : LaurentDist →+ ℂ) _ _]
  rw [Finset.sum_congr rfl fun k _ ↦ show ((p.coeff k).eval (-Complex.I * (n : ℂ)) •
      Finsupp.single (n + (k : ℤ)) (1 : ℂ)) (n + (j : ℤ)) =
      if k = j then (p.coeff j).eval (-Complex.I * (n : ℂ)) else 0 by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk, show n + (k : ℤ) ≠ n + (j : ℤ) from fun h ↦ hk (Int.ofNat.inj (add_left_cancel h))],
    Finset.sum_ite_eq']
  split_ifs with hj; · rfl
  · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.eval_zero]

/-- Faithfulness of the $\mathrm{b}$-differential operator quantization `laurentOpEval`. -/
theorem laurentOpEval_injective : Function.Injective laurentOpEval := by
  rw [injective_iff_map_eq_zero]; intro p hp; ext j
  have hzero : p.coeff j = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    have hinj : Function.Injective (fun n : ℤ ↦ -Complex.I * (n : ℂ)) := fun n m hnm ↦
      Int.cast_injective (α := ℂ) (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hnm)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    change (p.coeff j).IsRoot (-Complex.I * (n : ℂ))
    rw [Polynomial.IsRoot.def, ← laurentOpEval_single_apply, hp]; simp
  rw [hzero]; simp

private lemma exists_leftInvOp :
    ∃ g : (LaurentDist →ₗ[ℂ] LaurentDist) →ₗ[ℂ] LaurentOpPoly,
      g.comp laurentOpEval = LinearMap.id :=
  LinearMap.exists_leftInverse_of_injective laurentOpEval
    (LinearMap.ker_eq_bot.mpr laurentOpEval_injective)

private noncomputable def leftInvOp : (LaurentDist →ₗ[ℂ] LaurentDist) →ₗ[ℂ] LaurentOpPoly :=
  exists_leftInvOp.choose

private lemma leftInvOp_opEval (p : LaurentOpPoly) : leftInvOp (laurentOpEval p) = p :=
  LinearMap.congr_fun exists_leftInvOp.choose_spec p

@[simp] lemma laurentOpEval_one : laurentOpEval 1 = LinearMap.id := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  change laurentOpEval 1 (Finsupp.single n 1) = Finsupp.single n 1
  rw [show (1 : LaurentOpPoly) = Polynomial.C 1 from Polynomial.C_1.symm, laurentOpEval_single,
    Polynomial.support_C one_ne_zero]; simp

@[simp] lemma laurentOpEval_X : laurentOpEval Polynomial.X = laurentShift.toLinearMap := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  change laurentOpEval Polynomial.X (Finsupp.single n 1) = laurentShift (Finsupp.single n 1)
  rw [laurentOpEval_single, Polynomial.support_X, Finset.sum_singleton, Polynomial.coeff_X_one,
    Polynomial.eval_one, one_smul]; ext k; simp [Finsupp.single_apply]; grind

@[simp] lemma laurentOpEval_C_X : laurentOpEval (Polynomial.C Polynomial.X) = laurentEuler := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  change laurentOpEval (Polynomial.C Polynomial.X) (Finsupp.single n 1) =
    laurentEuler (Finsupp.single n 1)
  rw [laurentOpEval_single, Polynomial.support_C Polynomial.X_ne_zero, Finset.sum_singleton,
    Polynomial.coeff_C_zero, Polynomial.eval_X, Nat.cast_zero, add_zero]
  ext k; simp [Finsupp.single_apply]; grind

private noncomputable def shiftXi (k : ℤ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ :=
  Polynomial.aeval (Polynomial.X - Polynomial.C (Complex.I * (k : ℂ)))

private lemma shiftXi_eq_comp (k : ℤ) (a : Polynomial ℂ) :
    shiftXi k a = a.comp (Polynomial.X - Polynomial.C (Complex.I * (k : ℂ))) := by
  rw [shiftXi, Polynomial.aeval_eq_sum_range, Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  refine (Finset.sum_subset (fun r hr ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp r hr))) fun r _ hr ↦ by
      simp [Polynomial.notMem_support_iff.mp hr]).symm.trans (Finset.sum_congr rfl fun r _ ↦ by
        simp [Polynomial.C_eq_algebraMap, Algebra.smul_def])

/-- Non-commutative differential operator product on `LaurentOpPoly` satisfying
$\mathrm{Op}(p \star q) = \mathrm{Op}(p) \circ \mathrm{Op}(q)$. -/
noncomputable def starOp (p q : LaurentOpPoly) : LaurentOpPoly :=
  p.sum fun j a ↦ q.sum fun k b ↦ Polynomial.C (shiftXi (k : ℤ) a * b) * Polynomial.X ^ (j + k)

private lemma natDegree_shiftXi_le (k : ℤ) (a : Polynomial ℂ) :
    (shiftXi k a).natDegree ≤ a.natDegree := by
  rw [shiftXi_eq_comp]
  exact Polynomial.natDegree_comp_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])

/-- Multiplicativity of `laurentOpEval` with respect to `starOp`. -/
lemma laurentOpEval_starOp (p q : LaurentOpPoly) :
    laurentOpEval (starOp p q) = (laurentOpEval p).comp (laurentOpEval q) := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  change laurentOpEval (starOp p q) (Finsupp.single n 1) =
    laurentOpEval p (laurentOpEval q (Finsupp.single n 1))
  rw [laurentOpEval_single q n]
  have hQ : laurentOpEval p (∑ k ∈ q.support, (q.coeff k).eval (-Complex.I * (n : ℂ)) •
      Finsupp.single (n + (k : ℤ)) (1 : ℂ)) =
      ∑ k ∈ q.support, ∑ j ∈ p.support,
        ((p.coeff j).eval (-Complex.I * ((n + (k : ℤ) : ℤ) : ℂ)) *
          (q.coeff k).eval (-Complex.I * (n : ℂ))) •
          Finsupp.single (n + ((j + k : ℕ) : ℤ)) (1 : ℂ) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, laurentOpEval_single, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_smul, mul_comm ((q.coeff k).eval _),
        show n + (k : ℤ) + (j : ℤ) = n + ((j + k : ℕ) : ℤ) by push_cast; ring]
  have hS : laurentOpEval (starOp p q) (Finsupp.single n (1 : ℂ)) =
      ∑ j ∈ p.support, ∑ k ∈ q.support,
        ((shiftXi (k : ℤ) (p.coeff j)).eval (-Complex.I * (n : ℂ)) *
          (q.coeff k).eval (-Complex.I * (n : ℂ))) •
          Finsupp.single (n + ((j + k : ℕ) : ℤ)) (1 : ℂ) := by
    rw [starOp, Polynomial.sum_def, map_sum, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.sum_def, map_sum, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial, laurentOpEval_single]
    by_cases h0 : shiftXi (k : ℤ) (p.coeff j) * q.coeff k = 0
    · rw [h0, Polynomial.monomial_zero_right, Polynomial.support_zero, Finset.sum_empty]
      have he := congrArg (Polynomial.eval (-Complex.I * (n : ℂ))) h0
      simp only [Polynomial.eval_mul, Polynomial.eval_zero] at he; rw [he, zero_smul]
    · rw [Polynomial.support_monomial (j + k) h0, Finset.sum_singleton, Polynomial.coeff_monomial]
      simp [Polynomial.eval_mul]
  rw [hS, hQ]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [shiftXi_eq_comp, Polynomial.eval_comp]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  congr 2; congr 1; push_cast; ring

private lemma coeff_starOp (p q : LaurentOpPoly) (n : ℕ) :
    (starOp p q).coeff n =
      ∑ jk ∈ Finset.antidiagonal n, shiftXi (jk.2 : ℤ) (p.coeff jk.1) * q.coeff jk.2 := by
  rw [starOp, Polynomial.coeff_sum, Polynomial.sum_def]
  simp_rw [Polynomial.coeff_sum, Polynomial.sum_def, Polynomial.coeff_C_mul_X_pow]
  have h1 : ∀ j ∈ p.support,
      ∑ k ∈ q.support, (if n = j + k then shiftXi (k : ℤ) (p.coeff j) * q.coeff k else 0) =
        if j ≤ n then shiftXi ((n - j : ℕ) : ℤ) (p.coeff j) * q.coeff (n - j) else 0 := fun j _ ↦ by
    split_ifs with hj
    · rw [Finset.sum_congr rfl fun k _ ↦ show (if n = j + k then shiftXi (k : ℤ) (p.coeff j) *
          q.coeff k else 0) = if k = n - j then shiftXi ((n - j : ℕ) : ℤ) (p.coeff j) *
            q.coeff (n - j) else 0 by
        by_cases hk : k = n - j
        · subst hk; split_ifs <;> first | rfl | omega
        · split_ifs <;> first | rfl | omega, Finset.sum_ite_eq']
      split_ifs with hmem; · rfl
      · rw [Polynomial.notMem_support_iff.mp hmem, mul_zero]
    · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  rw [Finset.sum_congr rfl h1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k ↦ shiftXi (k : ℤ) (p.coeff j) * q.coeff k) n, ← Finset.sum_filter]
  refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (by
    have := (Finset.mem_filter.mp hj).2; omega)) fun j hj hnot ↦ ?_
  have hnotP : j ∉ p.support := fun hmem ↦
    hnot (Finset.mem_filter.mpr ⟨hmem, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩)
  rw [Polynomial.notMem_support_iff.mp hnotP, map_zero, zero_mul]

lemma xiDeg_starOp_le {p q : LaurentOpPoly} {m₁ m₂ : ℕ}
    (hp : ∀ j, (p.coeff j).natDegree ≤ m₁) (hq : ∀ k, (q.coeff k).natDegree ≤ m₂) (n : ℕ) :
    ((starOp p q).coeff n).natDegree ≤ m₁ + m₂ := by
  rw [coeff_starOp]
  exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun jk _ ↦
    Polynomial.natDegree_mul_le.trans
      (add_le_add ((natDegree_shiftXi_le _ _).trans (hp jk.1)) (hq jk.2)))

private lemma coeff_sub_C_pow_top (c : ℂ) (r : ℕ) :
    ((Polynomial.X - Polynomial.C c) ^ r).coeff r = 1 := by
  have hm : (Polynomial.X - Polynomial.C c).Monic := Polynomial.monic_X_sub_C c
  rw [← (hm.pow r).coeff_natDegree, hm.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

private lemma coeff_sub_C_pow_subtop (c : ℂ) (r : ℕ) :
    ((Polynomial.X - Polynomial.C c) ^ r).coeff (r - 1) =
      if r = 0 then 1 else -((r : ℂ) * c) := by
  induction r with
  | zero => simp
  | succ r ih =>
      cases r with
      | zero => simp
      | succ r =>
          rw [Nat.add_sub_cancel] at ih
          rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel, pow_succ, mul_sub,
            Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih,
            ite_eq_right_iff.mpr (by omega), coeff_sub_C_pow_top, one_mul]
          push_cast; ring

private lemma coeff_shiftXi_top (k : ℤ) {a : Polynomial ℂ} {m : ℕ}
    (ha : a.natDegree ≤ m) : (shiftXi k a).coeff m = a.coeff m := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow a, map_sum]
  rw [← Polynomial.lcoeff_apply, map_sum]
  have hterm : ∀ r ∈ a.support,
      Polynomial.lcoeff ℂ m (shiftXi k (Polynomial.C (a.coeff r) * Polynomial.X ^ r)) =
        if r = m then a.coeff m else 0 := fun r hr ↦ by
    have hrm : r ≤ m := (Polynomial.le_natDegree_of_mem_supp r hr).trans ha
    rw [Polynomial.lcoeff_apply, map_mul, map_pow, shiftXi, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one, Polynomial.coeff_C_mul]
    split_ifs with h
    · subst h; rw [coeff_sub_C_pow_top, mul_one]
    · have hlt : ((Polynomial.X - Polynomial.C (Complex.I * (k : ℂ))) ^ r).natDegree < m :=
        Polynomial.natDegree_pow_le.trans_lt (by rw [Polynomial.natDegree_X_sub_C, mul_one]; omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hm; · rfl
  · exact (Polynomial.notMem_support_iff.mp hm).symm

private lemma coeff_shiftXi_subtop (k : ℤ) {a : Polynomial ℂ} {m : ℕ}
    (ha : a.natDegree ≤ m) (hm : 1 ≤ m) :
    (shiftXi k a).coeff (m - 1) =
      a.coeff (m - 1) - (m : ℂ) * (Complex.I * (k : ℂ)) * a.coeff m := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow a, map_sum]
  rw [← Polynomial.lcoeff_apply, map_sum]
  have hterm : ∀ r ∈ a.support,
      Polynomial.lcoeff ℂ (m - 1) (shiftXi k (Polynomial.C (a.coeff r) * Polynomial.X ^ r)) =
        (if r = m - 1 then a.coeff (m - 1) else 0) +
          (if r = m then -((m : ℂ) * (Complex.I * (k : ℂ)) * a.coeff m) else 0) := fun r hr ↦ by
    have hrm : r ≤ m := (Polynomial.le_natDegree_of_mem_supp r hr).trans ha
    rw [Polynomial.lcoeff_apply, map_mul, map_pow, shiftXi, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one, Polynomial.coeff_C_mul]
    by_cases h1 : r = m - 1
    · subst h1
      simp only [show m - 1 ≠ m by omega, ↓reduceIte, add_zero, coeff_sub_C_pow_top, mul_one]
    · by_cases h2 : r = m
      · subst h2
        simp only [h1, ↓reduceIte, zero_add, coeff_sub_C_pow_subtop, show r ≠ 0 by omega]; ring
      · simp only [h1, h2, ↓reduceIte, add_zero]
        have hlt : ((Polynomial.X - Polynomial.C (Complex.I * (k : ℂ))) ^ r).natDegree < m - 1 :=
          Polynomial.natDegree_pow_le.trans_lt
            (by rw [Polynomial.natDegree_X_sub_C, mul_one]; omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have hc1 : (if m - 1 ∈ a.support then a.coeff (m - 1) else 0) = a.coeff (m - 1) := by
    split_ifs with h; · rfl
    · exact (Polynomial.notMem_support_iff.mp h).symm
  have hc2 : (if m ∈ a.support then -((m : ℂ) * (Complex.I * (k : ℂ)) * a.coeff m) else 0) =
      -((m : ℂ) * (Complex.I * (k : ℂ)) * a.coeff m) := by
    split_ifs with h; · rfl
    · rw [Polynomial.notMem_support_iff.mp h, mul_zero, neg_zero]
  rw [hc1, hc2, sub_eq_add_neg]

private lemma coeff_mul_top {a b : Polynomial ℂ} {d₁ d₂ : ℕ}
    (ha : a.natDegree ≤ d₁) (hb : b.natDegree ≤ d₂) :
    (a * b).coeff (d₁ + d₂) = a.coeff d₁ * b.coeff d₂ := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (d₁, d₂) (fun ab hab hne ↦ ?_) (fun hnot ↦
    (hnot (Finset.mem_antidiagonal.mpr rfl)).elim)
  have hsum := Finset.mem_antidiagonal.mp hab
  by_cases h1 : d₁ < ab.1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (ha.trans_lt h1), zero_mul]
  · have h2 : d₂ < ab.2 := by by_contra hle; exact hne (Prod.ext (by omega) (by omega))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hb.trans_lt h2), mul_zero]

private lemma coeff_starOp_top {p q : LaurentOpPoly} {m₁ m₂ : ℕ}
    (hp : ∀ j, (p.coeff j).natDegree ≤ m₁) (hq : ∀ k, (q.coeff k).natDegree ≤ m₂) (n : ℕ) :
    ((starOp p q).coeff n).coeff (m₁ + m₂) =
      ∑ jk ∈ Finset.antidiagonal n, (p.coeff jk.1).coeff m₁ * (q.coeff jk.2).coeff m₂ := by
  rw [coeff_starOp, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun jk _ ↦ ?_
  rw [Polynomial.lcoeff_apply,
    coeff_mul_top ((natDegree_shiftXi_le _ _).trans (hp jk.1)) (hq jk.2),
    coeff_shiftXi_top _ (hp jk.1)]

lemma xiDeg_starOp_comm_le {p q : LaurentOpPoly} {m₁ m₂ : ℕ}
    (hp : ∀ j, (p.coeff j).natDegree ≤ m₁) (hq : ∀ k, (q.coeff k).natDegree ≤ m₂) (n : ℕ) :
    ((starOp p q - starOp q p).coeff n).natDegree ≤ m₁ + m₂ - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ ?_
  by_cases hgt : m₁ + m₂ < r
  · rw [Polynomial.coeff_sub, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt ((xiDeg_starOp_le hp hq n).trans_lt hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((xiDeg_starOp_le hq hp n).trans_lt (by omega)),
      sub_self]
  · have hre : r = m₁ + m₂ := by omega
    subst hre
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_starOp_top hp hq,
      show m₁ + m₂ = m₂ + m₁ from add_comm _ _, coeff_starOp_top hq hp,
      ← Finset.Nat.sum_antidiagonal_swap]
    simp [mul_comm]

lemma starOp_comm_eq_zero_of_deg_zero {p q : LaurentOpPoly}
    (hp : ∀ j, (p.coeff j).natDegree ≤ 0) (hq : ∀ k, (q.coeff k).natDegree ≤ 0) :
    starOp p q - starOp q p = 0 := by
  ext n r
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_starOp, coeff_starOp,
    ← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum, map_sum]
  conv_lhs => arg 2; rw [← Finset.Nat.sum_antidiagonal_swap (n := n)]
  simp only [Polynomial.lcoeff_apply, Prod.fst_swap, Prod.snd_swap, Polynomial.coeff_zero]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun jk _ ↦ ?_
  have h1 : shiftXi (jk.2 : ℤ) (p.coeff jk.1) = p.coeff jk.1 := by
    rw [Polynomial.eq_C_of_natDegree_le_zero (hp jk.1), shiftXi_eq_comp, Polynomial.C_comp]
  have h2 : shiftXi (jk.1 : ℤ) (q.coeff jk.2) = q.coeff jk.2 := by
    rw [Polynomial.eq_C_of_natDegree_le_zero (hq jk.2), shiftXi_eq_comp, Polynomial.C_comp]
  rw [h1, h2, mul_comm (q.coeff jk.2), sub_self]

private lemma coeff_starOp_comm_subtop {p q : LaurentOpPoly} {m₁ m₂ : ℕ}
    (hp : ∀ j, (p.coeff j).natDegree ≤ m₁) (hq : ∀ k, (q.coeff k).natDegree ≤ m₂)
    (hpos : 1 ≤ m₁ + m₂) (n : ℕ) :
    ((starOp p q - starOp q p).coeff n).coeff (m₁ + m₂ - 1) =
      (-Complex.I) * ∑ jk ∈ Finset.antidiagonal n,
        ((m₁ : ℂ) * (jk.2 : ℂ) - (m₂ : ℂ) * (jk.1 : ℂ)) *
          ((p.coeff jk.1).coeff m₁ * (q.coeff jk.2).coeff m₂) := by
  have hmul_sub : ∀ (a b : Polynomial ℂ) (d₁ d₂ : ℕ),
      a.natDegree ≤ d₁ → b.natDegree ≤ d₂ → 1 ≤ d₁ + d₂ →
      (a * b).coeff (d₁ + d₂ - 1) =
        (if 1 ≤ d₁ then a.coeff (d₁ - 1) * b.coeff d₂ else 0) +
          (if 1 ≤ d₂ then a.coeff d₁ * b.coeff (d₂ - 1) else 0) := fun a b d₁ d₂ ha hb hd ↦ by
    rw [Polynomial.coeff_mul]
    have hsplit : ∀ ab ∈ Finset.antidiagonal (d₁ + d₂ - 1),
        a.coeff ab.1 * b.coeff ab.2 =
          (if ab = (d₁ - 1, d₂) ∧ 1 ≤ d₁ then a.coeff (d₁ - 1) * b.coeff d₂ else 0) +
            (if ab = (d₁, d₂ - 1) ∧ 1 ≤ d₂ then a.coeff d₁ * b.coeff (d₂ - 1) else 0) :=
      fun ab hab ↦ by
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases h1 : ab = (d₁ - 1, d₂) ∧ 1 ≤ d₁
        · rcases h1 with ⟨rfl, hd1⟩
          have hnot2 : ¬ ((d₁ - 1, d₂) = (d₁, d₂ - 1) ∧ 1 ≤ d₂) := by
            rintro ⟨heq, _⟩; have := congrArg Prod.fst heq; omega
          simp only [true_and, hd1, ↓reduceIte, hnot2, add_zero]
        · by_cases h2 : ab = (d₁, d₂ - 1) ∧ 1 ≤ d₂
          · rcases h2 with ⟨rfl, hd2⟩
            simp only [h1, ↓reduceIte, true_and, hd2, zero_add]
          · simp only [h1, h2, ↓reduceIte, add_zero]
            by_cases ha1 : d₁ < ab.1
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (ha.trans_lt ha1), zero_mul]
            · by_cases hb2 : d₂ < ab.2
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hb.trans_lt hb2), mul_zero]
              · exfalso; by_cases he1 : ab.1 = d₁
                · exact h2 ⟨Prod.ext he1 (by omega), by omega⟩
                · exact h1 ⟨Prod.ext (by omega) (by omega), by omega⟩
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · by_cases hd1 : 1 ≤ d₁
      · simp only [hd1, ↓reduceIte]
        exact (Finset.sum_eq_single (d₁ - 1, d₂) (fun ab _ hne ↦ by simp [hne])
          (fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (by omega))).elim)).trans (by simp)
      · simp [hd1]
    · by_cases hd2 : 1 ≤ d₂
      · simp only [hd2, ↓reduceIte]
        exact (Finset.sum_eq_single (d₁, d₂ - 1) (fun ab _ hne ↦ by simp [hne])
          (fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (by omega))).elim)).trans (by simp)
      · simp [hd2]
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_starOp, coeff_starOp,
    ← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum, map_sum]
  conv_lhs => arg 2; rw [← Finset.Nat.sum_antidiagonal_swap (n := n)]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun jk _ ↦ ?_
  simp only [Polynomial.lcoeff_apply, Prod.fst_swap, Prod.snd_swap]
  have h1 := hmul_sub (shiftXi (jk.2 : ℤ) (p.coeff jk.1)) (q.coeff jk.2) m₁ m₂
    ((natDegree_shiftXi_le _ _).trans (hp jk.1)) (hq jk.2) hpos
  have h2 := hmul_sub (shiftXi (jk.1 : ℤ) (q.coeff jk.2)) (p.coeff jk.1) m₂ m₁
    ((natDegree_shiftXi_le _ _).trans (hq jk.2)) (hp jk.1) (by omega)
  rw [add_comm m₂ m₁] at h2
  rw [h1, h2, coeff_shiftXi_top _ (hp jk.1), coeff_shiftXi_top _ (hq jk.2)]
  have hsh : ∀ (a : Polynomial ℂ) (c : ℂ) (m k : ℕ), a.natDegree ≤ m →
      (if 1 ≤ m then (shiftXi (k : ℤ) a).coeff (m - 1) * c else 0) =
        (if 1 ≤ m then a.coeff (m - 1) * c else 0) -
          Complex.I * ((m : ℂ) * (k : ℂ)) * (a.coeff m * c) := by
    intro a c m k ha; by_cases hm : 1 ≤ m
    · simp only [hm, ↓reduceIte, coeff_shiftXi_subtop _ ha hm]; push_cast; ring
    · obtain rfl : m = 0 := by omega
      simp
  rw [hsh (p.coeff jk.1) _ m₁ jk.2 (hp jk.1), hsh (q.coeff jk.2) _ m₂ jk.1 (hq jk.2)]
  by_cases hm₁ : 1 ≤ m₁ <;> by_cases hm₂ : 1 ≤ m₂ <;> simp [hm₁, hm₂] <;> ring

/-- Constant ($x^0$) coefficient of the non-commutative product `starOp p q`. -/
lemma coeff_zero_starOp (p q : LaurentOpPoly) :
    (starOp p q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [coeff_starOp]; simp [shiftXi_eq_comp]

/-- Quotient of an operator polynomial by the outer coordinate variable $x$, dropping the
degree-$0$ term. -/
noncomputable def laurentDivX (p : LaurentOpPoly) : LaurentOpPoly :=
  p.sum fun j a ↦ if j = 0 then 0 else Polynomial.C a * Polynomial.X ^ (j - 1)

/-- Coefficient formula for `laurentDivX`. -/
lemma coeff_laurentDivX (p : LaurentOpPoly) (j : ℕ) :
    (laurentDivX p).coeff j = p.coeff (j + 1) := by
  rw [laurentDivX, Polynomial.coeff_sum, Polynomial.sum_def]
  have hterm : ∀ k ∈ p.support,
      (if k = 0 then (0 : LaurentOpPoly)
        else Polynomial.C (p.coeff k) * Polynomial.X ^ (k - 1)).coeff j =
        if k = j + 1 then p.coeff (j + 1) else 0 := fun k _ ↦ by
    cases k with
    | zero => simp
    | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_C_mul_X_pow]
        by_cases h : j = k <;> simp [h, eq_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h; · rfl
  · exact (Polynomial.notMem_support_iff.mp h).symm

/-- Left division by coordinate multiplication $x$ on $\mathrm{b}$-differential operators whose
$x = 0$ coefficient vanishes. -/
theorem laurentOpEval_divX {p : LaurentOpPoly} (h0 : p.coeff 0 = 0) :
    laurentShift.symm.toLinearMap.comp (laurentOpEval p) = laurentOpEval (laurentDivX p) := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  change laurentShift.symm (laurentOpEval p (Finsupp.single n 1)) =
    laurentOpEval (laurentDivX p) (Finsupp.single n 1)
  simp only [laurentOpEval_single, map_sum, map_smul]
  have hmul : p = Polynomial.X * laurentDivX p := by
    ext j; cases j with
    | zero => simp [h0]
    | succ j => rw [Polynomial.coeff_X_mul, coeff_laurentDivX]
  conv_lhs => rw [hmul]
  have hsupp : (Polynomial.X * laurentDivX p).support =
      (laurentDivX p).support.map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext j; cases j with | zero => simp | succ j => simp [Polynomial.coeff_X_mul]
  rw [hsupp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Polynomial.coeff_X_mul]
  congr 1; ext k; simp [Finsupp.single_apply]; grind

/-- Conjugated operator polynomial corresponding to $x \circ A \circ x^{-1}$. -/
noncomputable def laurentConjOp (p : LaurentOpPoly) : LaurentOpPoly :=
  p.sum fun j a ↦ Polynomial.C (shiftXi (-1) a) * Polynomial.X ^ j

private lemma coeff_laurentConjOp (p : LaurentOpPoly) (j : ℕ) :
    (laurentConjOp p).coeff j = shiftXi (-1) (p.coeff j) := by
  rw [laurentConjOp, Polynomial.coeff_sum, Polynomial.sum_def]
  simp_rw [Polynomial.coeff_C_mul_X_pow]; rw [Finset.sum_ite_eq]
  split_ifs with hj; · rfl
  · rw [Polynomial.notMem_support_iff.mp hj, map_zero]

/-- Degree preservation of `laurentConjOp` in the radial-frequency variable $\xi$. -/
lemma xiDeg_laurentConjOp_le (p : LaurentOpPoly) (j : ℕ) :
    ((laurentConjOp p).coeff j).natDegree ≤ (p.coeff j).natDegree := by
  rw [coeff_laurentConjOp]; exact natDegree_shiftXi_le (-1) (p.coeff j)

/-- Conjugation formula $x \circ \mathrm{Op}(p) \circ x^{-1} = \mathrm{Op}(\mathrm{conj}(p))$. -/
theorem laurentOpEval_conjOp (p : LaurentOpPoly) :
    laurentShift.toLinearMap.comp ((laurentOpEval p).comp laurentShift.symm.toLinearMap) =
      laurentOpEval (laurentConjOp p) := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  change laurentShift (laurentOpEval p (laurentShift.symm (Finsupp.single n 1))) =
    laurentOpEval (laurentConjOp p) (Finsupp.single n 1)
  have hs : laurentShift.symm (Finsupp.single n (1 : ℂ)) = Finsupp.single (n - 1) (1 : ℂ) := by
    ext k; simp [Finsupp.single_apply]; grind
  simp only [hs, laurentOpEval_single, map_sum, map_smul]
  have hsub : (laurentConjOp p).support ⊆ p.support := fun j hj ↦ by
    by_contra hnot; exact Polynomial.mem_support_iff.mp hj
      (by rw [coeff_laurentConjOp, Polynomial.notMem_support_iff.mp hnot, map_zero])
  rw [Finset.sum_subset hsub fun j _ hj ↦ by
    rw [Polynomial.notMem_support_iff.mp hj, Polynomial.eval_zero, zero_smul]]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsh : laurentShift (Finsupp.single (n - 1 + (j : ℤ)) (1 : ℂ)) =
      Finsupp.single (n + (j : ℤ)) (1 : ℂ) := by ext k; simp [Finsupp.single_apply]; grind
  rw [hsh, coeff_laurentConjOp, shiftXi_eq_comp, Polynomial.eval_comp]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; congr 2; push_cast; ring

section SymbolAlgebraAndDerivations

/-- Evaluation $\mathbb{C}$-algebra homomorphism $\mathbb{C}[\xi][x] \to C(\mathbb{R}^2,
\mathbb{C})$. -/
noncomputable def laurentEvalSymbol : LaurentOpPoly →ₐ[ℂ] (LaurentPhase → ℂ) where
  toFun p q := (p.map (Polynomial.evalRingHom (q.2 : ℂ))).eval (q.1 : ℂ)
  map_one' := by ext q; simp
  map_mul' _ _ := by ext r; simp
  map_zero' := by ext q; simp
  map_add' _ _ := by ext r; simp
  commutes' c := by
    ext q; change ((Polynomial.C (Polynomial.C c)).map
      (Polynomial.evalRingHom (q.2 : ℂ))).eval (q.1 : ℂ) = c; simp

/-- Faithfulness of symbol evaluation on $\mathbb{R} \times \mathbb{R}$. -/
theorem laurentEvalSymbol_injective : Function.Injective laurentEvalSymbol := by
  rw [injective_iff_map_eq_zero]; intro p hp; ext j r
  have hslice : ∀ ξ : ℝ, p.map (Polynomial.evalRingHom (ξ : ℂ)) = 0 := fun ξ ↦ by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_)
    rintro _ ⟨x, rfl⟩; simpa [Polynomial.IsRoot.def, laurentEvalSymbol] using congrFun hp (x, ξ)
  have hcoeff : p.coeff j = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_)
    rintro _ ⟨ξ, rfl⟩
    simpa [Polynomial.IsRoot.def] using congrArg (fun f : Polynomial ℂ ↦ f.coeff j) (hslice ξ)
  rw [hcoeff]; simp

private lemma continuous_laurentEvalSymbol (p : LaurentOpPoly) :
    Continuous (laurentEvalSymbol p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [map_add] using hp.add hq
  | monomial j a =>
      rw [show laurentEvalSymbol (Polynomial.monomial j a) =
          fun q ↦ (a.eval (q.2 : ℂ)) * (q.1 : ℂ) ^ j by
        ext q; rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [laurentEvalSymbol]]
      exact (Polynomial.continuous a |>.comp (Complex.continuous_ofReal.comp continuous_snd)).mul
        ((Complex.continuous_ofReal.comp continuous_fst).pow j)

/-- Continuous polynomial symbol subalgebra on `LaurentPhase`. -/
noncomputable def laurentSymAlg : Subalgebra ℂ (LaurentPhase → ℂ) := laurentEvalSymbol.range

/-- Every polynomial symbol `laurentEvalSymbol p` lies in `laurentSymAlg`. -/
lemma laurentEvalSymbol_mem_symAlg (p : LaurentOpPoly) : laurentEvalSymbol p ∈ laurentSymAlg :=
  ⟨p, rfl⟩

/-- Continuity of every symbol in `laurentSymAlg`. -/
theorem laurentSymAlg_continuous : ∀ f ∈ laurentSymAlg, Continuous f := by
  rintro _ ⟨p, rfl⟩; exact continuous_laurentEvalSymbol p

private noncomputable def evalSymEquiv : LaurentOpPoly ≃ₐ[ℂ] laurentSymAlg :=
  AlgEquiv.ofInjective laurentEvalSymbol laurentEvalSymbol_injective

/-- Radial-frequency derivative $\partial_\xi$ on `LaurentOpPoly`. -/
noncomputable def partialXiOp (p : LaurentOpPoly) : LaurentOpPoly :=
  p.sum fun j a ↦ Polynomial.C a.derivative * Polynomial.X ^ j

/-- Coefficient formula for `partialXiOp`. -/
lemma coeff_partialXiOp (p : LaurentOpPoly) (j : ℕ) :
    (partialXiOp p).coeff j = (p.coeff j).derivative := by
  rw [partialXiOp, Polynomial.coeff_sum, Polynomial.sum_def]
  simp_rw [Polynomial.coeff_C_mul_X_pow]; rw [Finset.sum_ite_eq]
  split_ifs with hj; · rfl
  · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.derivative_zero]

/-- Coordinate differentiation $\partial_x$ as a $\mathbb{C}$-derivation on `laurentSymAlg`. -/
noncomputable def laurentDerivCoord : Derivation ℂ laurentSymAlg laurentSymAlg where
  toFun f := evalSymEquiv (evalSymEquiv.symm f).derivative
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_one_eq_zero' := by simp
  leibniz' f g := by
    change evalSymEquiv (evalSymEquiv.symm (f * g)).derivative =
      f • evalSymEquiv (evalSymEquiv.symm g).derivative +
        g • evalSymEquiv (evalSymEquiv.symm f).derivative
    rw [map_mul, Polynomial.derivative_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul]; ring

private lemma partialXiOp_add (p q : LaurentOpPoly) :
    partialXiOp (p + q) = partialXiOp p + partialXiOp q := by
  ext j r; rw [coeff_partialXiOp, Polynomial.coeff_add, Polynomial.coeff_add, coeff_partialXiOp,
    coeff_partialXiOp, Polynomial.derivative_add, Polynomial.coeff_add]

private lemma partialXiOp_smul (c : ℂ) (p : LaurentOpPoly) :
    partialXiOp (c • p) = c • partialXiOp p := by
  ext j r; rw [coeff_partialXiOp, AddMonoidAlgebra.coeff_smul_apply,
    AddMonoidAlgebra.coeff_smul_apply, coeff_partialXiOp, Polynomial.derivative_smul,
    AddMonoidAlgebra.coeff_smul_apply]

private lemma partialXiOp_mul (p q : LaurentOpPoly) :
    partialXiOp (p * q) = p * partialXiOp q + partialXiOp p * q := by
  ext n r
  rw [coeff_partialXiOp, Polynomial.coeff_mul, map_sum, Polynomial.coeff_add, Polynomial.coeff_mul,
    Polynomial.coeff_mul, ← Finset.sum_add_distrib, ← Polynomial.lcoeff_apply,
    ← Polynomial.lcoeff_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun jk _ ↦ ?_
  simp only [Polynomial.lcoeff_apply, coeff_partialXiOp, Polynomial.derivative_mul,
    Polynomial.coeff_add]; ring

/-- Radial-frequency differentiation $\partial_\xi$ as a $\mathbb{C}$-derivation on
`laurentSymAlg`. -/
noncomputable def laurentDerivFreq : Derivation ℂ laurentSymAlg laurentSymAlg where
  toFun f := evalSymEquiv (partialXiOp (evalSymEquiv.symm f))
  map_add' f g := by rw [map_add, partialXiOp_add, map_add]
  map_smul' c f := by rw [map_smul, partialXiOp_smul, map_smul]; rfl
  map_one_eq_zero' := by
    change evalSymEquiv (partialXiOp (evalSymEquiv.symm 1)) = 0
    rw [map_one, show partialXiOp 1 = 0 by
      ext j r; rw [coeff_partialXiOp, Polynomial.coeff_one]; split_ifs <;> simp, map_zero]
  leibniz' f g := by
    change evalSymEquiv (partialXiOp (evalSymEquiv.symm (f * g))) =
      f • evalSymEquiv (partialXiOp (evalSymEquiv.symm g)) +
        g • evalSymEquiv (partialXiOp (evalSymEquiv.symm f))
    rw [map_mul, partialXiOp_mul, map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Coordinate symbol $(x, \xi) \mapsto x$ on `LaurentPhase`. -/
def laurentSymbolCoord : LaurentPhase → ℂ := fun q ↦ (q.1 : ℂ)

/-- Radial-frequency symbol $(x, \xi) \mapsto \xi$ on `LaurentPhase`. -/
def laurentSymbolFreq : LaurentPhase → ℂ := fun q ↦ (q.2 : ℂ)

/-- Pointwise evaluation of `laurentSymbolCoord`. -/
@[simp] lemma laurentSymbolCoord_apply (q : LaurentPhase) :
    laurentSymbolCoord q = (q.1 : ℂ) := by rfl

/-- Pointwise evaluation of `laurentSymbolFreq`. -/
@[simp] lemma laurentSymbolFreq_apply (q : LaurentPhase) :
    laurentSymbolFreq q = (q.2 : ℂ) := by rfl

/-- Symbol evaluation of $X$ is `laurentSymbolCoord`. -/
@[simp] lemma laurentEvalSymbol_X : laurentEvalSymbol Polynomial.X = laurentSymbolCoord := by
  ext q; simp [laurentEvalSymbol, laurentSymbolCoord]

/-- Symbol evaluation of $C(X)$ is `laurentSymbolFreq`. -/
@[simp] lemma laurentEvalSymbol_C_X :
    laurentEvalSymbol (Polynomial.C Polynomial.X) = laurentSymbolFreq := by
  ext q; simp [laurentEvalSymbol, laurentSymbolFreq]

/-- Membership of `laurentSymbolCoord` in `laurentSymAlg`. -/
lemma laurentSymbolCoord_mem_symAlg : laurentSymbolCoord ∈ laurentSymAlg :=
  ⟨Polynomial.X, laurentEvalSymbol_X⟩

/-- Membership of `laurentSymbolFreq` in `laurentSymAlg`. -/
lemma laurentSymbolFreq_mem_symAlg : laurentSymbolFreq ∈ laurentSymAlg :=
  ⟨Polynomial.C Polynomial.X, laurentEvalSymbol_C_X⟩

/-- Density of the interior locus $\{q \in \mathbb{R}^2 \mid x(q) \neq 0\}$. -/
theorem dense_laurentCoord_ne_zero : Dense {q : LaurentPhase | laurentSymbolCoord q ≠ 0} := by
  rw [Metric.dense_iff]
  intro q ε hε
  by_cases hq : q.1 = 0
  · refine ⟨(ε / 2, q.2), ?_, by simp [laurentSymbolCoord, ne_of_gt (half_pos hε)]⟩
    rw [Metric.mem_ball, Prod.dist_eq, hq, dist_self, max_eq_left (by positivity)]
    simp only [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
  · exact ⟨q, Metric.mem_ball_self hε, Complex.ofReal_ne_zero.mpr hq⟩

/-- Canonical $\mathrm{b}$-Poisson bracket $\{f, g\}_{\mathrm{b}} = x(\partial_\xi f \, \partial_x g
- \partial_x f \, \partial_\xi g)$ on `LaurentPhase`. -/
noncomputable def laurentBPoissonBracket (f g : LaurentPhase → ℂ) (q : LaurentPhase) : ℂ :=
  let _ : Decidable (f ∈ laurentSymAlg) := Classical.propDecidable _
  let _ : Decidable (g ∈ laurentSymAlg) := Classical.propDecidable _
  let dfx := if hf : f ∈ laurentSymAlg then (laurentDerivCoord ⟨f, hf⟩).1 q else 0
  let dfxi := if hf : f ∈ laurentSymAlg then (laurentDerivFreq ⟨f, hf⟩).1 q else 0
  let dgx := if hg : g ∈ laurentSymAlg then (laurentDerivCoord ⟨g, hg⟩).1 q else 0
  let dgxi := if hg : g ∈ laurentSymAlg then (laurentDerivFreq ⟨g, hg⟩).1 q else 0
  laurentSymbolCoord q * (dfxi * dgx - dfx * dgxi)

/-- Evaluation of `laurentBPoissonBracket` on two polynomial symbols. -/
theorem laurentBPoissonBracket_evalSymbol (p q : LaurentOpPoly) (pt : LaurentPhase) :
    laurentBPoissonBracket (laurentEvalSymbol p) (laurentEvalSymbol q) pt =
      laurentEvalSymbol (Polynomial.X *
        (partialXiOp p * q.derivative - p.derivative * partialXiOp q)) pt := by
  have hp : laurentEvalSymbol p ∈ laurentSymAlg := ⟨p, rfl⟩
  have hq : laurentEvalSymbol q ∈ laurentSymAlg := ⟨q, rfl⟩
  have heq : ∀ a : LaurentOpPoly, evalSymEquiv.symm ⟨laurentEvalSymbol a, ⟨a, rfl⟩⟩ = a :=
    fun a ↦ evalSymEquiv.injective (by
      apply Subtype.ext; ext r; rw [AlgEquiv.apply_symm_apply]; rfl)
  simp only [laurentBPoissonBracket, hp, hq, ↓reduceDIte]
  change laurentSymbolCoord pt *
      ((evalSymEquiv (partialXiOp (evalSymEquiv.symm ⟨laurentEvalSymbol p, hp⟩))).1 pt *
        (evalSymEquiv (evalSymEquiv.symm ⟨laurentEvalSymbol q, hq⟩).derivative).1 pt -
      (evalSymEquiv (evalSymEquiv.symm ⟨laurentEvalSymbol p, hp⟩).derivative).1 pt *
        (evalSymEquiv (partialXiOp (evalSymEquiv.symm ⟨laurentEvalSymbol q, hq⟩))).1 pt) = _
  rw [heq p, heq q]
  have hev : ∀ a : LaurentOpPoly, (evalSymEquiv a).1 pt = laurentEvalSymbol a pt := fun _ ↦ rfl
  rw [hev, hev, hev, hev, map_mul, map_sub, map_mul, map_mul]
  simp [laurentSymbolCoord, laurentEvalSymbol]

/-- $\mathrm{b}$-Poisson bracket against the coordinate symbol $x$. -/
theorem laurentBPoissonBracket_coord {f : LaurentPhase → ℂ} (hf : f ∈ laurentSymAlg)
    (q : LaurentPhase) :
    laurentBPoissonBracket f laurentSymbolCoord q =
      laurentSymbolCoord q * (laurentDerivFreq ⟨f, hf⟩).1 q := by
  have hx_eq : evalSymEquiv.symm ⟨laurentSymbolCoord, laurentSymbolCoord_mem_symAlg⟩ =
      Polynomial.X := evalSymEquiv.injective (by
    rw [AlgEquiv.apply_symm_apply]; apply Subtype.ext; exact laurentEvalSymbol_X.symm)
  have hdx : (laurentDerivCoord ⟨laurentSymbolCoord, laurentSymbolCoord_mem_symAlg⟩).1 q = 1 := by
    change (evalSymEquiv (evalSymEquiv.symm _).derivative).1 q = 1
    rw [hx_eq, Polynomial.derivative_X, map_one]; rfl
  have hdxi : (laurentDerivFreq ⟨laurentSymbolCoord, laurentSymbolCoord_mem_symAlg⟩).1 q = 0 := by
    change (evalSymEquiv (partialXiOp (evalSymEquiv.symm _))).1 q = 0
    rw [hx_eq, show partialXiOp Polynomial.X = 0 by
      ext j r; rw [coeff_partialXiOp, Polynomial.coeff_X]; split_ifs <;> simp, map_zero]; rfl
  simp only [laurentBPoissonBracket, hf, laurentSymbolCoord_mem_symAlg, ↓reduceDIte, hdx, hdxi]
  ring

/-- $\mathrm{b}$-Poisson bracket against the radial-frequency symbol $\xi$. -/
theorem laurentBPoissonBracket_freq {f : LaurentPhase → ℂ} (hf : f ∈ laurentSymAlg)
    (q : LaurentPhase) :
    laurentBPoissonBracket laurentSymbolFreq f q =
      laurentSymbolCoord q * (laurentDerivCoord ⟨f, hf⟩).1 q := by
  have hxi_eq : evalSymEquiv.symm ⟨laurentSymbolFreq, laurentSymbolFreq_mem_symAlg⟩ =
      Polynomial.C Polynomial.X := evalSymEquiv.injective (by
    rw [AlgEquiv.apply_symm_apply]; apply Subtype.ext; exact laurentEvalSymbol_C_X.symm)
  have hdx : (laurentDerivCoord ⟨laurentSymbolFreq, laurentSymbolFreq_mem_symAlg⟩).1 q = 0 := by
    change (evalSymEquiv (evalSymEquiv.symm _).derivative).1 q = 0
    rw [hxi_eq, Polynomial.derivative_C, map_zero]; rfl
  have hdxi : (laurentDerivFreq ⟨laurentSymbolFreq, laurentSymbolFreq_mem_symAlg⟩).1 q = 1 := by
    change (evalSymEquiv (partialXiOp (evalSymEquiv.symm _))).1 q = 1
    rw [hxi_eq, show partialXiOp (Polynomial.C Polynomial.X) = 1 by
      ext j r; rw [coeff_partialXiOp, Polynomial.coeff_C, Polynomial.coeff_one]; split_ifs <;> simp,
      map_one]; rfl
  simp only [laurentBPoissonBracket, hf, laurentSymbolFreq_mem_symAlg, ↓reduceDIte, hdx, hdxi]; ring

end SymbolAlgebraAndDerivations

section WeightedBSobolevSeminorm

private lemma seminorm_sum_le {ι : Type*} (p : Seminorm ℂ LaurentDist) (s : Finset ι)
    (f : ι → LaurentDist) : p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add p _ _).trans (add_le_add le_rfl ih)

/-- Unified weighted $\mathrm{b}$-Sobolev seminorm on `LaurentDist`:
$\|u\|_{h, s, \ell} = \sum_n |u_n| \, 2^{-n + \ell} (1 + |h|\,|n|)^{s(0, 0)}$. -/
noncomputable def laurentWeightSeminorm (h : ℝ) (s : LaurentPhase → ℝ) (ℓ : ℝ) :
    Seminorm ℂ LaurentDist where
  toFun u := u.sum fun n c ↦ ‖c‖ * (2 : ℝ) ^ (-(n : ℝ) + ℓ) * (1 + |h| * |(n : ℝ)|) ^ (s (0, 0))
  map_zero' := by simp
  add_le' u v := by
    have hsub : ∀ w : LaurentDist, w.support ⊆ u.support ∪ v.support →
        w.sum (fun n c ↦ ‖c‖ * (2 : ℝ) ^ (-(n : ℝ) + ℓ) * (1 + |h| * |(n : ℝ)|) ^ (s (0, 0))) =
        ∑ n ∈ u.support ∪ v.support, ‖w n‖ * (2 : ℝ) ^ (-(n : ℝ) + ℓ) *
          (1 + |h| * |(n : ℝ)|) ^ (s (0, 0)) := fun w hw ↦
      Finset.sum_subset hw fun n _ hn ↦ by rw [Finsupp.notMem_support_iff.mp hn]; simp
    rw [hsub (u + v) Finsupp.support_add, hsub u Finset.subset_union_left,
      hsub v Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hle := mul_le_mul_of_nonneg_right (norm_add_le (u n) (v n))
      (show 0 ≤ (2 : ℝ) ^ (-(n : ℝ) + ℓ) * (1 + |h| * |(n : ℝ)|) ^ (s (0, 0)) by positivity)
    simp only [Finsupp.add_apply]; linarith
  neg' u := by
    change (Finsupp.sum (-u) _) = Finsupp.sum u _
    rw [Finsupp.sum, Finsupp.sum, Finsupp.support_neg]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  smul' a u := by
    change (Finsupp.sum (a • u) _) = ‖a‖ * Finsupp.sum u _
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact (Finset.sum_subset Finsupp.support_smul fun n _ hn ↦ by
      rw [Finsupp.notMem_support_iff.mp hn]; simp).trans (Finset.sum_congr rfl fun n _ ↦ by
      simp only [Finsupp.smul_apply, smul_eq_mul, norm_mul]; ring)

private lemma laurentWeightSeminorm_apply (h : ℝ) (s : LaurentPhase → ℝ) (ℓ : ℝ) (u : LaurentDist) :
    laurentWeightSeminorm h s ℓ u =
      u.sum fun n c ↦ ‖c‖ * (2 : ℝ) ^ (-(n : ℝ) + ℓ) * (1 + |h| * |(n : ℝ)|) ^ (s (0, 0)) := rfl

/-- Order and weight monotonicity of `laurentWeightSeminorm`. -/
theorem laurentWeightSeminorm_mono {h : ℝ} {s₁ s₂ : LaurentPhase → ℝ} {ℓ₁ ℓ₂ : ℝ}
    (hs : ∀ q, s₁ q ≤ s₂ q) (hℓ : ℓ₁ ≤ ℓ₂) :
    laurentWeightSeminorm h s₁ ℓ₁ ≤ laurentWeightSeminorm h s₂ ℓ₂ := fun u ↦
  Finset.sum_le_sum fun n _ ↦ mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (norm_nonneg _))
    (Real.rpow_le_rpow_of_exponent_le
      (by linarith [mul_nonneg (abs_nonneg h) (abs_nonneg (n : ℝ))]) (hs (0, 0)))
    (by positivity) (by positivity)

private lemma rpow_shift_le {h : ℝ} (hh : |h| ≤ 1) (k : ℤ) (s : ℝ) (n : ℤ) :
    (1 + |h| * |((n + k : ℤ) : ℝ)|) ^ s ≤ (1 + |(k : ℝ)|) ^ |s| * (1 + |h| * |(n : ℝ)|) ^ s := by
  have hb1 : 1 ≤ 1 + |h| * |(n : ℝ)| := by linarith [mul_nonneg (abs_nonneg h) (abs_nonneg (n : ℝ))]
  have hb2 : 1 ≤ 1 + |h| * |((n + k : ℤ) : ℝ)| := by
    linarith [mul_nonneg (abs_nonneg h) (abs_nonneg ((n + k : ℤ) : ℝ))]
  have hc : 1 ≤ 1 + |(k : ℝ)| := by linarith [abs_nonneg (k : ℝ)]
  have hup : 1 + |h| * |((n + k : ℤ) : ℝ)| ≤ (1 + |(k : ℝ)|) * (1 + |h| * |(n : ℝ)|) := by
    have htri : |((n + k : ℤ) : ℝ)| ≤ |(n : ℝ)| + |(k : ℝ)| := by push_cast; exact abs_add_le _ _
    nlinarith [abs_nonneg (k : ℝ), abs_nonneg (n : ℝ), abs_nonneg h]
  have hdn : 1 + |h| * |(n : ℝ)| ≤ (1 + |(k : ℝ)|) * (1 + |h| * |((n + k : ℤ) : ℝ)|) := by
    have htri : |(n : ℝ)| ≤ |((n + k : ℤ) : ℝ)| + |(k : ℝ)| := by
      rw [show (n : ℝ) = ((n + k : ℤ) : ℝ) + (-(k : ℝ)) by push_cast; ring]
      exact (abs_add_le _ _).trans (by simp)
    nlinarith [abs_nonneg (k : ℝ), abs_nonneg ((n + k : ℤ) : ℝ), abs_nonneg h]
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hup hs
  · push Not at hs; rw [abs_of_neg hs]
    have h1 := Real.rpow_le_rpow (by positivity) hdn (show 0 ≤ -s by linarith)
    rw [Real.mul_rpow (by positivity) (by positivity)] at h1
    have hneg : ∀ x : ℝ, 0 < x → x ^ s = (x ^ (-s))⁻¹ := fun x hx ↦ by
      rw [← Real.rpow_neg hx.le, neg_neg]
    rw [hneg _ (by positivity), hneg _ (by positivity), inv_le_iff_one_le_mul₀ (by positivity),
      mul_right_comm, mul_comm _ ((1 + |h| * |(n : ℝ)|) ^ (-s))⁻¹, ← div_eq_inv_mul,
      one_le_div (by positivity)]; exact h1

private lemma laurentWeightSeminorm_mapDomain_le {h : ℝ} (hh : |h| ≤ 1) (k : ℤ)
    (s : LaurentPhase → ℝ) (ℓ : ℝ) (u : LaurentDist) :
    laurentWeightSeminorm h s (ℓ + (k : ℝ)) (Finsupp.equivMapDomain (Equiv.addRight k) u) ≤
      (1 + |(k : ℝ)|) ^ |s (0, 0)| * laurentWeightSeminorm h s ℓ u := by
  rw [laurentWeightSeminorm_apply, laurentWeightSeminorm_apply,
    Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index_inj (Equiv.addRight k).injective,
    Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  change ‖u n‖ * (2 : ℝ) ^ (-((n + k : ℤ) : ℝ) + (ℓ + (k : ℝ))) *
    (1 + |h| * |((n + k : ℤ) : ℝ)|) ^ (s (0, 0)) ≤ _
  rw [show -((n + k : ℤ) : ℝ) + (ℓ + (k : ℝ)) = -(n : ℝ) + ℓ by push_cast; ring]
  have hle := mul_le_mul_of_nonneg_left (rpow_shift_le hh k (s (0, 0)) n)
    (show 0 ≤ ‖u n‖ * (2 : ℝ) ^ (-(n : ℝ) + ℓ) by positivity)
  linarith

/-- Uniform weight-increasing Sobolev bound for `laurentShift` ($x$) whenever $|h| \le 1$. -/
theorem laurentWeightSeminorm_shift_le {h : ℝ} (hh : |h| ≤ 1) (s : LaurentPhase → ℝ) (ℓ : ℝ)
    (u : LaurentDist) : laurentWeightSeminorm h s (ℓ + 1) (laurentShift u) ≤
      (2 : ℝ) ^ |s (0, 0)| * laurentWeightSeminorm h s ℓ u := by
  have h1 := laurentWeightSeminorm_mapDomain_le hh 1 s ℓ u; norm_num at h1; exact h1

/-- Uniform weight-decreasing Sobolev bound for `laurentShift.symm` ($x^{-1}$) when $|h| \le 1$. -/
theorem laurentWeightSeminorm_shift_symm_le {h : ℝ} (hh : |h| ≤ 1) (s : LaurentPhase → ℝ) (ℓ : ℝ)
    (u : LaurentDist) : laurentWeightSeminorm h s (ℓ - 1) (laurentShift.symm u) ≤
      (2 : ℝ) ^ |s (0, 0)| * laurentWeightSeminorm h s ℓ u := by
  have h1 := laurentWeightSeminorm_mapDomain_le hh (-1) s ℓ u; norm_num at h1
  rw [sub_eq_add_neg]; exact h1

/-- Uniform weighted $\mathrm{b}$-Sobolev mapping bound for $h^d \, \mathrm{Op}(p)$ of
$\xi$-degree $\le d \le m$ across $h \in (0, 1]$. -/
theorem laurentWeightSeminorm_op_le {p : LaurentOpPoly} {d : ℕ} {m : ℝ}
    (hp : ∀ j, (p.coeff j).natDegree ≤ d) (hdm : (d : ℝ) ≤ m) (s : LaurentPhase → ℝ) (ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ u : LaurentDist,
      laurentWeightSeminorm h (fun q ↦ s q - m) ℓ (((h : ℂ) ^ d) • laurentOpEval p u) ≤
        C * laurentWeightSeminorm h s ℓ u := by
  let C : ℝ := ∑ j ∈ p.support, (∑ r ∈ (p.coeff j).support, ‖(p.coeff j).coeff r‖) *
    (1 + (j : ℝ)) ^ |s (0, 0) - m|
  refine ⟨C, Finset.sum_nonneg fun j _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Real.rpow_nonneg (by positivity) _), fun h hh0 hh1 u ↦ ?_⟩
  have habs : |h| = h := abs_of_pos hh0
  have hsingle : ∀ (n : ℤ) (c : ℂ),
      laurentWeightSeminorm h (fun q ↦ s q - m) ℓ
          (((h : ℂ) ^ d) • laurentOpEval p (Finsupp.single n c)) ≤
        C * (‖c‖ * (2 : ℝ) ^ (-(n : ℝ) + ℓ) * (1 + |h| * |(n : ℝ)|) ^ (s (0, 0))) := fun n c ↦ by
    rw [show Finsupp.single n c = c • Finsupp.single n (1 : ℂ) by simp, LinearMap.map_smul,
      smul_comm, map_smul_eq_mul, laurentOpEval_single, Finset.smul_sum]
    refine (mul_le_mul_of_nonneg_left
      (seminorm_sum_le (laurentWeightSeminorm h (fun q ↦ s q - m) ℓ) p.support _)
      (norm_nonneg c)).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [smul_smul, map_smul_eq_mul, laurentWeightSeminorm_apply]
    simp only [Finsupp.sum_single_index, norm_zero, zero_mul, norm_one, one_mul]
    have hpoly_bd : ‖(h : ℂ) ^ d * (p.coeff j).eval (-Complex.I * (n : ℂ))‖ ≤
        (∑ r ∈ (p.coeff j).support, ‖(p.coeff j).coeff r‖) * (1 + |h| * |(n : ℝ)|) ^ m := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun r hr ↦ ?_
      have hrd : r ≤ d := (Polynomial.le_natDegree_of_mem_supp r hr).trans (hp j)
      rw [show ‖(h : ℂ) ^ d * ((p.coeff j).coeff r * (-Complex.I * (n : ℂ)) ^ r)‖ =
          ‖(p.coeff j).coeff r‖ * h ^ (d - r) * (h * |(n : ℝ)|) ^ r by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs, habs,
          show h ^ d = h ^ (d - r) * h ^ r by rw [← pow_add, Nat.sub_add_cancel hrd], mul_pow]
        ring]
      have h2 : (h * |(n : ℝ)|) ^ r ≤ (1 + |h| * |(n : ℝ)|) ^ m := by
        rw [habs]
        calc (h * |(n : ℝ)|) ^ r ≤ (1 + h * |(n : ℝ)|) ^ r :=
              pow_le_pow_left₀ (by positivity) (by linarith) r
          _ = (1 + h * |(n : ℝ)|) ^ (r : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (1 + h * |(n : ℝ)|) ^ m := Real.rpow_le_rpow_of_exponent_le
              (by linarith [mul_nonneg hh0.le (abs_nonneg (n : ℝ))])
              (le_trans (Nat.cast_le.mpr hrd) hdm)
      have hle := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_one₀ (n := d - r) hh0.le hh1)
          (norm_nonneg ((p.coeff j).coeff r)))
        h2 (by positivity) (by positivity)
      linarith
    have hpow2 : (2 : ℝ) ^ (-((n + (j : ℤ) : ℤ) : ℝ) + ℓ) ≤ (2 : ℝ) ^ (-(n : ℝ) + ℓ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have hrp := rpow_shift_le (by rw [habs]; exact hh1) (j : ℤ) (s (0, 0) - m) n
    rw [show |((j : ℤ) : ℝ)| = (j : ℝ) by simp] at hrp
    have hmul_rpow : (1 + |h| * |(n : ℝ)|) ^ m * (1 + |h| * |(n : ℝ)|) ^ (s (0, 0) - m) =
        (1 + |h| * |(n : ℝ)|) ^ (s (0, 0)) := by
      rw [← Real.rpow_add (by linarith [mul_nonneg (abs_nonneg h) (abs_nonneg (n : ℝ))])]
      congr 1; ring
    have hsum_nn : 0 ≤ ∑ r ∈ (p.coeff j).support, ‖(p.coeff j).coeff r‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc ‖c‖ * (‖(h : ℂ) ^ d * (p.coeff j).eval (-Complex.I * (n : ℂ))‖ *
          ((2 : ℝ) ^ (-((n + (j : ℤ) : ℤ) : ℝ) + ℓ) *
            (1 + |h| * |((n + (j : ℤ) : ℤ) : ℝ)|) ^ (s (0, 0) - m)))
        ≤ ‖c‖ * (((∑ r ∈ (p.coeff j).support, ‖(p.coeff j).coeff r‖) *
            (1 + |h| * |(n : ℝ)|) ^ m) * ((2 : ℝ) ^ (-(n : ℝ) + ℓ) *
            ((1 + (j : ℝ)) ^ |s (0, 0) - m| * (1 + |h| * |(n : ℝ)|) ^ (s (0, 0) - m)))) := by gcongr
      _ = (∑ r ∈ (p.coeff j).support, ‖(p.coeff j).coeff r‖) * (1 + (j : ℝ)) ^ |s (0, 0) - m| *
            (‖c‖ * (2 : ℝ) ^ (-(n : ℝ) + ℓ) *
              ((1 + |h| * |(n : ℝ)|) ^ m * (1 + |h| * |(n : ℝ)|) ^ (s (0, 0) - m))) := by ring
      _ = _ := by rw [hmul_rpow]
  conv_lhs => rw [← Finsupp.sum_single u, Finsupp.sum, map_sum, Finset.smul_sum]
  refine (seminorm_sum_le (laurentWeightSeminorm h (fun q ↦ s q - m) ℓ) u.support _).trans ?_
  rw [laurentWeightSeminorm_apply, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ ↦ hsingle n (u n)

end WeightedBSobolevSeminorm

section ConcreteCalculi

/-- Degree-$k$ homogeneous radial-frequency slice of an operator polynomial. -/
noncomputable def laurentHomSlice (k : ℕ) (p : LaurentOpPoly) : LaurentOpPoly :=
  p.sum fun j a ↦ Polynomial.C (Polynomial.C (a.coeff k) * Polynomial.X ^ k) * Polynomial.X ^ j

/-- Coefficient formula for `laurentHomSlice`. -/
lemma coeff_laurentHomSlice (k : ℕ) (p : LaurentOpPoly) (j : ℕ) :
    (laurentHomSlice k p).coeff j = Polynomial.C ((p.coeff j).coeff k) * Polynomial.X ^ k := by
  rw [laurentHomSlice, Polynomial.coeff_sum, Polynomial.sum_def]
  simp_rw [Polynomial.coeff_C_mul_X_pow]; rw [Finset.sum_ite_eq]
  split_ifs with hj; · rfl
  · rw [Polynomial.notMem_support_iff.mp hj]; simp

/-- Additivity of `laurentHomSlice`. -/
lemma laurentHomSlice_add (k : ℕ) (p q : LaurentOpPoly) :
    laurentHomSlice k (p + q) = laurentHomSlice k p + laurentHomSlice k q := by
  ext j r; simp [coeff_laurentHomSlice, add_mul]

private lemma laurentHomSlice_smul (k : ℕ) (c : ℂ) (p : LaurentOpPoly) :
    laurentHomSlice k (c • p) = c • laurentHomSlice k p := by
  ext j r
  simp only [coeff_laurentHomSlice, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    Polynomial.coeff_C_mul_X_pow]; split_ifs <;> simp

/-- Multiplicativity of `laurentHomSlice` on the non-commutative product `starOp`. -/
lemma laurentHomSlice_starOp {p q : LaurentOpPoly} {k₁ k₂ : ℕ}
    (hp : ∀ j, (p.coeff j).natDegree ≤ k₁) (hq : ∀ j, (q.coeff j).natDegree ≤ k₂) :
    laurentHomSlice (k₁ + k₂) (starOp p q) = laurentHomSlice k₁ p * laurentHomSlice k₂ q := by
  ext n r
  rw [coeff_laurentHomSlice, Polynomial.coeff_C_mul_X_pow, coeff_starOp_top hp hq,
    Polynomial.coeff_mul, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, coeff_laurentHomSlice,
    show ∀ j k, (Polynomial.C ((p.coeff j).coeff k₁) * Polynomial.X ^ k₁) *
        (Polynomial.C ((q.coeff k).coeff k₂) * Polynomial.X ^ k₂) =
        Polynomial.C ((p.coeff j).coeff k₁ * (q.coeff k).coeff k₂) * Polynomial.X ^ (k₁ + k₂) from
      fun j k ↦ by rw [map_mul, pow_add]; ring,
    Polynomial.coeff_C_mul_X_pow]
  split_ifs with hr
  · rfl
  · simp

/-- Principal-symbol $\mathrm{b}$-Poisson bracket identity for commutators of `starOp`. -/
lemma laurentHomSlice_starOp_comm {p q : LaurentOpPoly} {k₁ k₂ : ℕ}
    (hp : ∀ j, (p.coeff j).natDegree ≤ k₁) (hq : ∀ j, (q.coeff j).natDegree ≤ k₂)
    (hpos : 1 ≤ k₁ + k₂) :
    laurentHomSlice (k₁ + k₂ - 1) (starOp p q - starOp q p) =
      (-Complex.I) • (Polynomial.X *
        (partialXiOp (laurentHomSlice k₁ p) * (laurentHomSlice k₂ q).derivative -
          (laurentHomSlice k₁ p).derivative * partialXiOp (laurentHomSlice k₂ q))) := by
  ext n r
  rw [coeff_laurentHomSlice, coeff_starOp_comm_subtop hp hq hpos, Polynomial.coeff_C_mul_X_pow,
    AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  cases n with
  | zero => simp
  | succ n =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul,
        Polynomial.coeff_sub, ← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum,
        map_sum, ← Finset.sum_sub_distrib]
      have hterm1 : ∀ a b : ℕ, (Polynomial.lcoeff ℂ r)
            ((partialXiOp (laurentHomSlice k₁ p)).coeff a *
              (laurentHomSlice k₂ q).derivative.coeff b) =
            if r = k₁ + k₂ - 1 then
              (k₁ : ℂ) * ((b + 1 : ℕ) : ℂ) * ((p.coeff a).coeff k₁ * (q.coeff (b + 1)).coeff k₂)
            else 0 := fun a b ↦ by
        simp only [Polynomial.lcoeff_apply, coeff_partialXiOp, coeff_laurentHomSlice,
          Polynomial.coeff_derivative, Polynomial.derivative_C_mul_X_pow]
        by_cases hk1 : k₁ = 0; · subst hk1; simp
        have hm : Polynomial.C ((p.coeff a).coeff k₁ * (k₁ : ℂ)) * Polynomial.X ^ (k₁ - 1) *
            (Polynomial.C ((q.coeff (b + 1)).coeff k₂) * Polynomial.X ^ k₂ *
              ((b : Polynomial ℂ) + 1)) = Polynomial.C ((k₁ : ℂ) * ((b + 1 : ℕ) : ℂ) *
              ((p.coeff a).coeff k₁ * (q.coeff (b + 1)).coeff k₂)) *
              Polynomial.X ^ (k₁ + k₂ - 1) := by
          rw [show ((b : Polynomial ℂ) + 1) = Polynomial.C ((b + 1 : ℕ) : ℂ) by simp,
            show k₁ + k₂ - 1 = (k₁ - 1) + k₂ by omega, pow_add]; simp only [Polynomial.C_mul]; ring
        rw [hm, Polynomial.coeff_C_mul_X_pow]
      have hterm2 : ∀ a b : ℕ, (Polynomial.lcoeff ℂ r)
            ((laurentHomSlice k₁ p).derivative.coeff a *
              (partialXiOp (laurentHomSlice k₂ q)).coeff b) =
            if r = k₁ + k₂ - 1 then
              (k₂ : ℂ) * ((a + 1 : ℕ) : ℂ) * ((p.coeff (a + 1)).coeff k₁ * (q.coeff b).coeff k₂)
            else 0 := fun a b ↦ by
        simp only [Polynomial.lcoeff_apply, coeff_partialXiOp, coeff_laurentHomSlice,
          Polynomial.coeff_derivative, Polynomial.derivative_C_mul_X_pow]
        by_cases hk2 : k₂ = 0; · subst hk2; simp
        have hm : Polynomial.C ((p.coeff (a + 1)).coeff k₁) * Polynomial.X ^ k₁ *
            ((a : Polynomial ℂ) + 1) * (Polynomial.C ((q.coeff b).coeff k₂ * (k₂ : ℂ)) *
              Polynomial.X ^ (k₂ - 1)) = Polynomial.C ((k₂ : ℂ) * ((a + 1 : ℕ) : ℂ) *
              ((p.coeff (a + 1)).coeff k₁ * (q.coeff b).coeff k₂)) *
              Polynomial.X ^ (k₁ + k₂ - 1) := by
          rw [show ((a : Polynomial ℂ) + 1) = Polynomial.C ((a + 1 : ℕ) : ℂ) by simp,
            show k₁ + k₂ - 1 = k₁ + (k₂ - 1) by omega, pow_add]; simp only [Polynomial.C_mul]; ring
        rw [hm, Polynomial.coeff_C_mul_X_pow]
      simp_rw [hterm1, hterm2]
      by_cases hr : r = k₁ + k₂ - 1
      · simp only [hr, ↓reduceIte, Finset.sum_sub_distrib]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun j k ↦ ((k₁ : ℂ) * (k : ℂ) - (k₂ : ℂ) * (j : ℂ)) *
              ((p.coeff j).coeff k₁ * (q.coeff k).coeff k₂)) (n + 1),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ (k₁ : ℂ) * ((b + 1 : ℕ) : ℂ) *
            ((p.coeff a).coeff k₁ * (q.coeff (b + 1)).coeff k₂)) n,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ (k₂ : ℂ) * ((a + 1 : ℕ) : ℂ) *
            ((p.coeff (a + 1)).coeff k₁ * (q.coeff b).coeff k₂)) n]
        have hs1 : ∑ j ∈ Finset.range (n + 2), ((k₁ : ℂ) * ((n + 1 - j : ℕ) : ℂ)) *
            ((p.coeff j).coeff k₁ * (q.coeff (n + 1 - j)).coeff k₂) = ∑ j ∈ Finset.range (n + 1),
              (k₁ : ℂ) * ((n - j + 1 : ℕ) : ℂ) *
                ((p.coeff j).coeff k₁ * (q.coeff (n - j + 1)).coeff k₂) := by
          rw [Finset.sum_range_succ]
          simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [show n + 1 - j = n - j + 1 by have := Finset.mem_range.mp hj; omega]
        have hs2 : ∑ j ∈ Finset.range (n + 2), ((k₂ : ℂ) * (j : ℂ)) *
            ((p.coeff j).coeff k₁ * (q.coeff (n + 1 - j)).coeff k₂) = ∑ j ∈ Finset.range (n + 1),
              (k₂ : ℂ) * ((j + 1 : ℕ) : ℂ) *
                ((p.coeff (j + 1)).coeff k₁ * (q.coeff (n - j)).coeff k₂) := by
          rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [show n + 1 - (j + 1) = n - j by omega]
        rw [← hs1, ← hs2, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · simp [hr]

private noncomputable def conjPolyEquiv : Polynomial ℂ ≃ₛₗ[starRingEnd ℂ] Polynomial ℂ where
  toFun a := a.map (starRingEnd ℂ)
  invFun a := a.map (starRingEnd ℂ)
  map_add' _ _ := Polynomial.map_add _
  map_smul' _ _ := by ext r; simp
  left_inv _ := by ext r; simp
  right_inv _ := by ext r; simp

private noncomputable def conjOpPoly (p : LaurentOpPoly) : LaurentOpPoly :=
  p.map (Polynomial.mapRingHom (starRingEnd ℂ))

private noncomputable def laurentFormalAdjoint :
    (LaurentDist →ₗ[ℂ] LaurentDist) →ₛₗ[starRingEnd ℂ] (LaurentDist →ₗ[ℂ] LaurentDist) where
  toFun T := laurentOpEval (conjOpPoly (leftInvOp T))
  map_add' _ _ := by simp [conjOpPoly, map_add]
  map_smul' c A := by
    rw [map_smul, show conjOpPoly (c • leftInvOp A) = (starRingEnd ℂ c) • conjOpPoly (leftInvOp A)
      by ext j r; simp [conjOpPoly], map_smul]

private noncomputable def laurentBdryFormalAdjoint :
    (Polynomial ℂ →ₗ[ℂ] Polynomial ℂ) →ₛₗ[starRingEnd ℂ] (Polynomial ℂ →ₗ[ℂ] Polynomial ℂ) where
  toFun B :=
    { toFun := fun f ↦ conjPolyEquiv (B (conjPolyEquiv f))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun c f ↦ by
        rw [conjPolyEquiv.map_smulₛₗ, B.map_smul, conjPolyEquiv.map_smulₛₗ,
          starRingEnd_self_apply]; rfl }
  map_add' _ _ := by ext f; simp
  map_smul' c A := LinearMap.ext fun f ↦ by
    change conjPolyEquiv (c • A (conjPolyEquiv f)) = _
    rw [conjPolyEquiv.map_smulₛₗ]; rfl

private noncomputable def laurentPsiBOp (m : ℝ) : Submodule ℂ (LaurentDist →ₗ[ℂ] LaurentDist) where
  carrier := {T | T = 0 ∨ (0 ≤ m ∧ ∃ p : LaurentOpPoly,
    (∀ j, (p.coeff j).natDegree ≤ ⌊m⌋₊) ∧ T = laurentOpEval p)}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro A B (rfl | ⟨hm, p, hp, rfl⟩) (rfl | ⟨hm', q, hq, rfl⟩)
    · exact Or.inl (add_zero 0)
    · exact Or.inr ⟨hm', q, hq, by simp⟩
    · exact Or.inr ⟨hm, p, hp, by simp⟩
    · exact Or.inr ⟨hm, p + q, fun j ↦ by
        rw [Polynomial.coeff_add]; exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (hp j) (hq j)), (map_add _ _ _).symm⟩
  smul_mem' := by
    rintro c A (rfl | ⟨hm, p, hp, rfl⟩)
    · exact Or.inl (smul_zero c)
    · exact Or.inr ⟨hm, c • p, fun j ↦ by
        rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.smul_eq_C_mul]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (hp j), (map_smul _ _ _).symm⟩

private noncomputable def laurentHomSymbol (m : ℝ) (T : LaurentDist →ₗ[ℂ] LaurentDist) :
    LaurentPhase → ℂ :=
  let _ : Decidable (∃ k : ℕ, m = (k : ℝ)) := Classical.propDecidable _
  if h : ∃ k : ℕ, m = (k : ℝ) then laurentEvalSymbol (laurentHomSlice h.choose (leftInvOp T)) else 0

private lemma laurentHomSymbol_nat (k : ℕ) (p : LaurentOpPoly) :
    laurentHomSymbol (k : ℝ) (laurentOpEval p) = laurentEvalSymbol (laurentHomSlice k p) := by
  have hex : ∃ n : ℕ, (k : ℝ) = (n : ℝ) := ⟨k, rfl⟩
  simp only [laurentHomSymbol, hex, ↓reduceDIte, leftInvOp_opEval]
  rw [show hex.choose = k from Nat.cast_injective hex.choose_spec.symm]

private lemma laurentHomSymbol_zero (m : ℝ) : laurentHomSymbol m 0 = 0 := by
  by_cases h : ∃ k : ℕ, m = (k : ℝ)
  · simp only [laurentHomSymbol, h, ↓reduceDIte, map_zero]
    rw [show laurentHomSlice h.choose 0 = 0 by ext j r; simp [coeff_laurentHomSlice], map_zero]
  · simp [laurentHomSymbol, h]

private lemma laurentHomSymbol_eq_zero_of_lt {k : ℕ} {p : LaurentOpPoly}
    (hp : ∀ j, (p.coeff j).natDegree < k) : laurentHomSymbol (k : ℝ) (laurentOpEval p) = 0 := by
  rw [laurentHomSymbol_nat, show laurentHomSlice k p = 0 by
    ext j r; rw [coeff_laurentHomSlice, Polynomial.coeff_eq_zero_of_natDegree_lt (hp j)]; simp,
    map_zero]

private lemma laurentHomSymbol_starOp_eq_zero_of_lt {m₁ m₂ : ℝ} {p q : LaurentOpPoly}
    (hp : ∀ j, (p.coeff j).natDegree ≤ ⌊m₁⌋₊) (hq : ∀ j, (q.coeff j).natDegree ≤ ⌊m₂⌋₊)
    (hlt : (⌊m₁⌋₊ : ℝ) + (⌊m₂⌋₊ : ℝ) < m₁ + m₂) :
    laurentHomSymbol (m₁ + m₂) (laurentOpEval (starOp p q)) = 0 := by
  by_cases hsum : ∃ k : ℕ, m₁ + m₂ = (k : ℝ)
  · rcases hsum with ⟨k, hk⟩
    have hkl : ⌊m₁⌋₊ + ⌊m₂⌋₊ < k := by
      exact_mod_cast (by push_cast; linarith : ((⌊m₁⌋₊ + ⌊m₂⌋₊ : ℕ) : ℝ) < (k : ℝ))
    rw [hk, laurentHomSymbol_eq_zero_of_lt fun j ↦ (xiDeg_starOp_le hp hq j).trans_lt hkl]
  · simp [laurentHomSymbol, hsum]

private lemma laurentHomSymbol_comm_eq_zero_of_lt {m₁ m₂ : ℝ} {p q : LaurentOpPoly}
    (hp : ∀ j, (p.coeff j).natDegree ≤ ⌊m₁⌋₊) (hq : ∀ j, (q.coeff j).natDegree ≤ ⌊m₂⌋₊)
    (hlt : (⌊m₁⌋₊ : ℝ) + (⌊m₂⌋₊ : ℝ) < m₁ + m₂) :
    laurentHomSymbol (m₁ + m₂ - 1) (laurentOpEval (starOp p q - starOp q p)) = 0 := by
  by_cases hsum : ∃ k : ℕ, m₁ + m₂ - 1 = (k : ℝ)
  · rcases hsum with ⟨k, hk⟩
    by_cases hdeg : ⌊m₁⌋₊ + ⌊m₂⌋₊ = 0
    · obtain ⟨h1, h2⟩ : ⌊m₁⌋₊ = 0 ∧ ⌊m₂⌋₊ = 0 := by omega
      rw [h1] at hp; rw [h2] at hq
      rw [starOp_comm_eq_zero_of_deg_zero hp hq, map_zero, laurentHomSymbol_zero]
    · have hkl : ⌊m₁⌋₊ + ⌊m₂⌋₊ - 1 < k := by
        have : ⌊m₁⌋₊ + ⌊m₂⌋₊ < k + 1 := by
          exact_mod_cast (by push_cast; linarith : ((⌊m₁⌋₊ + ⌊m₂⌋₊ : ℕ) : ℝ) < (k : ℝ) + 1)
        omega
      rw [hk, laurentHomSymbol_eq_zero_of_lt fun j ↦ (xiDeg_starOp_comm_le hp hq j).trans_lt hkl]
  · simp [laurentHomSymbol, hsum]

/-- Concrete non-commutative Melrose $\mathrm{b}$-calculus on `LaurentDist`
($\mathbb{C}[x, x^{-1}]$) over `LaurentPhase` ($\mathbb{R} \times \mathbb{R}$) with boundary space
`Polynomial ℂ`. -/
noncomputable def laurentBCalculus :
    MelroseBCalculus ℝ LaurentPhase LaurentDist (Polynomial ℂ) where
  baseProj q := q.1
  boundaryDefFun x := |x|
  psiBOp := laurentPsiBOp
  formalAdjoint := laurentFormalAdjoint
  scalarSymbolOps := laurentPsiBOp
  principalSymbol := laurentHomSymbol
  bPoissonBracket := laurentBPoissonBracket
  operatorMicrosupport _ := Set.univ
  normalOp T := LinearMap.mulLeft ℂ ((leftInvOp T).coeff 0)
  mellinNormalOp T σ := (((leftInvOp T).coeff 0).eval σ) • LinearMap.id
  bdryFormalAdjoint := laurentBdryFormalAdjoint
  bSobolevNorm := laurentWeightSeminorm 1
  bWavefrontSet _ _ _ := ∅
  boundaryDefFun_nonneg x := abs_nonneg x
  id_mem_psiBOp := Or.inr ⟨le_rfl, 1, fun j ↦ by
    rw [Polynomial.coeff_one]; split_ifs <;> simp, laurentOpEval_one.symm⟩
  psiBOp_mono := by
    rintro m m' hmm' _ (rfl | ⟨hm, p, hp, rfl⟩); · exact Or.inl rfl
    exact Or.inr ⟨hm.trans hmm', p, fun j ↦ (hp j).trans (Nat.floor_mono hmm'), rfl⟩
  comp_mem_psiBOp := by
    rintro m₁ m₂ _ _ (rfl | ⟨hm₁, p, hp, rfl⟩) (rfl | ⟨hm₂, q, hq, rfl⟩) <;>
      try exact Or.inl (by simp)
    exact Or.inr ⟨add_nonneg hm₁ hm₂, starOp p q, fun j ↦ (xiDeg_starOp_le hp hq j).trans
      (Nat.le_floor (by push_cast; linarith [Nat.floor_le hm₁, Nat.floor_le hm₂])),
      (laurentOpEval_starOp p q).symm⟩
  formalAdjoint_mem_psiBOp := by
    rintro m _ (rfl | ⟨hm, p, hp, rfl⟩); · exact Or.inl (map_zero _)
    exact Or.inr ⟨hm, conjOpPoly p, fun j ↦ by
      rw [show (conjOpPoly p).coeff j = (p.coeff j).map (starRingEnd ℂ) by simp [conjOpPoly]]
      exact Polynomial.natDegree_map_le.trans (hp j), by
        change laurentOpEval (conjOpPoly (leftInvOp (laurentOpEval p))) = _; rw [leftInvOp_opEval]⟩
  scalarSymbolOps_le_psiBOp _ := le_rfl
  principalSymbol_id q := by
    rw [← laurentOpEval_one, show (0 : ℝ) = ((0 : ℕ) : ℝ) by simp, laurentHomSymbol_nat,
      show laurentHomSlice 0 1 = 1 by
        ext j r; rw [coeff_laurentHomSlice, Polynomial.coeff_one]; split_ifs <;> simp, map_one]
    rfl
  principalSymbol_add := fun m _ _ _ _ q ↦ by
    by_cases h : ∃ k : ℕ, m = (k : ℝ)
    · simp only [laurentHomSymbol, h, ↓reduceDIte, map_add, laurentHomSlice_add]; rfl
    · simp [laurentHomSymbol, h]
  principalSymbol_smul := fun m _ _ _ q ↦ by
    by_cases h : ∃ k : ℕ, m = (k : ℝ)
    · simp only [laurentHomSymbol, h, ↓reduceDIte, map_smul, laurentHomSlice_smul]; rfl
    · simp [laurentHomSymbol, h]
  principalSymbol_comp := by
    rintro m₁ m₂ _ _ (rfl | ⟨hm₁, p, hp, rfl⟩) (rfl | ⟨hm₂, q', hq, rfl⟩) q <;>
      try simp [laurentHomSymbol_zero]
    rw [← laurentOpEval_starOp]
    by_cases h1 : ∃ k₁ : ℕ, m₁ = (k₁ : ℝ)
    · rcases h1 with ⟨k₁, rfl⟩
      by_cases h2 : ∃ k₂ : ℕ, m₂ = (k₂ : ℝ)
      · rcases h2 with ⟨k₂, rfl⟩
        rw [← Nat.cast_add, laurentHomSymbol_nat, laurentHomSymbol_nat, laurentHomSymbol_nat,
          laurentHomSlice_starOp (by simpa using hp) (by simpa using hq), map_mul]; rfl
      · have hlt : (⌊(k₁ : ℝ)⌋₊ : ℝ) + (⌊m₂⌋₊ : ℝ) < (k₁ : ℝ) + m₂ := by
          have := lt_of_le_of_ne (Nat.floor_le hm₂) fun heq ↦ h2 ⟨⌊m₂⌋₊, heq.symm⟩
          simp only [Nat.floor_natCast]; linarith
        rw [laurentHomSymbol_starOp_eq_zero_of_lt hp hq hlt,
          show laurentHomSymbol m₂ (laurentOpEval q') = 0 by simp [laurentHomSymbol, h2]]; simp
    · have hlt : (⌊m₁⌋₊ : ℝ) + (⌊m₂⌋₊ : ℝ) < m₁ + m₂ := by
        have := lt_of_le_of_ne (Nat.floor_le hm₁) fun heq ↦ h1 ⟨⌊m₁⌋₊, heq.symm⟩
        linarith [Nat.floor_le hm₂]
      rw [laurentHomSymbol_starOp_eq_zero_of_lt hp hq hlt,
        show laurentHomSymbol m₁ (laurentOpEval p) = 0 by simp [laurentHomSymbol, h1]]; simp
  principalSymbol_formalAdjoint := by
    intro m A hA q
    rcases hA with rfl | ⟨_, p, _, rfl⟩; · simp [laurentHomSymbol_zero]
    by_cases h : ∃ k : ℕ, m = (k : ℝ)
    · rcases h with ⟨k, rfl⟩
      have hfa : laurentFormalAdjoint (laurentOpEval p) = laurentOpEval (conjOpPoly p) := by
        change laurentOpEval (conjOpPoly (leftInvOp (laurentOpEval p))) = _; rw [leftInvOp_opEval]
      rw [hfa, laurentHomSymbol_nat, laurentHomSymbol_nat,
        show laurentHomSlice k (conjOpPoly p) = conjOpPoly (laurentHomSlice k p) by
          ext j r; simp only [coeff_laurentHomSlice, conjOpPoly, Polynomial.coeff_map,
            Polynomial.coe_mapRingHom, Polynomial.coeff_C_mul_X_pow]; split_ifs <;> simp]
      have hev : ∀ f : LaurentOpPoly,
          ((conjOpPoly f).map (Polynomial.evalRingHom (q.2 : ℂ))).eval (q.1 : ℂ) =
            starRingEnd ℂ
              ((f.map (Polynomial.evalRingHom (q.2 : ℂ))).eval (q.1 : ℂ)) := fun f ↦ by
        induction f using Polynomial.induction_on' with
        | add f₁ f₂ h₁ h₂ =>
            simp only [conjOpPoly, Polynomial.map_add, Polynomial.eval_add, map_add]
            rw [← conjOpPoly, ← conjOpPoly, h₁, h₂]
        | monomial j a =>
            have ha : (a.map (starRingEnd ℂ)).eval (q.2 : ℂ) =
                starRingEnd ℂ (a.eval (q.2 : ℂ)) := by
              conv_lhs => rw [← Complex.conj_ofReal q.2]; rw [Polynomial.eval_map_apply]
            simp [conjOpPoly, ← Polynomial.C_mul_X_pow_eq_monomial, ha]
      exact hev (laurentHomSlice k p)
    · simp [laurentHomSymbol, h]
  comm_mem_psiBOp := by
    intro m₁ m₂ A B hA hB
    rcases hA with rfl | ⟨hm₁, p, hp, rfl⟩; · exact Or.inl (LinearMap.ext fun _ ↦ by simp)
    rcases hB with rfl | ⟨hm₂, q, hq, rfl⟩; · exact Or.inl (LinearMap.ext fun _ ↦ by simp)
    rw [← laurentOpEval_starOp, ← laurentOpEval_starOp, ← map_sub laurentOpEval]
    by_cases hsum : m₁ + m₂ < 1
    · rw [Nat.floor_eq_zero.mpr (by linarith)] at hp hq
      rw [starOp_comm_eq_zero_of_deg_zero hp hq, map_zero]; exact Or.inl rfl
    · push Not at hsum
      have hfl : ⌊m₁⌋₊ + ⌊m₂⌋₊ ≤ ⌊m₁ + m₂⌋₊ :=
        Nat.le_floor (by push_cast; linarith [Nat.floor_le hm₁, Nat.floor_le hm₂])
      have hsub : ⌊m₁ + m₂ - 1⌋₊ = ⌊m₁ + m₂⌋₊ - 1 := by
        conv_rhs => rw [show m₁ + m₂ = (m₁ + m₂ - 1) + 1 by ring, Nat.floor_add_one (by linarith)]
        omega
      exact Or.inr ⟨by linarith, starOp p q - starOp q p, fun j ↦
        (xiDeg_starOp_comm_le hp hq j).trans (by omega), rfl⟩
  principalSymbol_comm := by
    intro m₁ m₂ A B hA hB q
    have h0m : (0 : LaurentPhase → ℂ) ∈ laurentSymAlg := Subalgebra.zero_mem _
    have hb0L : ∀ g, laurentBPoissonBracket 0 g q = 0 := fun g ↦ by
      simp [laurentBPoissonBracket, h0m, show laurentDerivCoord ⟨0, h0m⟩ = 0 from map_zero _,
        show laurentDerivFreq ⟨0, h0m⟩ = 0 from map_zero _]
    have hb0R : ∀ f, laurentBPoissonBracket f 0 q = 0 := fun f ↦ by
      simp [laurentBPoissonBracket, h0m, show laurentDerivCoord ⟨0, h0m⟩ = 0 from map_zero _,
        show laurentDerivFreq ⟨0, h0m⟩ = 0 from map_zero _]
    rcases hA with rfl | ⟨hm₁, p, hp, rfl⟩
    · rw [show (0 : LaurentDist →ₗ[ℂ] LaurentDist).comp B - B.comp 0 = 0 from
        LinearMap.ext fun _ ↦ by simp]; simp [laurentHomSymbol_zero, hb0L]
    rcases hB with rfl | ⟨hm₂, q', hq, rfl⟩
    · rw [show (laurentOpEval p).comp 0 - (0 : LaurentDist →ₗ[ℂ] LaurentDist).comp _ = 0 from
        LinearMap.ext fun _ ↦ by simp]; simp [laurentHomSymbol_zero, hb0R]
    rw [← laurentOpEval_starOp, ← laurentOpEval_starOp, ← map_sub laurentOpEval]
    by_cases h1 : ∃ k₁ : ℕ, m₁ = (k₁ : ℝ)
    · rcases h1 with ⟨k₁, rfl⟩
      by_cases h2 : ∃ k₂ : ℕ, m₂ = (k₂ : ℝ)
      · rcases h2 with ⟨k₂, rfl⟩
        have hp' : ∀ j, (p.coeff j).natDegree ≤ k₁ := by simpa using hp
        have hq' : ∀ j, (q'.coeff j).natDegree ≤ k₂ := by simpa using hq
        by_cases hpos : 1 ≤ k₁ + k₂
        · rw [show (k₁ : ℝ) + (k₂ : ℝ) - 1 = ((k₁ + k₂ - 1 : ℕ) : ℝ) by
              rw [Nat.cast_sub hpos, Nat.cast_add, Nat.cast_one],
            laurentHomSymbol_nat, laurentHomSymbol_nat, laurentHomSymbol_nat,
            laurentHomSlice_starOp_comm hp' hq' hpos, laurentBPoissonBracket_evalSymbol, map_smul]
          change Complex.I * (-Complex.I * _) = _; rw [← mul_assoc]; simp
        · obtain ⟨rfl, rfl⟩ : k₁ = 0 ∧ k₂ = 0 := by omega
          rw [starOp_comm_eq_zero_of_deg_zero hp' hq', map_zero, laurentHomSymbol_zero,
            laurentHomSymbol_nat, laurentHomSymbol_nat, laurentBPoissonBracket_evalSymbol]
          have h0 : ∀ f, partialXiOp (laurentHomSlice 0 f) = 0 := fun f ↦ by
            ext j r; rw [coeff_partialXiOp, coeff_laurentHomSlice]; simp
          rw [h0 p, h0 q']; simp
      · have hlt : (⌊(k₁ : ℝ)⌋₊ : ℝ) + (⌊m₂⌋₊ : ℝ) < (k₁ : ℝ) + m₂ := by
          have := lt_of_le_of_ne (Nat.floor_le hm₂) fun heq ↦ h2 ⟨⌊m₂⌋₊, heq.symm⟩
          simp only [Nat.floor_natCast]; linarith
        rw [laurentHomSymbol_comm_eq_zero_of_lt hp hq hlt,
          show laurentHomSymbol m₂ (laurentOpEval q') = 0 by simp [laurentHomSymbol, h2], hb0R]
        simp
    · have hlt : (⌊m₁⌋₊ : ℝ) + (⌊m₂⌋₊ : ℝ) < m₁ + m₂ := by
        have := lt_of_le_of_ne (Nat.floor_le hm₁) fun heq ↦ h1 ⟨⌊m₁⌋₊, heq.symm⟩
        linarith [Nat.floor_le hm₂]
      rw [laurentHomSymbol_comm_eq_zero_of_lt hp hq hlt,
        show laurentHomSymbol m₁ (laurentOpEval p) = 0 by simp [laurentHomSymbol, h1], hb0L]; simp
  operatorMicrosupport_comp_subset _ _ _ _ _ _ := by simp
  normalOp_id := by rw [← laurentOpEval_one, leftInvOp_opEval]; ext f; simp
  normalOp_mul := by
    intro m₁ m₂ A B hA hB; rcases hA with rfl | ⟨_, p, _, rfl⟩; · ext f; simp
    rcases hB with rfl | ⟨_, q, _, rfl⟩; · ext f; simp
    rw [← laurentOpEval_starOp, leftInvOp_opEval, leftInvOp_opEval, leftInvOp_opEval,
      coeff_zero_starOp]; ext f; simp
  mellinNormalOp_id σ := by rw [← laurentOpEval_one, leftInvOp_opEval]; simp
  mellinNormalOp_mul := by
    rintro m₁ m₂ A B (rfl | ⟨_, p, _, rfl⟩) (rfl | ⟨_, q, _, rfl⟩) σ <;> try simp
    rw [← laurentOpEval_starOp, leftInvOp_opEval, leftInvOp_opEval, leftInvOp_opEval,
      coeff_zero_starOp, Polynomial.eval_mul]; ext f; simp [mul_smul]
  mellinNormalOp_formalAdjoint := by
    rintro m A (rfl | ⟨_, p, _, rfl⟩) σ; · simp
    have hfa : laurentFormalAdjoint (laurentOpEval p) = laurentOpEval (conjOpPoly p) := by
      change laurentOpEval (conjOpPoly (leftInvOp (laurentOpEval p))) = _; rw [leftInvOp_opEval]
    rw [hfa, leftInvOp_opEval, leftInvOp_opEval,
      show (conjOpPoly p).coeff 0 = (p.coeff 0).map (starRingEnd ℂ) by simp [conjOpPoly]]
    refine LinearMap.ext fun f ↦ ?_
    change (((p.coeff 0).map (starRingEnd ℂ)).eval σ • f) =
      conjPolyEquiv (((p.coeff 0).eval (starRingEnd ℂ σ)) • conjPolyEquiv f)
    rw [conjPolyEquiv.map_smulₛₗ, show conjPolyEquiv (conjPolyEquiv f) = f from
      conjPolyEquiv.right_inv f]
    congr 1; conv_lhs => rw [← starRingEnd_self_apply σ]; rw [Polynomial.eval_map_apply]
  bijective_bdryFormalAdjoint_iff B := by
    change Function.Bijective (conjPolyEquiv ∘ B ∘ conjPolyEquiv) ↔ Function.Bijective B
    exact ⟨fun hbij ↦ by
      have h1 := conjPolyEquiv.bijective.comp (hbij.comp conjPolyEquiv.bijective)
      have hcc : ∀ g : Polynomial ℂ, conjPolyEquiv (conjPolyEquiv g) = g := conjPolyEquiv.left_inv
      rwa [show (conjPolyEquiv ∘ (conjPolyEquiv ∘ B ∘ conjPolyEquiv) ∘ conjPolyEquiv) = B from
        funext fun f ↦ by simp only [Function.comp_apply, hcc]] at h1,
      fun hbij ↦ conjPolyEquiv.bijective.comp (hbij.comp conjPolyEquiv.bijective)⟩
  bSobolevNorm_mono _ _ _ _ hs hℓ := laurentWeightSeminorm_mono hs hℓ
  bSobolevNorm_op_le := by
    rintro m A (rfl | ⟨hm, p, hp, rfl⟩) s ℓ; · exact ⟨0, le_rfl, fun u ↦ by simp⟩
    obtain ⟨C, hC, hbd⟩ := laurentWeightSeminorm_op_le hp (Nat.floor_le hm) s ℓ
    exact ⟨C, hC, fun u ↦ by simpa using hbd 1 zero_lt_one le_rfl u⟩
  bWavefrontSet_zero _ _ := rfl
  mem_bWavefrontSet_mono _ _ _ _ _ _ _ _ h := h
  bWavefrontSet_op_subset _ _ _ _ _ _ _ h := h.elim

/-- Membership criterion for `laurentOpEval p` in `laurentBCalculus.psiBOp m`. -/
lemma laurentOpEval_mem_psiBOp {m : ℝ} {p : LaurentOpPoly} (hm : 0 ≤ m)
    (hp : ∀ j, (p.coeff j).natDegree ≤ ⌊m⌋₊) :
    laurentOpEval p ∈ laurentBCalculus.psiBOp m := Or.inr ⟨hm, p, hp, rfl⟩
/-- Scalar-symbol operators coincide with $\Psi_{\mathrm{b}}^m$ in `laurentBCalculus`. -/
lemma laurentBCalculus_scalarSymbolOps (m : ℝ) :
    laurentBCalculus.scalarSymbolOps m = laurentBCalculus.psiBOp m := by rfl
/-- Weighted $\mathrm{b}$-Sobolev seminorm of `laurentBCalculus` is `laurentWeightSeminorm 1`. -/
lemma laurentBCalculus_bSobolevNorm (s : LaurentPhase → ℝ) (ℓ : ℝ) :
    laurentBCalculus.bSobolevNorm s ℓ = laurentWeightSeminorm 1 s ℓ := by rfl
/-- The $\mathrm{b}$-Poisson bracket of `laurentBCalculus` is `laurentBPoissonBracket`. -/
lemma laurentBCalculus_bPoissonBracket :
    laurentBCalculus.bPoissonBracket = laurentBPoissonBracket := by rfl
/-- Every principal symbol of `laurentBCalculus` lies in `laurentSymAlg`. -/
lemma laurentBCalculus_principalSymbol_mem_symAlg (m : ℝ) (A : LaurentDist →ₗ[ℂ] LaurentDist) :
    laurentBCalculus.principalSymbol m A ∈ laurentSymAlg := by
  by_cases h : ∃ k : ℕ, m = (k : ℝ)
  · simp only [laurentBCalculus, laurentHomSymbol, h, ↓reduceDIte]
    exact ⟨laurentHomSlice h.choose (leftInvOp A), rfl⟩
  · simp only [laurentBCalculus, laurentHomSymbol, h, ↓reduceDIte]; exact Subalgebra.zero_mem _
/-- Principal-symbol evaluation formula for `laurentBCalculus` at integer order $k$. -/
lemma laurentBCalculus_principalSymbol_nat (k : ℕ) (p : LaurentOpPoly) (q : LaurentPhase) :
    laurentBCalculus.principalSymbol (k : ℝ) (laurentOpEval p) q =
      laurentEvalSymbol (laurentHomSlice k p) q := congrFun (laurentHomSymbol_nat k p) q
/-- Boundary normal operator formula for `laurentBCalculus` on `laurentOpEval p`. -/
lemma laurentBCalculus_normalOp_opEval (p : LaurentOpPoly) :
    laurentBCalculus.normalOp (laurentOpEval p) = LinearMap.mulLeft ℂ (p.coeff 0) := by
  change LinearMap.mulLeft ℂ ((leftInvOp (laurentOpEval p)).coeff 0) = _; rw [leftInvOp_opEval]
/-- Subtractivity of `laurentBCalculus.normalOp`. -/
lemma laurentBCalculus_normalOp_sub (A B : LaurentDist →ₗ[ℂ] LaurentDist) :
    laurentBCalculus.normalOp (A - B) =
      laurentBCalculus.normalOp A - laurentBCalculus.normalOp B :=
  LinearMap.ext fun f ↦ by
    change ((leftInvOp (A - B)).coeff 0) * f = _
    rw [LinearMap.map_sub, Polynomial.coeff_sub, sub_mul]; rfl
/-- Commutativity of boundary normal operators in `laurentBCalculus`. -/
lemma laurentBCalculus_normalOp_comm (A B : LaurentDist →ₗ[ℂ] LaurentDist) :
    (laurentBCalculus.normalOp A).comp (laurentBCalculus.normalOp B) =
      (laurentBCalculus.normalOp B).comp (laurentBCalculus.normalOp A) :=
  LinearMap.ext fun f ↦ by change _ * (_ * f) = _ * (_ * f); ring

/-- Conjugation invariance $x B x^{-1} \in \Psi_{\mathrm{b}}^k$ for `laurentBCalculus`. -/
theorem laurentBCalculus_conj_mem_psiBOp {k : ℝ} {B : LaurentDist →ₗ[ℂ] LaurentDist}
    (hB : B ∈ laurentBCalculus.psiBOp k) :
    laurentShift.toLinearMap.comp (B.comp laurentShift.symm.toLinearMap) ∈
      laurentBCalculus.psiBOp k := by
  rcases hB with rfl | ⟨hk, p, hp, rfl⟩; · exact Or.inl (by simp)
  exact Or.inr ⟨hk, laurentConjOp p, fun j ↦ (xiDeg_laurentConjOp_le p j).trans (hp j),
    laurentOpEval_conjOp p⟩

/-- Primitive $x$-division ideal property on $\ker N \cap \Psi_{\mathrm{b}}^k$ for
`laurentBCalculus`. -/
theorem laurentBCalculus_div_mem_psiBOp {k : ℝ} {R : LaurentDist →ₗ[ℂ] LaurentDist}
    (hR : R ∈ laurentBCalculus.psiBOp k) (hN : laurentBCalculus.normalOp R = 0) :
    laurentShift.symm.toLinearMap.comp R ∈ laurentBCalculus.psiBOp k := by
  rcases hR with rfl | ⟨hk, p, hp, rfl⟩; · exact Or.inl (by simp)
  have hp0 : p.coeff 0 = 0 := by
    simpa [laurentBCalculus_normalOp_opEval] using
      congrArg (fun T : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ ↦ T 1) hN
  exact Or.inr ⟨hk, laurentDivX p, fun j ↦ by rw [coeff_laurentDivX]; exact hp (j + 1),
    laurentOpEval_divX hp0⟩

/-- $\mathbb{C}$-linear boundary restriction homomorphism $T \mapsto (\mathrm{Op}^{-1} T)_0$ into
$\mathbb{C}[\xi]$. -/
noncomputable def laurentBdryHom : (LaurentDist →ₗ[ℂ] LaurentDist) →ₗ[ℂ] Polynomial ℂ where
  toFun T := (leftInvOp T).coeff 0
  map_add' A B := by rw [map_add, Polynomial.coeff_add]
  map_smul' c A := by simp [map_smul]

/-- Boundary restriction of `laurentOpEval p` extracts the $x^0$-coefficient `p.coeff 0`. -/
@[simp] lemma laurentBdryHom_opEval (p : LaurentOpPoly) :
    laurentBdryHom (laurentOpEval p) = p.coeff 0 := by
  change (leftInvOp (laurentOpEval p)).coeff 0 = p.coeff 0; rw [leftInvOp_opEval]

end ConcreteCalculi
end PaperLib.Microlocal
end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import Mathlib.RingTheory.Trace.Basic

import PaperLib.FieldTheory.Finite.NormalBasis
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# Trace Adjoint and Right Annihilators of $q$-Linearized Polynomials

Given a finite field $K$ of cardinality $q = |K|$ and a finite field extension $L / K$ of degree
$m = [L : K]$, every polynomial $f = \sum_i f_i X^i \in L[X]$ induces a $K$-linear evaluation
endomorphism $\mathrm{ev}_f : x \mapsto \mathcal{L}_q(f)(x) = \sum_i f_i x^{q^i}$ on $L$.
With respect to the nondegenerate symmetric $K$-bilinear trace pairing
$(x, y) \mapsto \mathrm{Tr}_{L/K}(x y)$, the formal $q$-adjoint
$$f^\vee(X) := \sum_i f_i^{q^{(m - i) \bmod m}} X^{(m - i) \bmod m} \in L[X]$$
represents the transpose endomorphism of $\mathrm{ev}_f$ on $L$. All results in this module are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Polynomial.qLinearizedEnd`: the $K$-linear evaluation endomorphism
  $x \mapsto \mathcal{L}_{|K|}(f)(x)$ on $L$.
* `Polynomial.qLinearizedEvalEquiv`: the canonical $K$-linear isomorphism
  $L[X]_{< m} \simeq_K \mathrm{End}_K(L)$ identifying truncated coefficient polynomials with
  $K$-linear endomorphisms of $L$.
* `Polynomial.qLinearizedAdjoint`: the symbolic $q$-adjoint $f^\vee \in L[X]$ relative to the
  finite extension $L / K$.

## Main results

* `Polynomial.qLinearizedEnd_def`, `Polynomial.qLinearizedEnd_apply`,
  `Polynomial.qLinearizedEnd_monomial`, `Polynomial.qLinearizedEnd_C_mul`,
  `Polynomial.qLinearizedEnd_mul_X_pow`, `Polynomial.qLinearizedEnd_X_pow_finrank`,
  `Polynomial.qLinearizedEvalEquiv_apply`: evaluation, Frobenius shift law
  $\mathrm{ev}_{f X^k} = \mathrm{ev}_f \circ \mathrm{ev}_{X^k}$, and periodicity
  $\mathrm{ev}_{X^m} = \mathrm{id}_L$.
* `Polynomial.qLinearizedAdjoint_def`, `Polynomial.qLinearizedAdjoint_monomial`,
  `Polynomial.natDegree_qLinearizedAdjoint_lt`, `Polynomial.mem_degreeLT_qLinearizedAdjoint`,
  `Polynomial.trace_eval_qLinearizedAdjoint`, `Polynomial.qLinearizedAdjoint_qLinearizedAdjoint`,
  `Polynomial.qLinearizedEnd_qLinearizedAdjoint_mul_X_pow`, `Polynomial.mem_ker_qLinearizedEnd_iff`,
  `Polynomial.finrank_range_qLinearizedAdjoint`, `Polynomial.finrank_ker_qLinearizedAdjoint`:
  degree bound, trace adjunction identity
  $\mathrm{Tr}_{L/K}(\mathrm{ev}_f(x) y) = \mathrm{Tr}_{L/K}(x \mathrm{ev}_{f^\vee}(y))$,
  involution on $L[X]_{< m}$, Frobenius shift duality, and rank/kernel dimension preservation.
* `Polynomial.existsUnique_monic_right_annihilator`: existence and uniqueness of the monic
  right-hand side annihilator $V \in L[X]$ of degree $\le \mathrm{rank}_K(\mathrm{ev}_E)$
  satisfying $\mathrm{ev}_E \circ \mathrm{ev}_V = 0$.
* `Polynomial.qLinearizedAdjoint_one_zmod_two`,
  `Polynomial.exists_quadratic_extension_qLinearizedAdjoint_witness`: witnesses over $\mathbb{F}_2$
  and a quadratic extension of $\mathbb{F}_2$.

## References

* O. Ore, *On a special class of polynomials*, Trans. Amer. Math. Soc. **35** (1933), no. 3,
  559–584, doi:10.1090/s0002-9947-1933-1501703-0.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, doi:10.1017/cbo9780511525926.
* S. Lang, *Algebra*, rev. 3rd ed., Springer, 2002, Ch. V–VI, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.
* B. Wu and Z. Liu, *Linearized polynomials over finite fields revisited*, Finite Fields Appl.
  **22** (2013), 79–100, doi:10.1016/j.ffa.2013.03.003.
* B. Csajbók, G. Marino, O. Polverino, and F. Zullo, *A characterization of linearized polynomials
  with maximum kernel*, Finite Fields Appl. **56** (2019), 109–130,
  doi:10.1016/j.ffa.2018.11.009.

## Tags

finite fields, linearized polynomials, trace adjoint, right annihilator
-/

public section

open Polynomial

namespace Polynomial

section EvaluationEndomorphism

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]

/-- The $K$-linear evaluation endomorphism $x \mapsto \mathcal{L}_{|K|}(f)(x)$ on $L$ associated
to a coefficient polynomial $f \in L[X]$. -/
noncomputable def qLinearizedEnd : L[X] →ₗ[K] (L →ₗ[K] L) where
  toFun f :=
    { toFun := fun x ↦ (qLinearizedMap L (Fintype.card K) f).eval x
      map_add' := fun x y ↦ by
        rw [← Nat.card_eq_fintype_card]
        exact eval_qLinearizedMap_add f x y
      map_smul' := fun c x ↦ by
        rw [← Nat.card_eq_fintype_card, RingHom.id_apply]
        exact eval_qLinearizedMap_smul f c x }
  map_add' f g := by
    ext x
    simp [map_add, eval_add]
  map_smul' c f := by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [← algebraMap_smul L c f, smul_eq_C_mul]
    induction f using Polynomial.induction_on' with
    | add p r hp hr =>
      simp only [mul_add, map_add, eval_add, smul_add, hp, hr]
    | monomial i a =>
      rw [← smul_eq_C_mul, smul_monomial, qLinearizedMap_monomial, qLinearizedMap_monomial,
        eval_monomial, eval_monomial, smul_eq_mul, Algebra.smul_def, mul_assoc]

/-- Explicit unfolding of `Polynomial.qLinearizedEnd`. -/
theorem qLinearizedEnd_def (f : L[X]) :
    qLinearizedEnd K L f =
      { toFun := fun x ↦ (qLinearizedMap L (Fintype.card K) f).eval x
        map_add' := fun x y ↦ by
          rw [← Nat.card_eq_fintype_card]
          exact eval_qLinearizedMap_add f x y
        map_smul' := fun c x ↦ by
          rw [← Nat.card_eq_fintype_card, RingHom.id_apply]
          exact eval_qLinearizedMap_smul f c x } := by
  ext x
  rfl

/-- Applying `Polynomial.qLinearizedEnd K L f` evaluates $\mathcal{L}_{|K|}(f)$ at $x$. -/
@[simp, grind =]
theorem qLinearizedEnd_apply (f : L[X]) (x : L) :
    qLinearizedEnd K L f x = (qLinearizedMap L (Fintype.card K) f).eval x := by
  rw [qLinearizedEnd_def]
  rfl

/-- On `monomial i a`, `Polynomial.qLinearizedEnd K L` acts by $x \mapsto a x^{|K|^i}$. -/
@[grind =]
theorem qLinearizedEnd_monomial (i : ℕ) (a : L) (x : L) :
    qLinearizedEnd K L (monomial i a) x = a * x ^ (Fintype.card K ^ i) := by
  simp [eval_monomial]

/-- Left multiplication of `f` by `C c` scales `qLinearizedEnd K L f x` on the left by `c`. -/
theorem qLinearizedEnd_C_mul (c : L) (f : L[X]) (x : L) :
    qLinearizedEnd K L (C c * f) x = c * qLinearizedEnd K L f x := by
  induction f using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [mul_add, map_add, LinearMap.add_apply, hp, hr]
  | monomial i a =>
    rw [← smul_eq_C_mul, smul_monomial, qLinearizedEnd_monomial, qLinearizedEnd_monomial,
      smul_eq_mul, mul_assoc]

/-- Right-multiplying $f \in L[X]$ by $X^k$ pre-composes $\mathrm{ev}_f$ with the $k$-fold
Frobenius endomorphism $\mathrm{ev}_{X^k}$:
$\mathrm{ev}_{f X^k} = \mathrm{ev}_f \circ \mathrm{ev}_{X^k}$. -/
theorem qLinearizedEnd_mul_X_pow (f : L[X]) (k : ℕ) :
    qLinearizedEnd K L (f * X ^ k) =
      (qLinearizedEnd K L f).comp (qLinearizedEnd K L (X ^ k)) := by
  ext x
  rw [LinearMap.comp_apply]
  have hXk : (X ^ k : L[X]) = monomial k 1 := (monomial_one_right_eq_X_pow k).symm
  induction f using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [add_mul, map_add, LinearMap.add_apply, hp, hr]
  | monomial i a =>
    rw [monomial_mul_X_pow, qLinearizedEnd_monomial, hXk, qLinearizedEnd_monomial,
      qLinearizedEnd_monomial, one_mul, ← pow_mul, ← pow_add, add_comm k i]

/-- When $m = [L : K]$ is finite, $\mathrm{ev}_{X^m} = \mathrm{id}_L$. -/
@[simp]
theorem qLinearizedEnd_X_pow_finrank [FiniteDimensional K L] :
    qLinearizedEnd K L (X ^ Module.finrank K L) = LinearMap.id := by
  have : Finite L := Module.finite_of_finite K
  let _ : Fintype L := Fintype.ofFinite L
  ext x
  have h1 : (X ^ Module.finrank K L : L[X]) = monomial (Module.finrank K L) 1 :=
    (monomial_one_right_eq_X_pow _).symm
  rw [h1, qLinearizedEnd_monomial, one_mul, LinearMap.id_apply,
    ← Module.card_eq_pow_finrank (K := K) (V := L)]
  exact FiniteField.pow_card x

end EvaluationEndomorphism

section TruncatedIsomorphism

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L]

private noncomputable def truncatedEvalHom :
    Polynomial.degreeLT L (Module.finrank K L) →ₗ[K] (L →ₗ[K] L) :=
  (qLinearizedEnd K L).comp ((Polynomial.degreeLT L (Module.finrank K L)).subtype.restrictScalars K)

private lemma truncatedEvalHom_injective :
    Function.Injective (truncatedEvalHom K L) := by
  have : Finite L := Module.finite_of_finite K
  let _ : Fintype L := Fintype.ofFinite L
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, hf⟩ h0
  suffices f = 0 from Subtype.ext this
  by_contra hfne
  have hdeg : f.natDegree < Module.finrank K L := by
    have hlt : f.degree < (Module.finrank K L : WithBot ℕ) := Polynomial.mem_degreeLT.mp hf
    rw [Polynomial.degree_eq_natDegree hfne] at hlt
    exact WithBot.coe_lt_coe.mp hlt
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  let P : L[X] := qLinearizedMap L (Fintype.card K) f
  have hPne : P ≠ 0 := (qLinearizedMap_eq_zero_iff hq).not.mpr hfne
  have hPdeg : P.natDegree < Fintype.card L := by
    rw [natDegree_qLinearizedMap hq hfne, Module.card_eq_pow_finrank (K := K) (V := L)]
    exact Nat.pow_lt_pow_right hq hdeg
  have hroots : ∀ x : L, x ∈ P.roots := fun x ↦ by
    rw [mem_roots hPne, IsRoot.def]
    have hx := LinearMap.congr_fun h0 x
    simpa [truncatedEvalHom, P] using hx
  have hcard : Fintype.card L ≤ P.roots.card := by
    have hsub : (Finset.univ : Finset L).val ⊆ P.roots := fun x _ ↦ hroots x
    simpa using Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
  have hle : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

private noncomputable def degreeLTEquivFin (m : ℕ) :
    Polynomial.degreeLT L m ≃ₗ[L] (Fin m → L) where
  toFun f i := f.1.coeff i
  invFun v :=
    ⟨∑ i : Fin m, monomial (i : ℕ) (v i), by
      rw [Polynomial.mem_degreeLT]
      by_cases h0 : (∑ i : Fin m, monomial (i : ℕ) (v i)) = 0
      · rw [h0]; simp
      · rw [Polynomial.degree_eq_natDegree h0]
        refine WithBot.coe_lt_coe.mpr ((natDegree_sum_le _ _).trans_lt ?_)
        rw [Finset.fold_max_lt]
        refine ⟨?_, fun i _ ↦ (natDegree_monomial_le _).trans_lt i.2⟩
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp at h0
        · exact hmpos⟩
  left_inv f := by
    ext n
    simp only [finsetSum_coeff, coeff_monomial_apply]
    by_cases hnm : n < m
    · rw [Finset.sum_eq_single ⟨n, hnm⟩]
      · simp
      · intro i _ hne
        rw [ite_eq_right]
        exact fun h ↦ hne (Fin.ext h)
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · have hlt := Polynomial.mem_degreeLT.mp f.2
        by_cases hf0 : f.1 = 0
        · simp [hf0]
        · rw [Polynomial.degree_eq_natDegree hf0] at hlt
          have hdeg : f.1.natDegree < m := WithBot.coe_lt_coe.mp hlt
          exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro i _
        rw [ite_eq_right]
        intro hi
        omega
  right_inv v := by
    ext i
    simp only [finsetSum_coeff, coeff_monomial_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      rw [ite_eq_right]
      exact fun h ↦ hne (Fin.ext h)
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp

/-- The canonical $K$-linear equivalence $L[X]_{< [L : K]} \simeq_K \mathrm{End}_K(L)$ sending $f$
to $x \mapsto \mathcal{L}_{|K|}(f)(x)$. -/
noncomputable def qLinearizedEvalEquiv :
    Polynomial.degreeLT L (Module.finrank K L) ≃ₗ[K] (L →ₗ[K] L) :=
  (LinearEquiv.ofInjective (truncatedEvalHom K L) (truncatedEvalHom_injective K L)).trans
    (LinearEquiv.ofTop _ (Submodule.eq_top_of_finrank_eq (by
      have hdim : Module.finrank L (Polynomial.degreeLT L (Module.finrank K L)) =
          Module.finrank K L :=
        (degreeLTEquivFin L (Module.finrank K L)).finrank_eq.trans
          (Module.finrank_fin_fun L)
      rw [LinearMap.finrank_range_of_inj (truncatedEvalHom_injective K L),
        ← Module.finrank_mul_finrank K L (Polynomial.degreeLT L (Module.finrank K L)),
        hdim, ← Module.finrank_linearMap (R := K) (S := K) (M := L) (N := L)])))

/-- Applying `Polynomial.qLinearizedEvalEquiv K L` coincides with
`Polynomial.qLinearizedEnd K L`. -/
@[simp, grind =]
theorem qLinearizedEvalEquiv_apply (f : Polynomial.degreeLT L (Module.finrank K L)) (x : L) :
    qLinearizedEvalEquiv K L f x = (qLinearizedMap L (Fintype.card K) f.1).eval x := by
  unfold qLinearizedEvalEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.ofTop_apply, LinearEquiv.ofInjective_apply]
  rfl

end TruncatedIsomorphism

section SymbolicAdjoint

variable (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L] [FiniteDimensional K L]

private def adjointExp (m i : ℕ) : ℕ :=
  (m - i % m) % m

private lemma adjointExp_lt {m : ℕ} (hm : 0 < m) (i : ℕ) : adjointExp m i < m :=
  Nat.mod_lt _ hm

private lemma adjointExp_add_dvd {m : ℕ} (hm : 0 < m) (i : ℕ) : m ∣ (i + adjointExp m i) := by
  have hlt : i % m < m := Nat.mod_lt i hm
  have hsub : m - i % m ≤ m := Nat.sub_le m (i % m)
  rcases lt_or_eq_of_le hsub with hlt2 | heq
  · have hadj : adjointExp m i = m - i % m := Nat.mod_eq_of_lt hlt2
    have hdiv : m * (i / m) + i % m = i := Nat.div_add_mod i m
    have hrewrite : i + (m - i % m) = m * (i / m) + m := by omega
    rw [hadj, hrewrite]
    exact dvd_add (dvd_mul_right m _) (dvd_refl m)
  · have hmod0 : i % m = 0 := by omega
    have hadj : adjointExp m i = 0 := by simp [adjointExp, hmod0]
    rw [hadj, add_zero]
    exact Nat.dvd_of_mod_eq_zero hmod0

private noncomputable def adjointTermHom (i : ℕ) : L →ₗ[K] L[X] where
  toFun a :=
    monomial (adjointExp (Module.finrank K L) i)
      (a ^ (Nat.card K ^ adjointExp (Module.finrank K L) i))
  map_add' a b := by
    let _ := Fintype.ofFinite K
    simp only [← TauCeti.FiniteField.frobeniusAlgHom_pow_apply K L, map_add]
  map_smul' c a := by
    let _ := Fintype.ofFinite K
    rw [RingHom.id_apply, smul_monomial]
    congr 1
    rw [Algebra.smul_def, ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply K L, map_mul,
      AlgHom.commutes, TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Algebra.smul_def]

/-- The symbolic $q$-adjoint $f^\vee \in L[X]$ of $f \in L[X]$ relative to the finite extension
$L / K$ of degree $m = [L : K]$ and $q = |K|$, defined by
$f^\vee(X) = \sum_{i} f_i^{q^{(m - i) \bmod m}} X^{(m - i) \bmod m}$. -/
noncomputable def qLinearizedAdjoint : L[X] →ₗ[K] L[X] where
  toFun f := f.sum fun i a ↦ adjointTermHom K L i a
  map_add' f g := by
    rw [Polynomial.sum_add_index]
    · intro i; exact map_zero _
    · intro i a b; exact map_add _ a b
  map_smul' c f := by
    rw [RingHom.id_apply, ← algebraMap_smul L c f, Polynomial.sum_smul_index]
    · rw [Polynomial.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change adjointTermHom K L i (algebraMap K L c • f.coeff i) =
        c • adjointTermHom K L i (f.coeff i)
      rw [algebraMap_smul, map_smul]
    · intro i; exact map_zero _

omit [FiniteDimensional K L] in
/-- Explicit unfolding of `Polynomial.qLinearizedAdjoint`. -/
theorem qLinearizedAdjoint_def (f : L[X]) :
    qLinearizedAdjoint K L f =
      f.sum fun i a ↦
        monomial ((Module.finrank K L - i % Module.finrank K L) % Module.finrank K L)
          (a ^ (Nat.card K ^
            ((Module.finrank K L - i % Module.finrank K L) % Module.finrank K L))) := by
  simp [qLinearizedAdjoint, adjointTermHom, adjointExp]

omit [FiniteDimensional K L] in
/-- On a monomial `monomial i a`, `Polynomial.qLinearizedAdjoint K L` produces
`monomial ((m - i % m) % m) (a ^ (|K| ^ ((m - i % m) % m)))`. -/
@[simp]
theorem qLinearizedAdjoint_monomial (i : ℕ) (a : L) :
    qLinearizedAdjoint K L (monomial i a) =
      monomial ((Module.finrank K L - i % Module.finrank K L) % Module.finrank K L)
        (a ^ (Nat.card K ^
          ((Module.finrank K L - i % Module.finrank K L) % Module.finrank K L))) := by
  have hcard_ne : Nat.card K ≠ 0 := Nat.card_pos.ne'
  rw [qLinearizedAdjoint_def, Polynomial.sum_monomial_index]
  simp [hcard_ne]

/-- Every symbolic $q$-adjoint $f^\vee$ has `natDegree` strictly less than `[L : K]`. -/
theorem natDegree_qLinearizedAdjoint_lt (f : L[X]) :
    (qLinearizedAdjoint K L f).natDegree < Module.finrank K L := by
  have hm : 0 < Module.finrank K L := Module.finrank_pos
  rw [qLinearizedAdjoint_def]
  refine (natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨hm, fun i _ ↦ ?_⟩
  exact (natDegree_monomial_le _).trans_lt (adjointExp_lt hm i)

/-- Every symbolic $q$-adjoint $f^\vee$ belongs to `Polynomial.degreeLT L (Module.finrank K L)`. -/
theorem mem_degreeLT_qLinearizedAdjoint (f : L[X]) :
    qLinearizedAdjoint K L f ∈ Polynomial.degreeLT L (Module.finrank K L) := by
  rw [Polynomial.mem_degreeLT]
  by_cases h0 : qLinearizedAdjoint K L f = 0
  · rw [h0]; simp
  · rw [Polynomial.degree_eq_natDegree h0]
    exact WithBot.coe_lt_coe.mpr (natDegree_qLinearizedAdjoint_lt K L f)

private lemma trace_frobenius_pow (e : ℕ) (z : L) :
    Algebra.trace K L (z ^ (Nat.card K ^ e)) = Algebra.trace K L z := by
  let _ := Fintype.ofFinite K
  have : Finite L := Module.finite_of_finite K
  let _ : Fintype L := Fintype.ofFinite L
  rw [← TauCeti.FiniteField.frobeniusAlgHom_pow_apply K L]
  let φ : L →ₐ[K] L := (FiniteField.frobeniusAlgHom K L) ^ e
  have hbij : Function.Bijective φ := Finite.injective_iff_bijective.mp φ.injective
  let ψ : L ≃ₐ[K] L := AlgEquiv.ofBijective φ hbij
  have hconj : Algebra.lmul K L (ψ z) = ψ.toLinearEquiv.conj (Algebra.lmul K L z) := by
    ext x
    simp [LinearEquiv.conj_apply]
  rw [Algebra.trace_apply, Algebra.trace_apply]
  change LinearMap.trace K L (Algebra.lmul K L (ψ z)) = LinearMap.trace K L (Algebra.lmul K L z)
  rw [hconj, LinearMap.trace_conj']

end SymbolicAdjoint

section SymbolicAdjointFintype

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **Trace adjunction identity**: for every $f \in L[X]$ and all $x, y \in L$,
$\mathrm{Tr}_{L/K}(\mathrm{ev}_f(x) y) = \mathrm{Tr}_{L/K}(x \, \mathrm{ev}_{f^\vee}(y))$. -/
theorem trace_eval_qLinearizedAdjoint (f : L[X]) (x y : L) :
    Algebra.trace K L (qLinearizedEnd K L f x * y) =
      Algebra.trace K L (x * qLinearizedEnd K L (qLinearizedAdjoint K L f) y) := by
  have : Finite L := Module.finite_of_finite K
  let _ : Fintype L := Fintype.ofFinite L
  induction f using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [map_add, LinearMap.add_apply, add_mul, mul_add, hp, hr]
  | monomial i a =>
    rw [qLinearizedEnd_monomial, qLinearizedAdjoint_monomial, qLinearizedEnd_monomial]
    set e := adjointExp (Module.finrank K L) i
    have hdvd : Module.finrank K L ∣ (i + e) :=
      adjointExp_add_dvd (Module.finrank_pos (R := K) (M := L)) i
    obtain ⟨c, hc⟩ := hdvd
    have hxpow : x ^ (Fintype.card K ^ (i + e)) = x := by
      rw [hc, pow_mul, ← Module.card_eq_pow_finrank (K := K) (V := L)]
      clear hc e a y
      induction c with
      | zero => simp
      | succ c ih =>
        rw [pow_succ, pow_mul, FiniteField.pow_card, ih]
    simp only [Nat.card_eq_fintype_card]
    calc Algebra.trace K L (a * x ^ (Fintype.card K ^ i) * y)
        = Algebra.trace K L ((a * x ^ (Fintype.card K ^ i) * y) ^ (Fintype.card K ^ e)) := by
          rw [← Nat.card_eq_fintype_card, trace_frobenius_pow K L e]
      _ = Algebra.trace K L (a ^ (Fintype.card K ^ e) *
            x ^ (Fintype.card K ^ (i + e)) * y ^ (Fintype.card K ^ e)) := by
          congr 1
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_add]
      _ = Algebra.trace K L (x * (a ^ (Fintype.card K ^ e) * y ^ (Fintype.card K ^ e))) := by
          rw [hxpow, mul_assoc, mul_left_comm]

end SymbolicAdjointFintype

section SymbolicAdjointInvolution

variable (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- On `Polynomial.degreeLT L (Module.finrank K L)`, symbolic $q$-adjunction is an involution:
$(f^\vee)^\vee = f$. -/
theorem qLinearizedAdjoint_qLinearizedAdjoint {f : L[X]}
    (hf : f ∈ Polynomial.degreeLT L (Module.finrank K L)) :
    qLinearizedAdjoint K L (qLinearizedAdjoint K L f) = f := by
  let _ : Fintype K := Fintype.ofFinite K
  have htrace : ∀ x y : L,
      Algebra.trace K L
        (qLinearizedEnd K L (qLinearizedAdjoint K L (qLinearizedAdjoint K L f)) x * y) =
        Algebra.trace K L (qLinearizedEnd K L f x * y) := by
    intro x y
    calc Algebra.trace K L
          (qLinearizedEnd K L (qLinearizedAdjoint K L (qLinearizedAdjoint K L f)) x * y)
        = Algebra.trace K L
            (y * qLinearizedEnd K L (qLinearizedAdjoint K L (qLinearizedAdjoint K L f)) x) := by
          rw [mul_comm]
      _ = Algebra.trace K L (qLinearizedEnd K L (qLinearizedAdjoint K L f) y * x) :=
          (trace_eval_qLinearizedAdjoint K L (qLinearizedAdjoint K L f) y x).symm
      _ = Algebra.trace K L (x * qLinearizedEnd K L (qLinearizedAdjoint K L f) y) := by
          rw [mul_comm]
      _ = Algebra.trace K L (qLinearizedEnd K L f x * y) :=
          (trace_eval_qLinearizedAdjoint K L f x y).symm
  have hend : qLinearizedEnd K L (qLinearizedAdjoint K L (qLinearizedAdjoint K L f)) =
      qLinearizedEnd K L f := by
    ext x
    have hnd := traceForm_nondegenerate K L
    refine sub_eq_zero.mp (hnd.1 _ fun y ↦ ?_)
    rw [Algebra.traceForm_apply, sub_mul, map_sub, sub_eq_zero]
    exact htrace x y
  have hmem1 : qLinearizedAdjoint K L (qLinearizedAdjoint K L f) ∈
      Polynomial.degreeLT L (Module.finrank K L) :=
    mem_degreeLT_qLinearizedAdjoint K L _
  exact congrArg Subtype.val
    (truncatedEvalHom_injective K L (a₁ := ⟨_, hmem1⟩) (a₂ := ⟨f, hf⟩) hend)

end SymbolicAdjointInvolution

section SymbolicAdjointFintype

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **Frobenius shift duality for the symbolic $q$-adjoint**:
$\mathrm{ev}_{(f X^k)^\vee} = \mathrm{ev}_{(X^k)^\vee} \circ \mathrm{ev}_{f^\vee}$. -/
theorem qLinearizedEnd_qLinearizedAdjoint_mul_X_pow (f : L[X]) (k : ℕ) :
    qLinearizedEnd K L (qLinearizedAdjoint K L (f * X ^ k)) =
      (qLinearizedEnd K L (qLinearizedAdjoint K L (X ^ k))).comp
        (qLinearizedEnd K L (qLinearizedAdjoint K L f)) := by
  ext y
  have hnd := traceForm_nondegenerate K L
  refine sub_eq_zero.mp (hnd.1 _ fun x ↦ ?_)
  rw [Algebra.traceForm_apply, sub_mul, map_sub, sub_eq_zero, LinearMap.comp_apply]
  rw [mul_comm _ x, ← trace_eval_qLinearizedAdjoint K L (f * X ^ k) x y,
    qLinearizedEnd_mul_X_pow, LinearMap.comp_apply,
    trace_eval_qLinearizedAdjoint K L f (qLinearizedEnd K L (X ^ k) x) y,
    trace_eval_qLinearizedAdjoint K L (X ^ k) x (qLinearizedEnd K L (qLinearizedAdjoint K L f) y),
    mul_comm x]

/-- The kernel of $\mathrm{ev}_f$ is the orthogonal complement of
$\mathrm{im}(\mathrm{ev}_{f^\vee})$ under the trace form. -/
theorem mem_ker_qLinearizedEnd_iff (f : L[X]) (x : L) :
    x ∈ LinearMap.ker (qLinearizedEnd K L f) ↔
      ∀ y : L, Algebra.trace K L (x * qLinearizedEnd K L (qLinearizedAdjoint K L f) y) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx y
    rw [← trace_eval_qLinearizedAdjoint, hx, zero_mul, map_zero]
  · intro hall
    have hnd := traceForm_nondegenerate K L
    refine hnd.1 (qLinearizedEnd K L f x) fun y ↦ ?_
    rw [Algebra.traceForm_apply, trace_eval_qLinearizedAdjoint]
    exact hall y

/-- **Rank equality for the $q$-adjoint**: $\mathrm{rank}_K(\mathrm{ev}_{f^\vee}) =
\mathrm{rank}_K(\mathrm{ev}_f)$. -/
theorem finrank_range_qLinearizedAdjoint (f : L[X]) :
    Module.finrank K (LinearMap.range (qLinearizedEnd K L (qLinearizedAdjoint K L f))) =
      Module.finrank K (LinearMap.range (qLinearizedEnd K L f)) := by
  have hnd := traceForm_nondegenerate K L
  have htf_inj : Function.Injective (Algebra.traceForm K L) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    exact hnd.1 y fun x ↦ LinearMap.congr_fun hy x
  let toD : L ≃ₗ[K] Module.Dual K L :=
    (LinearEquiv.ofInjective (Algebra.traceForm K L) htf_inj).trans
      (LinearEquiv.ofTop _ (Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj htf_inj).trans (Subspace.dual_finrank_eq.symm))))
  set φ := qLinearizedEnd K L f
  set ψ := qLinearizedEnd K L (qLinearizedAdjoint K L f)
  have hker_eq : (LinearMap.ker ψ).map toD.toLinearMap =
      (LinearMap.range φ).dualAnnihilator := by
    ext α
    obtain ⟨y, rfl⟩ := toD.surjective α
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.injective,
      Function.Injective.eq_iff, exists_eq_right, LinearMap.mem_ker,
      Submodule.mem_dualAnnihilator, LinearMap.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff]
    constructor
    · intro hy x
      change Algebra.trace K L (y * φ x) = 0
      rw [mul_comm, trace_eval_qLinearizedAdjoint, hy, mul_zero, map_zero]
    · intro hall
      refine hnd.1 (ψ y) fun x ↦ ?_
      change Algebra.trace K L (ψ y * x) = 0
      rw [mul_comm, ← trace_eval_qLinearizedAdjoint, mul_comm]
      exact hall x
  have hker_dim : Module.finrank K (LinearMap.ker ψ) =
      Module.finrank K (LinearMap.range φ).dualAnnihilator := by
    rw [← hker_eq]
    exact (LinearEquiv.finrank_map_eq toD (LinearMap.ker ψ)).symm
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range φ)
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  omega

/-- **Kernel dimension equality for the $q$-adjoint**:
$\dim_K \ker(\mathrm{ev}_{f^\vee}) = \dim_K \ker(\mathrm{ev}_f)$. -/
theorem finrank_ker_qLinearizedAdjoint (f : L[X]) :
    Module.finrank K (LinearMap.ker (qLinearizedEnd K L (qLinearizedAdjoint K L f))) =
      Module.finrank K (LinearMap.ker (qLinearizedEnd K L f)) := by
  have hrn1 := LinearMap.finrank_range_add_finrank_ker
    (qLinearizedEnd K L (qLinearizedAdjoint K L f))
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (qLinearizedEnd K L f)
  rw [finrank_range_qLinearizedAdjoint K L f] at hrn1
  omega

end SymbolicAdjointFintype

section RightAnnihilator

private lemma natDegree_sub_lt_of_monic {L : Type*} [Field L] {P Q : L[X]}
    (hP : P.Monic) (hQ : Q.Monic) (hdeg : P.natDegree = Q.natDegree) (hne : P ≠ Q) :
    (P - Q).natDegree < P.natDegree := by
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  rw [natDegree_lt_iff_degree_lt hsub_ne, degree_lt_iff_coeff_zero]
  intro n hn
  rw [coeff_sub]
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have hcP : P.coeff P.natDegree = 1 := hP.coeff_natDegree
    have hcQ : Q.coeff P.natDegree = 1 := by
      rw [hdeg]
      exact hQ.coeff_natDegree
    rw [hcP, hcQ, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt hgt, coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt), sub_zero]

private lemma coeff_finsetSum_range_monomial {L : Type*} [Semiring L] (c : ℕ → L) (t : ℕ) :
    (∑ j ∈ Finset.range (t + 1), monomial j (c j)).coeff t = c t := by
  rw [finsetSum_coeff, Finset.sum_eq_single t]
  · simp
  · intro j _ hj
    rw [coeff_monomial_apply, ite_eq_right]
    exact fun h ↦ hj h
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self t))).elim

private lemma natDegree_finsetSum_range_monomial {L : Type*} [Semiring L] (c : ℕ → L) (t : ℕ)
    (hc : c t ≠ 0) :
    (∑ j ∈ Finset.range (t + 1), monomial j (c j)).natDegree = t := by
  apply le_antisymm
  · refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le t, fun j hj ↦ ?_⟩
    rw [Finset.mem_range] at hj
    exact (natDegree_monomial_le _).trans (by omega)
  · refine le_natDegree_of_ne_zero ?_
    rwa [coeff_finsetSum_range_monomial]

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L]

private lemma eq_zero_of_mem_degreeLT_of_qLinearizedEnd_eq_zero {p : L[X]}
    (hp : p ∈ Polynomial.degreeLT L (Module.finrank K L)) (h0 : qLinearizedEnd K L p = 0) :
    p = 0 := by
  have htr : truncatedEvalHom K L ⟨p, hp⟩ = truncatedEvalHom K L ⟨0, Submodule.zero_mem _⟩ := by
    ext x
    exact (LinearMap.congr_fun h0 x).trans
      (LinearMap.congr_fun (map_zero (truncatedEvalHom K L)).symm x)
  exact congrArg Subtype.val (truncatedEvalHom_injective K L htr)

private lemma finrank_ker_qLinearizedEnd_le {V : L[X]} (hV : V ≠ 0) :
    Module.finrank K (LinearMap.ker (qLinearizedEnd K L V)) ≤ V.natDegree := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  let Q : L[X] := qLinearizedMap L (Fintype.card K) V
  have hQne : Q ≠ 0 := (qLinearizedMap_eq_zero_iff hq).not.mpr hV
  have hQdeg : Q.natDegree ≤ Fintype.card K ^ V.natDegree := by
    rw [natDegree_qLinearizedMap hq hV]
  let kerV := LinearMap.ker (qLinearizedEnd K L V)
  have hsub : ∀ x : kerV, x.1 ∈ Q.roots := fun x ↦ by
    rw [mem_roots hQne, IsRoot.def, ← qLinearizedEnd_apply]
    exact LinearMap.mem_ker.mp x.2
  have : Finite L := Module.finite_of_finite K
  let _ : Fintype kerV := Fintype.ofFinite kerV
  have hcard_le : Fintype.card kerV ≤ Q.roots.card := by
    have hinj : Function.Injective (Subtype.val : kerV → L) := Subtype.val_injective
    have hs : (Finset.univ.map ⟨Subtype.val, hinj⟩).val ⊆ Q.roots := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
      exact hsub y
    simpa using Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hs)
  have hpow : Fintype.card K ^ Module.finrank K kerV ≤ Fintype.card K ^ V.natDegree := by
    rw [← Module.card_eq_pow_finrank (K := K) (V := kerV)]
    exact hcard_le.trans ((Polynomial.card_roots' Q).trans hQdeg)
  exact (Nat.pow_le_pow_iff_right hq).mp hpow

private lemma existsUnique_monic_right_annihilator_of_finrank_eq (E : L[X])
    (htm_eq : Module.finrank K (LinearMap.range (qLinearizedEnd K L E)) = Module.finrank K L) :
    ∃! V : L[X],
      V.Monic ∧
      V.natDegree ≤ Module.finrank K (LinearMap.range (qLinearizedEnd K L E)) ∧
      qLinearizedEnd K L E ∘ₗ qLinearizedEnd K L V = 0 := by
  set m := Module.finrank K L
  have hm : 0 < m := Module.finrank_pos
  have hE_inj : Function.Injective (qLinearizedEnd K L E) := by
    refine LinearMap.injective_iff_surjective.mpr ?_
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq htm_eq
  have hXm1_mon : (X ^ m - 1 : L[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : L) hm.ne'
  have hXm1_deg : (X ^ m - 1 : L[X]).natDegree = m := by
    simpa using natDegree_X_pow_sub_C (R := L) (n := m) (a := (1 : L))
  have hXm1_end : qLinearizedEnd K L (X ^ m - 1) = 0 := by
    ext x
    have h1 : (1 : L[X]) = monomial 0 1 := by simp
    rw [map_sub, LinearMap.sub_apply, qLinearizedEnd_X_pow_finrank, LinearMap.id_apply, h1,
      qLinearizedEnd_monomial, pow_zero, pow_one, one_mul, sub_self, LinearMap.zero_apply]
  refine ⟨X ^ m - 1, ⟨hXm1_mon, hXm1_deg.trans_le htm_eq.ge, ?_⟩, ?_⟩
  · rw [hXm1_end, LinearMap.comp_zero]
  · rintro V ⟨hVmon, hVdeg, hEV⟩
    have hV0 : qLinearizedEnd K L V = 0 := by
      ext x
      apply hE_inj
      simpa [map_zero] using LinearMap.congr_fun hEV x
    have hVdeg_le : V.natDegree ≤ m := hVdeg.trans htm_eq.le
    have hdiff_mem : V - (X ^ m - 1) ∈ Polynomial.degreeLT L m := by
      rw [Polynomial.mem_degreeLT]
      by_cases hd0 : V - (X ^ m - 1) = 0
      · rw [hd0]; simp
      · rw [Polynomial.degree_lt_iff_coeff_zero]
        intro n hn
        rw [coeff_sub]
        rcases eq_or_lt_of_le hn with rfl | hgt
        · by_cases hVdeg_eq : V.natDegree = m
          · have hVm : V.coeff m = 1 := hVdeg_eq ▸ hVmon.coeff_natDegree
            have hXm : (X ^ m - 1 : L[X]).coeff m = 1 :=
              (congrArg (X ^ m - 1 : L[X]).coeff hXm1_deg.symm).trans hXm1_mon.coeff_natDegree
            rw [hVm, hXm, sub_self]
          · have hVlt : V.natDegree < m := by omega
            have hVmem : V ∈ Polynomial.degreeLT L m := by
              rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hVmon.ne_zero]
              exact WithBot.coe_lt_coe.mpr hVlt
            exact (hVmon.ne_zero
              (eq_zero_of_mem_degreeLT_of_qLinearizedEnd_eq_zero K L hVmem hV0)).elim
        · rw [coeff_eq_zero_of_natDegree_lt (hVdeg_le.trans_lt hgt),
            coeff_eq_zero_of_natDegree_lt (hXm1_deg.trans_lt hgt), sub_zero]
    have hdiff0 : qLinearizedEnd K L (V - (X ^ m - 1)) = 0 := by
      rw [map_sub, hV0, hXm1_end, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_mem_degreeLT_of_qLinearizedEnd_eq_zero K L hdiff_mem hdiff0)

private lemma exists_monic_right_annihilator_of_finrank_lt (E : L[X])
    (htm_lt : Module.finrank K (LinearMap.range (qLinearizedEnd K L E)) < Module.finrank K L) :
    ∃ V : L[X],
      V.Monic ∧
      V.natDegree ≤ Module.finrank K (LinearMap.range (qLinearizedEnd K L E)) ∧
      qLinearizedEnd K L E ∘ₗ qLinearizedEnd K L V = 0 := by
  classical
  let _ : Finite K := Finite.of_fintype K
  have : Finite L := Module.finite_of_finite K
  let _ : Fintype L := Fintype.ofFinite L
  set m := Module.finrank K L
  set q := Fintype.card K
  set t := Module.finrank K (LinearMap.range (qLinearizedEnd K L E))
  have hq : 1 < q := Fintype.one_lt_card
  -- Step 1: Build the subspace polynomial P_W = L_q(Q) of W := im(ev_{E^\vee}).
  let W : Submodule K L := LinearMap.range (qLinearizedEnd K L (qLinearizedAdjoint K L E))
  have hWdim : Module.finrank K W = t := finrank_range_qLinearizedAdjoint K L E
  let PW : L[X] := W.subspacePolynomial
  have hPW_lin : PW.IsQLinearized (Nat.card K) := Submodule.isQLinearized_subspacePolynomial W
  obtain ⟨Q, hQ⟩ :=
    (isQLinearized_iff_mem_range_qLinearizedMap (Finite.one_lt_card (α := K))).mp hPW_lin
  have hQmon : Q.Monic := by
    rw [← monic_qLinearizedMap_iff (Finite.one_lt_card (α := K)), hQ]
    exact Submodule.monic_subspacePolynomial W
  have hQdeg : Q.natDegree = t := by
    have hdeg : PW.natDegree = Nat.card K ^ Module.finrank K W :=
      Submodule.natDegree_subspacePolynomial W
    rw [← hQ, natDegree_qLinearizedMap (Finite.one_lt_card (α := K)) hQmon.ne_zero,
      hWdim] at hdeg
    exact Nat.pow_right_injective (Finite.one_lt_card (α := K)) hdeg
  -- Step 2: Trace adjunction turns ev_Q ∘ ev_{E^\vee} = 0 into ev_E ∘ ev_{Q^\vee} = 0.
  have hEQ_zero : qLinearizedEnd K L E ∘ₗ qLinearizedEnd K L (qLinearizedAdjoint K L Q) = 0 := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    have hnd := traceForm_nondegenerate K L
    refine hnd.1 _ fun y ↦ ?_
    rw [Algebra.traceForm_apply]
    have hQy : qLinearizedEnd K L Q (qLinearizedEnd K L (qLinearizedAdjoint K L E) y) = 0 := by
      rw [qLinearizedEnd_apply, ← Nat.card_eq_fintype_card, hQ,
        Submodule.eval_subspacePolynomial_eq_zero_iff]
      exact ⟨y, rfl⟩
    calc Algebra.trace K L
          (qLinearizedEnd K L E (qLinearizedEnd K L (qLinearizedAdjoint K L Q) x) * y)
        = Algebra.trace K L (qLinearizedEnd K L (qLinearizedAdjoint K L Q) x *
            qLinearizedEnd K L (qLinearizedAdjoint K L E) y) :=
          trace_eval_qLinearizedAdjoint K L E _ y
      _ = Algebra.trace K L (qLinearizedEnd K L (qLinearizedAdjoint K L E) y *
            qLinearizedEnd K L (qLinearizedAdjoint K L Q) x) := by
          rw [mul_comm]
      _ = Algebra.trace K L (qLinearizedEnd K L Q
            (qLinearizedEnd K L (qLinearizedAdjoint K L E) y) * x) :=
          (trace_eval_qLinearizedAdjoint K L Q _ x).symm
      _ = 0 := by rw [hQy, zero_mul, map_zero]
  -- Step 3: When t = 0, Q = 1 so V = 1 already works; for t > 0, Q.coeff 0 ≠ 0 by separability.
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · have hQ1 : Q = 1 := eq_one_of_monic_natDegree_zero hQmon (hQdeg.trans ht0)
    have hQadj1 : qLinearizedAdjoint K L Q = 1 := by
      rw [hQ1, ← monomial_zero_one, qLinearizedAdjoint_monomial]
      simp
    refine ⟨1, monic_one, by simp [ht0], ?_⟩
    rwa [hQadj1] at hEQ_zero
  · have ha0_ne : Q.coeff 0 ≠ 0 := by
      intro hc0
      have hsep : PW.Separable := Submodule.separable_subspacePolynomial W
      have hderiv0 : PW.derivative = 0 := by
        have hQsum : Q = ∑ i ∈ Finset.range (t + 1), monomial i (Q.coeff i) := by
          rw [← hQdeg]
          exact as_sum_range' Q (Q.natDegree + 1) (Nat.lt_succ_self _)
        rw [← hQ, hQsum, map_sum, derivative_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Nat.card_eq_fintype_card, qLinearizedMap_monomial, derivative_monomial]
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · simp [hc0]
        · have hp_dvd : ringChar L ∣ Fintype.card K := by
            have hcard0 : ((Fintype.card K : ℕ) : K) = 0 := by simp
            have hcardL0 : ((Fintype.card K : ℕ) : L) = 0 := by
              rw [← map_natCast (algebraMap K L), hcard0, map_zero]
            exact (CharP.cast_eq_zero_iff L (ringChar L) (Fintype.card K)).mp hcardL0
          have hchar_dvd : ringChar L ∣ Fintype.card K ^ i := dvd_pow hp_dvd hipos.ne'
          have hcast0 : ((Fintype.card K ^ i : ℕ) : L) = 0 :=
            (CharP.cast_eq_zero_iff L (ringChar L) _).mpr hchar_dvd
          simp [hcast0]
      rw [Polynomial.Separable, hderiv0, isCoprime_zero_right] at hsep
      have hdegPW : PW.natDegree = Fintype.card K ^ t := by
        rw [Submodule.natDegree_subspacePolynomial W, Nat.card_eq_fintype_card, hWdim]
      have hdeg0 := natDegree_eq_zero_of_isUnit hsep
      rw [hdegPW] at hdeg0
      have hgt1 : 1 < Fintype.card K ^ t := Nat.one_lt_pow htpos.ne' hq
      omega
    -- Step 4: Factor ev_{Q^\vee} = ev_{Vraw * X^(m - t)} and rescale to monic V.
    let Vraw : L[X] := ∑ j ∈ Finset.range (t + 1),
      monomial j ((Q.coeff (t - j)) ^ (q ^ (m - t + j)))
    have hVraw_end : qLinearizedEnd K L (qLinearizedAdjoint K L Q) =
        qLinearizedEnd K L (Vraw * X ^ (m - t)) := by
      have hQsum : Q = ∑ i ∈ Finset.range (t + 1), monomial i (Q.coeff i) := by
        rw [← hQdeg]
        exact as_sum_range' Q (Q.natDegree + 1) (Nat.lt_succ_self _)
      conv_lhs => rw [hQsum, map_sum, map_sum]
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_bij (fun i _ ↦ t - i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_range] at hi₁ hi₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨t - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        ext x
        rw [qLinearizedAdjoint_monomial, monomial_mul_X_pow, Nat.card_eq_fintype_card,
          qLinearizedEnd_monomial, qLinearizedEnd_monomial]
        have ht_sub : t - (t - i) = i := by omega
        have hcomm_exp : t - i + (m - t) = m - i := by omega
        have hcomm_exp2 : m - t + (t - i) = m - i := by omega
        rw [ht_sub, hcomm_exp, hcomm_exp2]
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · simp only [Nat.zero_mod, Nat.sub_zero, Nat.mod_self, pow_zero, pow_one]
          have hcardL : q ^ m = Fintype.card L :=
            (Module.card_eq_pow_finrank (K := K) (V := L)).symm
          rw [hcardL, FiniteField.pow_card, FiniteField.pow_card]
        · have hlt_m : i < m := by omega
          have hlt_sub : m - i < m := by omega
          have hexp : (m - i % m) % m = m - i := by
            rw [Nat.mod_eq_of_lt hlt_m, Nat.mod_eq_of_lt hlt_sub]
          rw [hexp]
    have hEVraw : qLinearizedEnd K L E ∘ₗ qLinearizedEnd K L Vraw = 0 := by
      ext x
      have hx := LinearMap.congr_fun hEQ_zero (qLinearizedEnd K L (X ^ t) x)
      rw [hVraw_end, qLinearizedEnd_mul_X_pow] at hx
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hx ⊢
      have hXid : qLinearizedEnd K L (X ^ (m - t)) (qLinearizedEnd K L (X ^ t) x) = x := by
        rw [← LinearMap.comp_apply, ← qLinearizedEnd_mul_X_pow, ← pow_add,
          Nat.sub_add_cancel htm_lt.le, qLinearizedEnd_X_pow_finrank, LinearMap.id_apply]
      rwa [hXid] at hx
    let c : L := (Q.coeff 0)⁻¹ ^ (q ^ (m - t))
    let V : L[X] := ∑ j ∈ Finset.range (t + 1),
      monomial j ((Q.coeff (t - j)) ^ (q ^ (m - t + j)) * c ^ (q ^ j))
    have hct : c ^ (q ^ t) = (Q.coeff 0)⁻¹ := by
      dsimp only [c]
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel htm_lt.le,
        ← Module.card_eq_pow_finrank (K := K) (V := L)]
      exact FiniteField.pow_card _
    have hV_coeff_t : V.coeff t = 1 := by
      rw [coeff_finsetSum_range_monomial]
      simp only [Nat.sub_self, Nat.sub_add_cancel htm_lt.le]
      rw [← Module.card_eq_pow_finrank (K := K) (V := L), FiniteField.pow_card, hct,
        mul_inv_cancel₀ ha0_ne]
    have hV_deg : V.natDegree = t :=
      natDegree_finsetSum_range_monomial
        (fun j ↦ (Q.coeff (t - j)) ^ (q ^ (m - t + j)) * c ^ (q ^ j)) t
        (by
          have h := hV_coeff_t
          dsimp only [V] at h
          rw [coeff_finsetSum_range_monomial] at h
          rw [h]
          exact one_ne_zero)
    have hV_eval : ∀ x : L, qLinearizedEnd K L V x = qLinearizedEnd K L Vraw (c * x) := by
      intro x
      simp only [V, Vraw, map_sum, LinearMap.sum_apply, qLinearizedEnd_monomial]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, mul_assoc]
    refine ⟨V, ?_, hV_deg.le, ?_⟩
    · rw [Monic.def, leadingCoeff, hV_deg, hV_coeff_t]
    · ext x
      rw [LinearMap.comp_apply, LinearMap.zero_apply, hV_eval,
        ← LinearMap.comp_apply (f := qLinearizedEnd K L E), hEVraw, LinearMap.zero_apply]

private lemma natDegree_eq_of_monic_comp_eq_zero {E V : L[X]}
    (hVmon : V.Monic)
    (hVdeg : V.natDegree ≤ Module.finrank K (LinearMap.range (qLinearizedEnd K L E)))
    (hEV : qLinearizedEnd K L E ∘ₗ qLinearizedEnd K L V = 0) :
    V.natDegree = Module.finrank K (LinearMap.range (qLinearizedEnd K L E)) := by
  have hkerE_dim : Module.finrank K (LinearMap.ker (qLinearizedEnd K L E)) =
      Module.finrank K L - Module.finrank K (LinearMap.range (qLinearizedEnd K L E)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (qLinearizedEnd K L E)
    omega
  have hV_ker : LinearMap.range (qLinearizedEnd K L V) ≤ LinearMap.ker (qLinearizedEnd K L E) := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hEV x)
  apply le_antisymm hVdeg
  have hrn := LinearMap.finrank_range_add_finrank_ker (qLinearizedEnd K L V)
  have hrg : Module.finrank K (LinearMap.range (qLinearizedEnd K L V)) ≤
      Module.finrank K L - Module.finrank K (LinearMap.range (qLinearizedEnd K L E)) :=
    hkerE_dim ▸ Submodule.finrank_mono hV_ker
  have hle : Module.finrank K (LinearMap.range (qLinearizedEnd K L E)) ≤ Module.finrank K L :=
    Submodule.finrank_le _
  have hkl := finrank_ker_qLinearizedEnd_le K L hVmon.ne_zero
  omega

private lemma unique_monic_right_annihilator_of_finrank_lt (E V V' : L[X])
    (hVmon : V.Monic)
    (hVdeg : V.natDegree ≤ Module.finrank K (LinearMap.range (qLinearizedEnd K L E)))
    (hEV : qLinearizedEnd K L E ∘ₗ qLinearizedEnd K L V = 0)
    (hV'mon : V'.Monic)
    (hV'deg : V'.natDegree ≤ Module.finrank K (LinearMap.range (qLinearizedEnd K L E)))
    (hEV' : qLinearizedEnd K L E ∘ₗ qLinearizedEnd K L V' = 0) :
    V' = V := by
  set m := Module.finrank K L
  set t := Module.finrank K (LinearMap.range (qLinearizedEnd K L E))
  have htm : t ≤ m := Submodule.finrank_le _
  have hkerE_dim : Module.finrank K (LinearMap.ker (qLinearizedEnd K L E)) = m - t := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (qLinearizedEnd K L E)
    omega
  have hV'_ker : LinearMap.range (qLinearizedEnd K L V') ≤
      LinearMap.ker (qLinearizedEnd K L E) := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hEV' x)
  have hV_ker : LinearMap.range (qLinearizedEnd K L V) ≤
      LinearMap.ker (qLinearizedEnd K L E) := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hEV x)
  have hV'deg_eq : V'.natDegree = t :=
    natDegree_eq_of_monic_comp_eq_zero K L hV'mon hV'deg hEV'
  have hVdeg_eq : V.natDegree = t :=
    natDegree_eq_of_monic_comp_eq_zero K L hVmon hVdeg hEV
  by_contra hne
  have hne' : V ≠ V' := Ne.symm hne
  have hsub_ne : V - V' ≠ 0 := sub_ne_zero.mpr hne'
  have hsub_deg : (V - V').natDegree < t :=
    hVdeg_eq ▸ natDegree_sub_lt_of_monic hVmon hV'mon (hVdeg_eq.trans hV'deg_eq.symm) hne'
  have hsub_ker : LinearMap.range (qLinearizedEnd K L (V - V')) ≤
      LinearMap.ker (qLinearizedEnd K L E) := by
    rintro _ ⟨x, rfl⟩
    rw [map_sub, LinearMap.sub_apply]
    exact Submodule.sub_mem _ (hV_ker ⟨x, rfl⟩) (hV'_ker ⟨x, rfl⟩)
  have hrn := LinearMap.finrank_range_add_finrank_ker (qLinearizedEnd K L (V - V'))
  have hrg : Module.finrank K (LinearMap.range (qLinearizedEnd K L (V - V'))) ≤ m - t :=
    hkerE_dim ▸ Submodule.finrank_mono hsub_ker
  have hkl := finrank_ker_qLinearizedEnd_le K L hsub_ne
  omega

/-- **Existence and uniqueness of the right-hand side annihilator**: for any $E \in L[X]$ whose
evaluation endomorphism $\mathrm{ev}_E \in \mathrm{End}_K(L)$ has $K$-rank $t$, there exists a
unique monic polynomial $V \in L[X]$ of degree $\le t$ such that
$\mathrm{ev}_E \circ \mathrm{ev}_V = 0$ (equivalently $E \circ V \equiv 0 \pmod{X^{q^m} - X}$). -/
theorem existsUnique_monic_right_annihilator (E : L[X]) :
    ∃! V : L[X],
      V.Monic ∧
      V.natDegree ≤ Module.finrank K (LinearMap.range (qLinearizedEnd K L E)) ∧
      qLinearizedEnd K L E ∘ₗ qLinearizedEnd K L V = 0 := by
  have htm : Module.finrank K (LinearMap.range (qLinearizedEnd K L E)) ≤ Module.finrank K L :=
    Submodule.finrank_le _
  rcases eq_or_lt_of_le htm with htm_eq | htm_lt
  · exact existsUnique_monic_right_annihilator_of_finrank_eq K L E htm_eq
  · obtain ⟨V, hVmon, hVdeg, hEV⟩ := exists_monic_right_annihilator_of_finrank_lt K L E htm_lt
    exact ⟨V, ⟨hVmon, hVdeg, hEV⟩,
      fun V' ⟨hV'mon, hV'deg, hEV'⟩ ↦
        unique_monic_right_annihilator_of_finrank_lt K L E V V'
          hVmon hVdeg hEV hV'mon hV'deg hEV'⟩

end RightAnnihilator

section Witnesses

/-- Over $\mathbb{F}_2$ (degree $1$ over itself), the $2$-adjoint of $1$ is $1$. -/
theorem qLinearizedAdjoint_one_zmod_two :
    qLinearizedAdjoint (ZMod 2) (ZMod 2) (1 : (ZMod 2)[X]) = 1 := by
  rw [← monomial_zero_one, qLinearizedAdjoint_monomial]
  simp

/-- Non-vacuity and sharpness witness over a quadratic extension of $\mathbb{F}_2$: there exists
a degree-$2$ extension $E / \mathbb{F}_2$ with a nonzero $2$-linearized polynomial whose adjoint
is distinct from itself ($f^\vee \ne f$) and has equal $\mathbb{F}_2$-rank $1$. -/
theorem exists_quadratic_extension_qLinearizedAdjoint_witness :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E)
      (_ : FiniteDimensional (ZMod 2) E),
      Module.finrank (ZMod 2) E = 2 ∧
        ∃ f : E[X],
          f ∈ Polynomial.degreeLT E 2 ∧
          qLinearizedAdjoint (ZMod 2) E f ≠ f ∧
          Module.finrank (ZMod 2)
            (LinearMap.range
              (qLinearizedEnd (ZMod 2) E (qLinearizedAdjoint (ZMod 2) E f))) = 1 := by
  obtain ⟨E, instF, instFT, instA, hdeg⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 2) (n := 2) (by omega)
  have instFD : FiniteDimensional (ZMod 2) E := inferInstance
  have hex : ∃ α : E, α ^ 2 ≠ α := by
    by_contra! hall
    have hcard_le : Fintype.card E ≤ (X ^ 2 - X : E[X]).roots.card := by
      have hsub : (Finset.univ : Finset E).val ⊆ (X ^ 2 - X : E[X]).roots := fun x _ ↦ by
        rw [mem_roots (by
          have h1 : (X ^ 2 - X : E[X]).natDegree = 2 := by compute_degree!
          intro h0; rw [h0, natDegree_zero] at h1; omega), IsRoot.def]
        simp [hall x]
      simpa using Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
    have hdeg_le : (X ^ 2 - X : E[X]).roots.card ≤ 2 := by
      calc (X ^ 2 - X : E[X]).roots.card ≤ (X ^ 2 - X : E[X]).natDegree := Polynomial.card_roots' _
        _ = 2 := by compute_degree!
    have hcardE : Fintype.card E = 4 := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := E), hdeg, ZMod.card]
      decide
    omega
  obtain ⟨α, hα⟩ := hex
  have hα0 : α ≠ 0 := fun h ↦ hα (by simp [h])
  let f : E[X] := monomial 1 α + monomial 0 α
  refine ⟨E, instF, instFT, instA, instFD, hdeg, f, ?_, ?_, ?_⟩
  · rw [Polynomial.mem_degreeLT]
    by_cases hf0 : f = 0
    · rw [hf0, degree_zero]
      exact WithBot.bot_lt_coe 2
    · have hfdeg : f.natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_monomial_le _).trans le_rfl
        · exact (natDegree_monomial_le _).trans (by omega)
      rw [Polynomial.degree_eq_natDegree hf0]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hfdeg)
  · intro heq
    have hcoeff1 := congrArg (fun p : E[X] ↦ p.coeff 1) heq
    have hcard2 : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
    simp only [f, map_add, qLinearizedAdjoint_monomial, hdeg, hcard2] at hcoeff1
    norm_num [coeff_monomial_apply] at hcoeff1
    exact hα hcoeff1
  · rw [finrank_range_qLinearizedAdjoint]
    have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    have h2 : (2 : E) = 0 := by
      have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [← Nat.cast_ofNat, ← map_natCast (algebraMap (ZMod 2) E), h2z, map_zero]
    have hker : LinearMap.ker (qLinearizedEnd (ZMod 2) E f) =
        Submodule.span (ZMod 2) {(1 : E)} := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      simp only [f, map_add, LinearMap.add_apply, qLinearizedEnd_monomial, hcard2, pow_one,
        pow_zero]
      constructor
      · intro hx
        have hx2 : x ^ 2 - x = 0 := by
          apply mul_left_cancel₀ hα0
          have hsub_eq : α * (x ^ 2 - x) = (α * x ^ 2 + α * x) - (2 : E) * (α * x) := by ring
          rw [hsub_eq, hx, h2]
          ring
        have hroots : x ∈ (X ^ 2 - X : E[X]).roots := by
          rw [mem_roots (by
            have h1 : (X ^ 2 - X : E[X]).natDegree = 2 := by compute_degree!
            intro h0; rw [h0, natDegree_zero] at h1; omega), IsRoot.def]
          simp [hx2]
        have hfac : (X ^ 2 - X : E[X]) = X * (X - 1) := by ring
        have hXsub1_ne : (X - 1 : E[X]) ≠ 0 := by
          intro h1
          have hX1 : (X : E[X]) = 1 := sub_eq_zero.mp h1
          have hd := congrArg Polynomial.natDegree hX1
          simp at hd
        rw [hfac, roots_mul (mul_ne_zero X_ne_zero hXsub1_ne),
          Multiset.mem_add, roots_X, Multiset.mem_singleton] at hroots
        rcases hroots with rfl | h1
        · exact ⟨0, zero_smul _ _⟩
        · have hev : (X - 1 : E[X]).eval x = 0 := IsRoot.def.mp ((mem_roots hXsub1_ne).mp h1)
          rw [eval_sub, eval_X, eval_one, sub_eq_zero] at hev
          exact ⟨1, hev ▸ one_smul _ _⟩
      · rintro ⟨c, rfl⟩
        fin_cases c
        · change α * ((0 : ZMod 2) • (1 : E)) ^ 2 + α * ((0 : ZMod 2) • (1 : E)) = 0
          simp
        · change α * ((1 : ZMod 2) • (1 : E)) ^ 2 + α * ((1 : ZMod 2) • (1 : E)) = 0
          rw [one_smul]
          calc α * (1 : E) ^ 2 + α * 1 = (2 : E) * α := by ring
            _ = 0 := by rw [h2, zero_mul]
    have hrn := LinearMap.finrank_range_add_finrank_ker (qLinearizedEnd (ZMod 2) E f)
    rw [hker, finrank_span_singleton (one_ne_zero (α := E)), hdeg] at hrn
    omega

end Witnesses

end Polynomial

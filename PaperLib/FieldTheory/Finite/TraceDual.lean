/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.NormalBasis

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace

/-!
# Trace-Dual Reconstruction, Kernel Counting, and Linearized Composition Quotients

This module develops trace-dual functional representation, finite-field linear-combination kernel
counting, the field-trace linearized polynomial, subspace-polynomial derivatives and image
dimensions, and linearized composition quotients over finite fields, all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Trace-dual reconstruction and functional representation
   (`PaperLib.Module.Basis.sum_trace_mul_smul_traceDual`,
   `PaperLib.Module.Basis.sum_smul_trace_mul_traceDual`,
   `PaperLib.Module.Basis.eq_sum_traceDual_of_trace_mul_eq`,
   `PaperLib.Algebra.traceFormLinearEquiv`, `PaperLib.Algebra.traceTupleRepr`,
   `PaperLib.Algebra.exists_coeffs_trace_mul_eq`)**:
   for any finite separable field extension $F / B$ and any finite basis $b$ of $F$ over $B$,
   every element $x \in F$ reconstructs from its trace pairings against $b$ along the trace-dual
   basis `b.traceDual`. Packaging the pairing $x \mapsto \mathrm{Tr}_{F/B}(\theta x)$ with the
   explicit trace-dual inverse gives a linear isomorphism
   `PaperLib.Algebra.traceFormLinearEquiv B F : F ≃ₗ[B] Module.Dual B F`, unique trace
   representation for arbitrary $B$-linear functionals and tuple-valued maps
   `PaperLib.Algebra.traceTupleRepr`, and an annihilator-span coefficient representation for trace
   functionals.
2. **Finite-field linear-combination kernel counting
   (`PaperLib.Fintype.finrank_ker_linearCombination_add_finrank_span`,
   `PaperLib.Fintype.natCard_ker_linearCombination_mul_natCard_span`,
   `PaperLib.Fintype.natCard_ker_linearCombination_eq_pow_sub`,
   `PaperLib.Fintype.exists_ne_zero_linearCombination_eq_zero_of_finrank_lt`)**:
   rank–nullity and cardinality laws for `Fintype.linearCombination K v` over any field (resp.
   finite field) $K$.
3. **Field-trace linearized polynomial and subspace polynomial image dimension
   (`PaperLib.FiniteField.traceLinearizedPoly`, `PaperLib.Submodule.coeff_one_subspacePolynomial`,
   `PaperLib.Submodule.coeff_one_subspacePolynomial_ne_zero`,
   `PaperLib.Submodule.finrank_ker_evalLinearMap_subspacePolynomial`,
   `PaperLib.Submodule.finrank_range_evalLinearMap_subspacePolynomial`)**:
   reusing `Polynomial.tracePoly`, `PaperLib.FiniteField.traceLinearizedPoly B F` is the
   $|B|$-linearized lift $\sum_{i = 0}^{[F:B] - 1} X^{|B|^i} \in F[X]$ evaluating to
   $\mathrm{algebraMap}\,B\,F\,(\mathrm{Tr}_{F/B}(x))$, with degree $|B|^{[F:B] - 1}$, monicity,
   first coefficient $1$, and image $\mathrm{range}(\mathrm{algebraMap}\,B\,F)$ of $B$-dimension
   $1$. For any finite-dimensional $F$-subspace $W \subseteq K$,
   $P_W'(X) = \mathrm{C}(\mathrm{coeff}_1\,P_W)$ with $\mathrm{coeff}_1\,P_W \neq 0$, and the
   $F$-linear evaluation map of $P_W$ has kernel $W$ and image of $F$-dimension
   $[K : F] - \dim_F W$.
4. **Linearized composition quotients (`PaperLib.Polynomial.IsQLinearized.divByMonic_comp_C_mul`,
   `PaperLib.Polynomial.IsQLinearized.eval_divByMonic_comp_C_mul_of_eval_eq_zero`)**:
   for any $|F|$-linearized polynomial $L$ and monic $Q$, $Q$ divides $L \circ (u Q)$ and at every
   root $a$ of $Q$ the quotient $((L \circ (u Q)) /ₘ Q)(a)$ equals $\mathrm{coeff}_1(L) \cdot u$.

## Main definitions

- `PaperLib.Algebra.traceFormLinearEquiv`: the $B$-linear isomorphism
  $F \simeq_B \mathrm{Hom}_B(F, B)$ induced by $(x, y) \mapsto \mathrm{Tr}_{F/B}(x y)$ with
  explicit trace-dual inverse.
- `PaperLib.Algebra.traceTupleRepr`: trace representative in $F$ for the $k$-th coordinate of a
  $B$-linear map $F \to_B (\sigma \to B)$.
- `PaperLib.FiniteField.traceLinearizedPoly`: the $|B|$-linearized trace polynomial
  $\sum_{i = 0}^{[F:B] - 1} X^{|B|^i} \in F[X]$.

## Main results

- `PaperLib.Module.Basis.sum_trace_mul_smul_traceDual`,
  `PaperLib.Module.Basis.sum_smul_trace_mul_traceDual`,
  `PaperLib.Module.Basis.eq_sum_traceDual_of_trace_mul_eq`,
  `PaperLib.Algebra.existsUnique_trace_mul_eq`, `PaperLib.Algebra.trace_traceTupleRepr_mul`,
  `PaperLib.Algebra.exists_coeffs_trace_mul_eq`: trace-dual reconstruction, functional
  representation, and trace-annihilator linear dependence.
- `PaperLib.Fintype.finrank_ker_linearCombination_add_finrank_span`,
  `PaperLib.Fintype.natCard_ker_linearCombination_mul_natCard_span`,
  `PaperLib.Fintype.natCard_ker_linearCombination_eq_pow_sub`,
  `PaperLib.Fintype.exists_ne_zero_linearCombination_eq_zero_of_finrank_lt`: linear-combination
  kernel dimension and cardinality laws.
- `PaperLib.FiniteField.eval_traceLinearizedPoly_eq_algebraMap_trace`,
  `PaperLib.FiniteField.natDegree_traceLinearizedPoly`,
  `PaperLib.FiniteField.monic_traceLinearizedPoly`,
  `PaperLib.FiniteField.coeff_one_traceLinearizedPoly`,
  `PaperLib.FiniteField.finrank_range_evalLinearMap_traceLinearizedPoly`,
  `PaperLib.FiniteField.finrank_ker_evalLinearMap_traceLinearizedPoly`: evaluation, degree,
  monicity, image, and kernel dimensions of `traceLinearizedPoly`.
- `PaperLib.Submodule.derivative_subspacePolynomial`,
  `PaperLib.Submodule.coeff_one_subspacePolynomial`,
  `PaperLib.Submodule.coeff_one_subspacePolynomial_ne_zero`,
  `PaperLib.Submodule.ker_evalLinearMap_subspacePolynomial`,
  `PaperLib.Submodule.finrank_ker_evalLinearMap_subspacePolynomial`,
  `PaperLib.Submodule.finrank_range_evalLinearMap_subspacePolynomial`: subspace polynomial
  derivative, nonvanishing linear coefficient, and kernel/image dimensions.
- `PaperLib.Polynomial.IsQLinearized.comp_C_mul_eval_zero`,
  `PaperLib.Polynomial.IsQLinearized.dvd_comp_C_mul`,
  `PaperLib.Polynomial.IsQLinearized.modByMonic_comp_C_mul`,
  `PaperLib.Polynomial.IsQLinearized.divByMonic_comp_C_mul`,
  `PaperLib.Polynomial.IsQLinearized.eval_divByMonic_comp_C_mul_of_eval_eq_zero`,
  `PaperLib.Submodule.eval_divByMonic_comp_C_mul_subspacePolynomial`,
  `PaperLib.FiniteField.eval_divByMonic_traceLinearizedPoly_comp_C_mul_subspacePolynomial`:
  linearized composition quotients and root evaluation identities.

## References

- R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications, Cambridge University Press, 1997, `doi:10.1017/cbo9780511525926`.
- S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, vol. 211, Springer, New York,
  2002, `doi:10.1007/978-1-4613-0041-0`, ISBN `978-0-387-95385-4`.

## Tags

finite field, trace dual basis, linearized polynomial, subspace polynomial
-/

public section

open Polynomial

namespace PaperLib

/-! ### 1. Trace-Dual Reconstruction and Functional Representation -/

namespace Module.Basis

section TraceDual

variable {B F : Type*} [Field B] [Field F] [Algebra B F] [FiniteDimensional B F]
  [Algebra.IsSeparable B F]

/-- Reconstructing an element $x \in F$ from its trace pairings $\mathrm{Tr}_{F/B}(b_i x)$
against a finite $B$-basis $b$ along the trace-dual basis `b.traceDual`. -/
theorem sum_trace_mul_smul_traceDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : _root_.Module.Basis ι B F) (x : F) :
    ∑ i : ι, _root_.Algebra.trace B F (b i * x) • b.traceDual i = x := by
  conv_rhs => rw [← b.traceDual.sum_repr x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.traceDual_repr_apply, _root_.Algebra.traceForm_apply, mul_comm]

/-- Reconstructing an element $x \in F$ from its trace pairings $\mathrm{Tr}_{F/B}(x b_i)$
against a finite $B$-basis $b$ along the trace-dual basis `b.traceDual`. -/
theorem sum_smul_trace_mul_traceDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : _root_.Module.Basis ι B F) (x : F) :
    ∑ i : ι, _root_.Algebra.trace B F (x * b i) • b.traceDual i = x := by
  simpa only [mul_comm x] using sum_trace_mul_smul_traceDual b x

/-- If the trace pairings $\mathrm{Tr}_{F/B}(b_i x)$ agree with $c_i \in B$ for every $i$, then
$x$ equals $\sum_i c_i \cdot b_i^*$. -/
theorem eq_sum_traceDual_of_trace_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : _root_.Module.Basis ι B F) {x : F} {c : ι → B}
    (h : ∀ i : ι, _root_.Algebra.trace B F (b i * x) = c i) :
    x = ∑ i : ι, c i • b.traceDual i := by
  rw [← sum_trace_mul_smul_traceDual b x]
  simp_rw [h]

end TraceDual

end Module.Basis

namespace Algebra

section TraceFormLinearEquiv

variable (B F : Type*) [Field B] [Field F] [Algebra B F] [FiniteDimensional B F]
  [Algebra.IsSeparable B F]

/-- The $B$-linear equivalence $F \simeq_B \mathrm{Hom}_B(F, B)$ sending $\theta \in F$ to
$x \mapsto \mathrm{Tr}_{F/B}(\theta x)$, with explicit trace-dual reconstruction inverse. -/
@[expose] noncomputable def traceFormLinearEquiv : F ≃ₗ[B] _root_.Module.Dual B F where
  toFun θ := _root_.Algebra.traceForm B F θ
  invFun φ :=
    ∑ i, φ (_root_.Module.finBasis B F i) • (_root_.Module.finBasis B F).traceDual i
  map_add' θ₁ θ₂ := map_add (_root_.Algebra.traceForm B F) θ₁ θ₂
  map_smul' c θ := map_smul (_root_.Algebra.traceForm B F) c θ
  left_inv θ := by
    simpa only [_root_.Algebra.traceForm_apply] using
      Module.Basis.sum_smul_trace_mul_traceDual (_root_.Module.finBasis B F) θ
  right_inv φ := by
    let b := _root_.Module.finBasis B F
    refine b.ext fun j ↦ ?_
    change _root_.Algebra.trace B F ((∑ i, φ (b i) • b.traceDual i) * b j) = φ (b j)
    simp [Finset.sum_mul, _root_.Algebra.smul_mul_assoc, b.trace_traceDual_mul]

/-- Definitional unfolding of `PaperLib.Algebra.traceFormLinearEquiv`. -/
theorem traceFormLinearEquiv_def (θ : F) :
    traceFormLinearEquiv B F θ = _root_.Algebra.traceForm B F θ :=
  rfl

/-- Applying `PaperLib.Algebra.traceFormLinearEquiv B F` to $\theta$ and $x$ yields
$\mathrm{Tr}_{F/B}(\theta x)$. -/
@[simp, grind =]
theorem traceFormLinearEquiv_apply (θ x : F) :
    traceFormLinearEquiv B F θ x = _root_.Algebra.trace B F (θ * x) :=
  rfl

/-- Explicit trace-dual basis reconstruction formula for
`(PaperLib.Algebra.traceFormLinearEquiv B F).symm`. -/
theorem traceFormLinearEquiv_symm_apply (φ : _root_.Module.Dual B F) :
    (traceFormLinearEquiv B F).symm φ =
      ∑ i, φ (_root_.Module.finBasis B F i) • (_root_.Module.finBasis B F).traceDual i :=
  rfl

/-- Evaluating $\mathrm{Tr}_{F/B}(\theta x)$ at the trace-dual representative
$\theta = (\mathrm{traceFormLinearEquiv}\,B\,F)^{-1}(\varphi)$ recovers $\varphi(x)$. -/
@[simp, grind =]
theorem trace_traceFormLinearEquiv_symm_mul (φ : _root_.Module.Dual B F) (x : F) :
    _root_.Algebra.trace B F ((traceFormLinearEquiv B F).symm φ * x) = φ x := by
  change traceFormLinearEquiv B F ((traceFormLinearEquiv B F).symm φ) x = φ x
  rw [LinearEquiv.apply_symm_apply]

variable {B F}

/-- Every $B$-linear functional $\varphi : F \to_B B$ is represented by a unique $\theta \in F$ via
$x \mapsto \mathrm{Tr}_{F/B}(\theta x)$. -/
theorem existsUnique_trace_mul_eq (φ : _root_.Module.Dual B F) :
    ∃! θ : F, ∀ x : F, _root_.Algebra.trace B F (θ * x) = φ x := by
  refine ⟨(traceFormLinearEquiv B F).symm φ, fun x ↦ trace_traceFormLinearEquiv_symm_mul B F φ x,
    fun θ hθ ↦ ?_⟩
  rw [LinearEquiv.eq_symm_apply]
  exact LinearMap.ext fun x ↦ (traceFormLinearEquiv_apply B F θ x).trans (hθ x)

/-- Trace representative in $F$ for the $k$-th coordinate functional of a $B$-linear map
$g : F \to_B (\sigma \to B)$. -/
@[expose] noncomputable def traceTupleRepr {σ : Type*} (g : F →ₗ[B] (σ → B)) (k : σ) : F :=
  (traceFormLinearEquiv B F).symm ((LinearMap.proj k).comp g)

/-- Definitional unfolding of `PaperLib.Algebra.traceTupleRepr`. -/
theorem traceTupleRepr_def {σ : Type*} (g : F →ₗ[B] (σ → B)) (k : σ) :
    traceTupleRepr g k = (traceFormLinearEquiv B F).symm ((LinearMap.proj k).comp g) :=
  rfl

/-- Pairing `PaperLib.Algebra.traceTupleRepr g k` with $x \in F$ under the relative trace recovers
$g(x)(k)$. -/
@[simp, grind =]
theorem trace_traceTupleRepr_mul {σ : Type*} (g : F →ₗ[B] (σ → B)) (k : σ) (x : F) :
    _root_.Algebra.trace B F (traceTupleRepr g k * x) = g x k := by
  rw [traceTupleRepr_def, trace_traceFormLinearEquiv_symm_mul, LinearMap.comp_apply,
    LinearMap.proj_apply]

end TraceFormLinearEquiv

section TraceSpan

/-- If every $x \in F$ annihilated by all trace functionals $\mathrm{Tr}_{F/B}(\chi_s \cdot -)$
is also annihilated by all $\mathrm{Tr}_{F/B}(\mu_i \cdot -)$, then each
$\mathrm{Tr}_{F/B}(\mu_i \cdot -)$ is a $B$-linear combination of the
$\mathrm{Tr}_{F/B}(\chi_s \cdot -)$. -/
theorem exists_coeffs_trace_mul_eq {B F ι σ : Type*} [Field B] [Field F] [Algebra B F]
    [Fintype σ] (χ : σ → F) (μ : ι → F)
    (h : ∀ x : F, (∀ s : σ, _root_.Algebra.trace B F (χ s * x) = 0) →
      ∀ i : ι, _root_.Algebra.trace B F (μ i * x) = 0) :
    ∃ a : ι → σ → B, ∀ i x,
      _root_.Algebra.trace B F (μ i * x) = ∑ s : σ, a i s * _root_.Algebra.trace B F (χ s * x) :=
  by
  let L : σ → _root_.Module.Dual B F := fun s ↦ _root_.Algebra.traceForm B F (χ s)
  have hmem : ∀ i : ι,
      _root_.Algebra.traceForm B F (μ i) ∈ _root_.Submodule.span B (Set.range L) := by
    intro i
    refine mem_span_of_iInf_ker_le_ker fun x hx ↦ ?_
    rw [LinearMap.mem_ker, _root_.Algebra.traceForm_apply]
    refine h x (fun s ↦ ?_) i
    have hs := (_root_.Submodule.mem_iInf _).mp hx s
    rwa [LinearMap.mem_ker, _root_.Algebra.traceForm_apply] at hs
  choose a ha using fun i ↦ (_root_.Submodule.mem_span_range_iff_exists_fun B).mp (hmem i)
  refine ⟨a, fun i x ↦ ?_⟩
  have hgx := congrArg (fun φ : _root_.Module.Dual B F ↦ φ x) (ha i).symm
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, L,
    _root_.Algebra.traceForm_apply] using hgx

end TraceSpan

end Algebra

/-! ### 2. Finite-Field Linear-Combination Kernel Counting -/

namespace Fintype

section LinearCombinationKernel

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

/-- Rank–nullity identity for `Fintype.linearCombination K v`: the dimensions of its kernel and
the span of `v` sum to `Fintype.card ι`. -/
theorem finrank_ker_linearCombination_add_finrank_span (v : ι → V) :
    _root_.Module.finrank K (LinearMap.ker (_root_.Fintype.linearCombination K v)) +
      _root_.Module.finrank K (_root_.Submodule.span K (Set.range v)) =
        _root_.Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker (_root_.Fintype.linearCombination K v)
  rw [_root_.Fintype.range_linearCombination, _root_.Module.finrank_fintype_fun_eq_card,
    add_comm] at h
  exact h

/-- Over a finite field $K$, the product of the kernel cardinality of
`Fintype.linearCombination K v` and the cardinality of `Submodule.span K (Set.range v)` equals
$|K|^{|\iota|}$. -/
theorem natCard_ker_linearCombination_mul_natCard_span [Finite K] (v : ι → V) :
    Nat.card (LinearMap.ker (_root_.Fintype.linearCombination K v)) *
      Nat.card (_root_.Submodule.span K (Set.range v)) = Nat.card K ^ _root_.Fintype.card ι := by
  have : _root_.Module.Finite K (LinearMap.ker (_root_.Fintype.linearCombination K v)) :=
    _root_.Module.Finite.of_finite
  have : _root_.Module.Finite K (_root_.Submodule.span K (Set.range v)) :=
    _root_.Module.Finite.span_of_finite K (Set.finite_range v)
  rw [_root_.Module.natCard_eq_pow_finrank (K := K)
      (V := LinearMap.ker (_root_.Fintype.linearCombination K v)),
    _root_.Module.natCard_eq_pow_finrank (K := K) (V := _root_.Submodule.span K (Set.range v)),
    ← pow_add, finrank_ker_linearCombination_add_finrank_span]

/-- Over a finite field $K$, the kernel of `Fintype.linearCombination K v` has cardinality
$|K|^{|\iota| - \dim_K \mathrm{span}(v)}$. -/
theorem natCard_ker_linearCombination_eq_pow_sub [Finite K] (v : ι → V) :
    Nat.card (LinearMap.ker (_root_.Fintype.linearCombination K v)) =
      Nat.card K ^
        (_root_.Fintype.card ι - _root_.Module.finrank K (_root_.Submodule.span K (Set.range v))) :=
  by
  have : _root_.Module.Finite K (LinearMap.ker (_root_.Fintype.linearCombination K v)) :=
    _root_.Module.Finite.of_finite
  have hdim := finrank_ker_linearCombination_add_finrank_span (K := K) v
  rw [_root_.Module.natCard_eq_pow_finrank (K := K)
      (V := LinearMap.ker (_root_.Fintype.linearCombination K v)),
    Nat.eq_sub_of_add_eq hdim]

/-- If the span of `v : ι → V` has dimension strictly less than `Fintype.card ι`, there exists a
nonzero coefficient tuple `c : ι → K` with `Fintype.linearCombination K v c = 0`. -/
theorem exists_ne_zero_linearCombination_eq_zero_of_finrank_lt (v : ι → V)
    (h : _root_.Module.finrank K (_root_.Submodule.span K (Set.range v)) < _root_.Fintype.card ι) :
    ∃ c : ι → K, c ≠ 0 ∧ _root_.Fintype.linearCombination K v c = 0 := by
  have hdim := finrank_ker_linearCombination_add_finrank_span (K := K) v
  have hpos :
      0 < _root_.Module.finrank K (LinearMap.ker (_root_.Fintype.linearCombination K v)) := by
    omega
  have hne : LinearMap.ker (_root_.Fintype.linearCombination K v) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨c, hc, hc0⟩ := (_root_.Submodule.ne_bot_iff _).mp hne
  exact ⟨c, hc0, LinearMap.mem_ker.mp hc⟩

end LinearCombinationKernel

end Fintype

/-! ### 3. Field-Trace Linearized Polynomial and Subspace Polynomial Image Dimension -/

namespace FiniteField

section TraceLinearizedPoly

/-- The $|B|$-linearized trace polynomial $\sum_{i = 0}^{[F:B] - 1} X^{|B|^i} \in F[X]$, which
evaluates on $F$ to the relative trace $\mathrm{algebraMap}\,B\,F\,(\mathrm{Tr}_{F/B}(x))$. -/
@[expose] noncomputable def traceLinearizedPoly (B F : Type*) [Field B] [Finite B] [Field F]
    [Algebra B F] : F[X] :=
  let _ : Fintype B := Fintype.ofFinite B
  ∑ i ∈ Finset.range (_root_.Module.finrank B F), X ^ (_root_.Fintype.card B ^ i)

/-- Definitional unfolding of `PaperLib.FiniteField.traceLinearizedPoly`. -/
theorem traceLinearizedPoly_def (B F : Type*) [Field B] [Finite B] [Field F] [Algebra B F] :
    traceLinearizedPoly B F =
      ∑ i ∈ Finset.range (_root_.Module.finrank B F), X ^ (Nat.card B ^ i) := by
  let _ : Fintype B := Fintype.ofFinite B
  simp only [traceLinearizedPoly, Nat.card_eq_fintype_card]

/-- `PaperLib.FiniteField.traceLinearizedPoly B F` is the $|B|$-linearized lift of
`Polynomial.tracePoly F`. -/
theorem traceLinearizedPoly_eq_qLinearizedMap_tracePoly (B F : Type*) [Field B] [Finite B]
    [Field F] [Algebra B F] :
    traceLinearizedPoly B F =
      _root_.Polynomial.qLinearizedMap F (Nat.card B)
        (_root_.Polynomial.tracePoly F (_root_.Module.finrank B F)) := by
  rw [traceLinearizedPoly_def, _root_.Polynomial.tracePoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.Polynomial.qLinearizedMap_X_pow]

/-- `PaperLib.FiniteField.traceLinearizedPoly B F` is $|B|$-linearized in $F[X]$. -/
theorem isQLinearized_traceLinearizedPoly (B F : Type*) [Field B] [Finite B] [Field F]
    [Algebra B F] :
    (traceLinearizedPoly B F).IsQLinearized (Nat.card B) := by
  rw [traceLinearizedPoly_eq_qLinearizedMap_tracePoly]
  exact _root_.Polynomial.isQLinearized_qLinearizedMap (Nat.card B) _

section FiniteDimensional

variable (B F : Type*) [Field B] [Finite B] [Field F] [Algebra B F] [FiniteDimensional B F]

/-- Evaluating `PaperLib.FiniteField.traceLinearizedPoly B F` at $x \in F$ recovers
$\mathrm{algebraMap}\,B\,F\,(\mathrm{Tr}_{F/B}(x))$. -/
theorem eval_traceLinearizedPoly_eq_algebraMap_trace (x : F) :
    (traceLinearizedPoly B F).eval x = algebraMap B F (_root_.Algebra.trace B F x) := by
  have : Finite F := _root_.Module.finite_of_finite B
  rw [traceLinearizedPoly_def, eval_finsetSum]
  simp_rw [eval_pow, eval_X]
  exact (_root_.FiniteField.algebraMap_trace_eq_sum_pow B F x).symm

/-- The natural degree of `PaperLib.FiniteField.traceLinearizedPoly B F` is
$|B|^{[F:B] - 1}$. -/
@[simp]
theorem natDegree_traceLinearizedPoly :
    (traceLinearizedPoly B F).natDegree = Nat.card B ^ (_root_.Module.finrank B F - 1) := by
  rw [traceLinearizedPoly_eq_qLinearizedMap_tracePoly,
    _root_.Polynomial.natDegree_qLinearizedMap Finite.one_lt_card
      (_root_.Polynomial.tracePoly_ne_zero F _root_.Module.finrank_pos),
    _root_.Polynomial.natDegree_tracePoly F (_root_.Module.finrank B F)]

/-- `PaperLib.FiniteField.traceLinearizedPoly B F` is monic. -/
theorem monic_traceLinearizedPoly : (traceLinearizedPoly B F).Monic := by
  rw [traceLinearizedPoly_eq_qLinearizedMap_tracePoly,
    _root_.Polynomial.monic_qLinearizedMap_iff Finite.one_lt_card]
  exact _root_.Polynomial.monic_tracePoly F _root_.Module.finrank_pos

/-- The $X^1$-coefficient of `PaperLib.FiniteField.traceLinearizedPoly B F` is $1$. -/
@[simp]
theorem coeff_one_traceLinearizedPoly : (traceLinearizedPoly B F).coeff 1 = 1 := by
  rw [traceLinearizedPoly_eq_qLinearizedMap_tracePoly, ← pow_zero (Nat.card B),
    _root_.Polynomial.coeff_qLinearizedMap_pow Finite.one_lt_card,
    _root_.Polynomial.coeff_tracePoly, ite_eq_left _root_.Module.finrank_pos]

private lemma evalLinearMap_traceLinearizedPoly_eq_comp :
    (isQLinearized_traceLinearizedPoly B F).evalLinearMap =
      (_root_.Algebra.linearMap B F).comp (_root_.Algebra.trace B F) := by
  ext x
  rw [IsQLinearized.evalLinearMap_apply, LinearMap.comp_apply, _root_.Algebra.linearMap_apply,
    eval_traceLinearizedPoly_eq_algebraMap_trace]

/-- The image of the $B$-linear evaluation endomorphism of
`PaperLib.FiniteField.traceLinearizedPoly B F` equals the image of $B$ in $F$. -/
theorem range_evalLinearMap_traceLinearizedPoly :
    LinearMap.range (isQLinearized_traceLinearizedPoly B F).evalLinearMap =
      LinearMap.range (_root_.Algebra.linearMap B F) := by
  have : Finite F := _root_.Module.finite_of_finite B
  rw [evalLinearMap_traceLinearizedPoly_eq_comp, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.mpr (_root_.Algebra.trace_surjective B F)

/-- The image of the $B$-linear evaluation endomorphism of
`PaperLib.FiniteField.traceLinearizedPoly B F` has $B$-dimension $1$. -/
theorem finrank_range_evalLinearMap_traceLinearizedPoly :
    _root_.Module.finrank B
        (LinearMap.range (isQLinearized_traceLinearizedPoly B F).evalLinearMap) = 1 := by
  rw [range_evalLinearMap_traceLinearizedPoly,
    LinearMap.finrank_range_of_inj (FaithfulSMul.algebraMap_injective B F),
    _root_.Module.finrank_self]

/-- The kernel of the $B$-linear evaluation endomorphism of
`PaperLib.FiniteField.traceLinearizedPoly B F` coincides with $\ker(\mathrm{Tr}_{F/B})$. -/
theorem ker_evalLinearMap_traceLinearizedPoly :
    LinearMap.ker (isQLinearized_traceLinearizedPoly B F).evalLinearMap =
      LinearMap.ker (_root_.Algebra.trace B F) := by
  ext x
  simp only [LinearMap.mem_ker, IsQLinearized.evalLinearMap_apply,
    eval_traceLinearizedPoly_eq_algebraMap_trace, map_eq_zero]

/-- The kernel of the $B$-linear evaluation endomorphism of
`PaperLib.FiniteField.traceLinearizedPoly B F` has $B$-dimension $[F : B] - 1$. -/
theorem finrank_ker_evalLinearMap_traceLinearizedPoly :
    _root_.Module.finrank B
        (LinearMap.ker (isQLinearized_traceLinearizedPoly B F).evalLinearMap) =
      _root_.Module.finrank B F - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (isQLinearized_traceLinearizedPoly B F).evalLinearMap
  rw [finrank_range_evalLinearMap_traceLinearizedPoly] at h
  omega

end FiniteDimensional

end TraceLinearizedPoly

end FiniteField

namespace Submodule

section SubspacePolyDerivativeAndImage

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
variable (W : _root_.Submodule F K) [_root_.Module.Finite F W]

/-- The formal derivative of the subspace polynomial $P_W$ is the constant polynomial
$\prod_{w \in W \setminus \{0\}} (-w)$. -/
theorem derivative_subspacePolynomial :
    derivative W.subspacePolynomial = C (∏ᶠ w : {w : W // w ≠ 0}, -(w : K)) := by
  have : Finite W := _root_.Module.finite_of_finite F
  let _ : Fintype W := Fintype.ofFinite W
  rw [_root_.Submodule.subspacePolynomial_def]
  convert AddSubgroup.derivative_additivePolynomial W.toAddSubgroup using 2

/-- The $X^1$-coefficient of the subspace polynomial $P_W$ equals
$\prod_{w \in W \setminus \{0\}} (-w)$. -/
theorem coeff_one_subspacePolynomial :
    W.subspacePolynomial.coeff 1 = ∏ᶠ w : {w : W // w ≠ 0}, -(w : K) := by
  have h0 : (derivative W.subspacePolynomial).coeff 0 = W.subspacePolynomial.coeff 1 := by
    simp [coeff_derivative]
  rw [← h0, derivative_subspacePolynomial, coeff_C_zero]

/-- The $X^1$-coefficient of the subspace polynomial $P_W$ is nonzero. -/
theorem coeff_one_subspacePolynomial_ne_zero :
    W.subspacePolynomial.coeff 1 ≠ 0 := by
  have : Finite W := _root_.Module.finite_of_finite F
  rw [coeff_one_subspacePolynomial]
  exact finprod_ne_zero fun w ↦ neg_ne_zero.mpr (by simpa using w.2)

/-- The kernel of the $F$-linear evaluation endomorphism of $P_W$ equals $W$. -/
theorem ker_evalLinearMap_subspacePolynomial :
    LinearMap.ker (W.isQLinearized_subspacePolynomial).evalLinearMap = W := by
  ext x
  rw [LinearMap.mem_ker, IsQLinearized.evalLinearMap_apply,
    _root_.Submodule.eval_subspacePolynomial_eq_zero_iff]

/-- The kernel of the $F$-linear evaluation endomorphism of $P_W$ has $F$-dimension
$\dim_F W$. -/
theorem finrank_ker_evalLinearMap_subspacePolynomial :
    _root_.Module.finrank F (LinearMap.ker (W.isQLinearized_subspacePolynomial).evalLinearMap) =
      _root_.Module.finrank F W := by
  rw [ker_evalLinearMap_subspacePolynomial]

/-- For a finite-dimensional field extension $K / F$ and an $F$-subspace $W \subseteq K$, the
image of the $F$-linear evaluation endomorphism of $P_W$ has $F$-dimension
$[K : F] - \dim_F W$. -/
theorem finrank_range_evalLinearMap_subspacePolynomial [FiniteDimensional F K] :
    _root_.Module.finrank F (LinearMap.range (W.isQLinearized_subspacePolynomial).evalLinearMap) =
      _root_.Module.finrank F K - _root_.Module.finrank F W := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (W.isQLinearized_subspacePolynomial).evalLinearMap
  rw [finrank_ker_evalLinearMap_subspacePolynomial] at h
  omega

end SubspacePolyDerivativeAndImage

end Submodule

/-! ### 4. Linearized Composition Quotients `(L.comp (C u * Q)) /ₘ Q` -/

namespace Polynomial

section LinearizedCompositionQuotient

variable {F R : Type*} [Field F] [Finite F] [CommRing R]

private lemma eq_C_mul_X_add_X_sq_mul {L : R[X]} (hL0 : L.coeff 0 = 0) :
    ∃ H : R[X], L = C (L.coeff 1) * X + X ^ 2 * H := by
  have hdvd : X ^ 2 ∣ L - C (L.coeff 1) * X := by
    rw [X_pow_dvd_iff]
    intro d hd
    rcases d with _ | _ | d
    · simp [hL0]
    · simp
    · omega
  obtain ⟨H, hH⟩ := hdvd
  exact ⟨H, eq_add_of_sub_eq' hH⟩

private lemma IsQLinearized.comp_C_mul_eq {L : R[X]} (hL : L.IsQLinearized (Nat.card F))
    (Q : R[X]) (u : R) :
    ∃ H : R[X], L.comp (C u * Q) =
      Q * (C (L.coeff 1 * u) + Q * (C (u ^ 2) * H.comp (C u * Q))) := by
  obtain ⟨H, hH⟩ := eq_C_mul_X_add_X_sq_mul (hL.coeff_zero Finite.one_lt_card)
  refine ⟨H, ?_⟩
  conv_lhs => rw [hH]
  simp only [add_comp, mul_comp, C_comp, X_comp, pow_comp, map_mul, map_pow]
  ring

/-- If `Q.eval x = 0` and $L$ is $|F|$-linearized, then `(L.comp (C u * Q)).eval x = 0`. -/
theorem IsQLinearized.comp_C_mul_eval_zero {L : R[X]} (hL : L.IsQLinearized (Nat.card F))
    (Q : R[X]) (u x : R) (hx : Q.eval x = 0) :
    (L.comp (C u * Q)).eval x = 0 := by
  rw [eval_comp, eval_mul, eval_C, hx, mul_zero]
  exact hL.eval_zero Finite.one_lt_card

/-- If $L$ is $|F|$-linearized, then $Q \mid L \circ (u Q)$ for every $Q \in R[X]$ and $u \in R$. -/
theorem IsQLinearized.dvd_comp_C_mul {L : R[X]} (hL : L.IsQLinearized (Nat.card F))
    (Q : R[X]) (u : R) :
    Q ∣ L.comp (C u * Q) := by
  obtain ⟨H, hcomp⟩ := IsQLinearized.comp_C_mul_eq hL Q u
  exact ⟨C (L.coeff 1 * u) + Q * (C (u ^ 2) * H.comp (C u * Q)), hcomp⟩

/-- If $L$ is $|F|$-linearized and $Q$ is monic, then `(L.comp (C u * Q)) %ₘ Q = 0`. -/
theorem IsQLinearized.modByMonic_comp_C_mul {L Q : R[X]} (hL : L.IsQLinearized (Nat.card F))
    (hQ : Q.Monic) (u : R) :
    (L.comp (C u * Q)) %ₘ Q = 0 :=
  (modByMonic_eq_zero_iff_dvd hQ).mpr (IsQLinearized.dvd_comp_C_mul hL Q u)

/-- Exact quotient identity: if $L$ is $|F|$-linearized and $Q$ is monic, then
$Q \cdot ((L \circ (u Q)) /ₘ Q) = L \circ (u Q)$. -/
theorem IsQLinearized.divByMonic_comp_C_mul {L Q : R[X]} (hL : L.IsQLinearized (Nat.card F))
    (hQ : Q.Monic) (u : R) :
    Q * ((L.comp (C u * Q)) /ₘ Q) = L.comp (C u * Q) := by
  have h := modByMonic_add_div (L.comp (C u * Q)) Q
  rwa [IsQLinearized.modByMonic_comp_C_mul hL hQ u, zero_add] at h

/-- Root-evaluation identity for linearized composition quotients: if $L$ is $|F|$-linearized,
$Q$ is monic, and $Q(a) = 0$, then $((L \circ (u Q)) /ₘ Q)(a) = \mathrm{coeff}_1(L) \cdot u$. -/
theorem IsQLinearized.eval_divByMonic_comp_C_mul_of_eval_eq_zero {L Q : R[X]}
    (hL : L.IsQLinearized (Nat.card F)) (hQ : Q.Monic) (u a : R) (ha : Q.eval a = 0) :
    ((L.comp (C u * Q)) /ₘ Q).eval a = L.coeff 1 * u := by
  obtain ⟨H, hcomp⟩ := IsQLinearized.comp_C_mul_eq hL Q u
  rw [hcomp, mul_divByMonic_cancel_left _ hQ, _root_.Polynomial.eval_add, eval_C, eval_mul, ha,
    zero_mul, add_zero]

/-- Specialization of `PaperLib.Polynomial.IsQLinearized.dvd_comp_C_mul` to $u = 1$:
$Q \mid L \circ Q$. -/
theorem IsQLinearized.dvd_comp {L : R[X]} (hL : L.IsQLinearized (Nat.card F)) (Q : R[X]) :
    Q ∣ L.comp Q := by
  simpa using IsQLinearized.dvd_comp_C_mul hL Q 1

/-- Specialization of `PaperLib.Polynomial.IsQLinearized.modByMonic_comp_C_mul` to $u = 1$:
`(L.comp Q) %ₘ Q = 0`. -/
theorem IsQLinearized.modByMonic_comp {L Q : R[X]} (hL : L.IsQLinearized (Nat.card F))
    (hQ : Q.Monic) :
    (L.comp Q) %ₘ Q = 0 := by
  simpa using IsQLinearized.modByMonic_comp_C_mul hL hQ 1

/-- Specialization of `PaperLib.Polynomial.IsQLinearized.divByMonic_comp_C_mul` to $u = 1$:
$Q \cdot ((L \circ Q) /ₘ Q) = L \circ Q$. -/
theorem IsQLinearized.divByMonic_comp {L Q : R[X]} (hL : L.IsQLinearized (Nat.card F))
    (hQ : Q.Monic) :
    Q * ((L.comp Q) /ₘ Q) = L.comp Q := by
  simpa using IsQLinearized.divByMonic_comp_C_mul hL hQ 1

/-- Specialization of `PaperLib.Polynomial.IsQLinearized.eval_divByMonic_comp_C_mul_of_eval_eq_zero`
to $u = 1$: at any root $a$ of $Q$, $((L \circ Q) /ₘ Q)(a) = \mathrm{coeff}_1(L)$. -/
theorem IsQLinearized.eval_divByMonic_comp_of_eval_eq_zero {L Q : R[X]}
    (hL : L.IsQLinearized (Nat.card F)) (hQ : Q.Monic) (a : R) (ha : Q.eval a = 0) :
    ((L.comp Q) /ₘ Q).eval a = L.coeff 1 := by
  simpa using IsQLinearized.eval_divByMonic_comp_C_mul_of_eval_eq_zero hL hQ 1 a ha

end LinearizedCompositionQuotient

end Polynomial

namespace Submodule

section SubspaceCompQuotient

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]

/-- For an $|F|$-linearized polynomial $L \in K[X]$, a finite-dimensional $F$-subspace
$W \subseteq K$, and $a \in W$, evaluating $(L \circ (u P_W)) /ₘ P_W$ at $a$ gives
$\mathrm{coeff}_1(L) \cdot u$. -/
theorem eval_divByMonic_comp_C_mul_subspacePolynomial {L : K[X]}
    (hL : L.IsQLinearized (Nat.card F)) (W : _root_.Submodule F K) [_root_.Module.Finite F W]
    (u : K) {a : K} (ha : a ∈ W) :
    ((L.comp (C u * W.subspacePolynomial)) /ₘ W.subspacePolynomial).eval a = L.coeff 1 * u :=
  Polynomial.IsQLinearized.eval_divByMonic_comp_C_mul_of_eval_eq_zero hL
    W.monic_subspacePolynomial u a (W.eval_subspacePolynomial_eq_zero_iff.mpr ha)

/-- When $\mathrm{coeff}_1(L) \neq 0$ and $u \neq 0$, the linearized composition quotient
$(L \circ (u P_W)) /ₘ P_W$ vanishes at no element $a \in W$. -/
theorem eval_divByMonic_comp_C_mul_subspacePolynomial_ne_zero {L : K[X]}
    (hL : L.IsQLinearized (Nat.card F)) (hL1 : L.coeff 1 ≠ 0) (W : _root_.Submodule F K)
    [_root_.Module.Finite F W] {u : K} (hu : u ≠ 0) {a : K} (ha : a ∈ W) :
    ((L.comp (C u * W.subspacePolynomial)) /ₘ W.subspacePolynomial).eval a ≠ 0 := by
  rw [eval_divByMonic_comp_C_mul_subspacePolynomial hL W u ha]
  exact mul_ne_zero hL1 hu

end SubspaceCompQuotient

end Submodule

namespace FiniteField

section TraceCompQuotient

variable {B F : Type*} [Field B] [Finite B] [Field F] [Algebra B F] [FiniteDimensional B F]

/-- Composing `PaperLib.FiniteField.traceLinearizedPoly B F` with $u P_W$ and dividing by $P_W$
evaluates to $u$ at every $a \in W$. -/
theorem eval_divByMonic_traceLinearizedPoly_comp_C_mul_subspacePolynomial
    (W : _root_.Submodule B F) [_root_.Module.Finite B W] (u : F) {a : F} (ha : a ∈ W) :
    (((traceLinearizedPoly B F).comp (C u * W.subspacePolynomial)) /ₘ
      W.subspacePolynomial).eval a = u := by
  rw [Submodule.eval_divByMonic_comp_C_mul_subspacePolynomial
    (isQLinearized_traceLinearizedPoly B F) W u ha, coeff_one_traceLinearizedPoly, one_mul]

/-- Composing `PaperLib.FiniteField.traceLinearizedPoly B F` with $P_W$ and dividing by $P_W$
evaluates to $1$ at every $a \in W$. -/
theorem eval_divByMonic_traceLinearizedPoly_comp_subspacePolynomial
    (W : _root_.Submodule B F) [_root_.Module.Finite B W] {a : F} (ha : a ∈ W) :
    (((traceLinearizedPoly B F).comp W.subspacePolynomial) /ₘ W.subspacePolynomial).eval a = 1 := by
  simpa using eval_divByMonic_traceLinearizedPoly_comp_C_mul_subspacePolynomial W 1 ha

end TraceCompQuotient

end FiniteField

/-! ### 5. Concrete Non-Vacuity and Separation Examples -/

section Examples

example :
    ∃ g : GaloisField 2 2 →ₗ[ZMod 2] (Fin 1 → ZMod 2),
      Algebra.traceTupleRepr g 0 ≠ 0 ∧
      Algebra.traceTupleRepr (0 : GaloisField 2 2 →ₗ[ZMod 2] (Fin 1 → ZMod 2)) 0 = 0 := by
  let g : GaloisField 2 2 →ₗ[ZMod 2] (Fin 1 → ZMod 2) :=
    { toFun := fun x _ ↦ _root_.Algebra.trace (ZMod 2) (GaloisField 2 2) x
      map_add' := fun x y ↦ by ext _; simp
      map_smul' := fun c x ↦ by ext _; simp }
  refine ⟨g, ?_, by simp [Algebra.traceTupleRepr_def]⟩
  intro h0
  obtain ⟨x₀, hx₀⟩ := _root_.Algebra.trace_surjective (ZMod 2) (GaloisField 2 2) (1 : ZMod 2)
  have htr := Algebra.trace_traceTupleRepr_mul g 0 x₀
  rw [h0, zero_mul, map_zero] at htr
  have hg : g x₀ 0 = 1 := hx₀
  exact one_ne_zero (hg.symm.trans htr.symm)

example :
    let v : Fin 2 → GaloisField 2 2 := fun _ ↦ 1
    Nat.card (LinearMap.ker (_root_.Fintype.linearCombination (ZMod 2) v)) = 2 ∧
      ∃ c : Fin 2 → ZMod 2, c ≠ 0 ∧ _root_.Fintype.linearCombination (ZMod 2) v c = 0 := by
  intro v
  have hrange : Set.range v = {(1 : GaloisField 2 2)} := by
    ext x
    simp [v]
  have hfinrank :
      _root_.Module.finrank (ZMod 2) (_root_.Submodule.span (ZMod 2) (Set.range v)) = 1 := by
    rw [hrange, finrank_span_singleton (one_ne_zero : (1 : GaloisField 2 2) ≠ 0)]
  refine ⟨?_, Fintype.exists_ne_zero_linearCombination_eq_zero_of_finrank_lt v ?_⟩
  · rw [Fintype.natCard_ker_linearCombination_eq_pow_sub v, hfinrank, Nat.card_zmod,
      _root_.Fintype.card_fin]
    norm_num
  · rw [hfinrank, _root_.Fintype.card_fin]
    decide

example :
    FiniteField.traceLinearizedPoly (ZMod 2) (GaloisField 2 2) = X ^ 2 + X := by
  rw [FiniteField.traceLinearizedPoly_def, GaloisField.finrank 2 two_ne_zero, Nat.card_zmod,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

example :
    (((FiniteField.traceLinearizedPoly (ZMod 2) (GaloisField 2 2)).comp X) /ₘ X).eval 0 = 1 ∧
      (((FiniteField.traceLinearizedPoly (ZMod 2) (GaloisField 2 2)).comp X) /ₘ X).eval 0 ≠ 0 := by
  have hev : (((FiniteField.traceLinearizedPoly (ZMod 2) (GaloisField 2 2)).comp X) /ₘ X).eval 0 =
      1 := by
    rw [Polynomial.IsQLinearized.eval_divByMonic_comp_of_eval_eq_zero
        (FiniteField.isQLinearized_traceLinearizedPoly (ZMod 2) (GaloisField 2 2)) monic_X 0
        eval_X,
      FiniteField.coeff_one_traceLinearizedPoly]
  exact ⟨hev, hev ▸ one_ne_zero⟩

example :
    (((X ^ 2 : (GaloisField 2 2)[X]).comp X) /ₘ X).eval 0 = 0 := by
  have hL : (X ^ 2 : (GaloisField 2 2)[X]).IsQLinearized (Nat.card (ZMod 2)) := by
    rw [Nat.card_zmod]
    simpa using _root_.Polynomial.IsQLinearized.X_pow (R := GaloisField 2 2) 2 1
  rw [Polynomial.IsQLinearized.eval_divByMonic_comp_of_eval_eq_zero hL monic_X 0 eval_X]
  simp

end Examples

end PaperLib

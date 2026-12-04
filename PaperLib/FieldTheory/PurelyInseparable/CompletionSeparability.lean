/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import PaperLib.FieldTheory.PurelyInseparable.ImperfectionDegree

import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.FieldTheory.Separable.GeometricallyReduced
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Imperfection Degree under Separable Extensions, Completion Separability, and Rigid-Point Descent

This module develops three foundational interactions between Frobenius subfields, intrinsic
imperfection degree, separable algebraic extensions, and Galois descent. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Invariance of imperfection and Ershov degrees under separable algebraic extensions**:
   for any separable algebraic extension $S / K$ of exponential characteristic $p$, $S$ is generated
   over $S^p$ by $K$ (`Field.sup_frobeniusSubfield_eq_top_of_isSeparable`), while $K^p$-linear
   independence lifts to $S^p$-linear independence across geometrically reduced extensions
   (`Field.linearIndependent_frobeniusSubfield_map_of_isGeometricallyReduced`), yielding
   $[S : S^p] = [K : K^p]$ (`Field.imperfectionDegree_le_of_isSeparable`,
   `Field.imperfectionDegree_eq_of_isSeparable`, `Field.HasImperfectionDegreeAtMost.of_isSeparable`)
   and $e(S) = e(K)$ (`Field.ershovDegree_eq_of_isSeparable`).
2. **Automatic separability over imperfection-degree-$p$ fields omitting a $p$-th root**:
   if $[S : S^p] \le p$ in prime characteristic $p$ and $\beta \in M \setminus S$ satisfies
   $\beta^p \in S$, every element of $S$ has a $p$-th root in $S(\beta)$
   (`Field.exists_pow_eq_of_hasImperfectionDegreeAtMost_one`). Propagating $[K : K^p] \le p$ to
   `separableClosure K L` shows that if some $\varpi \in K$ has no $p$-th root in $M$, every
   algebraic extension $L / K$ in a tower $K \to L \to M$ is separable
   (`Algebra.isSeparable_of_hasImperfectionDegreeAtMost_one_of_not_exists_pow_eq`).
3. **Local-to-global Galois descent for geometrically unique points and Laurent series witnesses**:
   in reduced rings of exponential characteristic $p$, $x^{p^n} = 1 \implies x = 1$
   (`Field.eq_one_of_pow_prime_pow_eq_one`). Along separable algebraic $L / K \le \Omega$ with
   $\Omega$ algebraically closed, any $\varphi : A \to_K L$ with
   $\mathrm{Subsingleton}\;(A \to_K \Omega)$ descends uniquely to $A \to_K K$
   (`AlgHom.descentOfSubsingletonAlgClosure`,
   `AlgHom.nonempty_of_subsingleton_algClosure_of_isSeparable`), giving local-to-global descent
   (`AlgHom.nonempty_of_completion_hom_of_subsingleton_algClosure`) and concrete witnesses on
   $\mathbb{F}_p(X) \hookrightarrow \mathbb{F}_p(\!(X)\!)$.

## Main definitions

* `AlgHom.descentOfSubsingletonAlgClosure`: explicit descent of a $K$-algebra homomorphism
  $A \to_K L$ to $A \to_K K$ along a separable algebraic extension $L / K \le \Omega$ when
  $\mathrm{Subsingleton}\;(A \to_K \Omega)$.
* `AlgHom.descentOfCompletionHom`: explicit local-to-global descent of a $K$-algebra homomorphism
  $A \to_K M$ to $A \to_K K$ for an integral commutative $K$-algebra $A$ when $[K : K^p] \le p$,
  some $\varpi \in K$ has no $p$-th root in $M$, and
  $\mathrm{Subsingleton}\;(A \to_K \overline{M})$.
* `LaurentSeries.artinSchreierSeries`: the formal power series
  $\sum_{k=0}^\infty X^{p^k} \in \mathbb{F}_p\llbracket X \rrbracket$ satisfying
  $\sigma^p - \sigma + X = 0$.

## Main results

* `Field.frobeniusAdjoin_range_algebraMap_eq_top_of_isSeparable`,
  `Field.sup_frobeniusSubfield_eq_top_of_isSeparable`,
  `Field.span_frobeniusSubfield_range_algebraMap_eq_top_of_isSeparable`,
  `Field.linearIndependent_frobeniusSubfield_map_of_isGeometricallyReduced`,
  `Field.imperfectionDegree_le_of_isGeometricallyReduced`,
  `Field.rank_frobeniusSubfield_le_of_isSeparable`, `Field.imperfectionDegree_le_of_isSeparable`,
  `Field.imperfectionDegree_eq_of_isSeparable`, `Field.HasImperfectionDegreeAtMost.of_isSeparable`,
  `Field.hasImperfectionDegreeAtMost_iff_of_isSeparable`, `Field.ershovDegree_eq_of_isSeparable`:
  Frobenius generation and invariance of imperfection and Ershov degrees under separable algebraic
  extensions.
* `Field.exists_pow_eq_of_hasImperfectionDegreeAtMost_one`,
  `Algebra.isSeparable_of_hasImperfectionDegreeAtMost_one_of_forall_pow_ne`,
  `Algebra.isSeparable_of_hasImperfectionDegreeAtMost_one_of_not_exists_pow_eq`,
  `Algebra.isSeparable_of_finiteDimensional_of_not_exists_pow_eq`,
  `IntermediateField.isSeparable_of_finiteDimensional_of_not_exists_pow_eq`: radical exhaustion and
  automatic separability when $[K : K^p] \le p$ and some $\varpi \in K$ omits a $p$-th root.
* `Field.eq_one_of_pow_prime_pow_eq_one`, `Field.pow_expChar_pow_eq_one_iff`,
  `AlgHom.subsingleton_adjoinRoot_X_pow_prime_pow_sub_one`,
  `AlgHom.mem_range_algebraMap_of_subsingleton_algClosure_of_isSeparable`,
  `AlgHom.existsUnique_comp_eq_of_subsingleton_algClosure_of_isSeparable`,
  `AlgHom.nonempty_of_subsingleton_algClosure_of_isSeparable`,
  `AlgHom.mem_range_algebraMap_of_completion_hom_of_subsingleton_algClosure`,
  `AlgHom.nonempty_of_completion_hom_of_subsingleton_algClosure`: infinitesimal roots of unity and
  local-to-global Galois descent for geometrically unique points.
* `LaurentSeries.pow_ne_X_of_one_lt`, `LaurentSeries.pow_prime_ne_X`,
  `LaurentSeries.algebraMap_ratFunc_X`, `LaurentSeries.pow_ne_algebraMap_ratFunc_X_of_one_lt`,
  `LaurentSeries.pow_prime_ne_algebraMap_ratFunc_X`,
  `LaurentSeries.isSeparable_of_isAlgebraic_ratFunc_zmod`,
  `LaurentSeries.artinSchreierSeries_pow_sub_self_add_X`,
  `LaurentSeries.exists_nontrivial_finiteDimensional_isSeparable_ratFunc_zmod`,
  `Field.exists_finiteDimensional_not_isSeparable_ratFunc_zmod_algClosure`,
  `Field.rigid_point_descent_ratFunc_zmod_witness`,
  `Field.not_nonempty_algHom_adjoinRoot_pth_root_X_ratFunc_zmod_witness`: formal Laurent series
  non-$p$-th-root lemmas and concrete non-vacuity and sharpness witnesses over $\mathbb{F}_p(X)$.

## References

* [S. Mac Lane, *Modular fields. I. Separating transcendence bases*][maclane_1939_modular_fields_i]
  (1939), Duke Mathematical Journal, doi:10.1215/s0012-7094-39-00532-6.
* [N. Bourbaki, *Algebra. II. Chapters 4--7*][bourbaki1981] (1990), Elements of Mathematics,
  Springer-Verlag, Berlin, Ch. V, ISBN 3-540-19375-8, MR1080964.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Ch. 9, §26, doi:10.1017/cbo9781139171762, ISBN 9781139171762.

## Tags

purely inseparable, imperfection degree, Ershov degree, separable extension, Galois descent,
Laurent series
-/

public section

universe u v

open scoped IntermediateField
open Polynomial
open PaperLib.Field

/-! ### Imperfection degree invariance under separable algebraic extensions -/

section SeparableInvariance

namespace Field

/-- If $S / K$ is a separable algebraic field extension of exponential characteristic $p$, then $S$
is generated as an intermediate field over its Frobenius subfield $S^p$ by the image of $K$. -/
theorem frobeniusAdjoin_range_algebraMap_eq_top_of_isSeparable (K S : Type*) [Field K] [Field S]
    [Algebra K S] [Algebra.IsSeparable K S] (p : ℕ) [ExpChar S p] :
    frobeniusAdjoin S p (Set.range (algebraMap K S)) = ⊤ := by
  let E : IntermediateField K S := IntermediateField.adjoin K (frobeniusSubfield S p : Set S)
  have : Algebra.IsSeparable E S := Algebra.isSeparable_tower_top_of_isSeparable K E S
  have : ExpChar E p := IntermediateField.expChar' E p
  have : IsPurelyInseparable E S := (isPurelyInseparable_iff_pow_mem E p).mpr fun x ↦
    ⟨1, ⟨x ^ p, IntermediateField.subset_adjoin K (frobeniusSubfield S p : Set S)
      (pow_mem_frobeniusSubfield x)⟩, by rw [pow_one]; rfl⟩
  let F : IntermediateField K S :=
    (frobeniusAdjoin S p (Set.range (algebraMap K S))).toSubfield.toIntermediateField fun c ↦
      IntermediateField.subset_adjoin (frobeniusSubfield S p) (Set.range (algebraMap K S)) ⟨c, rfl⟩
  have hEF : E ≤ F := IntermediateField.adjoin_le_iff.mpr fun y hy ↦
    (frobeniusAdjoin S p (Set.range (algebraMap K S))).algebraMap_mem ⟨y, hy⟩
  rw [eq_top_iff]
  rintro z -
  obtain ⟨w, rfl⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable E S z
  exact hEF w.2

/-- If $S / K$ is a separable algebraic field extension of exponential characteristic $p$, then $S$
is generated as an $S^p$-subalgebra by the image of $K$. -/
theorem sup_frobeniusSubfield_eq_top_of_isSeparable (K S : Type*) [Field K] [Field S]
    [Algebra K S] [Algebra.IsSeparable K S] (p : ℕ) [ExpChar S p] :
    Algebra.adjoin (frobeniusSubfield S p) (Set.range (algebraMap K S)) = ⊤ := by
  rw [← frobeniusAdjoin_toSubalgebra, frobeniusAdjoin_range_algebraMap_eq_top_of_isSeparable K S p,
    IntermediateField.top_toSubalgebra]

/-- If $S / K$ is a separable algebraic field extension of exponential characteristic $p$, then the
$S^p$-linear span of the image of $K$ equals $S$. -/
theorem span_frobeniusSubfield_range_algebraMap_eq_top_of_isSeparable (K S : Type*) [Field K]
    [Field S] [Algebra K S] [Algebra.IsSeparable K S] (p : ℕ) [ExpChar S p] :
    Submodule.span (frobeniusSubfield S p) (Set.range (algebraMap K S)) = ⊤ := by
  have htop := congrArg Subalgebra.toSubmodule (sup_frobeniusSubfield_eq_top_of_isSeparable K S p)
  rw [Algebra.adjoin_eq_span, Algebra.top_toSubmodule] at htop
  have hcl : (Submonoid.closure (Set.range (algebraMap K S)) : Set S) =
      Set.range (algebraMap K S) := by
    change (Submonoid.closure ((algebraMap K S).range.toSubmonoid : Set S) : Set S) = _
    rw [Submonoid.closure_eq]; rfl
  rwa [hcl] at htop

/-- Across any geometrically reduced field extension $S / K$ of exponential characteristic $p$, any
$K^p$-linearly independent family in $K$ maps under `algebraMap K S` to an $S^p$-linearly
independent family in $S$. -/
theorem linearIndependent_frobeniusSubfield_map_of_isGeometricallyReduced {K S ι : Type*}
    [Field K] [Field S] [Algebra K S] [Algebra.IsGeometricallyReduced K S] (p : ℕ)
    [ExpChar K p] [ExpChar S p] {b : ι → K}
    (hb : LinearIndependent (frobeniusSubfield K p) b) :
    LinearIndependent (frobeniusSubfield S p) (fun i : ι ↦ algebraMap K S (b i)) := by
  classical
  have hp_ne : p ≠ 0 := expChar_ne_zero K p
  rw [linearIndependent_iff]
  intro l hl
  -- Step 1: Lift a $K$-basis of $S$ to $K$-linearly independent $p$-th powers.
  let ψ : frobeniusSubfield S p ≃+* S := (frobenius S p).rangeRestrictFieldEquiv.symm
  have hψ_pow (r : frobeniusSubfield S p) : (ψ r) ^ p = (r : S) :=
    congrArg Subtype.val ((frobenius S p).rangeRestrictFieldEquiv.apply_symm_apply r)
  let e := Module.Basis.ofVectorSpace K S
  have he_pow : LinearIndependent K (fun a ↦ (e a) ^ p) :=
    (TauCeti.linearIndepOn_pow_of_isGeometricallyReduced p
      e.linearIndependent.linearIndepOn_id).comp
      (fun a ↦ (⟨e a, Set.mem_range_self a⟩ : Set.range e))
      (fun a₁ a₂ ha ↦ e.injective (congrArg Subtype.val ha))
  -- Step 2: Expand each $S^p$-coefficient over the $K$-basis and exchange the finite sums.
  let A : Finset (Module.Basis.ofVectorSpaceIndex K S) :=
    l.support.biUnion fun i ↦ (e.repr (ψ (l i))).support
  have hli_expand (i : ι) (hi : i ∈ l.support) :
      (l i : S) = ∑ a ∈ A, algebraMap K S ((e.repr (ψ (l i)) a) ^ p) * (e a) ^ p := by
    rw [← hψ_pow (l i)]
    have hrepr : ψ (l i) = ∑ a ∈ A, e.repr (ψ (l i)) a • e a := by
      conv_lhs => rw [← e.linearCombination_repr (ψ (l i))]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_subset
        (Finset.subset_biUnion_of_mem (fun j ↦ (e.repr (ψ (l j))).support) hi) fun a _ ha ↦ by
          rw [Finsupp.notMem_support_iff.mp ha, zero_smul]
    conv_lhs => rw [hrepr]
    rw [← frobenius_def, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [frobenius_def, Algebra.smul_def, mul_pow, map_pow]
  have hsum : ∑ a ∈ A, (∑ i ∈ l.support, (e.repr (ψ (l i)) a) ^ p * b i) • (e a) ^ p = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
    rw [← hl]
    trans ∑ i ∈ l.support, ∑ a ∈ A, ((e.repr (ψ (l i)) a) ^ p * b i) • (e a) ^ p
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_smul
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      change ∑ a ∈ A, ((e.repr (ψ (l i)) a) ^ p * b i) • (e a) ^ p =
        (l i : S) * algebraMap K S (b i)
      rw [hli_expand i hi, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Algebra.smul_def, map_mul]; ring
  -- Step 3: Deduce all coefficients vanish from $K$- and $K^p$-linear independence.
  have ha_zero (a : Module.Basis.ofVectorSpaceIndex K S) (ha : a ∈ A) :
      ∑ i ∈ l.support, (e.repr (ψ (l i)) a) ^ p * b i = 0 :=
    linearIndependent_iff'.mp he_pow A
      (fun x ↦ ∑ i ∈ l.support, (e.repr (ψ (l i)) x) ^ p * b i) hsum a ha
  refine Finsupp.ext fun i ↦ ?_
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hi : i ∈ l.support
  · refine ψ.injective ?_
    rw [map_zero]; refine e.repr.injective ?_
    rw [map_zero]; refine Finsupp.ext fun a ↦ ?_
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_cases ha : a ∈ (e.repr (ψ (l i))).support
    · have hbi := linearIndependent_iff'.mp hb l.support
        (fun j ↦ ⟨(e.repr (ψ (l j)) a) ^ p, pow_mem_frobeniusSubfield _⟩)
        (ha_zero a (Finset.mem_biUnion.mpr ⟨i, hi, ha⟩)) i hi
      exact (pow_eq_zero_iff hp_ne).mp (congrArg Subtype.val hbi)
    · exact Finsupp.notMem_support_iff.mp ha
  · exact Finsupp.notMem_support_iff.mp hi

/-- Across any geometrically reduced field extension $S / K$ of exponential characteristic $p$,
$[K : K^p] \le [S : S^p]$ in $\mathbb{N}_\infty$. -/
theorem imperfectionDegree_le_of_isGeometricallyReduced (K S : Type*) [Field K] [Field S]
    [Algebra K S] [Algebra.IsGeometricallyReduced K S] (p : ℕ) [ExpChar K p] [ExpChar S p] :
    imperfectionDegree K p ≤ imperfectionDegree S p := by
  let b := Module.Basis.ofVectorSpace (frobeniusSubfield K p) K
  have hcard := (linearIndependent_frobeniusSubfield_map_of_isGeometricallyReduced (S := S) p
    b.linearIndependent).cardinal_lift_le_rank
  rw [b.mk_eq_rank''] at hcard
  have henat := OrderHomClass.mono Cardinal.toENat hcard
  rwa [Cardinal.toENat_lift, Cardinal.toENat_lift, ← imperfectionDegree_def,
    ← imperfectionDegree_def] at henat

/-- For any separable algebraic field extension $S / K$ of exponential characteristic $p$, the
cardinal vector-space rank of $S$ over $S^p$ is at most that of $K$ over $K^p$ up to universe
lifting. -/
theorem rank_frobeniusSubfield_le_of_isSeparable (K : Type u) (S : Type v) [Field K] [Field S]
    [Algebra K S] [Algebra.IsSeparable K S] (p : ℕ) [ExpChar K p] [ExpChar S p] :
    Cardinal.lift.{u} (Module.rank (frobeniusSubfield S p) S) ≤
      Cardinal.lift.{v} (Module.rank (frobeniusSubfield K p) K) := by
  let b := Module.Basis.ofVectorSpace (frobeniusSubfield K p) K
  let v : Module.Basis.ofVectorSpaceIndex (frobeniusSubfield K p) K → S :=
    fun i ↦ algebraMap K S (b i)
  have hspan_top : Submodule.span (frobeniusSubfield S p) (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← span_frobeniusSubfield_range_algebraMap_eq_top_of_isSeparable K S p,
      Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, ← b.linearCombination_repr x, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨c, hc⟩ := mem_frobeniusSubfield_iff.mp (b.repr x i).2
    have hterm : algebraMap K S ((b.repr x i) • b i) =
        (⟨(algebraMap K S c) ^ p, pow_mem_frobeniusSubfield _⟩ : frobeniusSubfield S p) • v i := by
      rw [Subsemiring.smul_def, smul_eq_mul, ← hc, map_mul, map_pow]; rfl
    rw [hterm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hrank : Module.rank (frobeniusSubfield S p) S ≤ Cardinal.mk (Set.range v) := by
    rw [← rank_top (frobeniusSubfield S p) S, ← hspan_top]; exact rank_span_le (Set.range v)
  exact (Cardinal.lift_le.mpr hrank).trans
    (Cardinal.mk_range_le_lift.trans_eq (by rw [b.mk_eq_rank'']))

/-- For any separable algebraic field extension $S / K$ of exponential characteristic $p$,
$[S : S^p] \le [K : K^p]$ in $\mathbb{N}_\infty$. -/
theorem imperfectionDegree_le_of_isSeparable (K S : Type*) [Field K] [Field S]
    [Algebra K S] [Algebra.IsSeparable K S] (p : ℕ) [ExpChar K p] [ExpChar S p] :
    imperfectionDegree S p ≤ imperfectionDegree K p := by
  have henat := OrderHomClass.mono Cardinal.toENat (rank_frobeniusSubfield_le_of_isSeparable K S p)
  rwa [Cardinal.toENat_lift, Cardinal.toENat_lift, ← imperfectionDegree_def,
    ← imperfectionDegree_def] at henat

/-- For any separable algebraic field extension $S / K$ of exponential characteristic $p$, the
intrinsic imperfection degree is preserved: $[S : S^p] = [K : K^p]$ in $\mathbb{N}_\infty$. -/
theorem imperfectionDegree_eq_of_isSeparable (K S : Type*) [Field K] [Field S]
    [Algebra K S] [Algebra.IsSeparable K S] (p : ℕ) [ExpChar K p] [ExpChar S p] :
    imperfectionDegree S p = imperfectionDegree K p := by
  have : Algebra.IsGeometricallyReduced K S :=
    (Algebra.isGeometricallyReduced_field_iff K S).mpr inferInstance
  exact le_antisymm (imperfectionDegree_le_of_isSeparable K S p)
    (imperfectionDegree_le_of_isGeometricallyReduced K S p)

/-- If $K$ has imperfection degree at most $p^q$ and $S / K$ is a separable algebraic field
extension of exponential characteristic $p$, then $S$ has imperfection degree at most $p^q$. -/
theorem HasImperfectionDegreeAtMost.of_isSeparable {K S : Type*} [Field K] [Field S]
    [Algebra K S] [Algebra.IsSeparable K S] {p q : ℕ} [ExpChar K p] [ExpChar S p]
    (h : HasImperfectionDegreeAtMost K p q) : HasImperfectionDegreeAtMost S p q := by
  rw [hasImperfectionDegreeAtMost_iff] at h ⊢
  exact (imperfectionDegree_le_of_isSeparable K S p).trans h

/-- Across any separable algebraic field extension $S / K$ of exponential characteristic $p$,
$S$ has imperfection degree at most $p^q$ if and only if $K$ does. -/
theorem hasImperfectionDegreeAtMost_iff_of_isSeparable (K S : Type*) [Field K] [Field S]
    [Algebra K S] [Algebra.IsSeparable K S] (p : ℕ) [ExpChar K p] [ExpChar S p] (q : ℕ) :
    HasImperfectionDegreeAtMost S p q ↔ HasImperfectionDegreeAtMost K p q := by
  rw [hasImperfectionDegreeAtMost_iff, hasImperfectionDegreeAtMost_iff,
    imperfectionDegree_eq_of_isSeparable K S p]

/-- For any separable algebraic field extension $S / K$ of exponential characteristic $p$, the
Ershov degree is preserved: $e(S) = e(K)$ in $\mathbb{N}_\infty$. -/
theorem ershovDegree_eq_of_isSeparable (K S : Type*) [Field K] [Field S]
    [Algebra K S] [Algebra.IsSeparable K S] (p : ℕ) [ExpChar K p] [ExpChar S p] :
    ershovDegree S p = ershovDegree K p := by
  rcases ‹ExpChar K p› with _ | ⟨hp⟩
  · rw [ershovDegree_one, ershovDegree_one]
  · have : Fact p.Prime := ⟨hp⟩
    have himp := imperfectionDegree_eq_of_isSeparable K S p
    cases hK : ershovDegree K p with
    | top =>
      exact (imperfectionDegree_eq_top_iff_ershovDegree_eq_top p).mp
        (himp.trans ((imperfectionDegree_eq_top_iff_ershovDegree_eq_top p).mpr hK))
    | coe e =>
      exact (imperfectionDegree_eq_pow_iff_ershovDegree_eq_coe p e).mp
        (himp.trans ((imperfectionDegree_eq_pow_iff_ershovDegree_eq_coe p e).mpr hK))

end Field
end SeparableInvariance

/-! ### Automatic separability over imperfection-degree-`p` fields omitting a `p`-th root -/

section CompletionSeparability
namespace Field

/-- Let $S$ be a field of prime characteristic $p$ satisfying $[S : S^p] \le p$, and let $M / S$
be a field extension. If $\beta \in M$ lies outside the image of $S$ while $\beta^p$ lies in the
image of $S$, then every element $a \in S$ admits a $p$-th root inside the simple intermediate
extension $S(\beta) \le M$. -/
theorem exists_pow_eq_of_hasImperfectionDegreeAtMost_one {S M : Type*} [Field S] [Field M]
    [Algebra S M] {p : ℕ} [Fact p.Prime] [CharP S p] (himp : HasImperfectionDegreeAtMost S p 1)
    {β : M} (hβ_notMem : β ∉ Set.range (algebraMap S M))
    (hβ_pow : β ^ p ∈ Set.range (algebraMap S M)) (a : S) :
    ∃ y ∈ IntermediateField.adjoin S ({β} : Set M), y ^ p = algebraMap S M a := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : CharP M p := charP_of_injective_algebraMap (algebraMap S M).injective p
  obtain ⟨c, hc⟩ := hβ_pow
  have hc_notMem : c ∉ frobeniusSubfield S p := fun hc_mem ↦ by
    obtain ⟨s, rfl⟩ := mem_frobeniusSubfield_iff.mp hc_mem
    refine hβ_notMem ⟨s, (sub_eq_zero.mp ((pow_eq_zero_iff hp_ne).mp ?_)).symm⟩
    rw [sub_pow_char, ← map_pow, hc, sub_self]
  have hc_ind : IsPIndependent S p ![c] := by
    have hsnoc : (![c] : Fin 1 → S) = Fin.snoc Fin.elim0 c := by ext i; fin_cases i; rfl
    rw [hsnoc, isPIndependent_snoc_iff, Set.range_eq_empty, frobeniusAdjoin_empty]
    exact ⟨isPIndependent_empty _, fun ⟨⟨_y, hy⟩, hy_eq⟩ ↦ hc_notMem (hy_eq ▸ hy)⟩
  have ha_mem : a ∈ frobeniusAdjoin S p (Set.range ![c]) := by
    by_contra ha
    have h21 : (2 : ℕ) ≤ 1 := WithTop.coe_le_coe.mp
      ((le_ershovDegree_of_isPIndependent (isPIndependent_snoc_iff.mpr ⟨hc_ind, ha⟩)).trans
        (ershovDegree_le_of_hasImperfectionDegreeAtMost himp))
    omega
  obtain ⟨r, hr⟩ := mem_frobeniusAdjoin_range_iff_exists_sum_pow_mul_pMonomialEval.mp ha_mem
  let T := IntermediateField.adjoin S ({β} : Set M)
  refine ⟨∑ m : PMonomialIndex p 1, algebraMap S M (r m) * β ^ (m 0 : ℕ),
    T.sum_mem fun m _ ↦ T.mul_mem (T.algebraMap_mem (r m))
      (pow_mem (IntermediateField.subset_adjoin S ({β} : Set M) (Set.mem_singleton β)) (m 0 : ℕ)),
    ?_⟩
  rw [sum_pow_char, hr, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_pow, ← pow_mul, mul_comm _ p, pow_mul, ← hc, ← map_pow, ← map_pow, ← map_mul,
    pMonomialEval_apply, Fin.prod_univ_one, Matrix.cons_val_zero]

end Field

namespace Algebra

/-- Let $K$ be a field of prime characteristic $p$ with $[K : K^p] \le p$, and let $L / K$ be an
algebraic field extension. If some element $\varpi \in K$ has no $p$-th root in $L$, then $L / K$ is
separable. -/
theorem isSeparable_of_hasImperfectionDegreeAtMost_one_of_forall_pow_ne {K L : Type*}
    [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] {p : ℕ} [Fact p.Prime] [CharP K p]
    (himp : Field.HasImperfectionDegreeAtMost K p 1)
    (hno_root : ∃ ϖ : K, ∀ z : L, z ^ p ≠ algebraMap K L ϖ) : Algebra.IsSeparable K L := by
  classical
  obtain ⟨ϖ, hϖ⟩ := hno_root
  rw [← separableClosure.eq_top_iff]
  by_contra hne
  let S := separableClosure K L
  have hex : ∃ α : L, α ∉ S := by by_contra! hall; exact hne (top_unique fun x _ ↦ hall x)
  obtain ⟨α, hα⟩ := hex
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  have : Algebra.IsAlgebraic S L := Algebra.IsAlgebraic.tower_top (K := K) (L := S) (A := L)
  have : IsPurelyInseparable S L :=
    separableClosure.eq_bot_iff.mp (separableClosure.separableClosure_eq_bot K L)
  have hex_pow : ∃ n : ℕ, α ^ p ^ n ∈ S :=
    let ⟨n, s, hs⟩ := IsPurelyInseparable.pow_mem S p α; ⟨n, hs ▸ s.2⟩
  let k := Nat.find hex_pow
  have hk_spec : α ^ p ^ k ∈ S := Nat.find_spec hex_pow
  have hk_ne_zero : k ≠ 0 := fun hk0 ↦ hα (by simpa [k, hk0] using hk_spec)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := Nat.exists_eq_succ_of_ne_zero hk_ne_zero
  let β : L := α ^ p ^ m
  have hβ_notMem : β ∉ Set.range (algebraMap S L) := fun ⟨s, hs⟩ ↦
    Nat.find_min hex_pow (by omega : m < k) (show β ∈ S from hs ▸ s.2)
  have hpow : β ^ p = α ^ p ^ k := by dsimp only [β]; rw [← pow_mul, ← pow_succ, hm]
  have hβ_pow : β ^ p ∈ Set.range (algebraMap S L) := hpow ▸ ⟨⟨α ^ p ^ k, hk_spec⟩, rfl⟩
  obtain ⟨z, -, hz⟩ := Field.exists_pow_eq_of_hasImperfectionDegreeAtMost_one himp.of_isSeparable
    hβ_notMem hβ_pow (algebraMap K S ϖ)
  rw [← IsScalarTower.algebraMap_apply K S L] at hz; exact hϖ z hz

/-- **Completion separability theorem**: if $K$ is a field of prime characteristic $p$ with
$[K : K^p] \le p$ and $M / K$ is a field extension admitting an element $\varpi \in K$ with no
$p$-th root in $M$, then every algebraic extension $L / K$ in a tower $K \to L \to M$ (in
particular, every algebraic intermediate field $L$ of $M / K$) is separable over $K$. -/
theorem isSeparable_of_hasImperfectionDegreeAtMost_one_of_not_exists_pow_eq
    {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [Algebra.IsAlgebraic K L] {p : ℕ} [Fact p.Prime] [CharP K p]
    (himp : Field.HasImperfectionDegreeAtMost K p 1)
    (hno_root : ∃ ϖ : K, ∀ y : M, y ^ p ≠ algebraMap K M ϖ) : Algebra.IsSeparable K L := by
  obtain ⟨ϖ, hϖ⟩ := hno_root
  refine isSeparable_of_hasImperfectionDegreeAtMost_one_of_forall_pow_ne himp ⟨ϖ, fun z hz ↦ ?_⟩
  apply hϖ (algebraMap L M z); rw [← map_pow, hz, ← IsScalarTower.algebraMap_apply K L M]

/-- Finite-dimensional specialization of
`Algebra.isSeparable_of_hasImperfectionDegreeAtMost_one_of_not_exists_pow_eq`: if $[K : K^p] \le p$
in prime characteristic $p$ and some $\varpi \in K$ has no $p$-th root in $M$, then every
finite-dimensional extension $L / K$ in a tower $K \to L \to M$ is separable over $K$. -/
theorem isSeparable_of_finiteDimensional_of_not_exists_pow_eq
    {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [FiniteDimensional K L] {p : ℕ} [Fact p.Prime] [CharP K p]
    (himp : Field.HasImperfectionDegreeAtMost K p 1)
    (hno_root : ∃ ϖ : K, ∀ y : M, y ^ p ≠ algebraMap K M ϖ) : Algebra.IsSeparable K L :=
  isSeparable_of_hasImperfectionDegreeAtMost_one_of_not_exists_pow_eq himp hno_root

end Algebra

/-- Finite-dimensional `IntermediateField` specialization of
`Algebra.isSeparable_of_hasImperfectionDegreeAtMost_one_of_not_exists_pow_eq`. -/
theorem IntermediateField.isSeparable_of_finiteDimensional_of_not_exists_pow_eq
    {K M : Type*} [Field K] [Field M] [Algebra K M] {p : ℕ} [Fact p.Prime] [CharP K p]
    (himp : Field.HasImperfectionDegreeAtMost K p 1)
    (hno_root : ∃ ϖ : K, ∀ y : M, y ^ p ≠ algebraMap K M ϖ)
    (L : IntermediateField K M) [FiniteDimensional K L] : Algebra.IsSeparable K L :=
  Algebra.isSeparable_of_finiteDimensional_of_not_exists_pow_eq himp hno_root

end CompletionSeparability

/-! ### Rigid-point local-to-global Galois descent -/

section RigidPointDescent
namespace Field

/-- In any reduced commutative ring $M$ of exponential characteristic $p$, every $p^n$-th root of
unity is trivial: $x^{p^n} = 1$ implies $x = 1$. -/
theorem eq_one_of_pow_prime_pow_eq_one {M : Type*} [CommRing M] [IsReduced M] {p n : ℕ}
    [ExpChar M p] {x : M} (hx : x ^ (p ^ n) = 1) : x = 1 :=
  iterateFrobenius_inj M p n (by simpa [iterateFrobenius_def] using hx)

/-- In any reduced commutative ring $M$ of exponential characteristic $p$, $x^{p^n} = 1$ if and
only if $x = 1$. -/
@[simp, grind =]
theorem pow_expChar_pow_eq_one_iff {M : Type*} [CommRing M] [IsReduced M] (p n : ℕ)
    [ExpChar M p] (x : M) : x ^ (p ^ n) = 1 ↔ x = 1 :=
  ⟨eq_one_of_pow_prime_pow_eq_one, fun hx ↦ by rw [hx, one_pow]⟩

end Field

private lemma mem_range_algebraMap_of_isSeparable_of_subsingleton_rootSet
    {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω] [IsAlgClosed Ω]
    {x : L} (hx_sep : IsSeparable K x) (hroot : Subsingleton ((minpoly K x).rootSet Ω)) :
    x ∈ Set.range (algebraMap K L) := by
  classical
  have hx_int : IsIntegral K x := hx_sep.isIntegral
  have hcard : Fintype.card ((minpoly K x).rootSet Ω) = (minpoly K x).natDegree :=
    (Polynomial.card_rootSet_eq_natDegree_iff_of_splits (minpoly.ne_zero hx_int)
      (IsAlgClosed.splits _)).mpr hx_sep
  have hle1 : (minpoly K x).natDegree ≤ 1 := hcard ▸ Fintype.card_le_one_iff_subsingleton.mpr hroot
  have hpos : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hx_int
  exact minpoly.mem_range_of_degree_eq_one K x
    ((degree_eq_iff_natDegree_eq_of_pos Nat.one_pos).mpr (by omega))

namespace AlgHom

/-- Over any field $K$ of exponential characteristic $p$ and any reduced commutative $K$-algebra
$M$, there is at most one $K$-algebra homomorphism from $\mathrm{AdjoinRoot}\;(X^{p^n} - 1)$ into
$M$. -/
theorem subsingleton_adjoinRoot_X_pow_prime_pow_sub_one (K M : Type*) [Field K] [CommRing M]
    [IsReduced M] [Algebra K M] (p n : ℕ) [ExpChar K p] :
    Subsingleton (AdjoinRoot (X ^ (p ^ n) - 1 : K[X]) →ₐ[K] M) := by
  refine ⟨fun f g ↦ AdjoinRoot.algHom_ext ?_⟩
  rcases subsingleton_or_nontrivial M with _ | _
  · exact Subsingleton.elim _ _
  have : ExpChar M p := expChar_of_injective_algebraMap (algebraMap K M).injective p
  have hroot (φ : AdjoinRoot (X ^ (p ^ n) - 1 : K[X]) →ₐ[K] M) :
      φ (AdjoinRoot.root (X ^ (p ^ n) - 1 : K[X])) = 1 := by
    apply Field.eq_one_of_pow_prime_pow_eq_one (p := p) (n := n)
    rw [← map_pow, ← sub_eq_zero, ← map_one φ, ← map_sub]
    have haev := AdjoinRoot.aeval_eq (f := (X ^ (p ^ n) - 1 : K[X])) (X ^ (p ^ n) - 1 : K[X])
    rw [AdjoinRoot.mk_self, map_sub, map_pow, aeval_X, map_one] at haev; rw [haev, map_zero]
  rw [hroot f, hroot g]

section GaloisDescent

variable {K L Ω A : Type*} [Field K] [Field L] [Field Ω] [Semiring A]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Algebra K A]
  [IsAlgClosed Ω] [Algebra.IsSeparable K L]

/-- **Galois descent of values for geometrically unique points**: let $K \to L \to \Omega$ be a
tower of fields with $\Omega$ algebraically closed and $L / K$ separable algebraic, and let $A$ be a
$K$-algebra with $\mathrm{Subsingleton}\;(A \to_K \Omega)$. Then every $K$-algebra homomorphism
$\varphi : A \to L$ takes values in `Set.range (algebraMap K L)`. -/
theorem mem_range_algebraMap_of_subsingleton_algClosure_of_isSeparable
    (hsub : Subsingleton (A →ₐ[K] Ω)) (φ : A →ₐ[K] L) (a : A) :
    φ a ∈ Set.range (algebraMap K L) := by
  let x : L := φ a
  have hx_sep : IsSeparable K x := Algebra.IsSeparable.isSeparable K x
  have hx_int : IsIntegral K x := hx_sep.isIntegral
  refine mem_range_algebraMap_of_isSeparable_of_subsingleton_rootSet (Ω := Ω) hx_sep
    ⟨fun r₁ r₂ ↦ ?_⟩
  have hr_eq (r : (minpoly K x).rootSet Ω) : (r : Ω) = algebraMap L Ω x := by
    have hr0 : (minpoly K x).eval₂ (Algebra.ofId K Ω) (r : Ω) = 0 := by
      change aeval (r : Ω) (minpoly K x) = 0
      exact (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hx_int)).mp r.2
    let e : K⟮x⟯ ≃ₐ[K] AdjoinRoot (minpoly K x) :=
      (IntermediateField.adjoinRootEquivAdjoin K hx_int).symm
    let f₀ : AdjoinRoot (minpoly K x) →ₐ[K] Ω :=
      AdjoinRoot.liftAlgHom (minpoly K x) (Algebra.ofId K Ω) (r : Ω) hr0
    obtain ⟨σ, hσ⟩ :=
      IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := L) (f₀.comp e.toAlgHom)
    have hσx : σ x = (r : Ω) := by
      have hgen := DFunLike.congr_fun hσ (IntermediateField.AdjoinSimple.gen K x)
      have he_gen : e (IntermediateField.AdjoinSimple.gen K x) = AdjoinRoot.root (minpoly K x) := by
        simp [e]
      change σ x = f₀ (e (IntermediateField.AdjoinSimple.gen K x)) at hgen
      dsimp only [f₀] at hgen
      rwa [he_gen, AdjoinRoot.liftAlgHom_root] at hgen
    have happ := DFunLike.congr_fun
      (hsub.elim (σ.comp φ) ((IsScalarTower.toAlgHom K L Ω).comp φ)) a
    simpa [x, hσx] using happ
  exact Subtype.ext ((hr_eq r₁).trans (hr_eq r₂).symm)

/-- Explicit $K$-algebra homomorphism $A \to_K K$ descending $\varphi : A \to_K L$ along a separable
algebraic extension $L / K$ inside an algebraically closed field $\Omega$ when
$\mathrm{Subsingleton}\;(A \to_K \Omega)$. -/
@[expose] noncomputable def descentOfSubsingletonAlgClosure
    (φ : A →ₐ[K] L) (hsub : Subsingleton (A →ₐ[K] Ω)) : A →ₐ[K] K :=
  (AlgEquiv.ofInjective (Algebra.ofId K L) (algebraMap K L).injective).symm.toAlgHom.comp
    (φ.codRestrict (Algebra.ofId K L).range fun a ↦
      mem_range_algebraMap_of_subsingleton_algClosure_of_isSeparable hsub φ a)

/-- Definitional unfolding of `AlgHom.descentOfSubsingletonAlgClosure`. -/
theorem descentOfSubsingletonAlgClosure_def (φ : A →ₐ[K] L) (hsub : Subsingleton (A →ₐ[K] Ω)) :
    φ.descentOfSubsingletonAlgClosure hsub =
      (AlgEquiv.ofInjective (Algebra.ofId K L) (algebraMap K L).injective).symm.toAlgHom.comp
        (φ.codRestrict (Algebra.ofId K L).range fun a ↦
          mem_range_algebraMap_of_subsingleton_algClosure_of_isSeparable hsub φ a) := rfl

/-- Mapping `φ.descentOfSubsingletonAlgClosure hsub a` along `algebraMap K L` recovers `φ a`. -/
@[simp, grind =]
theorem algebraMap_descentOfSubsingletonAlgClosure_apply
    (φ : A →ₐ[K] L) (hsub : Subsingleton (A →ₐ[K] Ω)) (a : A) :
    algebraMap K L (φ.descentOfSubsingletonAlgClosure hsub a) = φ a := by
  let e := AlgEquiv.ofInjective (Algebra.ofId K L) (algebraMap K L).injective
  exact congrArg Subtype.val (e.apply_symm_apply
    ⟨φ a, mem_range_algebraMap_of_subsingleton_algClosure_of_isSeparable hsub φ a⟩)

/-- Post-composing `φ.descentOfSubsingletonAlgClosure hsub` with `Algebra.ofId K L` recovers `φ`. -/
@[simp]
theorem comp_descentOfSubsingletonAlgClosure (φ : A →ₐ[K] L) (hsub : Subsingleton (A →ₐ[K] Ω)) :
    (Algebra.ofId K L).comp (φ.descentOfSubsingletonAlgClosure hsub) = φ := by
  ext a; exact algebraMap_descentOfSubsingletonAlgClosure_apply φ hsub a

/-- Unique factorization of $\varphi : A \to_K L$ through `Algebra.ofId K L` when $L / K$ is
separable algebraic inside an algebraically closed field $\Omega$ and
$\mathrm{Subsingleton}\;(A \to_K \Omega)$. -/
theorem existsUnique_comp_eq_of_subsingleton_algClosure_of_isSeparable
    (hsub : Subsingleton (A →ₐ[K] Ω)) (φ : A →ₐ[K] L) :
    ∃! ψ : A →ₐ[K] K, (Algebra.ofId K L).comp ψ = φ := by
  refine ⟨φ.descentOfSubsingletonAlgClosure hsub, comp_descentOfSubsingletonAlgClosure φ hsub,
    fun ψ hψ ↦ ?_⟩
  ext a
  have hcomp := hψ.trans (comp_descentOfSubsingletonAlgClosure φ hsub).symm
  exact (algebraMap K L).injective (by simpa using DFunLike.congr_fun hcomp a)

/-- **Galois descent for unique geometric points**: if $K \to L \to \Omega$ is a tower of fields
with $\Omega$ algebraically closed and $L / K$ separable algebraic, and $A$ is a $K$-algebra with
$\mathrm{Subsingleton}\;(A \to_K \Omega)$, then `Nonempty (A →ₐ[K] L)` implies
`Nonempty (A →ₐ[K] K)`. -/
theorem nonempty_of_subsingleton_algClosure_of_isSeparable
    (hsub : Subsingleton (A →ₐ[K] Ω)) (hL : Nonempty (A →ₐ[K] L)) : Nonempty (A →ₐ[K] K) :=
  let ⟨φ⟩ := hL; ⟨φ.descentOfSubsingletonAlgClosure hsub⟩

end GaloisDescent

section LocalToGlobalDescent

variable {K M A : Type*} [Field K] [Field M] [CommRing A] [Algebra K M] [Algebra K A]
  [Algebra.IsIntegral K A] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Under $[K : K^p] \le p$ in prime characteristic $p$ and an element $\varpi \in K$ with no $p$-th
root in $M$, every $K$-algebra homomorphism $\varphi : A \to_K M$ from an integral commutative
$K$-algebra $A$ satisfying $\mathrm{Subsingleton}\;(A \to_K \overline{M})$ takes values in
`Set.range (algebraMap K M)`. -/
theorem mem_range_algebraMap_of_completion_hom_of_subsingleton_algClosure
    (himp : Field.HasImperfectionDegreeAtMost K p 1)
    (hno_root : ∃ ϖ : K, ∀ y : M, y ^ p ≠ algebraMap K M ϖ)
    (hsub : Subsingleton (A →ₐ[K] AlgebraicClosure M)) (φ : A →ₐ[K] M) (a : A) :
    φ a ∈ Set.range (algebraMap K M) := by
  let L₀ : IntermediateField K M := IntermediateField.adjoin K (Set.range φ)
  have : Algebra.IsAlgebraic K L₀ := IntermediateField.isAlgebraic_adjoin fun _ ⟨b, hb⟩ ↦
    hb ▸ (Algebra.IsIntegral.isIntegral (R := K) b).map φ
  have : Algebra.IsSeparable K L₀ :=
    Algebra.isSeparable_of_hasImperfectionDegreeAtMost_one_of_not_exists_pow_eq himp hno_root
  let ι : M →ₐ[K] AlgebraicClosure M := IsScalarTower.toAlgHom K M (AlgebraicClosure M)
  let L : IntermediateField K (AlgebraicClosure M) := L₀.map ι
  let eL : L₀ ≃ₐ[K] L := L₀.equivMap ι
  have : Algebra.IsSeparable K L := AlgEquiv.Algebra.isSeparable eL
  let φL : A →ₐ[K] L := eL.toAlgHom.comp (φ.codRestrict L₀.toSubalgebra fun b ↦
    IntermediateField.subset_adjoin K (Set.range φ) ⟨b, rfl⟩)
  obtain ⟨x, hx⟩ := mem_range_algebraMap_of_subsingleton_algClosure_of_isSeparable
    (Ω := AlgebraicClosure M) hsub φL a
  refine ⟨x, (algebraMap M (AlgebraicClosure M)).injective ?_⟩
  have hx' := congrArg (algebraMap L (AlgebraicClosure M)) hx
  rwa [← IsScalarTower.algebraMap_apply K L (AlgebraicClosure M),
    IsScalarTower.algebraMap_apply K M (AlgebraicClosure M)] at hx'

/-- Explicit $K$-algebra homomorphism $A \to_K K$ descending a local point $\varphi : A \to_K M$
when $[K : K^p] \le p$, some $\varpi \in K$ has no $p$-th root in $M$, $A / K$ is integral, and
$\mathrm{Subsingleton}\;(A \to_K \overline{M})$. -/
@[expose] noncomputable def descentOfCompletionHom (φ : A →ₐ[K] M)
    (himp : Field.HasImperfectionDegreeAtMost K p 1)
    (hno_root : ∃ ϖ : K, ∀ y : M, y ^ p ≠ algebraMap K M ϖ)
    (hsub : Subsingleton (A →ₐ[K] AlgebraicClosure M)) : A →ₐ[K] K :=
  (AlgEquiv.ofInjective (Algebra.ofId K M) (algebraMap K M).injective).symm.toAlgHom.comp
    (φ.codRestrict (Algebra.ofId K M).range fun a ↦
      mem_range_algebraMap_of_completion_hom_of_subsingleton_algClosure himp hno_root hsub φ a)

/-- Definitional unfolding of `AlgHom.descentOfCompletionHom`. -/
theorem descentOfCompletionHom_def (φ : A →ₐ[K] M) (himp : Field.HasImperfectionDegreeAtMost K p 1)
    (hno_root : ∃ ϖ : K, ∀ y : M, y ^ p ≠ algebraMap K M ϖ)
    (hsub : Subsingleton (A →ₐ[K] AlgebraicClosure M)) :
    φ.descentOfCompletionHom himp hno_root hsub =
      (AlgEquiv.ofInjective (Algebra.ofId K M) (algebraMap K M).injective).symm.toAlgHom.comp
        (φ.codRestrict (Algebra.ofId K M).range fun a ↦
          mem_range_algebraMap_of_completion_hom_of_subsingleton_algClosure
            himp hno_root hsub φ a) := rfl

/-- Mapping `φ.descentOfCompletionHom himp hno_root hsub a` along `algebraMap K M` gives `φ a`. -/
@[simp, grind =]
theorem algebraMap_descentOfCompletionHom_apply (φ : A →ₐ[K] M)
    (himp : Field.HasImperfectionDegreeAtMost K p 1)
    (hno_root : ∃ ϖ : K, ∀ y : M, y ^ p ≠ algebraMap K M ϖ)
    (hsub : Subsingleton (A →ₐ[K] AlgebraicClosure M)) (a : A) :
    algebraMap K M (φ.descentOfCompletionHom himp hno_root hsub a) = φ a := by
  let e := AlgEquiv.ofInjective (Algebra.ofId K M) (algebraMap K M).injective
  exact congrArg Subtype.val (e.apply_symm_apply ⟨φ a,
    mem_range_algebraMap_of_completion_hom_of_subsingleton_algClosure himp hno_root hsub φ a⟩)

/-- Composing `Algebra.ofId K M` with `φ.descentOfCompletionHom himp hno_root hsub` gives `φ`. -/
@[simp]
theorem comp_descentOfCompletionHom (φ : A →ₐ[K] M) (himp : Field.HasImperfectionDegreeAtMost K p 1)
    (hno_root : ∃ ϖ : K, ∀ y : M, y ^ p ≠ algebraMap K M ϖ)
    (hsub : Subsingleton (A →ₐ[K] AlgebraicClosure M)) :
    (Algebra.ofId K M).comp (φ.descentOfCompletionHom himp hno_root hsub) = φ := by
  ext a; exact algebraMap_descentOfCompletionHom_apply φ himp hno_root hsub a

/-- **Local-to-global rigid-point descent theorem**: let $K$ be a field of prime characteristic $p$
with $[K : K^p] \le p$, let $M / K$ be a field extension admitting $\varpi \in K$ with no $p$-th
root in $M$, and let $A$ be an integral commutative $K$-algebra (in particular, any
finite-dimensional commutative $K$-algebra) with $\mathrm{Subsingleton}\;(A \to_K \overline{M})$.
If `Nonempty (A →ₐ[K] M)`, then `Nonempty (A →ₐ[K] K)`. -/
theorem nonempty_of_completion_hom_of_subsingleton_algClosure
    (himp : Field.HasImperfectionDegreeAtMost K p 1)
    (hno_root : ∃ ϖ : K, ∀ y : M, y ^ p ≠ algebraMap K M ϖ)
    (hsub : Subsingleton (A →ₐ[K] AlgebraicClosure M)) (hM : Nonempty (A →ₐ[K] M)) :
    Nonempty (A →ₐ[K] K) :=
  let ⟨φ⟩ := hM; ⟨φ.descentOfCompletionHom himp hno_root hsub⟩

end LocalToGlobalDescent
end AlgHom
end RigidPointDescent

/-! ### Formal Laurent series non-`p`-th-root lemmas and concrete `[Nontrivial]` witnesses -/

section LaurentSeriesWitnesses
open scoped RatFunc

private lemma coeff_pow_expChar_powerSeries {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    (f : PowerSeries R) (m : ℕ) [Decidable (p ∣ m)] :
    PowerSeries.coeff m (f ^ p) = if p ∣ m then (PowerSeries.coeff (m / p) f) ^ p else 0 := by
  classical
  have hp : 0 < p := expChar_pos R p
  have h1 : PowerSeries.coeff m (f ^ p) = (PowerSeries.trunc (m + 1) (f ^ p)).coeff m := by
    rw [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self m)]
  rw [h1, ← PowerSeries.trunc_trunc_pow, ← Polynomial.coe_pow,
    PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self m), Polynomial.coeff_coe,
    ← Polynomial.map_frobenius_expand p, Polynomial.coeff_map, Polynomial.coeff_expand hp]
  split_ifs with hdvd
  · rw [frobenius_def, PowerSeries.coeff_trunc,
      ite_eq_left ((Nat.div_le_self m p).trans_lt (Nat.lt_succ_self m))]
  · rw [map_zero]

private lemma subsingleton_adjoinRoot_X_pow_sub_C {K E : Type*} [Field K] [Field E] [Algebra K E]
    (p : ℕ) [Fact p.Prime] [CharP K p] (c : K) :
    Subsingleton (AdjoinRoot (X ^ p - C c : K[X]) →ₐ[K] E) := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  let P : K[X] := X ^ p - C c
  refine ⟨fun f g ↦ AdjoinRoot.algHom_ext ?_⟩
  have hpow (ψ : AdjoinRoot P →ₐ[K] E) : (ψ (AdjoinRoot.root P)) ^ p = algebraMap K E c := by
    have haev := congrArg ψ (AdjoinRoot.aeval_eq (f := P) P)
    rw [AdjoinRoot.mk_self, map_zero, map_sub, map_pow, aeval_X, aeval_C, map_sub, map_pow,
      AlgHom.commutes] at haev
    exact sub_eq_zero.mp haev
  refine sub_eq_zero.mp ((pow_eq_zero_iff hp_ne).mp ?_)
  rw [sub_pow_char, hpow f, hpow g, sub_self]

namespace LaurentSeries

/-- Over any nontrivial semiring $R$ without zero divisors and any integer $n > 1$, no formal
Laurent series $y \in R(\!(X)\!)$ satisfies $y^n = X$. -/
theorem pow_ne_X_of_one_lt {R : Type*} [Semiring R] [NoZeroDivisors R] [Nontrivial R] {n : ℕ}
    (hn : 1 < n) (y : LaurentSeries R) :
    y ^ n ≠ ((PowerSeries.X : PowerSeries R) : LaurentSeries R) := by
  intro hy
  have hord := congrArg HahnSeries.order hy
  rw [HahnSeries.order_pow, PowerSeries.coe_X, HahnSeries.order_single one_ne_zero,
    nsmul_eq_mul] at hord
  have hn1 : (n : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) hord
  omega

/-- Over any field $k$ and any prime $p$, no formal Laurent series $y \in k(\!(X)\!)$ satisfies
$y^p = X$. -/
theorem pow_prime_ne_X {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] (y : LaurentSeries k) :
    y ^ p ≠ ((PowerSeries.X : PowerSeries k) : LaurentSeries k) :=
  pow_ne_X_of_one_lt (Fact.out : p.Prime).one_lt y

/-- Over any field $F$, the canonical `RatFunc F`-algebra map into `LaurentSeries F` sends the
rational indeterminate `RatFunc.X` to the formal power-series uniformizer `PowerSeries.X`. -/
@[grind =]
theorem algebraMap_ratFunc_X (F : Type*) [Field F] :
    algebraMap (RatFunc F) (LaurentSeries F) RatFunc.X =
      ((PowerSeries.X : PowerSeries F) : LaurentSeries F) :=
  (RatFunc.coe_X (F := F)).trans (PowerSeries.coe_X (R := F)).symm

/-- Over any field $F$ and any $n > 1$, no formal Laurent series $y \in F(\!(X)\!)$ is an $n$-th
root of `algebraMap (RatFunc F) (LaurentSeries F) RatFunc.X`. -/
theorem pow_ne_algebraMap_ratFunc_X_of_one_lt {F : Type*} [Field F] {n : ℕ} (hn : 1 < n)
    (y : LaurentSeries F) : y ^ n ≠ algebraMap (RatFunc F) (LaurentSeries F) RatFunc.X := by
  rw [algebraMap_ratFunc_X]; exact pow_ne_X_of_one_lt hn y

/-- Over any field $F$ and any prime $p$, no formal Laurent series $y \in F(\!(X)\!)$ is a $p$-th
root of `algebraMap (RatFunc F) (LaurentSeries F) RatFunc.X`. -/
theorem pow_prime_ne_algebraMap_ratFunc_X {F : Type*} [Field F] (p : ℕ) [Fact p.Prime]
    (y : LaurentSeries F) : y ^ p ≠ algebraMap (RatFunc F) (LaurentSeries F) RatFunc.X :=
  pow_ne_algebraMap_ratFunc_X_of_one_lt (Fact.out : p.Prime).one_lt y

/-- For every prime $p$, every algebraic field extension $L$ of $\mathbb{F}_p(X)$ in a tower
$\mathbb{F}_p(X) \to L \to \mathbb{F}_p(\!(X)\!)$ (in particular, every algebraic intermediate field
$L \le \mathbb{F}_p(\!(X)\!)$ over $\mathbb{F}_p(X)$) is separable over $\mathbb{F}_p(X)$. -/
theorem isSeparable_of_isAlgebraic_ratFunc_zmod (p : ℕ) [Fact p.Prime] (L : Type*) [Field L]
    [Algebra (RatFunc (ZMod p)) L] [Algebra L (LaurentSeries (ZMod p))]
    [IsScalarTower (RatFunc (ZMod p)) L (LaurentSeries (ZMod p))]
    [Algebra.IsAlgebraic (RatFunc (ZMod p)) L] : Algebra.IsSeparable (RatFunc (ZMod p)) L :=
  Algebra.isSeparable_of_hasImperfectionDegreeAtMost_one_of_not_exists_pow_eq
    (Field.hasImperfectionDegreeAtMost_ratFunc_zmod_one p)
    ⟨RatFunc.X, pow_prime_ne_algebraMap_ratFunc_X p⟩

/-- The formal Artin--Schreier power series $\sum_{k=0}^\infty X^{p^k} \in \mathbb{F}_p\llbracket X
\rrbracket$, whose image in $\mathbb{F}_p(\!(X)\!)$ satisfies $\sigma^p - \sigma + X = 0$. -/
@[expose] def artinSchreierSeries (p : ℕ) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun n ↦ if ∃ k ≤ n, n = p ^ k then 1 else 0

/-- Definitional unfolding of `LaurentSeries.artinSchreierSeries`. -/
theorem artinSchreierSeries_def (p : ℕ) :
    artinSchreierSeries p = PowerSeries.mk fun n ↦ if ∃ k ≤ n, n = p ^ k then 1 else 0 := rfl

/-- Coefficient formula for `LaurentSeries.artinSchreierSeries`. -/
@[simp, grind =]
theorem coeff_artinSchreierSeries (p n : ℕ) :
    PowerSeries.coeff n (artinSchreierSeries p) = if ∃ k ≤ n, n = p ^ k then 1 else 0 :=
  PowerSeries.coeff_mk n _

/-- Over $\mathbb{F}_p$ ($p$ prime), the formal power series $\sigma =
\mathrm{artinSchreierSeries}\;p$ satisfies $\sigma^p - \sigma + X = 0$. -/
theorem artinSchreierSeries_pow_sub_self_add_X (p : ℕ) [Fact p.Prime] :
    (artinSchreierSeries p) ^ p - artinSchreierSeries p + PowerSeries.X = 0 := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpow_iff (n : ℕ) : (∃ k ≤ n, n = p ^ k) ↔ (∃ k : ℕ, n = p ^ k) :=
    ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ (Nat.lt_pow_self hp1).le, hk⟩⟩
  ext m; rcases m with _ | _ | m'
  · rw [map_add, map_sub, map_zero, coeff_pow_expChar_powerSeries p, PowerSeries.coeff_X]
    simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · have hndvd : ¬ (p ∣ 1) := fun hd ↦ by have := Nat.le_of_dvd Nat.one_pos hd; omega
    have hyes : ∃ k ≤ 1, 1 = p ^ k := ⟨0, Nat.zero_le 1, (pow_zero p).symm⟩
    rw [map_add, map_sub, map_zero, coeff_pow_expChar_powerSeries p, PowerSeries.coeff_X]
    simp [hndvd, hyes]
  · change PowerSeries.coeff (m' + 2)
        ((artinSchreierSeries p) ^ p - artinSchreierSeries p + PowerSeries.X) =
      PowerSeries.coeff (m' + 2) 0
    set d := m' + 2
    have hm_ne1 : d ≠ 1 := by omega
    rw [map_add, map_sub, map_zero, coeff_pow_expChar_powerSeries p, PowerSeries.coeff_X,
      ite_eq_right hm_ne1, add_zero, coeff_artinSchreierSeries p (d / p),
      coeff_artinSchreierSeries p d]
    by_cases hex : ∃ k : ℕ, d = p ^ k
    · have hex_le : ∃ k ≤ d, d = p ^ k := (hpow_iff d).mpr hex
      obtain ⟨k, hk⟩ := hex
      have hk_ne0 : k ≠ 0 := by rintro rfl; rw [pow_zero] at hk; omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne0
      have hdvd : p ∣ d := ⟨p ^ j, by rw [hk, pow_succ']⟩
      have hdiv_ex : ∃ k ≤ d / p, d / p = p ^ k :=
        (hpow_iff (d / p)).mpr ⟨j, by rw [hk, pow_succ', Nat.mul_div_cancel_left _ hp1.pos]⟩
      rw [ite_eq_left hdvd, ite_eq_left hdiv_ex, ite_eq_left hex_le, one_pow, sub_self]
    · have hex_le : ¬ ∃ k ≤ d, d = p ^ k := fun h ↦ hex ((hpow_iff d).mp h)
      rw [ite_eq_right hex_le, sub_zero]
      by_cases hdvd : p ∣ d
      · have hdiv_no : ¬ ∃ k ≤ d / p, d / p = p ^ k := fun h ↦ by
          obtain ⟨j, hj⟩ := (hpow_iff (d / p)).mp h
          exact hex ⟨j + 1, by rw [pow_succ', ← hj, Nat.mul_div_cancel' hdvd]⟩
        rw [ite_eq_left hdvd, ite_eq_right hdiv_no, zero_pow (Fact.out : p.Prime).ne_zero]
      · rw [ite_eq_right hdvd]

private lemma ratFunc_artinSchreier_X_ne_zero (p : ℕ) [Fact p.Prime] (r : RatFunc (ZMod p)) :
    r ^ p - r + RatFunc.X ≠ 0 := by
  intro hr_eq
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set f := r.num; set g := r.denom
  have hg0 : g ≠ 0 := r.denom_ne_zero
  have hden : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) g ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective (ZMod p))).mpr hg0
  have hf_eq : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) f =
      r * algebraMap (ZMod p)[X] (RatFunc (ZMod p)) g :=
    (div_eq_iff hden).mp (RatFunc.num_div_denom r)
  have hpred : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  have hclear : algebraMap (ZMod p)[X] (RatFunc (ZMod p))
      (f ^ p - f * g ^ (p - 1) + X * g ^ p) = 0 := by
    rw [map_add, map_sub, map_pow, map_mul, map_pow, map_mul, map_pow, RatFunc.algebraMap_X,
      hf_eq, mul_pow, mul_assoc, ← pow_succ', hpred, ← sub_mul, ← add_mul, hr_eq, zero_mul]
  have hpoly : f ^ p - f * g ^ (p - 1) = -(X * g ^ p) :=
    eq_neg_of_add_eq_zero_left
      ((map_eq_zero_iff _ (RatFunc.algebraMap_injective (ZMod p))).mp hclear)
  have hrhs_deg : (-(X * g ^ p)).natDegree = 1 + p * g.natDegree := by
    rw [natDegree_neg, natDegree_mul X_ne_zero (pow_ne_zero p hg0), natDegree_X, natDegree_pow]
  by_cases hf0 : f = 0
  · rw [hf0, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul, sub_zero] at hpoly
    exact neg_ne_zero.mpr (mul_ne_zero X_ne_zero (pow_ne_zero p hg0)) hpoly.symm
  · by_cases hle : f.natDegree ≤ g.natDegree
    · have hdeg_le : (f ^ p - f * g ^ (p - 1)).natDegree ≤ p * g.natDegree := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [natDegree_pow]; exact Nat.mul_le_mul_left p hle
        · rw [natDegree_mul hf0 (pow_ne_zero _ hg0), natDegree_pow]
          have hmul_eq : g.natDegree + (p - 1) * g.natDegree = p * g.natDegree := by
            calc g.natDegree + (p - 1) * g.natDegree
              _ = (p - 1 + 1) * g.natDegree := by ring
              _ = p * g.natDegree := by rw [hpred]
          exact (Nat.add_le_add_right hle _).trans_eq hmul_eq
      rw [hpoly, hrhs_deg] at hdeg_le; omega
    · push Not at hle
      have hlt_deg : (f * g ^ (p - 1)).natDegree < (f ^ p).natDegree := by
        rw [natDegree_mul hf0 (pow_ne_zero _ hg0), natDegree_pow, natDegree_pow]
        calc f.natDegree + (p - 1) * g.natDegree
          _ < f.natDegree + (p - 1) * f.natDegree :=
              Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hle (by omega)) _
          _ = (p - 1 + 1) * f.natDegree := by ring
          _ = p * f.natDegree := by rw [hpred]
      have hdeg_eq : p * f.natDegree = 1 + p * g.natDegree := by
        rw [← natDegree_pow f p, ← natDegree_sub_eq_left_of_natDegree_lt hlt_deg, hpoly, hrhs_deg]
      have hmod := congrArg (· % p) hdeg_eq
      simp only [Nat.mul_mod_right, Nat.add_mul_mod_self_left] at hmod
      have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp2; omega

/-- Non-vacuity witness for `LaurentSeries.isSeparable_of_isAlgebraic_ratFunc_zmod`: for every prime
$p$, $\mathbb{F}_p(\!(X)\!)$ contains a nontrivial ($L \ne \bot$) finite-dimensional separable
intermediate field over $\mathbb{F}_p(X)$, generated by `artinSchreierSeries p`. -/
theorem exists_nontrivial_finiteDimensional_isSeparable_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    ∃ L : IntermediateField (RatFunc (ZMod p)) (LaurentSeries (ZMod p)),
      L ≠ ⊥ ∧ FiniteDimensional (RatFunc (ZMod p)) L ∧
        Algebra.IsSeparable (RatFunc (ZMod p)) L := by
  let σ : LaurentSeries (ZMod p) := (artinSchreierSeries p : PowerSeries (ZMod p))
  have hσ_eq :
      σ ^ p - σ + algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) RatFunc.X = 0 := by
    rw [algebraMap_ratFunc_X]
    simpa only [map_add, map_sub, map_pow, map_zero] using
      congrArg (HahnSeries.ofPowerSeries ℤ (ZMod p)) (artinSchreierSeries_pow_sub_self_add_X p)
  have hσ_int : IsIntegral (RatFunc (ZMod p)) σ := by
    refine ⟨X ^ p - X + C RatFunc.X, ?_, by simpa [map_add, map_sub, map_pow] using hσ_eq⟩
    have hdeg : ((X : (RatFunc (ZMod p))[X]) - C RatFunc.X).degree <
        ((X : (RatFunc (ZMod p))[X]) ^ p).degree := by
      refine ((degree_sub_le X (C RatFunc.X)).trans
        (max_le degree_X_le (degree_C_le.trans zero_le_one))).trans_lt ?_
      rw [degree_X_pow]; exact_mod_cast (Fact.out : p.Prime).one_lt
    have hsub : (X : (RatFunc (ZMod p))[X]) ^ p - X + C RatFunc.X =
        X ^ p - (X - C RatFunc.X) := by ring
    exact hsub ▸ (monic_X_pow p).sub_of_left hdeg
  have hσ_notMem : σ ∉ Set.range (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))) := by
    rintro ⟨r, hr⟩
    exact ratFunc_artinSchreier_X_ne_zero p r <|
      (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))).injective
        (by simpa [map_add, map_sub, map_pow, hr] using hσ_eq)
  have : FiniteDimensional (RatFunc (ZMod p)) (RatFunc (ZMod p))⟮σ⟯ :=
    IntermediateField.adjoin.finiteDimensional hσ_int
  refine ⟨(RatFunc (ZMod p))⟮σ⟯,
    fun hbot ↦ hσ_notMem (IntermediateField.adjoin_simple_eq_bot_iff.mp hbot), inferInstance,
    IntermediateField.isSeparable_of_finiteDimensional_of_not_exists_pow_eq
      (Field.hasImperfectionDegreeAtMost_ratFunc_zmod_one p)
      ⟨RatFunc.X, pow_prime_ne_algebraMap_ratFunc_X p⟩ (RatFunc (ZMod p))⟮σ⟯⟩

end LaurentSeries

namespace Field

private lemma exists_finiteDimensional_not_isSeparable_of_notMem_frobeniusSubfield
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (p : ℕ) [Fact p.Prime] [CharP K p] {x : K} (hx : x ∉ frobeniusSubfield K p) :
    ∃ L : IntermediateField K Ω,
      L ≠ ⊥ ∧ FiniteDimensional K L ∧ ¬ Algebra.IsSeparable K L := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω x) hp_pos
  have hγ_int : IsIntegral K γ := IsIntegral.of_pow hp_pos (hγ ▸ isIntegral_algebraMap)
  have hγ_notMem : γ ∉ Set.range (algebraMap K Ω) := fun ⟨g, hg⟩ ↦
    hx (mem_frobeniusSubfield_iff.mpr
      ⟨g, (algebraMap K Ω).injective (by simpa only [map_pow, hg] using hγ)⟩)
  refine ⟨K⟮γ⟯, fun hbot ↦ hγ_notMem (IntermediateField.adjoin_simple_eq_bot_iff.mp hbot),
    IntermediateField.adjoin.finiteDimensional hγ_int, fun hsep ↦ ?_⟩
  have : Algebra.IsSeparable K K⟮γ⟯ := hsep
  have : IsPurelyInseparable K K⟮γ⟯ :=
    (IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem K Ω p).mpr
      ⟨1, by rw [pow_one, hγ]; exact ⟨x, rfl⟩⟩
  obtain ⟨g, hg⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable K K⟮γ⟯
    ⟨γ, IntermediateField.mem_adjoin_simple_self K γ⟩
  exact hγ_notMem ⟨g, congrArg Subtype.val hg⟩

/-- Sharpness witness for
`Algebra.isSeparable_of_hasImperfectionDegreeAtMost_one_of_not_exists_pow_eq`:
over $K = \mathbb{F}_p(X)$ (where $[K : K^p] = p$), inside $M = \overline{K}$ (where $X$ possesses a
$p$-th root), adjoining a $p$-th root of $X$ produces a nontrivial finite-dimensional non-separable
intermediate field $L \le \overline{K}$. -/
theorem exists_finiteDimensional_not_isSeparable_ratFunc_zmod_algClosure
    (p : ℕ) [Fact p.Prime] :
    ∃ L : IntermediateField (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))),
      L ≠ ⊥ ∧ FiniteDimensional (RatFunc (ZMod p)) L ∧
        ¬ Algebra.IsSeparable (RatFunc (ZMod p)) L :=
  exists_finiteDimensional_not_isSeparable_of_notMem_frobeniusSubfield p
    (X_notMem_frobeniusSubfield_ratFunc_zmod p)

/-- Non-vacuity witness for `AlgHom.nonempty_of_completion_hom_of_subsingleton_algClosure` on a
nontrivial finite-dimensional commutative algebra over $K = \mathbb{F}_p(X)$: the coordinate ring
$A = K[T]/(T^p - 1)$ of $\mu_p$ is nontrivial and finite-dimensional, has at most one $K$-algebra
homomorphism into $\overline{\mathbb{F}_p(\!(X)\!)}$, admits a $K$-algebra homomorphism into
$\mathbb{F}_p(\!(X)\!)$, and descends to a $K$-algebra homomorphism into $K$. -/
theorem rigid_point_descent_ratFunc_zmod_witness (p : ℕ) [Fact p.Prime] :
    let K := RatFunc (ZMod p); let M := LaurentSeries (ZMod p)
    let A := AdjoinRoot (X ^ p - 1 : K[X])
    Nontrivial A ∧ FiniteDimensional K A ∧ Subsingleton (A →ₐ[K] AlgebraicClosure M) ∧
      Nonempty (A →ₐ[K] M) ∧ Nonempty (A →ₐ[K] K) := by
  dsimp only
  let K := RatFunc (ZMod p); let M := LaurentSeries (ZMod p)
  let P : K[X] := X ^ p - 1; let A := AdjoinRoot P
  have hmonic : P.Monic := by
    simpa [P] using monic_X_pow_sub_C (1 : K) (Fact.out : p.Prime).ne_zero
  have : FiniteDimensional K A := (AdjoinRoot.powerBasis hmonic.ne_zero).finite
  let φM : A →ₐ[K] M := AdjoinRoot.liftAlgHom P (Algebra.ofId K M) 1 (by simp [P])
  have hsub_q (q : ℕ) (hq : q = p ^ 1) :
      Subsingleton (AdjoinRoot (X ^ q - 1 : K[X]) →ₐ[K] AlgebraicClosure M) := by
    subst hq
    exact AlgHom.subsingleton_adjoinRoot_X_pow_prime_pow_sub_one K (AlgebraicClosure M) p 1
  have hsub : Subsingleton (A →ₐ[K] AlgebraicClosure M) := hsub_q p (pow_one p).symm
  have hK : Nonempty (A →ₐ[K] K) :=
    AlgHom.nonempty_of_completion_hom_of_subsingleton_algClosure
      (hasImperfectionDegreeAtMost_ratFunc_zmod_one p)
      ⟨RatFunc.X, LaurentSeries.pow_prime_ne_algebraMap_ratFunc_X p⟩ hsub ⟨φM⟩
  exact ⟨φM.toRingHom.domain_nontrivial, inferInstance, hsub, ⟨φM⟩, hK⟩

/-- Sharpness witness for `AlgHom.nonempty_of_completion_hom_of_subsingleton_algClosure`: over
$K = \mathbb{F}_p(X)$, the nontrivial finite-dimensional commutative $K$-algebra
$A = K[T]/(T^p - X)$ satisfies $\mathrm{Subsingleton}\;(A \to_K \overline{\overline{K}})$ and admits
a $K$-algebra homomorphism into $\overline{K}$ (where $X$ has a $p$-th root), yet admits no
$K$-algebra homomorphism into $K$ or into $\mathbb{F}_p(\!(X)\!)$. -/
theorem not_nonempty_algHom_adjoinRoot_pth_root_X_ratFunc_zmod_witness (p : ℕ) [Fact p.Prime] :
    let K := RatFunc (ZMod p); let Ω := AlgebraicClosure K
    let A := AdjoinRoot (X ^ p - C RatFunc.X : K[X])
    Nontrivial A ∧ FiniteDimensional K A ∧ Subsingleton (A →ₐ[K] AlgebraicClosure Ω) ∧
      Nonempty (A →ₐ[K] Ω) ∧ IsEmpty (A →ₐ[K] K) ∧ IsEmpty (A →ₐ[K] LaurentSeries (ZMod p)) := by
  dsimp only
  let K := RatFunc (ZMod p); let Ω := AlgebraicClosure K
  let P : K[X] := X ^ p - C RatFunc.X; let A := AdjoinRoot P
  have hmonic : P.Monic := monic_X_pow_sub_C RatFunc.X (Fact.out : p.Prime).ne_zero
  have : FiniteDimensional K A := (AdjoinRoot.powerBasis hmonic.ne_zero).finite
  obtain ⟨γ, hγ⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω RatFunc.X) (Fact.out : p.Prime).pos
  let φΩ : A →ₐ[K] Ω := AdjoinRoot.liftAlgHom P (Algebra.ofId K Ω) γ (by simp [P, hγ])
  have hemptyK : IsEmpty (A →ₐ[K] K) := ⟨fun ψ ↦
    X_notMem_frobeniusSubfield_ratFunc_zmod p <| mem_frobeniusSubfield_iff.mpr
      ⟨ψ (AdjoinRoot.root P), by
        have haev := congrArg ψ (AdjoinRoot.aeval_eq (f := P) P)
        rw [AdjoinRoot.mk_self, map_zero, map_sub, map_pow, aeval_X, aeval_C, map_sub, map_pow,
          AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at haev
        exact sub_eq_zero.mp haev⟩⟩
  have hemptyL : IsEmpty (A →ₐ[K] LaurentSeries (ZMod p)) := ⟨fun ψ ↦ hemptyK.false
    (Classical.choice (AlgHom.nonempty_of_completion_hom_of_subsingleton_algClosure
      (hasImperfectionDegreeAtMost_ratFunc_zmod_one p)
      ⟨RatFunc.X, LaurentSeries.pow_prime_ne_algebraMap_ratFunc_X p⟩
      (subsingleton_adjoinRoot_X_pow_sub_C p RatFunc.X) ⟨ψ⟩))⟩
  exact ⟨φΩ.toRingHom.domain_nontrivial, inferInstance,
    subsingleton_adjoinRoot_X_pow_sub_C p RatFunc.X, ⟨φΩ⟩, hemptyK, hemptyL⟩

end Field
end LaurentSeriesWitnesses

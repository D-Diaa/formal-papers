module

public import PaperLib.Dynamics.Polynomial.CompositionRigidity
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.DedekindDomain.SInteger

import Mathlib.NumberTheory.NumberField.ProductFormula
import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

/-!
# $S$-Integers of Number Fields and Polynomial Orbit Closure

This module develops the $\mathcal{O}_K$-subalgebra and subring of $S$-integers
(`NumberField.sIntegerSubalgebra`, `NumberField.sIntegerSubring`) of a number field $K$ with
respect to a finite set $S$ of nonarchimedean places via Mathlib's Dedekind-domain `Set.integer`
and `TauCeti`'s `IsDedekindDomain` theorem (`NumberField.instIsDedekindDomainSIntegerSubalgebra`,
`NumberField.instIsDedekindDomainSIntegerSubring`), finiteness of polar loci
(`NumberField.polarPlaces`, `NumberField.enclosingPlaces`), closure of subrings and $S$-integers
under polynomial evaluation, composition, and iterated word evaluation, and $S$-integral
affine-inverse parameterizations for Ghioca–Tucker–Zieve curve decompositions.

## Main declarations
- `Polynomial.eval_mem_subring`, `Polynomial.coeff_comp_mem_subring`,
  `Polynomial.eval_foldr_comp_mem_subring`: subring closure under polynomial evaluation,
  composition, and semigroup word evaluation.
- `NumberField.sIntegerSubalgebra`, `NumberField.sIntegerSubring`,
  `NumberField.instIsDedekindDomainSIntegerSubalgebra`,
  `NumberField.instIsDedekindDomainSIntegerSubring`: Dedekind-domain $\mathcal{O}_K$-subalgebra and
  subring of $S$-integers of a number field.
- `NumberField.polarPlaces`, `NumberField.enclosingPlaces`: polar place loci and choice-free
  enclosing finite sets of nonarchimedean places.
- `NumberField.eval_mem_sIntegerSubring`, `NumberField.foldr_eval_mem_sIntegerSubring`,
  `NumberField.eval_linearInv_mem_sIntegerSubring_left`,
  `NumberField.eval_linearInv_mem_sIntegerSubring_right`,
  `NumberField.eval_linearInv_eq_and_mem_sIntegerSubring`: $S$-integral closure under polynomial
  iterates and Ghioca–Tucker–Zieve affine-linear inverse parameterizations.

## Source correspondence
- Section `\label{sec:s_integral_composition_rigidity}`: polynomial composition rigidity and
  $S$-integral curve decompositions
- Definition `\label{def:s_integers_subring}`: `NumberField.valuation_maximalIdeal_le_one_iff`,
  `NumberField.sIntegerSubalgebra`, `NumberField.sIntegerSubalgebra_def`,
  `NumberField.sIntegerSubring`, `NumberField.sIntegerSubring_def`,
  `NumberField.instIsDedekindDomainSIntegerSubalgebra`,
  `NumberField.instIsDedekindDomainSIntegerSubring`,
  `NumberField.mem_sIntegerSubalgebra_iff`, `NumberField.mem_sIntegerSubring_iff`,
  `NumberField.sIntegerSubring_eq_iInf_valuationSubring`, `NumberField.sIntegerSubalgebra_empty`,
  `NumberField.mem_sIntegerSubring_empty_iff`, `NumberField.sIntegerSubring_mono`,
  `NumberField.mem_sIntegerSubring_intCast`, `NumberField.exists_finitePlace_rat_gt_one`,
  `NumberField.mem_sIntegerSubring_empty_rat_two`, `NumberField.exists_mem_sIntegerSubring_rat`,
  `NumberField.not_mem_sIntegerSubring_empty_rat_inv_two`,
  `NumberField.exists_not_mem_sIntegerSubring_rat`
- Lemma `\label{lem:s_integers_finiteness_and_polynomial_closure}`:
  `Polynomial.eval_mem_subring`, `Polynomial.coeff_mul_mem_subring`,
  `Polynomial.coeff_pow_mem_subring`, `Polynomial.coeff_comp_mem_subring`,
  `Polynomial.coeff_foldr_comp_mem_subring`, `Polynomial.eval_foldr_comp_mem_subring`,
  `NumberField.finite_setOf_one_lt_apply`, `NumberField.polarPlaces`,
  `NumberField.polarPlaces_def`, `NumberField.mem_polarPlaces_iff`,
  `NumberField.mem_sIntegerSubring_polarPlaces`, `NumberField.enclosingPlaces`,
  `NumberField.enclosingPlaces_def`, `NumberField.mem_enclosingPlaces_iff`,
  `NumberField.mem_sIntegerSubring_enclosingPlaces_of_mem`,
  `NumberField.coeff_mem_sIntegerSubring_enclosingPlaces_of_mem`,
  `NumberField.eval_mem_sIntegerSubring`, `NumberField.coeff_comp_mem_sIntegerSubring`,
  `NumberField.foldr_eval_mem_sIntegerSubring`
- Theorem `\label{thm:gtz_curve_decomposition_rigidity}`:
  `NumberField.eval_linearInv_mem_sIntegerSubring_left`,
  `NumberField.eval_linearInv_mem_sIntegerSubring_right`,
  `NumberField.eval_linearInv_eq_and_mem_sIntegerSubring`,
  `NumberField.eval_linearInv_eq_and_mem_sIntegerSubring_of_subset`
-/

@[expose] public section

section SubringPolynomialClosure

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- If all coefficients of $f \in R[X]$ over a commutative ring $R$ belong to a subring $T \le R$
and $x \in T$, then $f(x) \in T$. -/
theorem eval_mem_subring (T : Subring R) {f : R[X]} (hf : ∀ n : ℕ, f.coeff n ∈ T)
    {x : R} (hx : x ∈ T) : f.eval x ∈ T := by
  rw [f.as_sum_range_C_mul_X_pow, eval_finsetSum]
  refine T.sum_mem fun i _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]
  exact T.mul_mem (hf i) (T.pow_mem hx i)

/-- Over a commutative ring $R$, if all coefficients of $f, g \in R[X]$ belong to a subring
$T \le R$, then all coefficients of $f \cdot g$ belong to $T$. -/
theorem coeff_mul_mem_subring (T : Subring R) {f g : R[X]}
    (hf : ∀ n : ℕ, f.coeff n ∈ T) (hg : ∀ n : ℕ, g.coeff n ∈ T) (n : ℕ) :
    (f * g).coeff n ∈ T := by
  rw [coeff_mul]
  exact T.sum_mem fun ij _ ↦ T.mul_mem (hf ij.1) (hg ij.2)

/-- Over a commutative ring $R$, if all coefficients of $g \in R[X]$ belong to a subring $T \le R$,
then all coefficients of $g^k$ belong to $T$ for every $k \in \mathbb{N}$. -/
theorem coeff_pow_mem_subring (T : Subring R) {g : R[X]}
    (hg : ∀ n : ℕ, g.coeff n ∈ T) (k n : ℕ) : (g ^ k).coeff n ∈ T := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs
    · exact T.one_mem
    · exact T.zero_mem
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_mem_subring T ih hg n

/-- Over a commutative ring $R$, if all coefficients of $f, g \in R[X]$ belong to a subring
$T \le R$, then all coefficients of $f \circ g$ belong to $T$. -/
theorem coeff_comp_mem_subring (T : Subring R) {f g : R[X]}
    (hf : ∀ n : ℕ, f.coeff n ∈ T) (hg : ∀ n : ℕ, g.coeff n ∈ T) (n : ℕ) :
    (f.comp g).coeff n ∈ T := by
  have hfeq : f.comp g = ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * g ^ i := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow, sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comp, C_comp, X_pow_comp]
  rw [hfeq, finsetSum_coeff]
  refine T.sum_mem fun i _ ↦ ?_
  rw [coeff_C_mul]
  exact T.mul_mem (hf i) (coeff_pow_mem_subring T hg i n)

/-- Over a commutative ring $R$, for any list $L = [f_1, \dots, f_m]$ of polynomials whose
coefficients belong to a subring $T \le R$, all coefficients of the composed polynomial
$f_1 \circ \dots \circ f_m$ (`List.foldr` with `Polynomial.comp` and `Polynomial.X`) belong to
$T$. -/
theorem coeff_foldr_comp_mem_subring (T : Subring R) {L : List R[X]}
    (hL : ∀ f ∈ L, ∀ n : ℕ, f.coeff n ∈ T) (n : ℕ) :
    (L.foldr Polynomial.comp Polynomial.X).coeff n ∈ T := by
  induction L generalizing n with
  | nil =>
    simp only [List.foldr_nil, coeff_X]
    split_ifs
    · exact T.one_mem
    · exact T.zero_mem
  | cons f L ih =>
    simp only [List.foldr_cons]
    exact coeff_comp_mem_subring T (hL f List.mem_cons_self)
      (ih fun g hg ↦ hL g (List.mem_cons_of_mem f hg)) n

/-- Over a commutative ring $R$, for any list $L = [f_1, \dots, f_m]$ of polynomials whose
coefficients belong to a subring $T \le R$ and any $x_0 \in T$, evaluating the composed polynomial
$f_1 \circ \dots \circ f_m$ (`List.foldr` with `Polynomial.comp` and `Polynomial.X`) at $x_0$
yields an element of $T$. -/
theorem eval_foldr_comp_mem_subring (T : Subring R) {L : List R[X]}
    (hL : ∀ f ∈ L, ∀ n : ℕ, f.coeff n ∈ T) {x₀ : R} (hx₀ : x₀ ∈ T) :
    (L.foldr Polynomial.comp Polynomial.X).eval x₀ ∈ T :=
  eval_mem_subring T (coeff_foldr_comp_mem_subring T hL) hx₀

end Polynomial

end SubringPolynomialClosure

section SIntegersAndPolynomialOrbits

namespace NumberField

open Polynomial

variable {K : Type*} [Field K] [NumberField K]

/-- For a finite place $v$ of a number field $K$, the $\mathfrak{p}_v$-adic valuation of $x \in K$
at the maximal ideal $\mathfrak{p}_v$ (`NumberField.FinitePlace.maximalIdeal`) is at most $1$ if
and only if $v(x) \le 1$. -/
theorem valuation_maximalIdeal_le_one_iff (v : FinitePlace K) (x : K) :
    v.maximalIdeal.valuation K x ≤ 1 ↔ v x ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq v x, Valued.toNormedField.norm_le_one_iff,
    FinitePlace.embedding_apply,
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

/-- The $\mathcal{O}_K$-subalgebra $\mathcal{O}_{K, S}$ of $S$-integers of a number field $K$ with
respect to a finite set $S$ of nonarchimedean places, defined canonically via Mathlib's Dedekind
domain `Set.integer` along `NumberField.FinitePlace.equivHeightOneSpectrum`. -/
noncomputable def sIntegerSubalgebra (S : Finset (FinitePlace K)) : Subalgebra (𝓞 K) K :=
  (FinitePlace.equivHeightOneSpectrum '' (S : Set (FinitePlace K))).integer K

/-- Explicit equational unfolding of `NumberField.sIntegerSubalgebra`. -/
lemma sIntegerSubalgebra_def (S : Finset (FinitePlace K)) :
    sIntegerSubalgebra S =
      (FinitePlace.equivHeightOneSpectrum '' (S : Set (FinitePlace K))).integer K := rfl

/-- The subring $\mathcal{O}_{K, S} \le K$ of $S$-integers of a number field $K$ with respect to a
finite set $S$ of nonarchimedean places, obtained as the underlying subring of
`NumberField.sIntegerSubalgebra`. -/
noncomputable def sIntegerSubring (S : Finset (FinitePlace K)) : Subring K :=
  (sIntegerSubalgebra S).toSubring

/-- Explicit equational unfolding of `NumberField.sIntegerSubring`. -/
lemma sIntegerSubring_def (S : Finset (FinitePlace K)) :
    sIntegerSubring S = (sIntegerSubalgebra S).toSubring := rfl

/-- The $\mathcal{O}_K$-subalgebra $\mathcal{O}_{K, S}$ (`NumberField.sIntegerSubalgebra`) of a
number field $K$ is a Dedekind domain (`TauCeti.RingTheory.DedekindDomain.SInteger.Basic`). -/
instance instIsDedekindDomainSIntegerSubalgebra (S : Finset (FinitePlace K)) :
    IsDedekindDomain (sIntegerSubalgebra S) :=
  inferInstanceAs
    (IsDedekindDomain
      ((FinitePlace.equivHeightOneSpectrum '' (S : Set (FinitePlace K))).integer K))

/-- The $S$-integer subring $\mathcal{O}_{K, S}$ (`NumberField.sIntegerSubring`) of a number field
$K$ is a Dedekind domain. -/
instance instIsDedekindDomainSIntegerSubring (S : Finset (FinitePlace K)) :
    IsDedekindDomain (sIntegerSubring S) :=
  inferInstanceAs (IsDedekindDomain (sIntegerSubalgebra S))

/-- Membership in `NumberField.sIntegerSubalgebra` for a finite set of places $S$ characterizes
elements $x \in K$ satisfying $v(x) \le 1$ at all finite places $v \notin S$. -/
@[simp, grind =]
theorem mem_sIntegerSubalgebra_iff {S : Finset (FinitePlace K)} {x : K} :
    x ∈ sIntegerSubalgebra S ↔ ∀ v : FinitePlace K, v ∉ S → v x ≤ 1 := by
  rw [sIntegerSubalgebra_def, Set.mem_integer_iff,
    FinitePlace.equivHeightOneSpectrum.symm.forall_congr_left]
  simp [FinitePlace.maximalIdeal_inj, valuation_maximalIdeal_le_one_iff]

/-- Membership in `NumberField.sIntegerSubring` for a finite set of places $S$ characterizes
elements $x \in K$ satisfying $v(x) \le 1$ at all finite places $v \notin S$. -/
@[simp, grind =]
theorem mem_sIntegerSubring_iff {S : Finset (FinitePlace K)} {x : K} :
    x ∈ sIntegerSubring S ↔ ∀ v : FinitePlace K, v ∉ S → v x ≤ 1 := by
  rw [sIntegerSubring_def, Subalgebra.mem_toSubring, mem_sIntegerSubalgebra_iff]

/-- Bridge identifying `NumberField.sIntegerSubring` for $S$ with the intersection (`iInf`) of the
valuation subrings of `IsDedekindDomain.HeightOneSpectrum` on $\mathcal{O}_K$ away from the image
of $S$. -/
theorem sIntegerSubring_eq_iInf_valuationSubring (S : Finset (FinitePlace K)) :
    sIntegerSubring S =
      ⨅ w ∉ FinitePlace.equivHeightOneSpectrum '' (S : Set (FinitePlace K)),
        (w.valuation K).valuationSubring.toSubring :=
  Set.integer_eq _ K

/-- For $S = \emptyset$, $\mathcal{O}_{K, \emptyset}$ (`NumberField.sIntegerSubalgebra`) is the
bottom $\mathcal{O}_K$-subalgebra of $K$ (the image of the ring of integers $\mathcal{O}_K$). -/
@[simp]
theorem sIntegerSubalgebra_empty :
    sIntegerSubalgebra (∅ : Finset (FinitePlace K)) = ⊥ := by
  simp [sIntegerSubalgebra_def]

/-- Membership in $\mathcal{O}_{K, \emptyset}$ (`NumberField.sIntegerSubring`) is equivalent to
lying in the image of the ring of integers $\mathcal{O}_K$ under `algebraMap`. -/
theorem mem_sIntegerSubring_empty_iff {x : K} :
    x ∈ sIntegerSubring (∅ : Finset (FinitePlace K)) ↔ x ∈ Set.range (algebraMap (𝓞 K) K) := by
  rw [sIntegerSubring_def, Subalgebra.mem_toSubring, sIntegerSubalgebra_empty, Algebra.mem_bot]

/-- Enlarging the finite set of places $S \subseteq T$ induces an inclusion of $S$-integer subrings
$\mathcal{O}_{K, S} \le \mathcal{O}_{K, T}$. -/
theorem sIntegerSubring_mono {S T : Finset (FinitePlace K)} (hST : S ⊆ T) :
    sIntegerSubring S ≤ sIntegerSubring T := by
  intro x hx
  rw [mem_sIntegerSubring_iff] at hx ⊢
  exact fun v hv ↦ hx v fun hs ↦ hv (hST hs)

/-- Every rational integer $(n : K)$ belongs to $\mathcal{O}_{K, S}$. -/
theorem mem_sIntegerSubring_intCast (S : Finset (FinitePlace K)) (n : ℤ) :
    (n : K) ∈ sIntegerSubring S :=
  intCast_mem (sIntegerSubring S) n

/-- There exists a finite place $v$ of $\mathbb{Q}$ at which $v(2^{-1}) > 1$. -/
theorem exists_finitePlace_rat_gt_one : ∃ v : FinitePlace ℚ, 1 < v (2⁻¹ : ℚ) := by
  by_contra! h
  have hprod := FinitePlace.prod_eq_inv_abs_norm (K := ℚ) (x := 2) (by norm_num)
  have hpos : ∀ v : FinitePlace ℚ, 0 < v (2 : ℚ) :=
    fun v ↦ FinitePlace.pos_iff.mpr (by norm_num)
  have hle : ∀ v : FinitePlace ℚ, 1 ≤ v (2 : ℚ) := fun v ↦ by
    have hv := h v
    rw [map_inv₀] at hv
    exact (inv_le_one₀ (hpos v)).mp hv
  have h1 : 1 ≤ ∏ᶠ v : FinitePlace ℚ, v (2 : ℚ) := one_le_finprod hle
  rw [hprod, Algebra.norm_self] at h1
  norm_num at h1

/-- The rational number $2 \in \mathbb{Q}$ belongs to $\mathcal{O}_{\mathbb{Q}, \emptyset}$. -/
theorem mem_sIntegerSubring_empty_rat_two :
    (2 : ℚ) ∈ sIntegerSubring (∅ : Finset (FinitePlace ℚ)) := by
  exact_mod_cast mem_sIntegerSubring_intCast (∅ : Finset (FinitePlace ℚ)) 2

/-- There exists a rational number $x \in \mathbb{Q}$ belonging to
$\mathcal{O}_{\mathbb{Q}, \emptyset}$ (`NumberField.sIntegerSubring`). -/
theorem exists_mem_sIntegerSubring_rat :
    ∃ x : ℚ, x ∈ sIntegerSubring (∅ : Finset (FinitePlace ℚ)) :=
  ⟨2, mem_sIntegerSubring_empty_rat_two⟩

/-- The rational number $2^{-1} \in \mathbb{Q}$ does not belong to
$\mathcal{O}_{\mathbb{Q}, \emptyset}$. -/
theorem not_mem_sIntegerSubring_empty_rat_inv_two :
    (2⁻¹ : ℚ) ∉ sIntegerSubring (∅ : Finset (FinitePlace ℚ)) := by
  obtain ⟨v, hv⟩ := exists_finitePlace_rat_gt_one
  rw [mem_sIntegerSubring_iff]
  exact fun h ↦ hv.not_ge (h v (Finset.notMem_empty v))

/-- There exists a rational number $x \in \mathbb{Q}$ not belonging to
$\mathcal{O}_{\mathbb{Q}, \emptyset}$ (`NumberField.sIntegerSubring`). -/
theorem exists_not_mem_sIntegerSubring_rat :
    ∃ x : ℚ, x ∉ sIntegerSubring (∅ : Finset (FinitePlace ℚ)) :=
  ⟨2⁻¹, not_mem_sIntegerSubring_empty_rat_inv_two⟩

/-- For any element $x$ of a number field $K$, the set of finite places $v$ of $K$ satisfying
$1 < v(x)$ is finite. -/
theorem finite_setOf_one_lt_apply (x : K) : {v : FinitePlace K | 1 < v x}.Finite := by
  by_cases hx : x = 0
  · subst hx
    refine Set.Finite.subset Set.finite_empty fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, map_zero] at hv
    norm_num at hv
  · exact (FinitePlace.hasFiniteMulSupport hx).subset fun v hv ↦ ne_of_gt hv

/-- The finite set of nonarchimedean places of $K$ at which $x \in K$ has absolute value strictly
greater than $1$. -/
noncomputable def polarPlaces (x : K) : Finset (FinitePlace K) :=
  (finite_setOf_one_lt_apply x).toFinset

/-- Explicit equational unfolding of `NumberField.polarPlaces`. -/
lemma polarPlaces_def (x : K) : polarPlaces x = (finite_setOf_one_lt_apply x).toFinset := rfl

/-- Membership in `NumberField.polarPlaces` for $x \in K$ characterizes places $v$ with
$1 < v(x)$. -/
@[simp, grind =]
theorem mem_polarPlaces_iff {x : K} {v : FinitePlace K} :
    v ∈ polarPlaces x ↔ 1 < v x := by
  simp [polarPlaces_def]

/-- Every element $x \in K$ belongs to the $S$-integer subring (`NumberField.sIntegerSubring`)
for the finite set of polar places of $x$ (`NumberField.polarPlaces`). -/
theorem mem_sIntegerSubring_polarPlaces (x : K) : x ∈ sIntegerSubring (polarPlaces x) := by
  rw [mem_sIntegerSubring_iff]
  intro v hv
  rwa [mem_polarPlaces_iff, not_lt] at hv

/-- Given a finite set $A \subset K$ of field elements and a finite set $P \subset K[X]$ of
polynomials over a number field $K$, `NumberField.enclosingPlaces` on $(A, P)$ is the finite set of
finite places of $K$ where any element of $A$ or any coefficient of any polynomial in $P$ has
absolute value strictly greater than $1$. -/
noncomputable def enclosingPlaces (A : Finset K) (P : Finset K[X]) : Finset (FinitePlace K) := by
  classical
  exact A.biUnion polarPlaces ∪
    P.biUnion fun f ↦ (Finset.range (f.natDegree + 1)).biUnion fun n ↦ polarPlaces (f.coeff n)

/-- Explicit equational unfolding of `NumberField.enclosingPlaces`. -/
lemma enclosingPlaces_def (A : Finset K) (P : Finset K[X]) :
    enclosingPlaces A P = by
      classical
      exact A.biUnion polarPlaces ∪ P.biUnion fun f ↦
        (Finset.range (f.natDegree + 1)).biUnion fun n ↦ polarPlaces (f.coeff n) :=
  rfl

/-- Membership characterization for `NumberField.enclosingPlaces`. -/
@[simp, grind =]
theorem mem_enclosingPlaces_iff {A : Finset K} {P : Finset K[X]} {v : FinitePlace K} :
    v ∈ enclosingPlaces A P ↔
      (∃ x ∈ A, 1 < v x) ∨ ∃ f ∈ P, ∃ n < f.natDegree + 1, 1 < v (f.coeff n) := by
  classical
  simp [enclosingPlaces_def]

/-- Every element $x \in A$ belongs to $\mathcal{O}_{K, S}$ for the enclosing place set $S$ of
$(A, P)$ (`NumberField.enclosingPlaces`). -/
theorem mem_sIntegerSubring_enclosingPlaces_of_mem {A : Finset K} {P : Finset K[X]} {x : K}
    (hx : x ∈ A) :
    x ∈ sIntegerSubring (enclosingPlaces A P) := by
  refine sIntegerSubring_mono (fun v hv ↦ ?_) (mem_sIntegerSubring_polarPlaces x)
  rw [mem_enclosingPlaces_iff]
  exact Or.inl ⟨x, hx, mem_polarPlaces_iff.mp hv⟩

/-- Every coefficient of every $f \in P$ belongs to $\mathcal{O}_{K, S}$ for the enclosing place
set $S$ of $(A, P)$ (`NumberField.enclosingPlaces`). -/
theorem coeff_mem_sIntegerSubring_enclosingPlaces_of_mem {A : Finset K} {P : Finset K[X]}
    {f : K[X]} (hf : f ∈ P) (n : ℕ) :
    f.coeff n ∈ sIntegerSubring (enclosingPlaces A P) := by
  rcases le_or_gt n f.natDegree with hle | hgt
  · refine sIntegerSubring_mono (fun v hv ↦ ?_) (mem_sIntegerSubring_polarPlaces (f.coeff n))
    rw [mem_enclosingPlaces_iff]
    exact Or.inr ⟨f, hf, n, Nat.lt_succ_of_le hle, mem_polarPlaces_iff.mp hv⟩
  · rw [coeff_eq_zero_of_natDegree_lt hgt]
    exact (sIntegerSubring (enclosingPlaces A P)).zero_mem

/-- If all coefficients of $f \in K[X]$ are $S$-integers and $x \in K$ is an $S$-integer, then
$f(x)$ is an $S$-integer. -/
theorem eval_mem_sIntegerSubring {S : Finset (FinitePlace K)} {f : K[X]}
    (hf : ∀ n : ℕ, f.coeff n ∈ sIntegerSubring S) {x : K} (hx : x ∈ sIntegerSubring S) :
    f.eval x ∈ sIntegerSubring S :=
  Polynomial.eval_mem_subring (sIntegerSubring S) hf hx

/-- If all coefficients of $f, g \in K[X]$ are $S$-integers, then all coefficients of $f \circ g$
are $S$-integers. -/
theorem coeff_comp_mem_sIntegerSubring {S : Finset (FinitePlace K)} {f g : K[X]}
    (hf : ∀ n : ℕ, f.coeff n ∈ sIntegerSubring S)
    (hg : ∀ n : ℕ, g.coeff n ∈ sIntegerSubring S) (n : ℕ) :
    (f.comp g).coeff n ∈ sIntegerSubring S :=
  Polynomial.coeff_comp_mem_subring (sIntegerSubring S) hf hg n

/-- For any list $L = [f_1, \dots, f_m]$ of polynomials in $K[X]$ with $S$-integer coefficients and
any $S$-integer $x_0$, evaluating the composite $f_1 \circ \dots \circ f_m$ (`List.foldr` with
`Polynomial.comp` and `Polynomial.X`) at $x_0$ yields an $S$-integer. -/
theorem foldr_eval_mem_sIntegerSubring {S : Finset (FinitePlace K)} {L : List K[X]}
    (hL : ∀ f ∈ L, ∀ n : ℕ, f.coeff n ∈ sIntegerSubring S)
    {x₀ : K} (hx₀ : x₀ ∈ sIntegerSubring S) :
    (L.foldr Polynomial.comp Polynomial.X).eval x₀ ∈ sIntegerSubring S :=
  Polynomial.eval_foldr_comp_mem_subring (sIntegerSubring S) hL hx₀

end NumberField

end SIntegersAndPolynomialOrbits

section SIntegralParameterization

namespace NumberField

open scoped Polynomial

variable {K : Type*} [Field K] [NumberField K]

/-- Left $S$-integral parameterization for a Ghioca–Tucker–Zieve decomposition over $K$: enlarging
any finite set of places $S_0$ to $S_0 \cup S_{\mathrm{enc}}(\emptyset, \{a^{-1}, b^{-1}\})$ sends
every $t \in \mathcal{O}_{K, S}$ under $a^{-1}$ (`Polynomial.linearInv`) into
$\mathcal{O}_{K, S}$. -/
theorem eval_linearInv_mem_sIntegerSubring_left [DecidableEq K] [DecidableEq (FinitePlace K)]
    (S₀ : Finset (FinitePlace K)) (a b : K[X]) {t : K}
    (ht : t ∈ sIntegerSubring (S₀ ∪ enclosingPlaces ∅ {a.linearInv, b.linearInv})) :
    a.linearInv.eval t ∈ sIntegerSubring (S₀ ∪ enclosingPlaces ∅ {a.linearInv, b.linearInv}) := by
  refine eval_mem_sIntegerSubring (fun n ↦ ?_) ht
  exact sIntegerSubring_mono Finset.subset_union_right
    (coeff_mem_sIntegerSubring_enclosingPlaces_of_mem (by simp) n)

/-- Right $S$-integral parameterization for a Ghioca–Tucker–Zieve decomposition over $K$: enlarging
any finite set of places $S_0$ to $S_0 \cup S_{\mathrm{enc}}(\emptyset, \{a^{-1}, b^{-1}\})$ sends
every $t \in \mathcal{O}_{K, S}$ under $b^{-1}$ (`Polynomial.linearInv`) into
$\mathcal{O}_{K, S}$. -/
theorem eval_linearInv_mem_sIntegerSubring_right [DecidableEq K] [DecidableEq (FinitePlace K)]
    (S₀ : Finset (FinitePlace K)) (a b : K[X]) {t : K}
    (ht : t ∈ sIntegerSubring (S₀ ∪ enclosingPlaces ∅ {a.linearInv, b.linearInv})) :
    b.linearInv.eval t ∈ sIntegerSubring (S₀ ∪ enclosingPlaces ∅ {a.linearInv, b.linearInv}) := by
  refine eval_mem_sIntegerSubring (fun n ↦ ?_) ht
  exact sIntegerSubring_mono Finset.subset_union_right
    (coeff_mem_sIntegerSubring_enclosingPlaces_of_mem (by simp) n)

/-- Choice-free $S$-integral preimage parameterization for a Ghioca–Tucker–Zieve decomposition
$F = (E \circ H) \circ a$, $G = ((E \circ c) \circ H) \circ b$ over a number field $K$: whenever a
finite set of places $S$ encloses a finite polynomial set $P \subset K[X]$ containing $a^{-1}$ and
$b^{-1}$ (`Polynomial.linearInv`), any $S$-integral parameters $t_1, t_2 \in \mathcal{O}_{K, S}$
satisfying $H(t_1) = c(H(t_2))$ yield $S$-integral preimages $x = a^{-1}(t_1) \in
\mathcal{O}_{K, S}$ and $y = b^{-1}(t_2) \in \mathcal{O}_{K, S}$ with $F(x) = G(y)$. -/
theorem eval_linearInv_eq_and_mem_sIntegerSubring_of_subset
    {S : Finset (FinitePlace K)} {P : Finset K[X]} {F G E H a b c : K[X]}
    (ha : a.natDegree = 1) (hb : b.natDegree = 1)
    (haP : a.linearInv ∈ P) (hbP : b.linearInv ∈ P)
    (hS : enclosingPlaces ∅ P ⊆ S)
    (hF : F = (E.comp H).comp a) (hG : G = ((E.comp c).comp H).comp b)
    {t₁ t₂ : K} (ht₁ : t₁ ∈ sIntegerSubring S) (ht₂ : t₂ ∈ sIntegerSubring S)
    (ht : H.eval t₁ = c.eval (H.eval t₂)) :
    a.linearInv.eval t₁ ∈ sIntegerSubring S ∧
      b.linearInv.eval t₂ ∈ sIntegerSubring S ∧
      F.eval (a.linearInv.eval t₁) = G.eval (b.linearInv.eval t₂) :=
  ⟨eval_mem_sIntegerSubring
    (fun n ↦ sIntegerSubring_mono hS (coeff_mem_sIntegerSubring_enclosingPlaces_of_mem haP n)) ht₁,
   eval_mem_sIntegerSubring
    (fun n ↦ sIntegerSubring_mono hS (coeff_mem_sIntegerSubring_enclosingPlaces_of_mem hbP n)) ht₂,
   Polynomial.eval_linearInv_eq_of_comp_eq ha hb hF hG ht⟩

/-- $S$-integral preimage parameterization for a Ghioca–Tucker–Zieve decomposition
$F = (E \circ H) \circ a$, $G = ((E \circ c) \circ H) \circ b$ over a number field $K$ with linear
$a, b \in K[X]$: enlarging any finite set of places $S_0$ to
$S := S_0 \cup S_{\mathrm{enc}}(\emptyset, \{a^{-1}, b^{-1}\})$ ensures that for all
$t_1, t_2 \in \mathcal{O}_{K, S}$ with $H(t_1) = c(H(t_2))$, the preimages $x = a^{-1}(t_1)$ and
$y = b^{-1}(t_2)$ lie in $\mathcal{O}_{K, S}$ and satisfy $F(x) = G(y)$. -/
theorem eval_linearInv_eq_and_mem_sIntegerSubring [DecidableEq K] [DecidableEq (FinitePlace K)]
    (S₀ : Finset (FinitePlace K)) {F G E H a b c : K[X]}
    (ha : a.natDegree = 1) (hb : b.natDegree = 1)
    (hF : F = (E.comp H).comp a) (hG : G = ((E.comp c).comp H).comp b)
    {t₁ t₂ : K}
    (ht₁ : t₁ ∈ sIntegerSubring (S₀ ∪ enclosingPlaces ∅ {a.linearInv, b.linearInv}))
    (ht₂ : t₂ ∈ sIntegerSubring (S₀ ∪ enclosingPlaces ∅ {a.linearInv, b.linearInv}))
    (ht : H.eval t₁ = c.eval (H.eval t₂)) :
    a.linearInv.eval t₁ ∈ sIntegerSubring (S₀ ∪ enclosingPlaces ∅ {a.linearInv, b.linearInv}) ∧
      b.linearInv.eval t₂ ∈ sIntegerSubring (S₀ ∪ enclosingPlaces ∅ {a.linearInv, b.linearInv}) ∧
      F.eval (a.linearInv.eval t₁) = G.eval (b.linearInv.eval t₂) :=
  eval_linearInv_eq_and_mem_sIntegerSubring_of_subset ha hb (by simp) (by simp)
    Finset.subset_union_right hF hG ht₁ ht₂ ht

end NumberField

end SIntegralParameterization

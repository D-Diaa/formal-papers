module

public import PaperLib.Algebra.Tropical.Amoeba
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Multivariate Laurent Polynomial Torus Zero Existence

This module proves that every multivariate Laurent polynomial with at least two nonzero terms over
an algebraically closed field vanishes at a point of the algebraic torus, via Kronecker base-$B$
monomial specialization to a univariate Laurent polynomial:

1. **Integer-Lattice Hyperplane Avoidance (`Finsupp.exists_int_pairing_injOn`)**:
   Every finite set $T \subset \iota \to_0 \mathbb{Z}$ of integer exponent vectors is separated by
   a linear functional $\alpha \mapsto \sum_i \alpha_i r_i$ for an explicit weight vector
   $r : \iota \to \mathbb{Z}$ constructed via base-$B$ Kronecker substitution on the finite union
   of supports of $T$.
2. **Unit-Tuple Evaluation and Monomial Specialization**:
   Over any commutative semiring $R$, `AddMonoidAlgebra.laurentEvalUnits f u` evaluates
   $f \in R[\mathbb{Z}^{(\iota)}]$ at a unit tuple $u : \iota \to R^\times$, agreeing with
   `AddMonoidAlgebra.laurentEval` over $\mathbb{C}$
   (`AddMonoidAlgebra.laurentEvalUnits_eq_laurentEval`).
   The monomial specialization homomorphism
   `AddMonoidAlgebra.laurentSpecialize r : AddMonoidAlgebra R (ι →₀ ℤ) →+* LaurentPolynomial R`
   satisfies `AddMonoidAlgebra.laurentEvalUnits_zpow_eq_eval`, preserving support cardinality
   whenever $\alpha \mapsto \sum_i \alpha_i r_i$ is injective on $\mathrm{supp}(f)$.
3. **Univariate and Multivariate Torus Zero Existence**:
   Over any algebraically closed field $K$, shifting a univariate Laurent polynomial
   $q \in K[T, T^{-1}]$ with $|\mathrm{supp}(q)| \ge 2$ by $T^{-\min \mathrm{supp}(q)}$ produces a
   nonconstant polynomial with nonzero constant term, yielding a unit root
   (`LaurentPolynomial.exists_unit_root_of_two_le_card_support`). Combining this with Kronecker
   separation yields a torus zero for every multivariate Laurent polynomial with at least two
   nonzero terms (`AddMonoidAlgebra.exists_laurentEvalUnits_eq_zero_of_two_le_card_support`), and
   over $\mathbb{C}$ gives `AddMonoidAlgebra.exists_mem_torusZeroLocus_of_two_le_card_support` and
   `AddMonoidAlgebra.nonempty_torusZeroLocus_of_two_le_card_support`.
4. **Sharpness**:
   Nonzero monomials have empty torus zero locus
   (`AddMonoidAlgebra.torusZeroLocus_single_eq_empty`), showing that the hypothesis of at least
   two nonzero terms is sharp.

## Main declarations

* `Finsupp.exists_int_pairing_injOn`
* `AddMonoidAlgebra.laurentEvalUnits`, `AddMonoidAlgebra.laurentEvalUnits_eq_laurentEval`
* `AddMonoidAlgebra.laurentSpecialize`, `AddMonoidAlgebra.coeff_laurentSpecialize_of_injOn`,
  `AddMonoidAlgebra.card_support_laurentSpecialize_of_injOn`,
  `AddMonoidAlgebra.laurentEvalUnits_zpow_eq_eval`
* `LaurentPolynomial.exists_unit_root_of_two_le_card_support`
* `AddMonoidAlgebra.exists_laurentEvalUnits_eq_zero_of_two_le_card_support`
* `AddMonoidAlgebra.exists_mem_torusZeroLocus_of_two_le_card_support`,
  `AddMonoidAlgebra.nonempty_torusZeroLocus_of_two_le_card_support`
* `AddMonoidAlgebra.torusZeroLocus_single_eq_empty`
-/

open scoped Finset

/-! ### Integer-lattice exponent separation via Kronecker substitution -/

namespace Finsupp

private theorem geometric_bound_lt_pow (M : ℕ) (j : ℕ) :
    ∑ l ∈ Finset.range j, (2 * (M : ℤ)) * (2 * (M : ℤ) + 1) ^ l < (2 * (M : ℤ) + 1) ^ j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : (2 * (M : ℤ) + 1) ^ (k + 1) =
        (2 * (M : ℤ) + 1) ^ k + (2 * (M : ℤ)) * (2 * (M : ℤ) + 1) ^ k := by
      rw [pow_succ']
      ring
    linarith

/-- **Kronecker Exponent Separation**: for any finite set `T : Finset (ι →₀ ℤ)` of integer exponent
vectors, there exists a weight function `r : ι → ℤ` such that the linear pairing
`α ↦ α.sum (fun i m ↦ m * r i)` is injective on `T`. -/
public theorem exists_int_pairing_injOn {ι : Type*} (T : Finset (ι →₀ ℤ)) :
    ∃ r : ι → ℤ, Set.InjOn (fun α : ι →₀ ℤ ↦ α.sum (fun i m ↦ m * r i)) (T : Set (ι →₀ ℤ)) := by
  classical
  let S : Finset ι := T.biUnion Finsupp.support
  let e : Fin S.card ≃ S := S.equivFin.symm
  let M : ℕ := T.sup fun α ↦ S.sup fun i ↦ (α i).natAbs
  let B : ℤ := 2 * (M : ℤ) + 1
  have hB_pos : 0 < B := by positivity
  let r : ι → ℤ := fun i ↦ if hi : i ∈ S then B ^ (S.equivFin ⟨i, hi⟩ : ℕ) else 0
  have hsum_eq : ∀ α ∈ T,
      α.sum (fun i m ↦ m * r i) = ∑ j : Fin S.card, α (e j) * B ^ (j : ℕ) := by
    intro α hα
    have hsub : α.support ⊆ S := Finset.subset_biUnion_of_mem Finsupp.support hα
    rw [Finsupp.sum_of_support_subset α hsub (fun i m ↦ m * r i) (fun _ _ ↦ zero_mul _)]
    rw [← Finset.sum_coe_sort S (fun x ↦ α x * r x)]
    refine Fintype.sum_equiv e.symm _ _ fun x ↦ ?_
    have heq : e (e.symm x) = x := e.apply_symm_apply x
    have hrx : r x = B ^ ((e.symm x : Fin S.card) : ℕ) := by
      simp [r, x.2, e]
    rw [heq, hrx]
  have hbound : ∀ α ∈ T, ∀ i ∈ S, |α i| ≤ (M : ℤ) := by
    intro α hα i hi
    have h1 : (α i).natAbs ≤ S.sup fun k ↦ (α k).natAbs :=
      Finset.le_sup (f := fun k ↦ (α k).natAbs) hi
    have h2 : (S.sup fun k ↦ (α k).natAbs) ≤ M :=
      Finset.le_sup (f := fun γ ↦ S.sup fun k ↦ (γ k).natAbs) hα
    rw [← Int.natCast_natAbs]
    exact Nat.cast_le.mpr (h1.trans h2)
  refine ⟨r, ?_⟩
  intro α hα β hβ heq
  change α.sum (fun i m ↦ m * r i) = β.sum (fun i m ↦ m * r i) at heq
  rw [hsum_eq α hα, hsum_eq β hβ] at heq
  by_contra hne
  have hdiff_ne : ∃ j : Fin S.card, α (e j) ≠ β (e j) := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    by_cases hi : i ∈ S
    · simpa [e] using hall (S.equivFin ⟨i, hi⟩)
    · have hα0 : α i = 0 := by
        rw [← Finsupp.notMem_support_iff]
        exact fun hmem ↦ hi (Finset.mem_biUnion.mpr ⟨α, hα, hmem⟩)
      have hβ0 : β i = 0 := by
        rw [← Finsupp.notMem_support_iff]
        exact fun hmem ↦ hi (Finset.mem_biUnion.mpr ⟨β, hβ, hmem⟩)
      rw [hα0, hβ0]
  let D : Finset (Fin S.card) := Finset.univ.filter fun j ↦ α (e j) ≠ β (e j)
  have hD_ne : D.Nonempty := by
    rcases hdiff_ne with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ : Fin S.card := D.max' hD_ne
  have hj₀_mem : j₀ ∈ D := Finset.max'_mem D hD_ne
  have hj₀_ne : α (e j₀) ≠ β (e j₀) := (Finset.mem_filter.mp hj₀_mem).2
  have hsum_zero : ∑ j : Fin S.card, (α (e j) - β (e j)) * B ^ (j : ℕ) = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr heq
  let L : Finset (Fin S.card) := Finset.univ.filter fun j ↦ j < j₀
  have hsplit : ∑ j : Fin S.card, (α (e j) - β (e j)) * B ^ (j : ℕ) =
      (α (e j₀) - β (e j₀)) * B ^ (j₀ : ℕ) +
        ∑ j ∈ L, (α (e j) - β (e j)) * B ^ (j : ℕ) := by
    have hsub_le : ∀ j ∈ (Finset.univ : Finset (Fin S.card)),
        j ∉ insert j₀ L → (α (e j) - β (e j)) * B ^ (j : ℕ) = 0 := by
      intro j _ hj_not
      simp only [Finset.mem_insert, L, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_lt] at hj_not
      have hgt : j₀ < j := lt_of_le_of_ne hj_not.2 (Ne.symm hj_not.1)
      have hnotD : j ∉ D := fun hjD ↦ not_lt_of_ge (Finset.le_max' D j hjD) hgt
      have hEq : α (e j) = β (e j) := by
        by_contra hne_j
        exact hnotD (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩)
      rw [hEq, sub_self, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (insert j₀ L)) hsub_le]
    have hj₀_not_L : j₀ ∉ L := by simp [L]
    rw [Finset.sum_insert hj₀_not_L]
  have hterm_eq :
      (α (e j₀) - β (e j₀)) * B ^ (j₀ : ℕ) = -∑ j ∈ L, (α (e j) - β (e j)) * B ^ (j : ℕ) := by
    linarith [hsum_zero, hsplit]
  have hge : B ^ (j₀ : ℕ) ≤ |(α (e j₀) - β (e j₀)) * B ^ (j₀ : ℕ)| := by
    rw [abs_mul, abs_of_pos (pow_pos hB_pos _)]
    have hone : (1 : ℤ) ≤ |α (e j₀) - β (e j₀)| :=
      Int.one_le_abs (sub_ne_zero.mpr hj₀_ne)
    nlinarith [pow_pos hB_pos (j₀ : ℕ)]
  have hle_sum : |(α (e j₀) - β (e j₀)) * B ^ (j₀ : ℕ)| ≤
      ∑ j ∈ L, (2 * (M : ℤ)) * B ^ (j : ℕ) := by
    rw [hterm_eq, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, abs_of_pos (pow_pos hB_pos _)]
    have habs : |α (e j) - β (e j)| ≤ 2 * (M : ℤ) := by
      have h1 := hbound α hα (e j) (e j).2
      have h2 := hbound β hβ (e j) (e j).2
      have htri := abs_sub (α (e j)) (β (e j))
      linarith
    exact mul_le_mul_of_nonneg_right habs (pow_nonneg hB_pos.le _)
  have hsum_range :
      ∑ j ∈ L, (2 * (M : ℤ)) * B ^ (j : ℕ) =
        ∑ l ∈ Finset.range (j₀ : ℕ), (2 * (M : ℤ)) * B ^ l := by
    refine Finset.sum_nbij (fun j : Fin S.card ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ hval
      exact Fin.ext hval
    · intro l hl
      have hl_lt : l < (j₀ : ℕ) := Finset.mem_range.mp hl
      refine ⟨⟨l, lt_trans hl_lt j₀.2⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl_lt⟩
    · intro _ _
      rfl
  have hlt : ∑ l ∈ Finset.range (j₀ : ℕ), (2 * (M : ℤ)) * B ^ l < B ^ (j₀ : ℕ) :=
    geometric_bound_lt_pow M (j₀ : ℕ)
  linarith [hge, hle_sum, hsum_range, hlt]

end Finsupp

/-! ### Unit-tuple Laurent evaluation and monomial specialization -/

namespace AddMonoidAlgebra

section LaurentEvalUnits

variable {R ι : Type*}

/-- Evaluates a multivariate Laurent polynomial `f : AddMonoidAlgebra R (ι →₀ ℤ)` at a tuple of
units `u : ι → Rˣ` via $\sum_\alpha c_\alpha \prod_i u_i^{\alpha_i}$. -/
@[expose]
public def laurentEvalUnits [CommSemiring R] (f : AddMonoidAlgebra R (ι →₀ ℤ))
    (u : ι → Rˣ) : R :=
  f.coeff.sum fun α c ↦ c * α.prod fun i m ↦ ((u i ^ m : Rˣ) : R)

/-- Explicit defining formula for `AddMonoidAlgebra.laurentEvalUnits`. -/
public theorem laurentEvalUnits_def [CommSemiring R] (f : AddMonoidAlgebra R (ι →₀ ℤ))
    (u : ι → Rˣ) :
    f.laurentEvalUnits u = f.coeff.sum fun α c ↦ c * α.prod fun i m ↦ ((u i ^ m : Rˣ) : R) := rfl

/-- Evaluating the zero Laurent polynomial at a unit tuple yields `0`. -/
@[simp, grind =] public theorem laurentEvalUnits_zero [CommSemiring R] (u : ι → Rˣ) :
    laurentEvalUnits (0 : AddMonoidAlgebra R (ι →₀ ℤ)) u = 0 := by
  simp [laurentEvalUnits]

/-- Evaluating a Laurent monomial `single α c` at a unit tuple `u` yields
`c * α.prod (fun i m ↦ ((u i ^ m : Rˣ) : R))`. -/
@[simp, grind =] public theorem laurentEvalUnits_single [CommSemiring R] (α : ι →₀ ℤ) (c : R)
    (u : ι → Rˣ) :
    laurentEvalUnits (single α c) u = c * α.prod fun i m ↦ ((u i ^ m : Rˣ) : R) := by
  rw [laurentEvalUnits, coeff_single, Finsupp.sum_single_index (by simp)]

/-- Evaluating the unit Laurent polynomial `1` at any unit tuple yields `1`. -/
@[simp, grind =] public theorem laurentEvalUnits_one [CommSemiring R] (u : ι → Rˣ) :
    laurentEvalUnits (1 : AddMonoidAlgebra R (ι →₀ ℤ)) u = 1 := by
  rw [one_def, laurentEvalUnits_single, Finsupp.prod_zero_index, mul_one]

/-- Additivity of `AddMonoidAlgebra.laurentEvalUnits` in the Laurent polynomial argument. -/
@[simp, grind =] public theorem laurentEvalUnits_add [CommSemiring R]
    (f g : AddMonoidAlgebra R (ι →₀ ℤ)) (u : ι → Rˣ) :
    (f + g).laurentEvalUnits u = f.laurentEvalUnits u + g.laurentEvalUnits u := by
  rw [laurentEvalUnits, laurentEvalUnits, laurentEvalUnits, coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Negation compatibility of `AddMonoidAlgebra.laurentEvalUnits`. -/
@[simp, grind =] public theorem laurentEvalUnits_neg [CommRing R]
    (f : AddMonoidAlgebra R (ι →₀ ℤ)) (u : ι → Rˣ) :
    (-f).laurentEvalUnits u = -(f.laurentEvalUnits u) := by
  have h : (f + -f).laurentEvalUnits u = 0 := by rw [add_neg_cancel, laurentEvalUnits_zero]
  rw [laurentEvalUnits_add] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Subtraction compatibility of `AddMonoidAlgebra.laurentEvalUnits`. -/
@[simp, grind =] public theorem laurentEvalUnits_sub [CommRing R]
    (f g : AddMonoidAlgebra R (ι →₀ ℤ)) (u : ι → Rˣ) :
    (f - g).laurentEvalUnits u = f.laurentEvalUnits u - g.laurentEvalUnits u := by
  rw [sub_eq_add_neg, laurentEvalUnits_add, laurentEvalUnits_neg, ← sub_eq_add_neg]

/-- Multiplicativity of `AddMonoidAlgebra.laurentEvalUnits` in the Laurent polynomial argument. -/
@[simp, grind =] public theorem laurentEvalUnits_mul [CommSemiring R]
    (f g : AddMonoidAlgebra R (ι →₀ ℤ)) (u : ι → Rˣ) :
    (f * g).laurentEvalUnits u = f.laurentEvalUnits u * g.laurentEvalUnits u := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ => simp [add_mul, hf₁, hf₂]
  | single α c =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ hg₁ hg₂ => simp [mul_add, hg₁, hg₂]
    | single β d =>
      rw [single_mul_single, laurentEvalUnits_single, laurentEvalUnits_single,
        laurentEvalUnits_single]
      have hprod : (α + β).prod (fun i m ↦ ((u i ^ m : Rˣ) : R)) =
          α.prod (fun i m ↦ ((u i ^ m : Rˣ) : R)) * β.prod (fun i m ↦ ((u i ^ m : Rˣ) : R)) :=
        Finsupp.prod_add_index' (fun i ↦ by simp) (fun i m₁ m₂ ↦ by rw [zpow_add, Units.val_mul])
      rw [hprod]
      exact mul_mul_mul_comm c d _ _

/-- Over $\mathbb{C}$, `AddMonoidAlgebra.laurentEvalUnits` agrees with
`AddMonoidAlgebra.laurentEval` evaluated at the coerced tuple `fun i ↦ (u i : ℂ)`. -/
public theorem laurentEvalUnits_eq_laurentEval (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (u : ι → ℂˣ) :
    f.laurentEvalUnits u = f.laurentEval fun i ↦ (u i : ℂ) := by
  rw [laurentEvalUnits_def, laurentEval_def]
  refine Finsupp.sum_congr fun α _ ↦ ?_
  congr 1
  refine Finsupp.prod_congr fun i _ ↦ ?_
  exact Units.val_zpow_eq_zpow_val (u i) (α i)

end LaurentEvalUnits

section LaurentSpecialize

variable {R ι : Type*}

/-- **Monomial Specialization Homomorphism**: given integer weights `r : ι → ℤ`, the ring
homomorphism `AddMonoidAlgebra R (ι →₀ ℤ) →+* LaurentPolynomial R` sending each monomial
`single α c` to `LaurentPolynomial.C c * LaurentPolynomial.T (α.sum fun i m ↦ m * r i)`. -/
noncomputable def laurentSpecialize [Semiring R] (r : ι → ℤ) :
    AddMonoidAlgebra R (ι →₀ ℤ) →+* LaurentPolynomial R :=
  mapDomainRingHom R (Finsupp.liftAddHom fun i ↦ AddMonoidHom.mulRight (r i))

/-- Explicit defining formula for `AddMonoidAlgebra.laurentSpecialize`. -/
theorem laurentSpecialize_def [Semiring R] (r : ι → ℤ) (f : AddMonoidAlgebra R (ι →₀ ℤ)) :
    laurentSpecialize r f = mapDomain (fun α : ι →₀ ℤ ↦ α.sum fun i m ↦ m * r i) f := by
  rw [laurentSpecialize, mapDomainRingHom_apply]
  rfl

/-- Coefficient `Finsupp` formula for `AddMonoidAlgebra.laurentSpecialize`. -/
theorem coeff_laurentSpecialize [Semiring R] (r : ι → ℤ) (f : AddMonoidAlgebra R (ι →₀ ℤ)) :
    (laurentSpecialize r f).coeff =
      f.coeff.mapDomain fun α : ι →₀ ℤ ↦ α.sum fun i m ↦ m * r i := by
  rw [laurentSpecialize_def]
  rfl

/-- Specialization of a single multivariate Laurent monomial `single α c` yields
`LaurentPolynomial.C c * LaurentPolynomial.T (α.sum fun i m ↦ m * r i)`. -/
@[simp, grind =] theorem laurentSpecialize_single [Semiring R] (r : ι → ℤ) (α : ι →₀ ℤ) (c : R) :
    laurentSpecialize r (single α c) =
      LaurentPolynomial.C c * LaurentPolynomial.T (α.sum fun i m ↦ m * r i) := by
  rw [laurentSpecialize_def, mapDomain_single, LaurentPolynomial.single_eq_C_mul_T]

/-- When `α ↦ α.sum (fun i m ↦ m * r i)` is injective on `f.coeff.support`, specialization
preserves each coefficient in the support. -/
theorem coeff_laurentSpecialize_of_injOn [Semiring R] (r : ι → ℤ)
    {f : AddMonoidAlgebra R (ι →₀ ℤ)}
    (hinj : Set.InjOn (fun α : ι →₀ ℤ ↦ α.sum fun i m ↦ m * r i)
      (f.coeff.support : Set (ι →₀ ℤ)))
    {α : ι →₀ ℤ} (hα : α ∈ f.coeff.support) :
    (laurentSpecialize r f).coeff (α.sum fun i m ↦ m * r i) = f.coeff α := by
  rw [coeff_laurentSpecialize]
  exact Finsupp.mapDomain_apply' (f.coeff.support : Set (ι →₀ ℤ)) f.coeff Set.Subset.rfl hinj hα

/-- When `α ↦ α.sum (fun i m ↦ m * r i)` is injective on `f.coeff.support`, the support of
`laurentSpecialize r f` is the image of `f.coeff.support`. -/
theorem support_coeff_laurentSpecialize_of_injOn [Semiring R] (r : ι → ℤ)
    {f : AddMonoidAlgebra R (ι →₀ ℤ)}
    (hinj : Set.InjOn (fun α : ι →₀ ℤ ↦ α.sum fun i m ↦ m * r i)
      (f.coeff.support : Set (ι →₀ ℤ))) :
    (laurentSpecialize r f).coeff.support =
      f.coeff.support.image fun α : ι →₀ ℤ ↦ α.sum fun i m ↦ m * r i := by
  rw [coeff_laurentSpecialize]
  exact Finsupp.mapDomain_support_of_injOn f.coeff hinj

/-- When `α ↦ α.sum (fun i m ↦ m * r i)` is injective on `f.coeff.support`, specialization
preserves the support cardinality. -/
theorem card_support_laurentSpecialize_of_injOn [Semiring R] (r : ι → ℤ)
    {f : AddMonoidAlgebra R (ι →₀ ℤ)}
    (hinj : Set.InjOn (fun α : ι →₀ ℤ ↦ α.sum fun i m ↦ m * r i)
      (f.coeff.support : Set (ι →₀ ℤ))) :
    (laurentSpecialize r f).coeff.support.card = f.coeff.support.card := by
  rw [support_coeff_laurentSpecialize_of_injOn r hinj, Finset.card_image_of_injOn hinj]

/-- Evaluating a multivariate Laurent polynomial `f` along the one-parameter subgroup
`i ↦ u ^ r i` equals univariate Laurent evaluation `TauCeti.laurentEval u` of the specialization
`laurentSpecialize r f`. -/
theorem laurentEvalUnits_zpow_eq_eval [CommSemiring R] (f : AddMonoidAlgebra R (ι →₀ ℤ))
    (r : ι → ℤ) (u : Rˣ) :
    f.laurentEvalUnits (fun i ↦ u ^ r i) = TauCeti.laurentEval u (laurentSpecialize r f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ => simp [hf₁, hf₂]
  | single α c =>
    rw [laurentEvalUnits_single, laurentSpecialize_single, map_mul,
      AlgHom.apply_laurentPolynomial_C, TauCeti.laurentEval_T, Algebra.algebraMap_self,
      RingHom.id_apply]
    congr 1
    have hpow : α.prod (fun i m ↦ (((u ^ r i) ^ m : Rˣ) : R)) =
        ((u ^ (α.sum fun i m ↦ m * r i) : Rˣ) : R) := by
      induction α using Finsupp.induction_linear with
      | zero => simp
      | add α₁ α₂ h₁ h₂ =>
        rw [Finsupp.prod_add_index' (fun _ ↦ by simp)
          (fun _ _ _ ↦ by rw [zpow_add, Units.val_mul]),
          Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
          zpow_add, Units.val_mul, h₁, h₂]
      | single i m =>
        rw [Finsupp.prod_single_index (by simp), Finsupp.sum_single_index (zero_mul _),
          ← zpow_mul, mul_comm]
    exact hpow

end LaurentSpecialize

end AddMonoidAlgebra

/-! ### Univariate and multivariate torus zero existence over algebraically closed fields -/

namespace LaurentPolynomial

/-- **Univariate Laurent Torus Zero Existence**: over an algebraically closed field $K$, every
univariate Laurent polynomial `q : LaurentPolynomial K` with at least two nonzero terms admits a
unit root `u : Kˣ` satisfying `TauCeti.laurentEval u q = 0`. -/
theorem exists_unit_root_of_two_le_card_support {K : Type*} [Field K] [IsAlgClosed K]
    {q : LaurentPolynomial K} (hq : 2 ≤ q.coeff.support.card) :
    ∃ u : Kˣ, TauCeti.laurentEval u q = 0 := by
  have hne : q.coeff.support.Nonempty := Finset.card_pos.mp (by omega)
  let m : ℤ := q.coeff.support.min' hne
  let M : ℤ := q.coeff.support.max' hne
  have hm_mem : m ∈ q.coeff.support := Finset.min'_mem _ hne
  have hM_mem : M ∈ q.coeff.support := Finset.max'_mem _ hne
  have hm_le : ∀ n ∈ q.coeff.support, m ≤ n := fun n hn ↦ Finset.min'_le _ n hn
  have hm_lt_M : m < M := by
    refine lt_of_le_of_ne (hm_le M hM_mem) ?_
    intro hEq
    have hsub : q.coeff.support ⊆ {m} := by
      intro n hn
      have h1 : m ≤ n := hm_le n hn
      have h2 : n ≤ M := Finset.le_max' _ n hn
      rw [Finset.mem_singleton]
      omega
    have hle1 : q.coeff.support.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  let p : Polynomial K :=
    ∑ n ∈ q.coeff.support, Polynomial.C (q.coeff n) * Polynomial.X ^ (n - m).toNat
  have htoLaurent : Polynomial.toLaurent p = q * T (-m) := by
    rw [map_sum]
    have hq_eq : q = ∑ n ∈ q.coeff.support, C (q.coeff n) * T n := by
      ext k
      simp_rw [← single_eq_C_mul_T]
      rw [AddMonoidAlgebra.coeff_sum]
      simp_rw [AddMonoidAlgebra.coeff_single, Finset.sum_apply', Finsupp.single_apply]
      by_cases hk : k ∈ q.coeff.support
      · rw [Finset.sum_eq_single k]
        · exact (ite_eq_left rfl).symm
        · intro n _ hnk; exact ite_eq_right hnk
        · intro hnot; exact absurd hk hnot
      · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hk]
        intro n hn
        have hnk : n ≠ k := fun h ↦ hk (h ▸ hn)
        exact ite_eq_right hnk
    conv_rhs => rw [hq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Polynomial.toLaurent_C_mul_X_pow, mul_T_assoc,
      Int.toNat_of_nonneg (sub_nonneg.mpr (hm_le n hn)), sub_eq_add_neg]
  have hp_coeff : ∀ k : ℕ, p.coeff k = q.coeff (m + k) := by
    intro k
    change (∑ n ∈ q.coeff.support,
        Polynomial.C (q.coeff n) * Polynomial.X ^ (n - m).toNat).coeff k = q.coeff (m + k)
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hmk : m + (k : ℤ) ∈ q.coeff.support
    · rw [Finset.sum_eq_single (m + (k : ℤ))]
      · simp
      · intro n hn hne_n
        have hne_nat : (n - m).toNat ≠ k := by
          intro heq_nat
          apply hne_n
          have hnn : 0 ≤ n - m := sub_nonneg.mpr (hm_le n hn)
          omega
        exact ite_eq_right hne_nat.symm
      · intro hnot; exact absurd hmk hnot
    · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmk]
      intro n hn
      have hne_nat : (n - m).toNat ≠ k := by
        intro heq_nat
        apply hmk
        have hnn : 0 ≤ n - m := sub_nonneg.mpr (hm_le n hn)
        have hn_eq : m + (k : ℤ) = n := by omega
        rwa [hn_eq]
      exact ite_eq_right hne_nat.symm
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [hp_coeff 0, Nat.cast_zero, add_zero]
    exact Finsupp.mem_support_iff.mp hm_mem
  have hpos_k : 0 < (M - m).toNat := by omega
  have hpM : p.coeff (M - m).toNat ≠ 0 := by
    rw [hp_coeff (M - m).toNat, Int.toNat_of_nonneg (by omega), add_sub_cancel]
    exact Finsupp.mem_support_iff.mp hM_mem
  have hdeg_pos : 0 < p.natDegree := lt_of_lt_of_le hpos_k (Polynomial.le_natDegree_of_ne_zero hpM)
  have hdeg_ne : p.degree ≠ 0 := by
    intro hdeg0
    have hnat0 : p.natDegree = 0 := by
      rw [Polynomial.natDegree, hdeg0]
      rfl
    omega
  obtain ⟨a, ha_root⟩ := IsAlgClosed.exists_root p hdeg_ne
  have ha_ne : a ≠ 0 := by
    intro ha0
    have heval0 : Polynomial.eval 0 p = 0 := ha0 ▸ ha_root.eq_zero
    rw [← Polynomial.coeff_zero_eq_eval_zero] at heval0
    exact hp0 heval0
  let u : Kˣ := Units.mk0 a ha_ne
  refine ⟨u, ?_⟩
  have heval_toL : TauCeti.laurentEval u (Polynomial.toLaurent p) = 0 := by
    rw [TauCeti.laurentEval_eq_eval₂, eval₂_toLaurent]
    exact ha_root.eq_zero
  rw [htoLaurent, map_mul, TauCeti.laurentEval_T] at heval_toL
  exact (mul_eq_zero.mp heval_toL).resolve_right (Units.ne_zero _)

end LaurentPolynomial

namespace AddMonoidAlgebra

/-- **Multivariate Laurent Torus Zero Existence over Algebraically Closed Fields**: for any
algebraically closed field $K$ and any Laurent polynomial `f : AddMonoidAlgebra K (ι →₀ ℤ)` with
at least two nonzero terms (`2 ≤ f.coeff.support.card`), there exists a unit tuple `u : ι → Kˣ`
with `f.laurentEvalUnits u = 0`. -/
theorem exists_laurentEvalUnits_eq_zero_of_two_le_card_support {K ι : Type*}
    [Field K] [IsAlgClosed K] {f : AddMonoidAlgebra K (ι →₀ ℤ)}
    (hf : 2 ≤ f.coeff.support.card) :
    ∃ u : ι → Kˣ, f.laurentEvalUnits u = 0 := by
  obtain ⟨r, hinj⟩ := Finsupp.exists_int_pairing_injOn f.coeff.support
  have hq : 2 ≤ (laurentSpecialize r f).coeff.support.card := by
    rw [card_support_laurentSpecialize_of_injOn r hinj]
    exact hf
  obtain ⟨u, hu⟩ := LaurentPolynomial.exists_unit_root_of_two_le_card_support hq
  exact ⟨fun i ↦ u ^ r i, (laurentEvalUnits_zpow_eq_eval f r u).trans hu⟩

/-- **Complex Multivariate Laurent Torus Zero Existence**: every complex Laurent polynomial
`f : AddMonoidAlgebra ℂ (ι →₀ ℤ)` with at least two nonzero terms vanishes at a point of
`Complex.algebraicTorus ι`. -/
theorem exists_mem_torusZeroLocus_of_two_le_card_support {ι : Type*}
    {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} (hf : 2 ≤ f.coeff.support.card) :
    ∃ z ∈ Complex.algebraicTorus ι, f.laurentEval z = 0 := by
  obtain ⟨u, hu⟩ := exists_laurentEvalUnits_eq_zero_of_two_le_card_support hf
  exact ⟨fun i ↦ (u i : ℂ), fun i ↦ Units.ne_zero (u i),
    (laurentEvalUnits_eq_laurentEval f u).symm.trans hu⟩

/-- Every complex Laurent polynomial `f : AddMonoidAlgebra ℂ (ι →₀ ℤ)` with at least two nonzero
terms has a nonempty torus zero locus `torusZeroLocus {f}`. -/
theorem nonempty_torusZeroLocus_of_two_le_card_support {ι : Type*}
    {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} (hf : 2 ≤ f.coeff.support.card) :
    (torusZeroLocus ({f} : Set _)).Nonempty := by
  obtain ⟨z, hzT, hfz⟩ := exists_mem_torusZeroLocus_of_two_le_card_support hf
  refine ⟨z, mem_torusZeroLocus_iff.mpr ⟨hzT, ?_⟩⟩
  rintro g rfl
  exact hfz

/-! ### Sharpness and non-vacuity witnesses -/

/-- **Monomial Sharpness**: a nonzero Laurent monomial `single α c` has empty torus zero locus,
showing that the hypothesis `2 ≤ f.coeff.support.card` in
`exists_mem_torusZeroLocus_of_two_le_card_support` is sharp. -/
theorem torusZeroLocus_single_eq_empty {ι : Type*} (α : ι →₀ ℤ) {c : ℂ} (hc : c ≠ 0) :
    torusZeroLocus ({single α c} : Set _) = ∅ := by
  ext z
  simp only [mem_torusZeroLocus_iff, Set.mem_singleton_iff, forall_eq, laurentEval_single,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hzT hzero
  have hprod : α.prod (fun i m ↦ (z i) ^ m) ≠ 0 := by
    rw [Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (hzT i)
  exact mul_ne_zero hc hprod hzero

/-- Positive witness on `Fin 2 →₀ ℤ`: the binomial $1 - Z_0 \in \mathbb{C}[\mathbb{Z}^2]$ has
support cardinality $2$ and vanishes at $(1, 1) \in (\mathbb{C}^\times)^2$. -/
theorem exists_mem_torusZeroLocus_binomial_fin_two :
    ∃ f : AddMonoidAlgebra ℂ (Fin 2 →₀ ℤ),
      2 ≤ f.coeff.support.card ∧ ∃ z ∈ Complex.algebraicTorus (Fin 2), f.laurentEval z = 0 := by
  classical
  let e₀ : Fin 2 →₀ ℤ := Finsupp.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := Finsupp.ext_iff.mp h 0
    simp [e₀] at this
  let f : AddMonoidAlgebra ℂ (Fin 2 →₀ ℤ) := single 0 1 + single e₀ (-1)
  have hf_supp : f.coeff.support = {0, e₀} := by
    ext α
    simp only [f, coeff_add, coeff_single, Finsupp.mem_support_iff, Finsupp.add_apply,
      Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne α 0 with rfl | h0
    · simp [he₀_ne]
    · rcases eq_or_ne α e₀ with rfl | h1
      · simp [h0.symm]
      · simp [h0, h1, h0.symm, h1.symm]
  have hcard : 2 ≤ f.coeff.support.card := by
    rw [hf_supp, Finset.card_pair he₀_ne.symm]
  refine ⟨f, hcard, 1, Complex.one_mem_algebraicTorus, ?_⟩
  rw [show f = single 0 1 + single e₀ (-1) from rfl, laurentEval_add, laurentEval_single,
    laurentEval_single]
  simp [e₀]

/-- Negative sharpness witness on `Fin 2 →₀ ℤ`: the monomial $2 Z_0 \in \mathbb{C}[\mathbb{Z}^2]$
has support cardinality $1$ and empty torus zero locus. -/
theorem exists_card_support_eq_one_torusZeroLocus_empty_fin_two :
    ∃ f : AddMonoidAlgebra ℂ (Fin 2 →₀ ℤ),
      f.coeff.support.card = 1 ∧ torusZeroLocus ({f} : Set _) = ∅ := by
  let e₀ : Fin 2 →₀ ℤ := Finsupp.single 0 1
  refine ⟨single e₀ (2 : ℂ), ?_, torusZeroLocus_single_eq_empty e₀ (by norm_num)⟩
  rw [coeff_single, Finsupp.support_single e₀ (by norm_num), Finset.card_singleton]

end AddMonoidAlgebra

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.MvPolynomial.VarDeletion

import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
import PaperLib.RingTheory.StanleyDepth.Basic

/-!
# Corner Elements, Associated-Prime Variable Supports, and Disjoint-Support Monomial Sums

For a multivariate polynomial ring `MvPolynomial σ K` over a field `K` and a finite variable index
type `σ`, this module develops the theory of corner elements and variable-support decomposition of
associated primes for monomial ideals:

1. **Corner elements** (`MvPolynomial.IsCornerElement`, `MvPolynomial.cornerElements`): monic
   monomials `f ∉ I` such that `X i * f ∈ I` for every `i : σ`. Over a field, `IsCornerElement I f`
   is equivalent to `I.colon {f} = idealOfVars σ K`, and for a monomial ideal over a finite
   variable set, `idealOfVars σ K ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I)`
   holds iff `I` admits a corner element.
2. **Variable support of associated primes**: for every monomial ideal `I` in `MvPolynomial σ K`,
   the union of the variable supports of its associated primes equals `monomialIdealVarSupport I`.
   In particular, `idealOfVars σ K` is not an associated prime whenever some variable lies outside
   `monomialIdealVarSupport I`.
3. **Associated primes of disjoint-support sums and specializations**: colon splitting by
   coordinate filtering, the decomposition `Ass(R ⧸ (I₁ ⊔ I₂)) = {P₁ ⊔ P₂ | P₁ ∈ Ass(R ⧸ I₁),
   P₂ ∈ Ass(R ⧸ I₂)}` for monomial ideals with disjoint variable supports, the two-ring sum form
   on `MvPolynomial (σ₁ ⊕ σ₂) K` via injective `rename` embeddings, addition of a pure variable
   power `J ⊔ Ideal.span {X i ^ α}`, and associated primes of principal monomial powers
   `Ideal.span {u ^ t}`.
4. **Corner-element divisibility under variable deletion**: if `z` is a corner element of `I` (or
   `I ^ t`) and `coordVarIdeal K (Set.univ \ {i})` is not an associated prime of the `X i`-deletion
   `monomialEraseVar I i` (or `(monomialEraseVar I i) ^ t`), then `X i ∣ z`.
5. **Bivariate witnesses over `ℚ`**: concrete corner-element, disjoint-sum, and
   deletion-divisibility witnesses in `MvPolynomial (Fin 2) ℚ`.

All declarations in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `MvPolynomial.IsCornerElement`: predicate characterizing corner elements of an ideal in
  `MvPolynomial σ R`.
- `MvPolynomial.cornerElements`: the set of all corner elements of an ideal `I`.
- `MvPolynomial.disjointPurePowerSum`: the bivariate witness ideal `(X 0 ^ 2) ⊔ (X 1 ^ 3)` in
  `MvPolynomial (Fin 2) ℚ`.

## Main results

- `MvPolynomial.IsMonicMonomial.isCornerElement_iff_colon_eq_idealOfVars`,
  `MvPolynomial.IsMonomialIdeal.idealOfVars_mem_associatedPrimes_iff_exists_isCornerElement`:
  colon and associated-prime characterizations of corner elements.
- `MvPolynomial.IsMonomialIdeal.exists_mem_associatedPrimes_X_mem_of_mem_varSupport`,
  `MvPolynomial.IsMonomialIdeal.mem_varSupport_of_mem_associatedPrimes_X_mem`,
  `MvPolynomial.IsMonomialIdeal.iUnion_associatedPrimes_varSupport_eq`,
  `MvPolynomial.IsMonomialIdeal.idealOfVars_notMem_associatedPrimes_of_notMem_varSupport`:
  variable supports of associated primes of monomial ideals.
- `MvPolynomial.IsMonomialIdeal.colon_singleton_monomial_eq_filter`,
  `MvPolynomial.IsMonomialIdeal.colon_sup_singleton_monomial`,
  `MvPolynomial.IsMonomialIdeal.colon_sup_monomial_of_disjoint_varSupport`:
  coordinate-filtered colon splitting.
- `MvPolynomial.IsMonomialIdeal.mem_associatedPrimes_sup_iff_of_disjoint_varSupport`,
  `MvPolynomial.IsMonomialIdeal.mem_associatedPrimes_map_rename_iff`,
  `MvPolynomial.IsMonomialIdeal.mem_associatedPrimes_map_inl_sup_map_inr_iff`:
  associated-prime decomposition for disjoint-support sums and injective variable renamings.
- `MvPolynomial.IsMonicMonomial.mem_associatedPrimes_span_pow_iff`,
  `MvPolynomial.mem_associatedPrimes_span_X_pow_iff`,
  `MvPolynomial.IsMonomialIdeal.mem_associatedPrimes_sup_span_X_pow_iff`,
  `MvPolynomial.IsMonomialIdeal.mem_associatedPrimes_sup_span_X_pow_iff_of_isPrime`:
  associated primes of principal monomial powers and sums with a fresh pure variable power.
- `MvPolynomial.IsMonomialIdeal.X_dvd_of_isCornerElement_of_notMem_associatedPrimes_eraseVar`,
  `MvPolynomial.IsMonomialIdeal.X_dvd_of_isCornerElement_pow_of_notMem_associatedPrimes_eraseVar`:
  variable divisibility of corner elements under single-variable deletion.

## References

- J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics **260**, Springer, 2011,
  `doi:10.1007/978-0-85729-106-6`.
- E. Miller and B. Sturmfels, *Combinatorial Commutative Algebra*, Graduate Texts in Mathematics
  **227**, Springer, 2005, `doi:10.1007/b138602`.

## Tags

monomial ideal, corner element, associated prime, variable support, variable deletion
-/

public section

namespace MvPolynomial

/-! ### 1. Corner elements -/

section CornerElements

variable {σ R : Type*} [CommSemiring R]

private lemma support_monomial_one_eq [Nontrivial R] (α : σ →₀ ℕ) :
    (monomial α (1 : R)).support = {α} := by
  classical
  rw [support_monomial, ite_eq_right_iff.mpr fun h ↦ False.elim (one_ne_zero h)]

private lemma span_singleton_monomial_one_eq (α : σ →₀ ℕ) :
    Ideal.span ({monomial α (1 : R)} : Set (MvPolynomial σ R)) =
      Ideal.span ((fun m : σ →₀ ℕ ↦ monomial m (1 : R)) '' {α}) := by
  rw [Set.image_singleton]

private lemma isMonomialIdeal_span_monomial_one (α : σ →₀ ℕ) :
    IsMonomialIdeal (Ideal.span ({monomial α (1 : R)} : Set (MvPolynomial σ R))) :=
  span_singleton_monomial_one_eq (R := R) α ▸ isMonomialIdeal_span_monomial_image _

private lemma isMonomialIdeal_span_X_pow (i : σ) (n : ℕ) :
    IsMonomialIdeal (Ideal.span ({(X i : MvPolynomial σ R) ^ n} : Set (MvPolynomial σ R))) := by
  rw [X_pow_eq_monomial]
  exact isMonomialIdeal_span_monomial_one _

private lemma monomialIdealVarSupport_span_X_pow [Nontrivial R] (i : σ) {n : ℕ} (hn : n ≠ 0) :
    monomialIdealVarSupport
      (Ideal.span ({(X i : MvPolynomial σ R) ^ n} : Set (MvPolynomial σ R))) = {i} := by
  rw [X_pow_eq_monomial, monomialIdealVarSupport_span_monomial_one,
    Finsupp.support_single i hn, Finset.coe_singleton]

private lemma monomial_one_mem_span_monomial_one_iff [Nontrivial R] (μ δ : σ →₀ ℕ) :
    monomial δ (1 : R) ∈ Ideal.span ({monomial μ (1 : R)} : Set (MvPolynomial σ R)) ↔ μ ≤ δ := by
  rw [span_singleton_monomial_one_eq, mem_ideal_span_monomial_image, support_monomial_one_eq]
  simp

private lemma span_X_eq_coordVarIdeal_singleton (i : σ) :
    Ideal.span ({(X i : MvPolynomial σ R)} : Set (MvPolynomial σ R)) = coordVarIdeal R {i} := by
  rw [coordVarIdeal_def, Set.image_singleton]

private lemma X_mem_coordVarIdeal {T : Set σ} {i : σ} (hi : i ∈ T) :
    (X i : MvPolynomial σ R) ∈ coordVarIdeal R T := by
  rw [coordVarIdeal_def]
  exact Ideal.subset_span ⟨i, hi, rfl⟩

private lemma X_mem_idealOfVars (i : σ) :
    (X i : MvPolynomial σ R) ∈ idealOfVars σ R := by
  rw [← coordVarIdeal_univ]
  exact X_mem_coordVarIdeal (Set.mem_univ i)

/-- A polynomial `f : MvPolynomial σ R` is a corner element of an ideal `I` if `f` is a monic
monomial outside `I` whose product with every indeterminate `X i` lies in `I`. -/
def IsCornerElement (I : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) : Prop :=
  IsMonicMonomial f ∧ f ∉ I ∧ ∀ i : σ, X i * f ∈ I

/-- Definitional expansion of `MvPolynomial.IsCornerElement`. -/
lemma isCornerElement_def (I : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    IsCornerElement I f = (IsMonicMonomial f ∧ f ∉ I ∧ ∀ i : σ, X i * f ∈ I) := by rfl

/-- Characterization of `MvPolynomial.IsCornerElement`. -/
lemma isCornerElement_iff {I : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R} :
    IsCornerElement I f ↔ IsMonicMonomial f ∧ f ∉ I ∧ ∀ i : σ, X i * f ∈ I := Iff.rfl

/-- The set of corner elements of an ideal `I : Ideal (MvPolynomial σ R)`. -/
def cornerElements (I : Ideal (MvPolynomial σ R)) : Set (MvPolynomial σ R) :=
  {f | IsCornerElement I f}

/-- Definitional expansion of `MvPolynomial.cornerElements`. -/
lemma cornerElements_def (I : Ideal (MvPolynomial σ R)) :
    cornerElements I = {f | IsCornerElement I f} := by rfl

/-- Membership criterion for `MvPolynomial.cornerElements`. -/
@[simp, grind =] lemma mem_cornerElements_iff {I : Ideal (MvPolynomial σ R)}
    {f : MvPolynomial σ R} : f ∈ cornerElements I ↔ IsCornerElement I f := Iff.rfl

end CornerElements

section CornerElementsField

variable {σ K : Type*} [Field K]

private lemma isMaximal_idealOfVars : (idealOfVars σ K).IsMaximal := by
  rw [← coordVarIdeal_univ]
  exact instIsMaximalCoordVarIdealUniv K σ

/-- Over a field `K`, a monic monomial `f` is a corner element of `I` iff
`I.colon {f} = idealOfVars σ K`. -/
theorem IsMonicMonomial.isCornerElement_iff_colon_eq_idealOfVars
    {I : Ideal (MvPolynomial σ K)} {f : MvPolynomial σ K} (hf : IsMonicMonomial f) :
    IsCornerElement I f ↔ I.colon ({f} : Set (MvPolynomial σ K)) = idealOfVars σ K := by
  have hmax : (idealOfVars σ K).IsMaximal := isMaximal_idealOfVars
  constructor
  · rintro ⟨_, hf_not, hf_mul⟩
    have hle : idealOfVars σ K ≤ I.colon ({f} : Set (MvPolynomial σ K)) := by
      rw [← coordVarIdeal_univ, coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨i, _, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
      exact hf_mul i
    have hne : I.colon ({f} : Set (MvPolynomial σ K)) ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial σ K) ∈ I.colon ({f} : Set (MvPolynomial σ K)) :=
        htop ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul] at h1
      exact hf_not h1
    exact (hmax.eq_of_le hne hle).symm
  · intro hcol
    refine ⟨hf, ?_, fun i ↦ ?_⟩
    · intro hfI
      apply hmax.ne_top
      rw [← hcol]
      exact top_unique fun p _ ↦ Submodule.mem_colon_singleton.mpr
        (by rw [smul_eq_mul]; exact I.mul_mem_left p hfI)
    · have hi : (X i : MvPolynomial σ K) ∈ I.colon ({f} : Set (MvPolynomial σ K)) :=
        hcol ▸ X_mem_idealOfVars i
      rwa [Submodule.mem_colon_singleton, smul_eq_mul] at hi

/-- Over `[Field K] [Finite σ]`, the homogeneous maximal ideal `idealOfVars σ K` is an associated
prime of `MvPolynomial σ K ⧸ I` for a monomial ideal `I` iff `I` has a corner element. -/
theorem IsMonomialIdeal.idealOfVars_mem_associatedPrimes_iff_exists_isCornerElement [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) :
    idealOfVars σ K ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I) ↔
      ∃ f, IsCornerElement I f := by
  rw [← coordVarIdeal_univ, hI.isAssociatedPrime_iff_exists_monomial_colon, coordVarIdeal_univ]
  constructor
  · rintro ⟨α, hcol⟩
    exact ⟨monomial α 1,
      (isMonicMonomial_monomial_one α).isCornerElement_iff_colon_eq_idealOfVars.mpr hcol⟩
  · rintro ⟨f, hf⟩
    obtain ⟨α, rfl⟩ := isMonicMonomial_iff.mp hf.1
    exact ⟨α, hf.1.isCornerElement_iff_colon_eq_idealOfVars.mp hf⟩

end CornerElementsField

/-! ### 2. Variable support of associated primes -/

section VarSupportAssociatedPrimes

variable {σ K : Type*} [Field K] [Finite σ]

/-- Over `[Field K] [Finite σ]`, every variable in the support of an ideal `I` belongs to some
associated prime of `MvPolynomial σ K ⧸ I`. -/
theorem IsMonomialIdeal.exists_mem_associatedPrimes_X_mem_of_mem_varSupport
    {I : Ideal (MvPolynomial σ K)} {i : σ} (hi : i ∈ monomialIdealVarSupport I) :
    ∃ P ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I),
      (X i : MvPolynomial σ K) ∈ P := by
  obtain ⟨α, hα_min, hαi⟩ := mem_monomialIdealVarSupport_iff.mp hi
  let β : σ →₀ ℕ := α - Finsupp.single i 1
  have hβα : Finsupp.single i 1 + β = α := by
    ext j
    simp only [β, Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hji : j = i
    · subst hji; simp only [Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hji]
  have hβ_notI : monomial β (1 : K) ∉ I := by
    intro hβI
    have hβ_le : β ≤ α := by rw [← hβα]; exact le_add_self
    have heq : α = β := (hα_min.eq_of_le (mem_monomialUpperSet_iff.mpr hβI) hβ_le).symm
    have hi_eq := congrArg (· i) heq
    simp only [β, Finsupp.tsub_apply, Finsupp.single_eq_same] at hi_eq
    omega
  let x : MvPolynomial σ K ⧸ I := Ideal.Quotient.mk I (monomial β (1 : K))
  have hx : x ≠ 0 := fun hx0 ↦ hβ_notI (Ideal.Quotient.eq_zero_iff_mem.mp hx0)
  obtain ⟨P, hP, hcolP⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing (MvPolynomial σ K) x hx
  refine ⟨P, hP, hcolP ?_⟩
  rw [Submodule.mem_colon_singleton]
  change Ideal.Quotient.mk I ((X i : MvPolynomial σ K) * monomial β (1 : K)) = 0
  rw [X, monomial_mul_monomial, one_mul, hβα, Ideal.Quotient.eq_zero_iff_mem]
  exact hα_min.prop

/-- Over `[Field K] [Finite σ]`, if `P` is an associated prime of `MvPolynomial σ K ⧸ I` for a
monomial ideal `I` and `X i ∈ P`, then `i ∈ monomialIdealVarSupport I`. -/
theorem IsMonomialIdeal.mem_varSupport_of_mem_associatedPrimes_X_mem
    {I P : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I)
    (hP : P ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I)) {i : σ}
    (hi : (X i : MvPolynomial σ K) ∈ P) : i ∈ monomialIdealVarSupport I := by
  obtain ⟨⟨T, hPT⟩, ⟨α, hcol⟩⟩ := hI.exists_monomial_colon_eq_of_isAssociatedPrime hP
  have hP_prime : P.IsPrime := hP.isPrime
  have hiT : i ∈ T := by
    have hiP : i ∈ monomialIdealVarSupport P :=
      IsMonomialIdeal.mem_monomialIdealVarSupport_iff_X_mem_of_isPrime.mpr hi
    rwa [hPT, monomialIdealVarSupport_coordVarIdeal] at hiP
  have hlt : α i < iDegree I i :=
    IsMonomialIdeal.lt_iDegree_of_colon_monomial_eq_coordVarIdeal (hcol.trans hPT) hiT
  have hI_ne : I ≠ ⊥ := fun hbot ↦ Nat.not_lt_zero _ (by rwa [hbot, iDegree_bot] at hlt)
  obtain ⟨γ, hγ_min, hγ_eq⟩ := exists_mem_minimalMonomialExponents_iDegree_eq hI hI_ne i
  exact mem_monomialIdealVarSupport_iff.mpr ⟨γ, hγ_min, by omega⟩

/-- Over `[Field K] [Finite σ]`, the union of the variable supports of all associated primes of
`MvPolynomial σ K ⧸ I` equals `monomialIdealVarSupport I`. -/
theorem IsMonomialIdeal.iUnion_associatedPrimes_varSupport_eq
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) :
    (⋃ P ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I),
        monomialIdealVarSupport P) = monomialIdealVarSupport I := by
  ext i
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨P, hP, hiP⟩
    have hP_prime : P.IsPrime := hP.isPrime
    exact hI.mem_varSupport_of_mem_associatedPrimes_X_mem hP
      (IsMonomialIdeal.mem_monomialIdealVarSupport_iff_X_mem_of_isPrime.mp hiP)
  · intro hiI
    obtain ⟨P, hP, hXi⟩ :=
      IsMonomialIdeal.exists_mem_associatedPrimes_X_mem_of_mem_varSupport hiI
    have hP_prime : P.IsPrime := hP.isPrime
    exact ⟨P, hP, IsMonomialIdeal.mem_monomialIdealVarSupport_iff_X_mem_of_isPrime.mpr hXi⟩

/-- Over `[Field K] [Finite σ]`, if a variable `i` does not appear in `monomialIdealVarSupport I`,
then `idealOfVars σ K` is not an associated prime of `MvPolynomial σ K ⧸ I`. -/
theorem IsMonomialIdeal.idealOfVars_notMem_associatedPrimes_of_notMem_varSupport
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) {i : σ}
    (hi : i ∉ monomialIdealVarSupport I) :
    idealOfVars σ K ∉ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I) :=
  fun hmem ↦ hi (hI.mem_varSupport_of_mem_associatedPrimes_X_mem hmem (X_mem_idealOfVars i))

end VarSupportAssociatedPrimes

/-! ### 3. Associated primes of sums of monomial ideals in disjoint variable sets -/

section DisjointSupportColon

variable {σ R : Type*} [CommSemiring R]

private lemma filter_add_eq {S : Set σ} [DecidablePred (· ∈ S)] (β γ : σ →₀ ℕ) :
    (β + γ).filter (· ∈ S) = β.filter (· ∈ S) + γ.filter (· ∈ S) := by
  ext i
  by_cases hi : i ∈ S <;> simp [Finsupp.filter_apply_pos, Finsupp.filter_apply_neg, hi]

private lemma filter_filter_self {S : Set σ} [DecidablePred (· ∈ S)] (γ : σ →₀ ℕ) :
    (γ.filter (· ∈ S)).filter (· ∈ S) = γ.filter (· ∈ S) := by
  ext i
  by_cases hi : i ∈ S <;> simp [Finsupp.filter_apply_pos, Finsupp.filter_apply_neg, hi]

/-- Colon by a monic monomial `monomial γ 1` of a monomial ideal `I` with variable support inside
`S` depends only on the filtered exponent `γ.filter (· ∈ S)`. -/
theorem IsMonomialIdeal.colon_singleton_monomial_eq_filter
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I)
    {S : Set σ} [DecidablePred (· ∈ S)] (hS : monomialIdealVarSupport I ⊆ S) (γ : σ →₀ ℕ) :
    I.colon ({monomial γ (1 : R)} : Set (MvPolynomial σ R)) =
      I.colon ({monomial (γ.filter (· ∈ S)) (1 : R)} : Set (MvPolynomial σ R)) := by
  refine ((hI.isMonomialIdeal_colon_singleton_monomial γ).ext_iff
    (hI.isMonomialIdeal_colon_singleton_monomial (γ.filter (· ∈ S)))).mpr fun β ↦ ?_
  simp only [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul]
  rw [hI.monomial_one_mem_iff_filter_of_varSupport_subset hS (β + γ),
    hI.monomial_one_mem_iff_filter_of_varSupport_subset hS (β + γ.filter (· ∈ S)),
    filter_add_eq, filter_add_eq, filter_filter_self]

/-- Colon by a monic monomial distributes over lattice joins of monomial ideals. -/
theorem IsMonomialIdeal.colon_sup_singleton_monomial
    {I₁ I₂ : Ideal (MvPolynomial σ R)} (hI₁ : IsMonomialIdeal I₁) (hI₂ : IsMonomialIdeal I₂)
    (γ : σ →₀ ℕ) :
    (I₁ ⊔ I₂).colon ({monomial γ (1 : R)} : Set (MvPolynomial σ R)) =
      I₁.colon ({monomial γ (1 : R)} : Set (MvPolynomial σ R)) ⊔
        I₂.colon ({monomial γ (1 : R)} : Set (MvPolynomial σ R)) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  refine (((hI₁.sup hI₂).isMonomialIdeal_colon_singleton_monomial γ).ext_iff
    ((hI₁.isMonomialIdeal_colon_singleton_monomial γ).sup
      (hI₂.isMonomialIdeal_colon_singleton_monomial γ))).mpr fun β ↦ ?_
  rw [(hI₁.isMonomialIdeal_colon_singleton_monomial γ).monomial_mem_sup_iff
    (hI₂.isMonomialIdeal_colon_singleton_monomial γ)]
  simp only [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul]
  exact hI₁.monomial_mem_sup_iff hI₂

/-- Filtered colon splitting for a sum `I₁ ⊔ I₂` of monomial ideals with variable supports
contained in `S₁` and `S₂`, respectively. -/
theorem IsMonomialIdeal.colon_sup_monomial_of_disjoint_varSupport
    {I₁ I₂ : Ideal (MvPolynomial σ R)} (hI₁ : IsMonomialIdeal I₁) (hI₂ : IsMonomialIdeal I₂)
    {S₁ S₂ : Set σ} [DecidablePred (· ∈ S₁)] [DecidablePred (· ∈ S₂)]
    (hS₁ : monomialIdealVarSupport I₁ ⊆ S₁) (hS₂ : monomialIdealVarSupport I₂ ⊆ S₂)
    (γ : σ →₀ ℕ) :
    (I₁ ⊔ I₂).colon ({monomial γ (1 : R)} : Set (MvPolynomial σ R)) =
      I₁.colon ({monomial (γ.filter (· ∈ S₁)) (1 : R)} : Set (MvPolynomial σ R)) ⊔
        I₂.colon ({monomial (γ.filter (· ∈ S₂)) (1 : R)} : Set (MvPolynomial σ R)) := by
  rw [hI₁.colon_sup_singleton_monomial hI₂ γ,
    hI₁.colon_singleton_monomial_eq_filter hS₁ γ,
    hI₂.colon_singleton_monomial_eq_filter hS₂ γ]

end DisjointSupportColon

section DisjointSupportAssociatedPrimes

variable {σ K : Type*} [Field K]

private lemma mem_varSupport_of_X_mem_of_ne_top {J : Ideal (MvPolynomial σ K)}
    (hJne : J ≠ ⊤) {i : σ} (hXi : (X i : MvPolynomial σ K) ∈ J) :
    i ∈ monomialIdealVarSupport J := by
  have hsingle : Finsupp.single i 1 ∈ monomialUpperSet J := by
    rwa [mem_monomialUpperSet_iff, ← X]
  obtain ⟨α, hα_min, hα_le⟩ := exists_minimalMonomialExponents_le hsingle
  have hα_ne : α ≠ 0 := by
    rintro rfl
    exact hJne (Ideal.eq_top_of_isUnit_mem J hα_min.prop isUnit_one)
  have hαi : α i ≠ 0 := by
    intro h0; apply hα_ne; ext k
    by_cases hki : k = i
    · subst hki; exact h0
    · have hlek := hα_le k
      rw [Finsupp.single_eq_of_ne hki] at hlek
      exact Nat.eq_zero_of_le_zero hlek
  exact mem_monomialIdealVarSupport_iff.mpr ⟨α, hα_min, hαi⟩

private lemma le_coordVarIdeal_inter_of_sup_eq_coordVarIdeal
    {J₁ J₂ : Ideal (MvPolynomial σ K)} (hJ₁ : IsMonomialIdeal J₁)
    {S₁ T : Set σ} (hS₁ : monomialIdealVarSupport J₁ ⊆ S₁)
    (hsup : J₁ ⊔ J₂ = coordVarIdeal K T) : J₁ ≤ coordVarIdeal K (T ∩ S₁) := by
  classical
  rw [← hJ₁.monomialUpperSet_subset_iff]
  intro β hβ
  rw [SetLike.mem_coe, mem_monomialUpperSet_iff] at hβ ⊢
  have hfilt : monomial (β.filter (· ∈ S₁)) (1 : K) ∈ J₁ :=
    (hJ₁.monomial_one_mem_iff_filter_of_varSupport_subset hS₁ β).mp hβ
  have hmemT : monomial (β.filter (· ∈ S₁)) (1 : K) ∈ coordVarIdeal K T :=
    hsup ▸ Ideal.mem_sup_left hfilt
  rw [mem_coordVarIdeal_iff, support_monomial_one_eq] at hmemT ⊢
  obtain ⟨i, hiT, hne⟩ := hmemT (β.filter (· ∈ S₁)) (Finset.mem_singleton_self _)
  have hiS₁ : i ∈ S₁ := by
    by_contra hnot
    exact hne (Finsupp.filter_apply_neg _ _ hnot)
  have hβi : β i ≠ 0 := by rwa [Finsupp.filter_apply_pos _ _ hiS₁] at hne
  intro m hm
  rw [Finset.mem_singleton] at hm
  exact ⟨i, ⟨hiT, hiS₁⟩, hm ▸ hβi⟩

private lemma eq_coordVarIdeal_inter_of_sup_eq_coordVarIdeal
    {J₁ J₂ : Ideal (MvPolynomial σ K)} (hJ₁ : IsMonomialIdeal J₁) (hJ₂ : IsMonomialIdeal J₂)
    {S₁ S₂ T : Set σ} (hS₁ : monomialIdealVarSupport J₁ ⊆ S₁)
    (hS₂ : monomialIdealVarSupport J₂ ⊆ S₂) (hdisj : Disjoint S₁ S₂)
    (hsup : J₁ ⊔ J₂ = coordVarIdeal K T) : J₁ = coordVarIdeal K (T ∩ S₁) := by
  have hJ₂_ne : J₂ ≠ ⊤ := fun htop ↦ (isPrime_coordVarIdeal K T).ne_top
    (by rw [← hsup, htop, sup_top_eq])
  refine le_antisymm (le_coordVarIdeal_inter_of_sup_eq_coordVarIdeal hJ₁ hS₁ hsup) ?_
  rw [coordVarIdeal_def, Ideal.span_le]
  rintro _ ⟨i, ⟨hiT, hiS₁⟩, rfl⟩
  have hXi : (X i : MvPolynomial σ K) ∈ J₁ ⊔ J₂ := hsup ▸ X_mem_coordVarIdeal hiT
  rw [X] at hXi ⊢
  rcases (hJ₁.monomial_mem_sup_iff hJ₂).mp hXi with h1 | h2
  · exact h1
  · exact False.elim (Set.disjoint_left.mp hdisj hiS₁
      (hS₂ (mem_varSupport_of_X_mem_of_ne_top hJ₂_ne h2)))

private lemma filter_add_filter_left_of_disjoint {S₁ S₂ : Set σ}
    [DecidablePred (· ∈ S₁)] [DecidablePred (· ∈ S₂)] (hdisj : Disjoint S₁ S₂)
    (γ₁ γ₂ : σ →₀ ℕ) :
    (γ₁.filter (· ∈ S₁) + γ₂.filter (· ∈ S₂)).filter (· ∈ S₁) = γ₁.filter (· ∈ S₁) := by
  ext i
  by_cases hi₁ : i ∈ S₁
  · have hi₂ : i ∉ S₂ := Set.disjoint_left.mp hdisj hi₁
    simp [Finsupp.filter_apply_pos, Finsupp.filter_apply_neg, hi₁, hi₂]
  · simp [Finsupp.filter_apply_neg, hi₁]

/-- **Associated primes of sums of monomial ideals with disjoint variable supports.** Over
`[Field K] [Finite σ]`, if `I₁` and `I₂` are monomial ideals with disjoint variable supports, then
the associated primes of `MvPolynomial σ K ⧸ (I₁ ⊔ I₂)` are precisely the joins `P₁ ⊔ P₂` of
associated primes `P₁` of `MvPolynomial σ K ⧸ I₁` and `P₂` of `MvPolynomial σ K ⧸ I₂`. -/
theorem IsMonomialIdeal.mem_associatedPrimes_sup_iff_of_disjoint_varSupport [Finite σ]
    {I₁ I₂ P : Ideal (MvPolynomial σ K)}
    (hI₁ : IsMonomialIdeal I₁) (hI₂ : IsMonomialIdeal I₂)
    (hdisj : Disjoint (monomialIdealVarSupport I₁) (monomialIdealVarSupport I₂)) :
    P ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ (I₁ ⊔ I₂)) ↔
      ∃ P₁ ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I₁),
        ∃ P₂ ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ I₂),
          P = P₁ ⊔ P₂ := by
  classical
  set S₁ := monomialIdealVarSupport I₁
  set S₂ := monomialIdealVarSupport I₂
  constructor
  · -- Step 1: Split a monomial colon realizing `P = coordVarIdeal K T` across `S₁` and `S₂`.
    intro hP
    obtain ⟨⟨T, hPT⟩, ⟨γ, hcol⟩⟩ :=
      (hI₁.sup hI₂).exists_monomial_colon_eq_of_isAssociatedPrime hP
    rw [hI₁.colon_sup_monomial_of_disjoint_varSupport hI₂ (Set.Subset.refl S₁)
      (Set.Subset.refl S₂) γ, hPT] at hcol
    set γ₁ := γ.filter (· ∈ S₁)
    set γ₂ := γ.filter (· ∈ S₂)
    set J₁ := I₁.colon ({monomial γ₁ (1 : K)} : Set (MvPolynomial σ K))
    set J₂ := I₂.colon ({monomial γ₂ (1 : K)} : Set (MvPolynomial σ K))
    have hJ₁ : IsMonomialIdeal J₁ := hI₁.isMonomialIdeal_colon_singleton_monomial γ₁
    have hJ₂ : IsMonomialIdeal J₂ := hI₂.isMonomialIdeal_colon_singleton_monomial γ₂
    have hJ₁S : monomialIdealVarSupport J₁ ⊆ S₁ :=
      hI₁.monomialIdealVarSupport_colon_singleton_monomial_subset γ₁
    have hJ₂S : monomialIdealVarSupport J₂ ⊆ S₂ :=
      hI₂.monomialIdealVarSupport_colon_singleton_monomial_subset γ₂
    have hJ₁_eq : J₁ = coordVarIdeal K (T ∩ S₁) :=
      eq_coordVarIdeal_inter_of_sup_eq_coordVarIdeal hJ₁ hJ₂ hJ₁S hJ₂S hdisj hcol
    have hJ₂_eq : J₂ = coordVarIdeal K (T ∩ S₂) :=
      eq_coordVarIdeal_inter_of_sup_eq_coordVarIdeal hJ₂ hJ₁ hJ₂S hJ₁S hdisj.symm
        ((sup_comm (a := J₂) (b := J₁)).trans hcol)
    refine ⟨coordVarIdeal K (T ∩ S₁),
      (hI₁.isAssociatedPrime_iff_exists_monomial_colon (T ∩ S₁)).mpr ⟨γ₁, hJ₁_eq⟩,
      coordVarIdeal K (T ∩ S₂),
      (hI₂.isAssociatedPrime_iff_exists_monomial_colon (T ∩ S₂)).mpr ⟨γ₂, hJ₂_eq⟩, ?_⟩
    rw [hPT, ← hcol, hJ₁_eq, hJ₂_eq]
  · -- Step 2: Combine filtered colon witnesses on disjoint variable supports `S₁` and `S₂`.
    rintro ⟨P₁, hP₁, P₂, hP₂, rfl⟩
    obtain ⟨⟨T₁, hP₁T⟩, ⟨γ₁, hcol₁⟩⟩ := hI₁.exists_monomial_colon_eq_of_isAssociatedPrime hP₁
    obtain ⟨⟨T₂, hP₂T⟩, ⟨γ₂, hcol₂⟩⟩ := hI₂.exists_monomial_colon_eq_of_isAssociatedPrime hP₂
    let γ : σ →₀ ℕ := γ₁.filter (· ∈ S₁) + γ₂.filter (· ∈ S₂)
    have hγ₁ : γ.filter (· ∈ S₁) = γ₁.filter (· ∈ S₁) :=
      filter_add_filter_left_of_disjoint hdisj γ₁ γ₂
    have hγ₂ : γ.filter (· ∈ S₂) = γ₂.filter (· ∈ S₂) := by
      simpa [γ, add_comm] using filter_add_filter_left_of_disjoint hdisj.symm γ₂ γ₁
    have hcol : (I₁ ⊔ I₂).colon ({monomial γ (1 : K)} : Set (MvPolynomial σ K)) =
        coordVarIdeal K (T₁ ∪ T₂) := by
      rw [hI₁.colon_sup_monomial_of_disjoint_varSupport hI₂ (Set.Subset.refl S₁)
          (Set.Subset.refl S₂) γ,
        hγ₁, hγ₂, ← hI₁.colon_singleton_monomial_eq_filter (Set.Subset.refl S₁) γ₁,
        ← hI₂.colon_singleton_monomial_eq_filter (Set.Subset.refl S₂) γ₂,
        hcol₁, hcol₂, hP₁T, hP₂T, coordVarIdeal_union]
    rw [hP₁T, hP₂T, ← coordVarIdeal_union]
    exact ((hI₁.sup hI₂).isAssociatedPrime_iff_exists_monomial_colon (T₁ ∪ T₂)).mpr ⟨γ, hcol⟩

end DisjointSupportAssociatedPrimes

section RenameAndSum

variable {σ₁ σ₂ R K : Type*}

private lemma mapDomain_apply_of_injective {f : σ₁ → σ₂} (hf : Function.Injective f)
    (m : σ₁ →₀ ℕ) (x : σ₁) : (Finsupp.mapDomain f m) (f x) = m x :=
  Finsupp.mapDomain_apply' Set.univ m (Set.subset_univ _) hf.injOn (Set.mem_univ x)

private lemma map_rename_eq_span_monomial [CommSemiring R] {I : Ideal (MvPolynomial σ₁ R)}
    (hI : IsMonomialIdeal I) (f : σ₁ → σ₂) :
    I.map (rename f) = Ideal.span ((fun β : σ₂ →₀ ℕ ↦ monomial β (1 : R)) ''
      (Finsupp.mapDomain f '' {m : σ₁ →₀ ℕ | monomial m (1 : R) ∈ I})) := by
  conv_lhs => rw [hI.eq_span_monomial]
  rw [Ideal.map_span, Set.image_image, Set.image_image]
  congr 1; ext p; simp [rename_monomial]

/-- Pushing forward a monomial ideal along `MvPolynomial.rename f` yields a monomial ideal. -/
theorem IsMonomialIdeal.isMonomialIdeal_map_rename [CommSemiring R]
    {I : Ideal (MvPolynomial σ₁ R)} (hI : IsMonomialIdeal I) (f : σ₁ → σ₂) :
    IsMonomialIdeal (I.map (rename f)) :=
  map_rename_eq_span_monomial hI f ▸ isMonomialIdeal_span_monomial_image _

/-- Variable support of `I.map (rename f)` is contained in `Set.range f`. -/
theorem IsMonomialIdeal.monomialIdealVarSupport_map_rename_subset [CommSemiring R]
    {I : Ideal (MvPolynomial σ₁ R)} (hI : IsMonomialIdeal I) (f : σ₁ → σ₂) :
    monomialIdealVarSupport (I.map (rename f)) ⊆ Set.range f := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (I.map (rename f)) ⊤, monomialIdealVarSupport_top]
    exact Set.empty_subset _
  intro y hy
  obtain ⟨α, hα_min, hαy⟩ := mem_monomialIdealVarSupport_iff.mp hy
  obtain ⟨m, _, rfl⟩ :=
    IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
      (map_rename_eq_span_monomial hI f) hα_min
  have hy_supp : y ∈ (Finsupp.mapDomain f m).support := Finsupp.mem_support_iff.mpr hαy
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy_supp)
  exact ⟨x, rfl⟩

/-- Pushing forward a coordinate variable ideal along `MvPolynomial.rename f` gives the coordinate
variable ideal on the image `f '' T`. -/
theorem coordVarIdeal_map_rename [CommSemiring R] (f : σ₁ → σ₂) (T : Set σ₁) :
    (coordVarIdeal R T).map (rename f) = coordVarIdeal R (f '' T) := by
  rw [coordVarIdeal_def, coordVarIdeal_def, Ideal.map_span, Set.image_image, Set.image_image]
  congr 1; ext p; simp [rename_X]

private lemma monomial_one_mem_map_rename_iff [CommSemiring R] [Nontrivial R]
    {I : Ideal (MvPolynomial σ₁ R)} (hI : IsMonomialIdeal I) {f : σ₁ → σ₂}
    (hf : Function.Injective f) (β : σ₂ →₀ ℕ) :
    monomial β (1 : R) ∈ I.map (rename f) ↔
      monomial (Finsupp.comapDomain f β hf.injOn) (1 : R) ∈ I := by
  rw [map_rename_eq_span_monomial hI f, mem_ideal_span_monomial_image, support_monomial_one_eq]
  constructor
  · intro h
    obtain ⟨_, ⟨m, hmI, rfl⟩, hle⟩ := h β (Finset.mem_singleton_self β)
    refine monomial_one_mem_of_le (fun x ↦ ?_) hmI
    have hx := hle (f x)
    rw [mapDomain_apply_of_injective hf] at hx
    rw [Finsupp.comapDomain_apply]
    exact hx
  · intro hmem d hd
    rw [Finset.mem_singleton] at hd; cases hd
    refine ⟨Finsupp.mapDomain f (Finsupp.comapDomain f β hf.injOn),
      ⟨Finsupp.comapDomain f β hf.injOn, hmem, rfl⟩, fun y ↦ ?_⟩
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hy
      rw [mapDomain_apply_of_injective hf, Finsupp.comapDomain_apply]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hy]
      exact Nat.zero_le _

private lemma comapDomain_add_mapDomain {f : σ₁ → σ₂} (hf : Function.Injective f)
    (β : σ₂ →₀ ℕ) (α : σ₁ →₀ ℕ) :
    Finsupp.comapDomain f (β + Finsupp.mapDomain f α) hf.injOn =
      Finsupp.comapDomain f β hf.injOn + α := by
  ext x
  simp [Finsupp.comapDomain_apply, mapDomain_apply_of_injective hf]

private lemma colon_map_rename_eq_coordVarIdeal_iff [Field K]
    {I : Ideal (MvPolynomial σ₁ K)} (hI : IsMonomialIdeal I) {f : σ₁ → σ₂}
    (hf : Function.Injective f) (α : σ₁ →₀ ℕ) (T : Set σ₁) :
    (I.map (rename f)).colon
        ({monomial (Finsupp.mapDomain f α) (1 : K)} : Set (MvPolynomial σ₂ K)) =
        coordVarIdeal K (f '' T) ↔
      I.colon ({monomial α (1 : K)} : Set (MvPolynomial σ₁ K)) = coordVarIdeal K T := by
  have hI' : IsMonomialIdeal (I.map (rename f)) := hI.isMonomialIdeal_map_rename f
  have hcol_iff (β : σ₂ →₀ ℕ) :
      monomial β (1 : K) ∈ (I.map (rename f)).colon
          ({monomial (Finsupp.mapDomain f α) (1 : K)} : Set (MvPolynomial σ₂ K)) ↔
        monomial (Finsupp.comapDomain f β hf.injOn) (1 : K) ∈
          I.colon ({monomial α (1 : K)} : Set (MvPolynomial σ₁ K)) := by
    simp only [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul]
    rw [monomial_one_mem_map_rename_iff hI hf, comapDomain_add_mapDomain hf]
  have hcoord_iff (β : σ₂ →₀ ℕ) :
      monomial β (1 : K) ∈ coordVarIdeal K (f '' T) ↔
        monomial (Finsupp.comapDomain f β hf.injOn) (1 : K) ∈ coordVarIdeal K T := by
    rw [mem_coordVarIdeal_iff, mem_coordVarIdeal_iff, support_monomial_one_eq,
      support_monomial_one_eq]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_image, Finsupp.comapDomain_apply]
    exact ⟨fun ⟨_, ⟨x, hxT, rfl⟩, hne⟩ ↦ ⟨x, hxT, hne⟩,
      fun ⟨x, hxT, hne⟩ ↦ ⟨f x, ⟨x, hxT, rfl⟩, hne⟩⟩
  constructor
  · intro heq
    refine ((hI.isMonomialIdeal_colon_singleton_monomial α).ext_iff
      (isMonomialIdeal_coordVarIdeal K T)).mpr fun δ ↦ ?_
    have hcomap : Finsupp.comapDomain f (Finsupp.mapDomain f δ) hf.injOn = δ :=
      Finsupp.comapDomain_mapDomain f hf δ
    have h := ((hI'.isMonomialIdeal_colon_singleton_monomial (Finsupp.mapDomain f α)).ext_iff
      (isMonomialIdeal_coordVarIdeal K (f '' T))).mp heq (Finsupp.mapDomain f δ)
    rwa [hcol_iff, hcoord_iff, hcomap] at h
  · intro heq
    refine ((hI'.isMonomialIdeal_colon_singleton_monomial (Finsupp.mapDomain f α)).ext_iff
      (isMonomialIdeal_coordVarIdeal K (f '' T))).mpr fun β ↦ ?_
    rw [hcol_iff, hcoord_iff, heq]

/-- Associated primes of a monomial ideal pushed forward along an injective variable renaming
`rename f` are precisely the pushforwards of the associated primes of the original ideal. -/
theorem IsMonomialIdeal.mem_associatedPrimes_map_rename_iff [Field K] [Finite σ₁] [Finite σ₂]
    {I : Ideal (MvPolynomial σ₁ K)} (hI : IsMonomialIdeal I) {f : σ₁ → σ₂}
    (hf : Function.Injective f) {Q : Ideal (MvPolynomial σ₂ K)} :
    Q ∈ associatedPrimes (MvPolynomial σ₂ K) (MvPolynomial σ₂ K ⧸ I.map (rename f)) ↔
      ∃ P ∈ associatedPrimes (MvPolynomial σ₁ K) (MvPolynomial σ₁ K ⧸ I),
        Q = P.map (rename f) := by
  classical
  have hI' : IsMonomialIdeal (I.map (rename f)) := hI.isMonomialIdeal_map_rename f
  have hsupp' : monomialIdealVarSupport (I.map (rename f)) ⊆ Set.range f :=
    hI.monomialIdealVarSupport_map_rename_subset f
  constructor
  · -- Step 1: Pull back a monomial colon realizing `Q = coordVarIdeal K U` along `f`.
    intro hQ
    obtain ⟨⟨U, hQU⟩, ⟨γ, hcol⟩⟩ := hI'.exists_monomial_colon_eq_of_isAssociatedPrime hQ
    have hU_sub : U ⊆ Set.range f := fun y hyU ↦
      hsupp' (hI'.mem_varSupport_of_mem_associatedPrimes_X_mem hQ (hQU ▸ X_mem_coordVarIdeal hyU))
    set T : Set σ₁ := f ⁻¹' U
    have hUT : f '' T = U := Set.image_preimage_eq_iff.mpr hU_sub
    set α : σ₁ →₀ ℕ := Finsupp.comapDomain f γ hf.injOn
    have hfilt : γ.filter (· ∈ Set.range f) = Finsupp.mapDomain f α := by
      ext y
      by_cases hy : y ∈ Set.range f
      · obtain ⟨x, rfl⟩ := hy
        rw [Finsupp.filter_apply_pos _ _ ⟨x, rfl⟩, mapDomain_apply_of_injective hf,
          Finsupp.comapDomain_apply]
      · rw [Finsupp.filter_apply_neg _ _ hy, Finsupp.mapDomain_of_notMem_range _ _ hy]
    rw [hI'.colon_singleton_monomial_eq_filter hsupp' γ, hfilt, hQU, ← hUT] at hcol
    have hcol₁ : I.colon ({monomial α (1 : K)} : Set (MvPolynomial σ₁ K)) = coordVarIdeal K T :=
      (colon_map_rename_eq_coordVarIdeal_iff hI hf α T).mp hcol
    refine ⟨coordVarIdeal K T,
      (hI.isAssociatedPrime_iff_exists_monomial_colon T).mpr ⟨α, hcol₁⟩, ?_⟩
    rw [coordVarIdeal_map_rename, hUT, hQU]
  · -- Step 2: Push forward a monomial colon witness for `P ∈ Ass(S₁ ⧸ I)` along `f`.
    rintro ⟨P, hP, rfl⟩
    obtain ⟨⟨T, hPT⟩, ⟨α, hcol⟩⟩ := hI.exists_monomial_colon_eq_of_isAssociatedPrime hP
    rw [hPT, coordVarIdeal_map_rename]
    refine (hI'.isAssociatedPrime_iff_exists_monomial_colon (f '' T)).mpr
      ⟨Finsupp.mapDomain f α, ?_⟩
    exact (colon_map_rename_eq_coordVarIdeal_iff hI hf α T).mpr (hcol.trans hPT)

/-- Specialization of `IsMonomialIdeal.mem_associatedPrimes_map_rename_iff` to `Sum.inl`. -/
theorem IsMonomialIdeal.mem_associatedPrimes_map_rename_inl_iff [Field K] [Finite σ₁] [Finite σ₂]
    {I : Ideal (MvPolynomial σ₁ K)} (hI : IsMonomialIdeal I)
    {Q : Ideal (MvPolynomial (σ₁ ⊕ σ₂) K)} :
    Q ∈ associatedPrimes (MvPolynomial (σ₁ ⊕ σ₂) K)
        (MvPolynomial (σ₁ ⊕ σ₂) K ⧸ I.map (rename Sum.inl)) ↔
      ∃ P ∈ associatedPrimes (MvPolynomial σ₁ K) (MvPolynomial σ₁ K ⧸ I),
        Q = P.map (rename Sum.inl) :=
  hI.mem_associatedPrimes_map_rename_iff Sum.inl_injective

/-- Specialization of `IsMonomialIdeal.mem_associatedPrimes_map_rename_iff` to `Sum.inr`. -/
theorem IsMonomialIdeal.mem_associatedPrimes_map_rename_inr_iff [Field K] [Finite σ₁] [Finite σ₂]
    {I : Ideal (MvPolynomial σ₂ K)} (hI : IsMonomialIdeal I)
    {Q : Ideal (MvPolynomial (σ₁ ⊕ σ₂) K)} :
    Q ∈ associatedPrimes (MvPolynomial (σ₁ ⊕ σ₂) K)
        (MvPolynomial (σ₁ ⊕ σ₂) K ⧸ I.map (rename Sum.inr)) ↔
      ∃ P ∈ associatedPrimes (MvPolynomial σ₂ K) (MvPolynomial σ₂ K ⧸ I),
        Q = P.map (rename Sum.inr) :=
  hI.mem_associatedPrimes_map_rename_iff Sum.inr_injective

/-- **Two-ring disjoint-sum associated-prime decomposition.** Over `[Field K] [Finite σ₁]
[Finite σ₂]`, the associated primes of `I₁.map (rename Sum.inl) ⊔ I₂.map (rename Sum.inr)` in
`MvPolynomial (σ₁ ⊕ σ₂) K` are precisely `P₁.map (rename Sum.inl) ⊔ P₂.map (rename Sum.inr)` for
`P₁ ∈ Ass(MvPolynomial σ₁ K ⧸ I₁)` and `P₂ ∈ Ass(MvPolynomial σ₂ K ⧸ I₂)`. -/
theorem IsMonomialIdeal.mem_associatedPrimes_map_inl_sup_map_inr_iff [Field K]
    [Finite σ₁] [Finite σ₂] {I₁ : Ideal (MvPolynomial σ₁ K)} {I₂ : Ideal (MvPolynomial σ₂ K)}
    (hI₁ : IsMonomialIdeal I₁) (hI₂ : IsMonomialIdeal I₂)
    {P : Ideal (MvPolynomial (σ₁ ⊕ σ₂) K)} :
    P ∈ associatedPrimes (MvPolynomial (σ₁ ⊕ σ₂) K)
        (MvPolynomial (σ₁ ⊕ σ₂) K ⧸ (I₁.map (rename Sum.inl) ⊔ I₂.map (rename Sum.inr))) ↔
      ∃ P₁ ∈ associatedPrimes (MvPolynomial σ₁ K) (MvPolynomial σ₁ K ⧸ I₁),
        ∃ P₂ ∈ associatedPrimes (MvPolynomial σ₂ K) (MvPolynomial σ₂ K ⧸ I₂),
          P = P₁.map (rename Sum.inl) ⊔ P₂.map (rename Sum.inr) := by
  have hdisj_range : Disjoint (Set.range (Sum.inl : σ₁ → σ₁ ⊕ σ₂))
      (Set.range (Sum.inr : σ₂ → σ₁ ⊕ σ₂)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact Sum.inl_ne_inr hb.symm
  have hdisj : Disjoint (monomialIdealVarSupport (I₁.map (rename Sum.inl)))
      (monomialIdealVarSupport (I₂.map (rename Sum.inr))) :=
    hdisj_range.mono (hI₁.monomialIdealVarSupport_map_rename_subset Sum.inl)
      (hI₂.monomialIdealVarSupport_map_rename_subset Sum.inr)
  rw [(hI₁.isMonomialIdeal_map_rename Sum.inl).mem_associatedPrimes_sup_iff_of_disjoint_varSupport
    (hI₂.isMonomialIdeal_map_rename Sum.inr) hdisj]
  constructor
  · rintro ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩
    obtain ⟨P₁, hP₁, rfl⟩ := hI₁.mem_associatedPrimes_map_rename_inl_iff.mp hQ₁
    obtain ⟨P₂, hP₂, rfl⟩ := hI₂.mem_associatedPrimes_map_rename_inr_iff.mp hQ₂
    exact ⟨P₁, hP₁, P₂, hP₂, rfl⟩
  · rintro ⟨P₁, hP₁, P₂, hP₂, rfl⟩
    exact ⟨P₁.map (rename Sum.inl),
      hI₁.mem_associatedPrimes_map_rename_inl_iff.mpr ⟨P₁, hP₁, rfl⟩,
      P₂.map (rename Sum.inr),
      hI₂.mem_associatedPrimes_map_rename_inr_iff.mpr ⟨P₂, hP₂, rfl⟩, rfl⟩

end RenameAndSum

section Specializations

variable {σ K : Type*} [Field K] [Finite σ]

omit [Finite σ] in
private lemma colon_span_monomial_one (β γ : σ →₀ ℕ) :
    (Ideal.span ({monomial β (1 : K)} : Set (MvPolynomial σ K))).colon
        ({monomial γ (1 : K)} : Set (MvPolynomial σ K)) =
      Ideal.span ({monomial (β - γ) (1 : K)} : Set (MvPolynomial σ K)) := by
  refine (((isMonomialIdeal_span_monomial_one β).isMonomialIdeal_colon_singleton_monomial γ).ext_iff
    (isMonomialIdeal_span_monomial_one (β - γ))).mpr fun δ ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul,
    monomial_one_mem_span_monomial_one_iff, monomial_one_mem_span_monomial_one_iff]
  exact tsub_le_iff_right.symm

omit [Finite σ] in
private lemma minimalMonomialExponents_coordVarIdeal (T : Set σ) :
    minimalMonomialExponents (coordVarIdeal K T) = (fun j : σ ↦ Finsupp.single j 1) '' T := by
  refine ((isMonomialIdeal_coordVarIdeal K T).eq_minimalMonomialExponents_iff.mpr ⟨?_, ?_⟩).symm
  · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ hne hle
    have hab : a = b := by
      by_contra hab
      have h1 : (1 : ℕ) ≤ 0 := by
        simpa [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab] using hle a
      omega
    exact hne (congrArg (fun k ↦ Finsupp.single k 1) hab)
  · rw [coordVarIdeal_def, Set.image_image]
    rfl

/-- Over `[Field K] [Finite σ]`, the associated primes of `MvPolynomial σ K ⧸ Ideal.span {u ^ t}`
for a monic monomial `u` and `1 ≤ t` are precisely the coordinate primes `coordVarIdeal K {j}` for
`j ∈ monomialVarSupport u`. -/
theorem IsMonicMonomial.mem_associatedPrimes_span_pow_iff
    {u : MvPolynomial σ K} (hu : IsMonicMonomial u) {t : ℕ} (ht : 1 ≤ t)
    {P : Ideal (MvPolynomial σ K)} :
    P ∈ associatedPrimes (MvPolynomial σ K)
        (MvPolynomial σ K ⧸ Ideal.span ({u ^ t} : Set (MvPolynomial σ K))) ↔
      ∃ j ∈ monomialVarSupport u, P = coordVarIdeal K {j} := by
  obtain ⟨α, rfl⟩ := isMonicMonomial_iff.mp hu
  have hpow : (monomial α (1 : K)) ^ t = monomial (t • α) (1 : K) := by rw [monomial_pow, one_pow]
  have hmon : IsMonomialIdeal (Ideal.span ({monomial (t • α) (1 : K)} : Set (MvPolynomial σ K))) :=
    isMonomialIdeal_span_monomial_one (t • α)
  rw [hpow, monomialVarSupport_monomial_one]
  constructor
  · -- Step 1: Compare minimal monomial exponents of `(X^{tα} : X^γ) = coordVarIdeal K T`.
    intro hP
    obtain ⟨⟨T, hPT⟩, ⟨γ, hcol⟩⟩ := hmon.exists_monomial_colon_eq_of_isAssociatedPrime hP
    rw [colon_span_monomial_one, hPT] at hcol
    have hmin_lhs : minimalMonomialExponents
        (Ideal.span ({monomial (t • α - γ) (1 : K)} : Set (MvPolynomial σ K))) = {t • α - γ} :=
      ((isMonomialIdeal_span_monomial_one (t • α - γ)).eq_minimalMonomialExponents_iff.mpr
        ⟨Set.subsingleton_singleton.isAntichain _, span_singleton_monomial_one_eq _⟩).symm
    have hmin_eq : ({t • α - γ} : Set (σ →₀ ℕ)) = (fun j : σ ↦ Finsupp.single j 1) '' T := by
      rw [← hmin_lhs, hcol, minimalMonomialExponents_coordVarIdeal]
    obtain ⟨j, hjT, hj_eq⟩ : t • α - γ ∈ (fun j : σ ↦ Finsupp.single j 1) '' T :=
      hmin_eq ▸ Set.mem_singleton _
    have hT_eq : T = {j} := by
      ext k
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hkT
        have hk_mem : Finsupp.single k 1 ∈ ({t • α - γ} : Set (σ →₀ ℕ)) :=
          hmin_eq ▸ ⟨k, hkT, rfl⟩
        rw [Set.mem_singleton_iff, ← hj_eq] at hk_mem
        have hk_j := congrArg (· k) hk_mem
        by_contra hkj
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hkj] at hk_j
        exact one_ne_zero hk_j
      · rintro rfl; exact hjT
    have hj_supp : j ∈ (α.support : Set σ) := by
      have hj_pos : (t • α - γ) j = 1 := by rw [← hj_eq, Finsupp.single_eq_same]
      rw [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul] at hj_pos
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      rw [h0, mul_zero] at hj_pos
      simp at hj_pos
    exact ⟨j, hj_supp, hT_eq ▸ hPT⟩
  · -- Step 2: Realize `coordVarIdeal K {j}` as the colon by `X^{tα - e_j}`.
    rintro ⟨j, hj_supp, rfl⟩
    have hj_pos : 1 ≤ (t • α) j := by
      rw [Finsupp.smul_apply, smul_eq_mul]
      exact Nat.mul_pos ht (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj_supp))
    let γ : σ →₀ ℕ := t • α - Finsupp.single j 1
    have hsub : t • α - γ = Finsupp.single j 1 := by
      ext k
      simp only [γ, Finsupp.tsub_apply]
      by_cases hkj : k = j
      · subst hkj; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hkj]; omega
    refine (hmon.isAssociatedPrime_iff_exists_monomial_colon {j}).mpr ⟨γ, ?_⟩
    rw [colon_span_monomial_one, hsub, ← X, span_X_eq_coordVarIdeal_singleton]

/-- Over `[Field K] [Finite σ]`, the unique associated prime of
`MvPolynomial σ K ⧸ Ideal.span {X i ^ α}` for `1 ≤ α` is `Ideal.span {X i}`. -/
theorem mem_associatedPrimes_span_X_pow_iff (i : σ) {α : ℕ} (hα : 1 ≤ α)
    {P : Ideal (MvPolynomial σ K)} :
    P ∈ associatedPrimes (MvPolynomial σ K)
        (MvPolynomial σ K ⧸ Ideal.span ({(X i : MvPolynomial σ K) ^ α} : Set (MvPolynomial σ K))) ↔
      P = Ideal.span ({(X i : MvPolynomial σ K)} : Set (MvPolynomial σ K)) := by
  rw [(isMonicMonomial_X i).mem_associatedPrimes_span_pow_iff hα, monomialVarSupport_X,
    span_X_eq_coordVarIdeal_singleton]
  simp

/-- Over `[Field K] [Finite σ]`, adding a pure power `Ideal.span {X i ^ α}` (`1 ≤ α`) in a fresh
variable `i ∉ monomialIdealVarSupport J` shifts every associated prime `P₁` of `J` to
`P₁ ⊔ Ideal.span {X i}`. -/
theorem IsMonomialIdeal.mem_associatedPrimes_sup_span_X_pow_iff
    {J P : Ideal (MvPolynomial σ K)} (hJ : IsMonomialIdeal J) {i : σ}
    (hi : i ∉ monomialIdealVarSupport J) {α : ℕ} (hα : 1 ≤ α) :
    P ∈ associatedPrimes (MvPolynomial σ K)
        (MvPolynomial σ K ⧸ (J ⊔ Ideal.span ({(X i : MvPolynomial σ K) ^ α} :
          Set (MvPolynomial σ K)))) ↔
      ∃ P₁ ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ J),
        P = P₁ ⊔ Ideal.span ({(X i : MvPolynomial σ K)} : Set (MvPolynomial σ K)) := by
  have hdisj : Disjoint (monomialIdealVarSupport J)
      (monomialIdealVarSupport
        (Ideal.span ({(X i : MvPolynomial σ K) ^ α} : Set (MvPolynomial σ K)))) := by
    rw [monomialIdealVarSupport_span_X_pow i (by omega), Set.disjoint_singleton_right]
    exact hi
  rw [hJ.mem_associatedPrimes_sup_iff_of_disjoint_varSupport (isMonomialIdeal_span_X_pow i α) hdisj]
  simp only [mem_associatedPrimes_span_X_pow_iff i hα, exists_eq_left]

/-- Monomial-prime form of `IsMonomialIdeal.mem_associatedPrimes_sup_span_X_pow_iff`: a prime
monomial ideal `P` is an associated prime of `J ⊔ Ideal.span {X i ^ α}` (with
`i ∉ monomialIdealVarSupport J`, `1 ≤ α`) iff `X i ∈ P` and `monomialEraseVar P i` is an
associated prime of `J`. -/
theorem IsMonomialIdeal.mem_associatedPrimes_sup_span_X_pow_iff_of_isPrime
    {J P : Ideal (MvPolynomial σ K)} (hJ : IsMonomialIdeal J) (hP : IsMonomialIdeal P)
    [P.IsPrime] {i : σ} (hi : i ∉ monomialIdealVarSupport J) {α : ℕ} (hα : 1 ≤ α) :
    P ∈ associatedPrimes (MvPolynomial σ K)
        (MvPolynomial σ K ⧸ (J ⊔ Ideal.span ({(X i : MvPolynomial σ K) ^ α} :
          Set (MvPolynomial σ K)))) ↔
      (X i : MvPolynomial σ K) ∈ P ∧
        monomialEraseVar P i ∈ associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ J) := by
  rw [hJ.mem_associatedPrimes_sup_span_X_pow_iff hi hα]
  constructor
  · rintro ⟨P₁, hP₁, hP_eq⟩
    refine ⟨hP_eq ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)), ?_⟩
    obtain ⟨T₁, hP₁T⟩ := (hJ.exists_monomial_colon_eq_of_isAssociatedPrime hP₁).1
    have hiT₁ : i ∉ T₁ := fun hiT ↦
      hi (hJ.mem_varSupport_of_mem_associatedPrimes_X_mem hP₁ (hP₁T ▸ X_mem_coordVarIdeal hiT))
    have herase : monomialEraseVar P i = P₁ := by
      rw [hP_eq, hP₁T, span_X_eq_coordVarIdeal_singleton, ← coordVarIdeal_union,
        monomialEraseVar_coordVarIdeal]
      congr 1; ext j; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun hj ↦ ⟨Or.inl hj, fun heq ↦ hiT₁ (heq ▸ hj)⟩⟩
    rwa [herase]
  · rintro ⟨hXi, herase⟩
    refine ⟨monomialEraseVar P i, herase, ?_⟩
    set S := monomialIdealVarSupport P
    have hiP : i ∈ S := IsMonomialIdeal.mem_monomialIdealVarSupport_iff_X_mem_of_isPrime.mpr hXi
    have hP_eq : P = coordVarIdeal K S := hP.eq_coordVarIdeal_monomialIdealVarSupport
    rw [hP_eq, monomialEraseVar_coordVarIdeal, span_X_eq_coordVarIdeal_singleton,
      ← coordVarIdeal_union, Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hiP)]

end Specializations

/-! ### 4. Corner-element divisibility under variable deletion -/

section CornerDivisibility

variable {σ K : Type*} [Field K] [Finite σ]

/-- Over `[Field K] [Finite σ]`, if `z` is a corner element of an ideal `I` and
`coordVarIdeal K (Set.univ \ {i})` is not an associated prime of
`MvPolynomial σ K ⧸ monomialEraseVar I i`, then `X i ∣ z`. -/
theorem IsMonomialIdeal.X_dvd_of_isCornerElement_of_notMem_associatedPrimes_eraseVar
    {I : Ideal (MvPolynomial σ K)} {z : MvPolynomial σ K}
    (hz : IsCornerElement I z) {i : σ}
    (hnot : coordVarIdeal K (Set.univ \ {i}) ∉
      associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ monomialEraseVar I i)) :
    X i ∣ z := by
  -- Step 1: Assume `¬ X i ∣ z`, write `z = X^α` with `α i = 0`, and realize the deleted colon.
  by_contra hndvd
  obtain ⟨hz_mon, hz_not, hz_mul⟩ := hz
  obtain ⟨α, rfl⟩ := isMonicMonomial_iff.mp hz_mon
  have hαi : α i = 0 := by
    have hnot_supp : i ∉ monomialVarSupport (monomial α (1 : K)) :=
      mt (isMonicMonomial_monomial_one α).mem_monomialVarSupport_iff_X_dvd.mp hndvd
    rw [monomialVarSupport_monomial_one, Finset.mem_coe, Finsupp.notMem_support_iff] at hnot_supp
    exact hnot_supp
  apply hnot
  refine ((isMonomialIdeal_monomialEraseVar I i).isAssociatedPrime_iff_exists_monomial_colon
    (Set.univ \ {i})).mpr ⟨α, ?_⟩
  -- Step 2: Check `(I \ X_i : X^α) = coordVarIdeal K (Set.univ \ {i})` on monic monomials.
  have hcol_mon := (isMonomialIdeal_monomialEraseVar I i).isMonomialIdeal_colon_singleton_monomial α
  refine (hcol_mon.ext_iff
    (isMonomialIdeal_coordVarIdeal K (Set.univ \ {i}))).mpr fun β ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul,
    monomial_one_mem_monomialEraseVar_iff, mem_coordVarIdeal_iff, support_monomial_one_eq]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
    true_and]
  constructor
  · rintro ⟨γ, hγI, hγi, hγ_le⟩
    by_contra hall
    push Not at hall
    have hγα : γ ≤ α := fun j ↦ by
      by_cases hji : j = i
      · subst hji; rw [hγi]; exact Nat.zero_le _
      · have hj := hγ_le j
        rw [Finsupp.add_apply, hall j hji, zero_add] at hj
        exact hj
    exact hz_not (monomial_one_mem_of_le hγα hγI)
  · rintro ⟨j, hji, hβj⟩
    refine ⟨Finsupp.single j 1 + α, ?_, ?_, ?_⟩
    · rw [mem_monomialUpperSet_iff, ← one_mul (1 : K), ← monomial_mul_monomial, ← X]
      exact hz_mul j
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hji), hαi]
    · exact add_le_add (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hβj)) le_rfl

/-- Over `[Field K] [Finite σ]`, if `z` is a corner element of `I ^ t` for a monomial ideal `I`
and `coordVarIdeal K (Set.univ \ {i})` is not an associated prime of
`MvPolynomial σ K ⧸ (monomialEraseVar I i) ^ t`, then `X i ∣ z`. -/
theorem IsMonomialIdeal.X_dvd_of_isCornerElement_pow_of_notMem_associatedPrimes_eraseVar
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) {t : ℕ} {z : MvPolynomial σ K}
    (hz : IsCornerElement (I ^ t) z) {i : σ}
    (hnot : coordVarIdeal K (Set.univ \ {i}) ∉
      associatedPrimes (MvPolynomial σ K) (MvPolynomial σ K ⧸ (monomialEraseVar I i) ^ t)) :
    X i ∣ z :=
  IsMonomialIdeal.X_dvd_of_isCornerElement_of_notMem_associatedPrimes_eraseVar hz
    (hI.monomialEraseVar_pow t i ▸ hnot)

end CornerDivisibility

/-! ### 5. Concrete bivariate witnesses over `ℚ` -/

section Witnesses

/-- In `MvPolynomial (Fin 2) ℚ`, `X 0` is a corner element of
`varDeletionWitnessIdeal = (X 0 ^ 2, X 0 * X 1)`. -/
theorem isCornerElement_varDeletionWitnessIdeal_X_zero :
    IsCornerElement varDeletionWitnessIdeal (X (0 : Fin 2)) := by
  refine ⟨isMonicMonomial_X 0, ?_, fun i ↦ ?_⟩
  · intro hmem
    have hmem' : X (0 : Fin 2) ∈ Ideal.embIdeal := by
      rw [Ideal.embIdeal_def, ← varDeletionWitnessIdeal_def]; exact hmem
    have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈
        Ideal.embIdeal.colon ({monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℚ)} :
          Set (MvPolynomial (Fin 2) ℚ)) := by
      rw [Submodule.mem_colon_singleton, one_smul, ← X]; exact hmem'
    rw [assocPrimeWitnessIdeal_colon_X_zero] at h1
    exact (isMaximal_idealOfVars (σ := Fin 2) (K := ℚ)).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  · fin_cases i <;> dsimp
    · rw [varDeletionWitnessIdeal_def, ← sq]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [varDeletionWitnessIdeal_def, mul_comm]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- In `MvPolynomial (Fin 2) ℚ`, `idealOfVars (Fin 2) ℚ` is not an associated prime of
`varDeletionPureSqIdeal = (X 0 ^ 2)` because `1 ∉ monomialIdealVarSupport varDeletionPureSqIdeal`.
-/
theorem idealOfVars_notMem_associatedPrimes_varDeletionPureSqIdeal :
    idealOfVars (Fin 2) ℚ ∉
      associatedPrimes (MvPolynomial (Fin 2) ℚ)
        (MvPolynomial (Fin 2) ℚ ⧸ varDeletionPureSqIdeal) := by
  refine IsMonomialIdeal.idealOfVars_notMem_associatedPrimes_of_notMem_varSupport
    isMonomialIdeal_varDeletionPureSqIdeal (i := 1) ?_
  rw [monomialIdealVarSupport_varDeletionPureSqIdeal]
  decide

/-- Bivariate disjoint-support pure-power sum ideal `(X 0 ^ 2) ⊔ (X 1 ^ 3)` in
`MvPolynomial (Fin 2) ℚ`. -/
noncomputable def disjointPurePowerSum : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2} ⊔
    Ideal.span {(X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 3}

/-- Definitional expansion of `MvPolynomial.disjointPurePowerSum`. -/
lemma disjointPurePowerSum_def :
    disjointPurePowerSum =
      Ideal.span ({(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) ⊔
        Ideal.span ({(X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 3} :
          Set (MvPolynomial (Fin 2) ℚ)) := by rfl

/-- The unique associated prime of `MvPolynomial (Fin 2) ℚ ⧸ disjointPurePowerSum` is
`idealOfVars (Fin 2) ℚ`. -/
theorem associatedPrimes_disjointPurePowerSum_eq :
    associatedPrimes (MvPolynomial (Fin 2) ℚ)
        (MvPolynomial (Fin 2) ℚ ⧸ disjointPurePowerSum) =
      {idealOfVars (Fin 2) ℚ} := by
  have hdisj : Disjoint
      (monomialIdealVarSupport (Ideal.span ({(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2} :
        Set (MvPolynomial (Fin 2) ℚ))))
      (monomialIdealVarSupport (Ideal.span ({(X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 3} :
        Set (MvPolynomial (Fin 2) ℚ)))) := by
    rw [monomialIdealVarSupport_span_X_pow (0 : Fin 2) (by decide),
      monomialIdealVarSupport_span_X_pow (1 : Fin 2) (by decide)]
    simp
  ext P
  rw [disjointPurePowerSum_def,
    (isMonomialIdeal_span_X_pow (0 : Fin 2) 2).mem_associatedPrimes_sup_iff_of_disjoint_varSupport
      (isMonomialIdeal_span_X_pow (1 : Fin 2) 3) hdisj,
    Set.mem_singleton_iff]
  simp only [mem_associatedPrimes_span_X_pow_iff (0 : Fin 2) (by decide : 1 ≤ 2),
    mem_associatedPrimes_span_X_pow_iff (1 : Fin 2) (by decide : 1 ≤ 3), exists_eq_left]
  have hjoin : Ideal.span ({(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ)} :
        Set (MvPolynomial (Fin 2) ℚ)) ⊔
      Ideal.span ({(X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ)} : Set (MvPolynomial (Fin 2) ℚ)) =
      idealOfVars (Fin 2) ℚ := by
    rw [span_X_eq_coordVarIdeal_singleton, span_X_eq_coordVarIdeal_singleton,
      ← coordVarIdeal_union, ← coordVarIdeal_univ]
    congr 1; ext i; fin_cases i <;> simp
  rw [hjoin]

/-- In `MvPolynomial (Fin 2) ℚ`, `X 0 * X 1 ^ 2` is a corner element of
`disjointPurePowerSum = (X 0 ^ 2, X 1 ^ 3)`. -/
theorem isCornerElement_disjointPurePowerSum_witness :
    IsCornerElement disjointPurePowerSum ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 ^ 2) := by
  refine ⟨(isMonicMonomial_X 0).mul ((isMonicMonomial_X 1).pow 2), ?_, fun i ↦ ?_⟩
  · intro hmem
    have hrew : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 ^ 2 =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
      rw [X, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [disjointPurePowerSum_def, hrew,
      (isMonomialIdeal_span_X_pow (0 : Fin 2) 2).monomial_mem_sup_iff
        (isMonomialIdeal_span_X_pow (1 : Fin 2) 3)] at hmem
    rcases hmem with h0 | h1
    · rw [X_pow_eq_monomial, monomial_one_mem_span_monomial_one_iff] at h0
      have h0' := h0 0; simp at h0'
    · rw [X_pow_eq_monomial, monomial_one_mem_span_monomial_one_iff] at h1
      have h1' := h1 1; simp at h1'
  · rw [disjointPurePowerSum_def]
    fin_cases i <;> dsimp
    · have heq : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * (X 0 * X 1 ^ 2) =
          X 1 ^ 2 * (X 0 ^ 2) := by ring
      rw [heq]
      exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))
    · have heq : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) * (X 0 * X 1 ^ 2) =
          X 0 * (X 1 ^ 3) := by ring
      rw [heq]
      exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))

/-- Every corner element of `varDeletionWitnessIdeal ^ t` (`1 ≤ t`) in `MvPolynomial (Fin 2) ℚ`
is divisible by `X 0`. -/
theorem X_zero_dvd_of_isCornerElement_varDeletionWitnessIdeal_pow {t : ℕ} (ht : 1 ≤ t)
    {z : MvPolynomial (Fin 2) ℚ} (hz : IsCornerElement (varDeletionWitnessIdeal ^ t) z) :
    X (0 : Fin 2) ∣ z := by
  have herase : monomialEraseVar varDeletionWitnessIdeal 0 = ⊥ := by
    refine ((isMonomialIdeal_monomialEraseVar _ 0).ext_iff isMonomialIdeal_bot).mpr fun β ↦ ?_
    rw [monomial_one_mem_monomialEraseVar_iff]
    simp only [Ideal.mem_bot, monomial_eq_zero, one_ne_zero, iff_false, not_exists, not_and]
    intro α hα hα0 _
    have hle : varDeletionWitnessIdeal ≤ Ideal.span ({(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ)} :
        Set (MvPolynomial (Fin 2) ℚ)) := by
      rw [varDeletionWitnessIdeal_def, Ideal.span_le]
      rintro _ (rfl | rfl)
      · rw [sq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    have hmemX : monomial α (1 : ℚ) ∈ coordVarIdeal ℚ ({0} : Set (Fin 2)) := by
      rw [← span_X_eq_coordVarIdeal_singleton]; exact hle hα
    rw [mem_coordVarIdeal_iff, support_monomial_one_eq] at hmemX
    obtain ⟨j, hj0, hαj⟩ := hmemX α (Finset.mem_singleton_self α)
    rw [Set.mem_singleton_iff] at hj0
    exact hαj (hj0 ▸ hα0)
  refine IsMonomialIdeal.X_dvd_of_isCornerElement_pow_of_notMem_associatedPrimes_eraseVar
    isMonomialIdeal_varDeletionWitnessIdeal hz ?_
  rw [herase, ← Ideal.zero_eq_bot, zero_pow (by omega), Ideal.zero_eq_bot]
  intro hmem
  have h1 : (1 : Fin 2) ∈ monomialIdealVarSupport (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) :=
    isMonomialIdeal_bot.mem_varSupport_of_mem_associatedPrimes_X_mem hmem
      (X_mem_coordVarIdeal ⟨Set.mem_univ 1, by decide⟩)
  rw [monomialIdealVarSupport_bot] at h1
  exact h1

end Witnesses

end MvPolynomial
end

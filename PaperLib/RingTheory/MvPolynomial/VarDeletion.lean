module

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

/-!
# Variable Support and Monomial Deletion for Multivariate Polynomial Ideals

Over a commutative semiring `R` and variable index type `σ`, this module develops the
combinatorial variable-support and variable-deletion calculus on `MvPolynomial σ R` and its
monomial ideals:

1. **Monic monomials and polynomial variable support** (`IsMonicMonomial`, `monomialVarSupport`):
   closure of monic monomials `monomial α 1`, support laws, divisibility
   `i ∈ monomialVarSupport f ↔ X i ∣ f` over `[Nontrivial R]`, pure variable-power
   characterization, and invariance under positive powers.
2. **Ideal variable support and coordinate filtering** (`monomialIdealVarSupport`): variable
   support via `minimalMonomialExponents`, behavior under lattice joins, products, powers,
   monomial colons, coordinate ideals, pure-power ideals, principal monomial ideals, and the
   coordinate-filtering criterion.
3. **Monomial deletion** (`monomialDeletion`, `monomialEraseVar`): deleting variable sets `I \ S`
   and single variables `I \ X_i`, minimal-basis spans, coordinate-ideal and `idealOfVars`
   deletion, multiplicativity and commutation with powers `(I \ X_i)^t = I^t \ X_i`, prime
   monomial ideal characterization `P = coordVarIdeal R (monomialIdealVarSupport P)`, and
   preservation of squarefree monomial ideals.
4. **Bivariate witnesses over `ℚ`**: contrasting `(X 0 ^ 2, X 0 * X 1)` with its `X 1`-deletion
   `(X 0 ^ 2)`, including squares and variable support.

## Main declarations

- `MvPolynomial.IsMonicMonomial`, `MvPolynomial.monomialVarSupport`,
  `MvPolynomial.IsMonicMonomial.mem_monomialVarSupport_iff_X_dvd`,
  `MvPolynomial.IsMonicMonomial.monomialVarSupport_eq_singleton_iff`,
  `MvPolynomial.IsMonicMonomial.monomialVarSupport_pow`
- `MvPolynomial.monomialIdealVarSupport`,
  `MvPolynomial.monomialIdealVarSupport_span_monomial_one`,
  `MvPolynomial.IsMonomialIdeal.monomial_one_mem_iff_filter_of_varSupport_subset`
- `MvPolynomial.monomialDeletion`, `MvPolynomial.monomialEraseVar`,
  `MvPolynomial.IsMonomialIdeal.monomialDeletion_eq_span_minimalMonomialExponents`,
  `MvPolynomial.IsMonomialIdeal.monomialEraseVar_pow`,
  `MvPolynomial.IsMonomialIdeal.monomialEraseVar_eq_self_iff`,
  `MvPolynomial.IsMonomialIdeal.eq_coordVarIdeal_monomialIdealVarSupport`,
  `MvPolynomial.IsMonomialIdeal.isSquarefreeMonomialIdeal_monomialEraseVar`
- `MvPolynomial.varDeletionWitnessIdeal`, `MvPolynomial.varDeletionPureSqIdeal`,
  `MvPolynomial.monomialEraseVar_varDeletionWitnessIdeal_one`,
  `MvPolynomial.monomialEraseVar_varDeletionWitnessIdeal_sq_one`,
  `MvPolynomial.monomialIdealVarSupport_varDeletionPureSqIdeal`
-/

public section

namespace MvPolynomial

/-! ### 1. Monic monomials and polynomial variable support -/

section MonicMonomialAndSupport
variable {σ R : Type*} [CommSemiring R]

/-- A polynomial `f : MvPolynomial σ R` is a monic monomial if `f = monomial α 1`. -/
def IsMonicMonomial (f : MvPolynomial σ R) : Prop :=
  ∃ α : σ →₀ ℕ, f = monomial α (1 : R)

/-- Definitional expansion of `MvPolynomial.IsMonicMonomial`. -/
lemma isMonicMonomial_def (f : MvPolynomial σ R) :
    IsMonicMonomial f = (∃ α : σ →₀ ℕ, f = monomial α (1 : R)) := by rfl

/-- Characterization of `MvPolynomial.IsMonicMonomial`. -/
@[simp, grind =] lemma isMonicMonomial_iff {f : MvPolynomial σ R} :
    IsMonicMonomial f ↔ ∃ α : σ →₀ ℕ, f = monomial α (1 : R) := Iff.rfl

/-- Every pure unit-coefficient monomial `monomial α 1` is a monic monomial. -/
theorem isMonicMonomial_monomial_one (α : σ →₀ ℕ) : IsMonicMonomial (monomial α (1 : R)) :=
  ⟨α, rfl⟩

/-- The unit polynomial `1` is a monic monomial. -/
theorem isMonicMonomial_one : IsMonicMonomial (1 : MvPolynomial σ R) := ⟨0, rfl⟩

/-- Every coordinate variable `X i` is a monic monomial. -/
theorem isMonicMonomial_X (i : σ) : IsMonicMonomial (X i : MvPolynomial σ R) :=
  ⟨Finsupp.single i 1, rfl⟩

/-- Monic monomials are closed under multiplication. -/
theorem IsMonicMonomial.mul {f g : MvPolynomial σ R} (hf : IsMonicMonomial f)
    (hg : IsMonicMonomial g) : IsMonicMonomial (f * g) := by
  obtain ⟨α, rfl⟩ := hf; obtain ⟨β, rfl⟩ := hg
  exact ⟨α + β, by rw [monomial_mul_monomial, mul_one]⟩

/-- Monic monomials are closed under natural-number powers. -/
theorem IsMonicMonomial.pow {f : MvPolynomial σ R} (hf : IsMonicMonomial f) (n : ℕ) :
    IsMonicMonomial (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMonicMonomial_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

/-- Finite products of monic monomials are monic monomials. -/
theorem isMonicMonomial_finset_prod {ι : Type*} (s : Finset ι) {g : ι → MvPolynomial σ R}
    (hg : ∀ x ∈ s, IsMonicMonomial (g x)) : IsMonicMonomial (∏ x ∈ s, g x) :=
  Finset.prod_induction g IsMonicMonomial (fun _ _ ↦ IsMonicMonomial.mul) isMonicMonomial_one hg

/-- Over `[Nontrivial R]`, every monic monomial is nonzero. -/
theorem IsMonicMonomial.ne_zero [Nontrivial R] {f : MvPolynomial σ R} (hf : IsMonicMonomial f) :
    f ≠ 0 := by
  obtain ⟨α, rfl⟩ := hf; exact monomial_eq_zero.not.mpr one_ne_zero

/-- Variable support of `f : MvPolynomial σ R`, uniting `α.support` over `α ∈ f.support`. -/
def monomialVarSupport (f : MvPolynomial σ R) : Set σ :=
  ⋃ α ∈ f.support, (α.support : Set σ)

/-- Definitional expansion of `MvPolynomial.monomialVarSupport`. -/
lemma monomialVarSupport_def (f : MvPolynomial σ R) :
    monomialVarSupport f = ⋃ α ∈ f.support, (α.support : Set σ) := by rfl

/-- Membership criterion for `MvPolynomial.monomialVarSupport`: `i ∈ monomialVarSupport f` iff
some exponent in `f.support` has nonzero `i`-th coordinate. -/
@[simp, grind =] lemma mem_monomialVarSupport_iff {f : MvPolynomial σ R} {i : σ} :
    i ∈ monomialVarSupport f ↔ ∃ α ∈ f.support, α i ≠ 0 := by
  simp [monomialVarSupport_def, Finsupp.mem_support_iff]

/-- The variable support of `0 : MvPolynomial σ R` is empty. -/
@[simp] theorem monomialVarSupport_zero : monomialVarSupport (0 : MvPolynomial σ R) = ∅ := by
  simp [monomialVarSupport_def]

/-- The variable support of `1 : MvPolynomial σ R` is empty. -/
@[simp] theorem monomialVarSupport_one : monomialVarSupport (1 : MvPolynomial σ R) = ∅ := by
  ext i; rw [mem_monomialVarSupport_iff]
  simp only [Set.mem_empty_iff_false, iff_false, not_exists, not_and, Classical.not_not]
  intro α hα; simp [Finset.mem_singleton.mp (support_monomial_subset hα)]

section NontrivialSupport
variable [Nontrivial R]
private lemma support_monomial_one_eq (α : σ →₀ ℕ) : (monomial α (1 : R)).support = {α} := by
  classical
  rw [support_monomial, ite_eq_right_iff.mpr fun h ↦ False.elim (one_ne_zero h)]

/-- Over `[Nontrivial R]`, the variable support of `monomial α 1` is `α.support`. -/
@[simp] theorem monomialVarSupport_monomial_one (α : σ →₀ ℕ) :
    monomialVarSupport (monomial α (1 : R)) = (α.support : Set σ) := by
  ext i; simp [monomialVarSupport_def, support_monomial_one_eq]

/-- Over `[Nontrivial R]`, the variable support of `X i` is `{i}`. -/
@[simp] theorem monomialVarSupport_X (i : σ) :
    monomialVarSupport (X i : MvPolynomial σ R) = {i} := by
  rw [X, monomialVarSupport_monomial_one, Finsupp.support_single i one_ne_zero,
    Finset.coe_singleton]

/-- Over `[Nontrivial R]`, the variable support of `X i ^ k` (`k ≠ 0`) is `{i}`. -/
theorem monomialVarSupport_X_pow (i : σ) {k : ℕ} (hk : k ≠ 0) :
    monomialVarSupport ((X i : MvPolynomial σ R) ^ k) = {i} := by
  rw [X_pow_eq_monomial, monomialVarSupport_monomial_one, Finsupp.support_single i hk,
    Finset.coe_singleton]

/-- Over `[Nontrivial R]`, variable support converts products of monic monomials to unions. -/
theorem IsMonicMonomial.monomialVarSupport_mul {f g : MvPolynomial σ R}
    (hf : IsMonicMonomial f) (hg : IsMonicMonomial g) :
    monomialVarSupport (f * g) = monomialVarSupport f ∪ monomialVarSupport g := by
  obtain ⟨α, rfl⟩ := hf; obtain ⟨β, rfl⟩ := hg
  rw [monomial_mul_monomial, mul_one, monomialVarSupport_monomial_one,
    monomialVarSupport_monomial_one, monomialVarSupport_monomial_one]
  ext i; by_cases h : α i = 0 <;> simp [Finsupp.mem_support_iff, h]

/-- Over `[Nontrivial R]`, a monic monomial equals `1` iff its variable support is empty. -/
theorem IsMonicMonomial.eq_one_iff_monomialVarSupport_eq_empty {f : MvPolynomial σ R}
    (hf : IsMonicMonomial f) : f = 1 ↔ monomialVarSupport f = ∅ := by
  obtain ⟨α, rfl⟩ := hf
  rw [monomialVarSupport_monomial_one, Finset.coe_eq_empty, Finsupp.support_eq_empty]
  exact ⟨fun h ↦ monomial_left_injective one_ne_zero h, fun h ↦ by rw [h]; rfl⟩

/-- Over `[Nontrivial R]`, `X i ∣ f` iff `i ∈ monomialVarSupport f` for a monic monomial `f`. -/
theorem IsMonicMonomial.mem_monomialVarSupport_iff_X_dvd {f : MvPolynomial σ R}
    (hf : IsMonicMonomial f) {i : σ} : i ∈ monomialVarSupport f ↔ X i ∣ f := by
  classical
  obtain ⟨α, rfl⟩ := hf
  rw [monomialVarSupport_monomial_one, Finset.mem_coe, Finsupp.mem_support_iff]
  refine ⟨fun hne ↦ ?_, fun ⟨g, hg⟩ hα0 ↦ ?_⟩
  · obtain ⟨β, rfl⟩ := exists_add_of_le
      (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hne))
    exact ⟨monomial β 1, by rw [X, monomial_mul_monomial, mul_one]⟩
  · have hc1 : (monomial α (1 : R)).coeff α = 1 := by
      rw [coeff_monomial, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    rw [hg, X, coeff_mul] at hc1
    have hsum0 : (∑ pq ∈ Finset.antidiagonal α,
        (monomial (Finsupp.single i 1) (1 : R)).coeff pq.1 * g.coeff pq.2) = 0 := by
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have hpq1_i : pq.1 i = 0 := by
        have hi := congrArg (· i) (Finset.mem_antidiagonal.mp hpq)
        simp only [Finsupp.add_apply, hα0] at hi; omega
      have hne : Finsupp.single i 1 ≠ pq.1 := fun heq ↦ by
        rw [← heq, Finsupp.single_eq_same] at hpq1_i; exact one_ne_zero hpq1_i
      rw [coeff_monomial, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h), zero_mul]
    exact one_ne_zero (hc1.symm.trans hsum0)

/-- Over `[Nontrivial R]`, `monomialVarSupport f = {j}` iff `f = X j ^ k` for some `k ≥ 1`. -/
theorem IsMonicMonomial.monomialVarSupport_eq_singleton_iff {f : MvPolynomial σ R}
    (hf : IsMonicMonomial f) {j : σ} :
    monomialVarSupport f = {j} ↔ ∃ k ≥ 1, f = X j ^ k := by
  refine ⟨fun hsupp ↦ ?_, fun ⟨k, hk, hfk⟩ ↦ hfk ▸ monomialVarSupport_X_pow j (by omega)⟩
  obtain ⟨α, rfl⟩ := hf; rw [monomialVarSupport_monomial_one] at hsupp
  have hfin : α.support = {j} := Finset.coe_inj.mp (by rwa [Finset.coe_singleton])
  have hj_pos : α j ≥ 1 :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hfin ▸ Finset.mem_singleton_self j))
  have hα_eq : α = Finsupp.single j (α j) := by
    ext i; by_cases hij : i = j
    · subst hij; simp
    · have hi_not : i ∉ α.support := by rw [hfin]; exact Finset.notMem_singleton.mpr hij
      rw [Finsupp.notMem_support_iff.mp hi_not, Finsupp.single_eq_of_ne hij]
  exact ⟨α j, hj_pos, by rw [X_pow_eq_monomial, ← hα_eq]⟩

/-- Over `[Nontrivial R]`, raising a monic monomial to any positive power `1 ≤ n` preserves its
variable support. -/
theorem IsMonicMonomial.monomialVarSupport_pow {f : MvPolynomial σ R}
    (hf : IsMonicMonomial f) {n : ℕ} (hn : 1 ≤ n) :
    monomialVarSupport (f ^ n) = monomialVarSupport f := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · rw [zero_add, pow_one]
    · rw [pow_succ, (hf.pow (k + 1)).monomialVarSupport_mul hf, ih (by omega), Set.union_self]
end NontrivialSupport
end MonicMonomialAndSupport

/-! ### 2. Ideal variable support and coordinate filtering -/

section IdealVarSupportAndDeletion
variable {σ R : Type*} [CommSemiring R]

/-- Variable support of `I : Ideal (MvPolynomial σ R)` via `minimalMonomialExponents I`. -/
def monomialIdealVarSupport (I : Ideal (MvPolynomial σ R)) : Set σ :=
  ⋃ α ∈ minimalMonomialExponents I, (α.support : Set σ)

/-- Definitional expansion of `MvPolynomial.monomialIdealVarSupport`. -/
lemma monomialIdealVarSupport_def (I : Ideal (MvPolynomial σ R)) :
    monomialIdealVarSupport I = ⋃ α ∈ minimalMonomialExponents I, (α.support : Set σ) := by rfl

/-- Membership criterion for `MvPolynomial.monomialIdealVarSupport`: `i ∈ monomialIdealVarSupport I`
iff some minimal monomial exponent `α` of `I` satisfies `α i ≠ 0`. -/
@[simp, grind =] lemma mem_monomialIdealVarSupport_iff {I : Ideal (MvPolynomial σ R)} {i : σ} :
    i ∈ monomialIdealVarSupport I ↔ ∃ α ∈ minimalMonomialExponents I, α i ≠ 0 := by
  simp [monomialIdealVarSupport_def, Finsupp.mem_support_iff]

/-- The variable support of the unit ideal `⊤` is empty. -/
@[simp] theorem monomialIdealVarSupport_top :
    monomialIdealVarSupport (⊤ : Ideal (MvPolynomial σ R)) = ∅ := by
  ext i; rw [mem_monomialIdealVarSupport_iff]
  simp only [Set.mem_empty_iff_false, iff_false, not_exists, not_and, Classical.not_not]
  intro α hα
  have h0_mem : (0 : σ →₀ ℕ) ∈ monomialUpperSet (⊤ : Ideal (MvPolynomial σ R)) :=
    mem_monomialUpperSet_iff.mpr Submodule.mem_top
  simp [le_antisymm (hα.le_of_le h0_mem bot_le) bot_le]

/-- The variable support of the zero ideal `⊥` is empty. -/
@[simp] theorem monomialIdealVarSupport_bot :
    monomialIdealVarSupport (⊥ : Ideal (MvPolynomial σ R)) = ∅ := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (⊥ : Ideal (MvPolynomial σ R)) ⊤, monomialIdealVarSupport_top]
  ext i; rw [mem_monomialIdealVarSupport_iff]
  simp only [Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro α hα; have hm := hα.prop; rw [monomialUpperSet_bot] at hm
  exact False.elim (UpperSet.notMem_top hm)

private lemma minimalMonomialExponents_coordVarIdeal [Nontrivial R] (S : Set σ) :
    minimalMonomialExponents (coordVarIdeal R S) = (fun i : σ ↦ Finsupp.single i 1) '' S := by
  refine ((isMonomialIdeal_coordVarIdeal R S).eq_minimalMonomialExponents_iff.mpr ⟨?_, ?_⟩).symm
  · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hne hle
    have hij : i = j := by
      by_contra hij
      have h1 : (1 : ℕ) ≤ 0 := by
        simpa [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] using hle i
      omega
    exact hne (congrArg (fun k ↦ Finsupp.single k 1) hij)
  · rw [coordVarIdeal_def, Set.image_image]; rfl

/-- Over `[Nontrivial R]`, `monomialIdealVarSupport (coordVarIdeal R S) = S`. -/
@[simp] theorem monomialIdealVarSupport_coordVarIdeal [Nontrivial R] (S : Set σ) :
    monomialIdealVarSupport (coordVarIdeal R S) = S := by
  ext i; rw [mem_monomialIdealVarSupport_iff, minimalMonomialExponents_coordVarIdeal]
  refine ⟨?_, fun hiS ↦ ⟨Finsupp.single i 1, ⟨i, hiS, rfl⟩, by simp⟩⟩
  rintro ⟨_, ⟨j, hjS, rfl⟩, hne⟩
  by_cases hij : i = j
  · exact hij ▸ hjS
  · exact False.elim (hne (Finsupp.single_eq_of_ne hij))

private lemma minimalMonomialExponents_purePowerIdeal [Nontrivial R] (a : σ →₀ ℕ) :
    minimalMonomialExponents (purePowerIdeal R a) =
      (fun i : σ ↦ Finsupp.single i (a i)) '' (a.support : Set σ) := by
  refine ((isMonomialIdeal_purePowerIdeal R a).eq_minimalMonomialExponents_iff.mpr ⟨?_, ?_⟩).symm
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, _, rfl⟩ hne hle
    have hai : a i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hij : i = j := by
      by_contra hij
      have h1 : a i ≤ 0 := by
        simpa [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] using hle i
      omega
    exact hne (congrArg (fun k ↦ Finsupp.single k (a k)) hij)
  · rw [purePowerIdeal_def, Set.image_image]; congr 1; ext f; simp [X_pow_eq_monomial]

/-- Over `[Nontrivial R]`, `monomialIdealVarSupport (purePowerIdeal R a) = a.support`. -/
@[simp] theorem monomialIdealVarSupport_purePowerIdeal [Nontrivial R] (a : σ →₀ ℕ) :
    monomialIdealVarSupport (purePowerIdeal R a) = (a.support : Set σ) := by
  ext i; rw [mem_monomialIdealVarSupport_iff, minimalMonomialExponents_purePowerIdeal]
  refine ⟨?_, fun hi ↦ ⟨Finsupp.single i (a i), ⟨i, hi, rfl⟩,
    by simpa using Finsupp.mem_support_iff.mp hi⟩⟩
  rintro ⟨_, ⟨j, hj, rfl⟩, hne⟩
  by_cases hij : i = j
  · exact hij ▸ hj
  · exact False.elim (hne (Finsupp.single_eq_of_ne hij))

private lemma monomialIdealVarSupport_subset_of_eq_span [Nontrivial R]
    {I : Ideal (MvPolynomial σ R)} {B : Set (σ →₀ ℕ)}
    (hB : I = Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : R)) '' B)) :
    monomialIdealVarSupport I ⊆ ⋃ β ∈ B, (β.support : Set σ) := by
  have hsub := IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hB
  intro i hi; rw [monomialIdealVarSupport_def, Set.mem_iUnion₂] at hi
  obtain ⟨α, hα, hiα⟩ := hi; exact Set.mem_biUnion (hsub hα) hiα

/-- Variable support of `I ⊔ J` lies in the union of the variable supports of `I` and `J`. -/
theorem IsMonomialIdeal.monomialIdealVarSupport_sup_subset
    {I J : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) :
    monomialIdealVarSupport (I ⊔ J) ⊆ monomialIdealVarSupport I ∪ monomialIdealVarSupport J := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (I ⊔ J) ⊤, monomialIdealVarSupport_top]; exact Set.empty_subset _
  have hspan : I ⊔ J = Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : R)) ''
      (minimalMonomialExponents I ∪ minimalMonomialExponents J)) := by
    rw [Set.image_union, Ideal.span_union, ← hI.eq_span_minimalMonomialExponents,
      ← hJ.eq_span_minimalMonomialExponents]
  refine (monomialIdealVarSupport_subset_of_eq_span hspan).trans fun i hi ↦ ?_
  rw [Set.mem_iUnion₂] at hi; rcases hi with ⟨β, (hβI | hβJ), hiβ⟩
  · exact Or.inl (Set.mem_biUnion hβI hiβ)
  · exact Or.inr (Set.mem_biUnion hβJ hiβ)

/-- Variable support of `I * J` lies in the union of the variable supports of `I` and `J`. -/
theorem IsMonomialIdeal.monomialIdealVarSupport_mul_subset
    {I J : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) :
    monomialIdealVarSupport (I * J) ⊆ monomialIdealVarSupport I ∪ monomialIdealVarSupport J := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (I * J) ⊤, monomialIdealVarSupport_top]; exact Set.empty_subset _
  have hspan : I * J = Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : R)) ''
      Set.image2 (· + ·) (minimalMonomialExponents I) (minimalMonomialExponents J)) := by
    conv_lhs => rw [hI.eq_span_minimalMonomialExponents, hJ.eq_span_minimalMonomialExponents]
    exact span_monomial_image_mul_span_monomial_image _ _
  refine (monomialIdealVarSupport_subset_of_eq_span hspan).trans fun i hi ↦ ?_
  rw [Set.mem_iUnion₂] at hi; rcases hi with ⟨_, ⟨α, hα, β, hβ, rfl⟩, hi_add⟩
  rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply] at hi_add
  by_cases hαi : α i = 0
  · exact Or.inr (mem_monomialIdealVarSupport_iff.mpr ⟨β, hβ, by omega⟩)
  · exact Or.inl (mem_monomialIdealVarSupport_iff.mpr ⟨α, hα, hαi⟩)

/-- Variable support of `I ^ n` is contained in `monomialIdealVarSupport I`. -/
theorem IsMonomialIdeal.monomialIdealVarSupport_pow_subset
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (n : ℕ) :
    monomialIdealVarSupport (I ^ n) ⊆ monomialIdealVarSupport I := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top, monomialIdealVarSupport_top]; exact Set.empty_subset _
  | succ n ih =>
    rw [pow_succ]
    exact ((hI.pow n).monomialIdealVarSupport_mul_subset hI).trans
      (Set.union_subset ih Set.Subset.rfl)

/-- Variable support of `I.colon {monomial γ 1}` is contained in `monomialIdealVarSupport I`. -/
theorem IsMonomialIdeal.monomialIdealVarSupport_colon_singleton_monomial_subset
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (γ : σ →₀ ℕ) :
    monomialIdealVarSupport (I.colon ({monomial γ (1 : R)} : Set (MvPolynomial σ R))) ⊆
      monomialIdealVarSupport I := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (I.colon _) ⊤, monomialIdealVarSupport_top]; exact Set.empty_subset _
  have hspan : I.colon ({monomial γ (1 : R)} : Set (MvPolynomial σ R)) =
      Ideal.span ((fun m : σ →₀ ℕ ↦ monomial m (1 : R)) ''
        ((· - γ) '' minimalMonomialExponents I)) := by
    rw [hI.colon_singleton_monomial]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono ?_)
    · rintro _ ⟨β, hβ, rfl⟩; obtain ⟨α, hα, hαβ⟩ := exists_minimalMonomialExponents_le hβ
      exact monomial_one_mem_of_le (tsub_le_tsub_right hαβ γ)
        (Ideal.subset_span ⟨α - γ, ⟨α, hα, rfl⟩, rfl⟩)
    · rw [Set.image_image]
      exact Set.image_mono (minimalMonomialExponents_subset_monomialUpperSet I)
  refine (monomialIdealVarSupport_subset_of_eq_span hspan).trans fun i hi ↦ ?_
  rw [Set.mem_iUnion₂] at hi; rcases hi with ⟨_, ⟨α, hα, rfl⟩, hi_sub⟩
  rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply] at hi_sub
  exact mem_monomialIdealVarSupport_iff.mpr ⟨α, hα, by omega⟩

/-- Over `[Nontrivial R]`, the variable support of the principal monomial ideal
`Ideal.span {monomial α 1}` is `(α.support : Set σ)`. -/
@[simp] theorem monomialIdealVarSupport_span_monomial_one [Nontrivial R] (α : σ →₀ ℕ) :
    monomialIdealVarSupport (Ideal.span ({monomial α (1 : R)} : Set (MvPolynomial σ R))) =
      (α.support : Set σ) := by
  have hspan : Ideal.span ({monomial α (1 : R)} : Set (MvPolynomial σ R)) =
      Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : R)) '' {α}) := by
    rw [Set.image_singleton]
  have hmin : minimalMonomialExponents
      (Ideal.span ({monomial α (1 : R)} : Set (MvPolynomial σ R))) = {α} := by
    rw [hspan]
    exact ((isMonomialIdeal_span_monomial_image ({α} : Set (σ →₀ ℕ)))
      |>.eq_minimalMonomialExponents_iff.mpr
      ⟨Set.subsingleton_singleton.isAntichain _, rfl⟩).symm
  rw [monomialIdealVarSupport_def, hmin, Set.biUnion_singleton]

/-- **Coordinate filtering**: if `monomialIdealVarSupport I ⊆ S`, then `monomial β 1 ∈ I` depends
only on `β.filter (· ∈ S)`. -/
theorem IsMonomialIdeal.monomial_one_mem_iff_filter_of_varSupport_subset
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) {S : Set σ} [DecidablePred (· ∈ S)]
    (hS : monomialIdealVarSupport I ⊆ S) (β : σ →₀ ℕ) :
    monomial β (1 : R) ∈ I ↔ monomial (β.filter (· ∈ S)) (1 : R) ∈ I := by
  have hfilt_le : β.filter (· ∈ S) ≤ β := fun i ↦ by
    by_cases hi : i ∈ S <;> simp [Finsupp.filter_apply_pos, Finsupp.filter_apply_neg, hi]
  refine ⟨fun hβ ↦ ?_, monomial_one_mem_of_le hfilt_le⟩
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim (monomial (β.filter (· ∈ S)) (1 : R)) 0 ▸ I.zero_mem
  rw [hI.eq_span_minimalMonomialExponents, mem_ideal_span_monomial_image] at hβ ⊢
  obtain ⟨α, hα, hαβ⟩ := hβ β (by rw [support_monomial_one_eq]; exact Finset.mem_singleton_self β)
  intro m hm; rw [support_monomial_one_eq, Finset.mem_singleton] at hm; subst hm
  refine ⟨α, hα, fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · rw [Finsupp.filter_apply_pos _ _ hi]; exact hαβ i
  · rw [Finsupp.filter_apply_neg _ _ hi]
    have hnot : i ∉ monomialIdealVarSupport I := fun hmem ↦ hi (hS hmem)
    rw [mem_monomialIdealVarSupport_iff] at hnot; push Not at hnot; rw [hnot α hα]

/-! ### 3. Monomial variable deletion -/

/-- **Monomial variable-set deletion** `I \ S`: ideal spanned by `monomial α 1 ∈ I` with
`α.support` disjoint from `S`. -/
noncomputable def monomialDeletion (I : Ideal (MvPolynomial σ R)) (S : Set σ) :
    Ideal (MvPolynomial σ R) :=
  Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) ''
    {α ∈ monomialUpperSet I | Disjoint (α.support : Set σ) S})

/-- Definitional expansion of `MvPolynomial.monomialDeletion`. -/
lemma monomialDeletion_def (I : Ideal (MvPolynomial σ R)) (S : Set σ) :
    monomialDeletion I S = Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) ''
      {α ∈ monomialUpperSet I | Disjoint (α.support : Set σ) S}) := by rfl

/-- **Single-variable monomial deletion** `I \ X_i := monomialDeletion I {i}`. -/
noncomputable def monomialEraseVar (I : Ideal (MvPolynomial σ R)) (i : σ) :
    Ideal (MvPolynomial σ R) := monomialDeletion I {i}

/-- Definitional expansion of `MvPolynomial.monomialEraseVar`. -/
lemma monomialEraseVar_def (I : Ideal (MvPolynomial σ R)) (i : σ) :
    monomialEraseVar I i = monomialDeletion I {i} := by rfl

/-- `monomialDeletion I S` is always a monomial ideal. -/
theorem isMonomialIdeal_monomialDeletion (I : Ideal (MvPolynomial σ R)) (S : Set σ) :
    IsMonomialIdeal (monomialDeletion I S) := isMonomialIdeal_span_monomial_image _

/-- `monomialEraseVar I i` is always a monomial ideal. -/
theorem isMonomialIdeal_monomialEraseVar (I : Ideal (MvPolynomial σ R)) (i : σ) :
    IsMonomialIdeal (monomialEraseVar I i) := isMonomialIdeal_monomialDeletion I {i}

/-- `monomialDeletion I S` is contained in `I`. -/
theorem monomialDeletion_le (I : Ideal (MvPolynomial σ R)) (S : Set σ) :
    monomialDeletion I S ≤ I := by
  rw [monomialDeletion_def, Ideal.span_le]; rintro _ ⟨α, ⟨hα, _⟩, rfl⟩
  exact mem_monomialUpperSet_iff.mp hα

/-- `monomialEraseVar I i` is contained in `I`. -/
theorem monomialEraseVar_le (I : Ideal (MvPolynomial σ R)) (i : σ) : monomialEraseVar I i ≤ I :=
  monomialDeletion_le I {i}

/-- For a monomial ideal `I`, `monomialDeletion I S` is spanned by minimal monomial generators of
`I` disjoint from `S`. -/
theorem IsMonomialIdeal.monomialDeletion_eq_span_minimalMonomialExponents
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (S : Set σ) :
    monomialDeletion I S = Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) ''
      {α ∈ minimalMonomialExponents I | Disjoint (α.support : Set σ) S}) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  rw [monomialDeletion_def]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono ?_)
  · rintro _ ⟨β, ⟨hβ, hdisj⟩, rfl⟩
    have hmem : monomial β (1 : R) ∈ I := mem_monomialUpperSet_iff.mp hβ
    rw [hI.eq_span_minimalMonomialExponents, mem_ideal_span_monomial_image] at hmem
    obtain ⟨α, hα, hαβ⟩ :=
      hmem β (by rw [support_monomial_one_eq]; exact Finset.mem_singleton_self β)
    have hsupp_sub : (α.support : Set σ) ⊆ (β.support : Set σ) := fun j hj ↦ by
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj ⊢; have := hαβ j; omega
    exact monomial_one_mem_of_le hαβ
      (Ideal.subset_span ⟨α, ⟨hα, hdisj.mono_left hsupp_sub⟩, rfl⟩)
  · exact Set.image_mono fun α hα ↦ ⟨minimalMonomialExponents_subset_monomialUpperSet I hα.1, hα.2⟩

/-- For a monomial ideal `I`, `monomialEraseVar I i` is spanned by minimal monomial generators of
`I` with `α i = 0`. -/
theorem IsMonomialIdeal.monomialEraseVar_eq_span_minimalMonomialExponents
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (i : σ) :
    monomialEraseVar I i = Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) ''
      {α ∈ minimalMonomialExponents I | α i = 0}) := by
  rw [monomialEraseVar_def, hI.monomialDeletion_eq_span_minimalMonomialExponents]
  congr 2; ext α; simp [Finsupp.mem_support_iff]

/-- Deleting variable set `S` from `coordVarIdeal R T` yields `coordVarIdeal R (T \ S)`. -/
@[simp] theorem monomialDeletion_coordVarIdeal (T S : Set σ) :
    monomialDeletion (coordVarIdeal R T) S = coordVarIdeal R (T \ S) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  rw [(isMonomialIdeal_coordVarIdeal R T).monomialDeletion_eq_span_minimalMonomialExponents,
    minimalMonomialExponents_coordVarIdeal, coordVarIdeal_def]
  congr 1; ext f; simp only [Set.mem_image, Set.mem_sdiff]
  constructor
  · rintro ⟨_, ⟨⟨j, hjT, rfl⟩, hdisj⟩, rfl⟩
    rw [Finsupp.support_single j one_ne_zero, Finset.coe_singleton,
      Set.disjoint_singleton_left] at hdisj
    exact ⟨j, ⟨hjT, hdisj⟩, rfl⟩
  · rintro ⟨j, ⟨hjT, hjS⟩, rfl⟩
    refine ⟨Finsupp.single j 1, ⟨⟨j, hjT, rfl⟩, ?_⟩, rfl⟩
    rwa [Finsupp.support_single j one_ne_zero, Finset.coe_singleton, Set.disjoint_singleton_left]

/-- Deleting variable `i` from `coordVarIdeal R T` yields `coordVarIdeal R (T \ {i})`. -/
@[simp] theorem monomialEraseVar_coordVarIdeal (T : Set σ) (i : σ) :
    monomialEraseVar (coordVarIdeal R T) i = coordVarIdeal R (T \ {i}) := by
  rw [monomialEraseVar_def, monomialDeletion_coordVarIdeal]

/-- Deleting variable `i` from `idealOfVars σ R` yields `coordVarIdeal R (Set.univ \ {i})`. -/
@[simp] theorem monomialEraseVar_idealOfVars (i : σ) :
    monomialEraseVar (idealOfVars σ R) i = coordVarIdeal R (Set.univ \ {i}) := by
  rw [← coordVarIdeal_univ, monomialEraseVar_coordVarIdeal]

/-- Over `[Nontrivial R]`, `monomial β 1 ∈ monomialEraseVar I i` iff `α ≤ β` for some
`α ∈ monomialUpperSet I` with `α i = 0`. -/
theorem monomial_one_mem_monomialEraseVar_iff [Nontrivial R] {I : Ideal (MvPolynomial σ R)}
    {i : σ} {β : σ →₀ ℕ} :
    monomial β (1 : R) ∈ monomialEraseVar I i ↔ ∃ α ∈ monomialUpperSet I, α i = 0 ∧ α ≤ β := by
  rw [monomialEraseVar_def, monomialDeletion_def, mem_ideal_span_monomial_image]
  constructor
  · intro h
    obtain ⟨α, ⟨hα, hdisj⟩, hαβ⟩ :=
      h β (by rw [support_monomial_one_eq]; exact Finset.mem_singleton_self β)
    rw [Set.disjoint_singleton_right, Finset.mem_coe, Finsupp.notMem_support_iff] at hdisj
    exact ⟨α, hα, hdisj, hαβ⟩
  · rintro ⟨α, hα, hα0, hαβ⟩ m hm
    rw [support_monomial_one_eq, Finset.mem_singleton] at hm; subst hm
    refine ⟨α, ⟨hα, ?_⟩, hαβ⟩
    rwa [Set.disjoint_singleton_right, Finset.mem_coe, Finsupp.notMem_support_iff]

/-- Whenever `β i = 0`, `monomial β 1 ∈ monomialEraseVar I i` iff `monomial β 1 ∈ I`. -/
theorem monomial_one_mem_monomialEraseVar_iff_of_apply_eq_zero {I : Ideal (MvPolynomial σ R)}
    {i : σ} {β : σ →₀ ℕ} (hβ : β i = 0) :
    monomial β (1 : R) ∈ monomialEraseVar I i ↔ monomial β (1 : R) ∈ I := by
  refine ⟨fun h ↦ monomialEraseVar_le I i h, fun h ↦ ?_⟩
  rw [monomialEraseVar_def, monomialDeletion_def]
  refine Ideal.subset_span ⟨β, ⟨mem_monomialUpperSet_iff.mpr h, ?_⟩, rfl⟩
  rwa [Set.disjoint_singleton_right, Finset.mem_coe, Finsupp.notMem_support_iff]

/-- Single-variable monomial deletion distributes over products of monomial ideals. -/
theorem IsMonomialIdeal.monomialEraseVar_mul {I J : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) (i : σ) :
    monomialEraseVar (I * J) i = monomialEraseVar I i * monomialEraseVar J i := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  refine ((isMonomialIdeal_monomialEraseVar _ i).ext_iff
    ((isMonomialIdeal_monomialEraseVar I i).mul
      (isMonomialIdeal_monomialEraseVar J i))).mpr fun δ ↦ ?_
  rw [monomial_one_mem_monomialEraseVar_iff, ← mem_monomialUpperSet_iff,
    (isMonomialIdeal_monomialEraseVar I i).mem_monomialUpperSet_mul_iff
      (isMonomialIdeal_monomialEraseVar J i)]
  constructor
  · rintro ⟨γ, hγ, hγi, hγδ⟩
    obtain ⟨α, hα, β, hβ, hαβγ⟩ := (hI.mem_monomialUpperSet_mul_iff hJ).mp hγ
    have hle_i : α i + β i ≤ 0 := by simpa [hγi] using hαβγ i
    refine ⟨α, ?_, β, ?_, hαβγ.trans hγδ⟩
    · rw [mem_monomialUpperSet_iff,
        monomial_one_mem_monomialEraseVar_iff_of_apply_eq_zero (by omega)]
      exact mem_monomialUpperSet_iff.mp hα
    · rw [mem_monomialUpperSet_iff,
        monomial_one_mem_monomialEraseVar_iff_of_apply_eq_zero (by omega)]
      exact mem_monomialUpperSet_iff.mp hβ
  · rintro ⟨α', hα', β', hβ', hle⟩
    rw [mem_monomialUpperSet_iff, monomial_one_mem_monomialEraseVar_iff] at hα' hβ'
    obtain ⟨α, hα, hαi, hα_le⟩ := hα'; obtain ⟨β, hβ, hβi, hβ_le⟩ := hβ'
    exact ⟨α + β, (hI.mem_monomialUpperSet_mul_iff hJ).mpr ⟨α, hα, β, hβ, le_rfl⟩,
      by simp [hαi, hβi], (add_le_add hα_le hβ_le).trans hle⟩

/-- **Single-variable monomial deletion commutes with ideal powers**: `(I \ X_i)^t = I^t \ X_i`. -/
theorem IsMonomialIdeal.monomialEraseVar_pow {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (t : ℕ) (i : σ) :
    monomialEraseVar (I ^ t) i = (monomialEraseVar I i) ^ t := by
  induction t with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    refine top_unique fun f _ ↦ ?_
    have h1 : (1 : MvPolynomial σ R) ∈ monomialEraseVar ⊤ i :=
      (monomial_one_mem_monomialEraseVar_iff_of_apply_eq_zero Finsupp.zero_apply).mpr
        Submodule.mem_top
    simpa using (monomialEraseVar ⊤ i).mul_mem_left f h1
  | succ t ih => rw [pow_succ, pow_succ, (hI.pow t).monomialEraseVar_mul hI i, ih]

/-- Over `[Nontrivial R]`, `i ∉ monomialIdealVarSupport (monomialEraseVar I i)`. -/
theorem notMem_monomialIdealVarSupport_monomialEraseVar [Nontrivial R]
    (I : Ideal (MvPolynomial σ R)) (i : σ) :
    i ∉ monomialIdealVarSupport (monomialEraseVar I i) := by
  intro hi
  have hsub := monomialIdealVarSupport_subset_of_eq_span (rfl : monomialEraseVar I i = _) hi
  rw [Set.mem_iUnion₂] at hsub; rcases hsub with ⟨α, ⟨_, hdisj⟩, hiα⟩
  exact Set.disjoint_singleton_right.mp hdisj hiα

/-- Over `[Nontrivial R]`, `monomialEraseVar I i = I ↔ i ∉ monomialIdealVarSupport I`. -/
theorem IsMonomialIdeal.monomialEraseVar_eq_self_iff [Nontrivial R]
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) {i : σ} :
    monomialEraseVar I i = I ↔ i ∉ monomialIdealVarSupport I := by
  refine ⟨fun heq ↦ heq ▸ notMem_monomialIdealVarSupport_monomialEraseVar I i, fun hnot ↦ ?_⟩
  rw [hI.monomialEraseVar_eq_span_minimalMonomialExponents]
  conv_rhs => rw [hI.eq_span_minimalMonomialExponents]
  congr 2; ext α; simp only [Set.mem_sep_iff, and_iff_left_iff_imp]
  intro hα; by_contra hne
  exact hnot (mem_monomialIdealVarSupport_iff.mpr ⟨α, hα, hne⟩)

/-- For any prime ideal `P`, `i ∈ monomialIdealVarSupport P ↔ X i ∈ P`. -/
theorem IsMonomialIdeal.mem_monomialIdealVarSupport_iff_X_mem_of_isPrime
    {P : Ideal (MvPolynomial σ R)} [hprime : P.IsPrime] {i : σ} :
    i ∈ monomialIdealVarSupport P ↔ (X i : MvPolynomial σ R) ∈ P := by
  refine ⟨fun hi ↦ ?_, fun hXi ↦ ?_⟩
  · obtain ⟨α, hα, hαi⟩ := mem_monomialIdealVarSupport_iff.mp hi
    have hmem : (∏ j ∈ α.support, (X j : MvPolynomial σ R) ^ α j) ∈ P := by
      rw [prod_X_pow_eq_monomial]; exact hα.prop
    obtain ⟨j, hj_supp, hjP⟩ := hprime.prod_mem_iff.mp hmem
    have hXj : (X j : MvPolynomial σ R) ∈ P := hprime.mem_of_pow_mem (α j) hjP
    have hsingle_mem : Finsupp.single j 1 ∈ monomialUpperSet P := by
      rwa [mem_monomialUpperSet_iff, ← X]
    have hle : Finsupp.single j 1 ≤ α :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj_supp))
    have hα_eq : α = Finsupp.single j 1 := le_antisymm (hα.le_of_le hsingle_mem hle) hle
    have hij : i = j := by
      by_contra hij; rw [hα_eq, Finsupp.single_eq_of_ne hij] at hαi; exact hαi rfl
    exact hij ▸ hXj
  · have hsingle_mem : Finsupp.single i 1 ∈ monomialUpperSet P := by
      rwa [mem_monomialUpperSet_iff, ← X]
    obtain ⟨α, hα, hle⟩ := exists_minimalMonomialExponents_le hsingle_mem
    have hα_ne : α ≠ 0 := by
      rintro rfl; exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem P hα.prop isUnit_one)
    have hαi : α i ≠ 0 := by
      by_contra h0; apply hα_ne; ext k
      by_cases hki : k = i
      · subst hki; exact h0
      · have hlek := hle k; rw [Finsupp.single_eq_of_ne hki] at hlek; simpa using hlek
    exact mem_monomialIdealVarSupport_iff.mpr ⟨α, hα, hαi⟩

/-- Every prime monomial ideal `P` equals `coordVarIdeal R (monomialIdealVarSupport P)`. -/
theorem IsMonomialIdeal.eq_coordVarIdeal_monomialIdealVarSupport
    {P : Ideal (MvPolynomial σ R)} (hP : IsMonomialIdeal P) [hprime : P.IsPrime] :
    P = coordVarIdeal R (monomialIdealVarSupport P) := by
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [hP.eq_span_minimalMonomialExponents]
    rw [Ideal.span_le]; rintro _ ⟨α, hα, rfl⟩
    have hα_ne : α ≠ 0 := by
      rintro rfl; exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem P hα.prop isUnit_one)
    obtain ⟨i, hi_supp⟩ := Finsupp.support_nonempty_iff.mpr hα_ne
    have hi_var : i ∈ monomialIdealVarSupport P :=
      mem_monomialIdealVarSupport_iff.mpr ⟨α, hα, Finsupp.mem_support_iff.mp hi_supp⟩
    have hle : Finsupp.single i 1 ≤ α :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi_supp))
    exact monomial_one_mem_of_le hle
      (by rw [← X, coordVarIdeal_def]; exact Ideal.subset_span ⟨i, hi_var, rfl⟩)
  · rw [coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨i, hi, rfl⟩
    exact IsMonomialIdeal.mem_monomialIdealVarSupport_iff_X_mem_of_isPrime.mp hi

/-- Deleting any variable set `S` from a squarefree monomial ideal preserves squarefreeness. -/
theorem IsMonomialIdeal.isSquarefreeMonomialIdeal_monomialDeletion
    {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I) (S : Set σ) :
    IsSquarefreeMonomialIdeal (monomialDeletion I S) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (monomialDeletion I S) ⊤]; exact isSquarefreeMonomialIdeal_top
  obtain ⟨s, rfl⟩ := isSquarefreeMonomialIdeal_iff.mp hI
  have hspan : Ideal.span ((squarefreeMonomial R) '' s) =
      Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : R)) ''
        ((fun T : Finset σ ↦ T.sum fun j ↦ Finsupp.single j 1) '' s)) := by
    congr 1; ext p; simp [Set.mem_image, squarefreeMonomial_eq_monomial]
  have heq : monomialDeletion (Ideal.span ((squarefreeMonomial R) '' s)) S =
      Ideal.span ((squarefreeMonomial R) '' {T : Finset σ | T ∈ s ∧ Disjoint (T : Set σ) S}) := by
    rw [monomialDeletion_def]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨α, ⟨hα, hdisj⟩, rfl⟩
      have hmem : monomial α (1 : R) ∈ Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : R)) ''
          ((fun T : Finset σ ↦ T.sum fun j ↦ Finsupp.single j 1) '' s)) :=
        hspan ▸ mem_monomialUpperSet_iff.mp hα
      rw [mem_ideal_span_monomial_image] at hmem
      obtain ⟨_, ⟨T, hTs, rfl⟩, hle⟩ :=
        hmem α (by rw [support_monomial_one_eq]; exact Finset.mem_singleton_self α)
      have hTsub : (T : Set σ) ⊆ (α.support : Set σ) := finset_sum_single_one_le_iff.mp hle
      have hTmem : squarefreeMonomial R T ∈ Ideal.span ((squarefreeMonomial R) ''
          {T : Finset σ | T ∈ s ∧ Disjoint (T : Set σ) S}) :=
        Ideal.subset_span ⟨T, ⟨hTs, hdisj.mono_left hTsub⟩, rfl⟩
      rw [squarefreeMonomial_eq_monomial] at hTmem
      exact monomial_one_mem_of_le hle hTmem
    · rintro _ ⟨T, ⟨hTs, hdisj⟩, rfl⟩
      rw [squarefreeMonomial_eq_monomial]
      refine Ideal.subset_span ⟨T.sum fun j ↦ Finsupp.single j 1, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_monomialUpperSet_iff, ← squarefreeMonomial_eq_monomial]
        exact Ideal.subset_span ⟨T, hTs, rfl⟩
      · rwa [support_finset_sum_single_one]
  exact heq ▸ isSquarefreeMonomialIdeal_span_image _

/-- Deleting a single variable `i` from a squarefree monomial ideal preserves squarefreeness. -/
theorem IsMonomialIdeal.isSquarefreeMonomialIdeal_monomialEraseVar
    {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I) (i : σ) :
    IsSquarefreeMonomialIdeal (monomialEraseVar I i) := by
  rw [monomialEraseVar_def]
  exact IsMonomialIdeal.isSquarefreeMonomialIdeal_monomialDeletion hI {i}

end IdealVarSupportAndDeletion

/-! ### 4. Concrete bivariate deletion witnesses over `ℚ` -/

section Witnesses

/-- Bivariate monomial ideal `(X 0 ^ 2, X 0 * X 1)` in `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def varDeletionWitnessIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 2, X 0 * X 1}

/-- Definitional expansion of `MvPolynomial.varDeletionWitnessIdeal`. -/
lemma varDeletionWitnessIdeal_def :
    varDeletionWitnessIdeal =
      Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ)) := by rfl

/-- Pure-square bivariate ideal `(X 0 ^ 2)` in `MvPolynomial (Fin 2) ℚ`, obtained by deleting
variable `X 1` from `varDeletionWitnessIdeal`. -/
noncomputable def varDeletionPureSqIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 2}

/-- Definitional expansion of `MvPolynomial.varDeletionPureSqIdeal`. -/
lemma varDeletionPureSqIdeal_def :
    varDeletionPureSqIdeal =
      Ideal.span ({X (0 : Fin 2) ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) := by rfl

private lemma varDeletionWitnessIdeal_eq_span_monomial :
    varDeletionWitnessIdeal = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1}) := by
  rw [varDeletionWitnessIdeal_def]; congr 1; ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  have hmul : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  rw [X_pow_eq_monomial, hmul]
  exact ⟨fun h ↦ h.elim (fun hp ↦ hp ▸ ⟨_, Or.inl rfl, rfl⟩)
      (fun hp ↦ hp ▸ ⟨_, Or.inr rfl, rfl⟩),
    by rintro ⟨_, (rfl | rfl), rfl⟩ <;> simp⟩

private lemma varDeletionPureSqIdeal_eq_span_monomial :
    varDeletionPureSqIdeal =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) '' {Finsupp.single 0 2}) := by
  rw [varDeletionPureSqIdeal_def, Set.image_singleton, X_pow_eq_monomial]

/-- `varDeletionWitnessIdeal` is a monomial ideal in `MvPolynomial (Fin 2) ℚ`. -/
theorem isMonomialIdeal_varDeletionWitnessIdeal : IsMonomialIdeal varDeletionWitnessIdeal :=
  varDeletionWitnessIdeal_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _

/-- `varDeletionPureSqIdeal` is a monomial ideal in `MvPolynomial (Fin 2) ℚ`. -/
theorem isMonomialIdeal_varDeletionPureSqIdeal : IsMonomialIdeal varDeletionPureSqIdeal :=
  varDeletionPureSqIdeal_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _

private lemma monomial_one_mem_varDeletionWitnessIdeal_iff {m : Fin 2 →₀ ℕ} :
    monomial m (1 : ℚ) ∈ varDeletionWitnessIdeal ↔ 2 ≤ m 0 ∨ (1 ≤ m 0 ∧ 1 ≤ m 1) := by
  rw [varDeletionWitnessIdeal_eq_span_monomial, mem_ideal_span_monomial_image]
  constructor
  · intro h
    obtain ⟨α, hα, hle⟩ :=
      h m (by rw [support_monomial_one_eq]; exact Finset.mem_singleton_self m)
    rcases hα with rfl | rfl
    · exact Or.inl (by simpa using hle 0)
    · exact Or.inr ⟨by simpa using hle 0, by simpa using hle 1⟩
  · intro h k hk
    rw [support_monomial_one_eq (R := ℚ), Finset.mem_singleton] at hk; cases hk
    rcases h with h2 | ⟨h0, h1⟩
    · exact ⟨Finsupp.single 0 2, Or.inl rfl, Finsupp.single_le_iff.mpr h2⟩
    · refine ⟨Finsupp.single 0 1 + Finsupp.single 1 1, Or.inr rfl, fun i ↦ ?_⟩
      fin_cases i <;> simpa

private lemma monomial_one_mem_varDeletionPureSqIdeal_iff {m : Fin 2 →₀ ℕ} :
    monomial m (1 : ℚ) ∈ varDeletionPureSqIdeal ↔ 2 ≤ m 0 := by
  rw [varDeletionPureSqIdeal_eq_span_monomial, mem_ideal_span_monomial_image]
  constructor
  · intro h
    obtain ⟨_, rfl, hle⟩ :=
      h m (by rw [support_monomial_one_eq]; exact Finset.mem_singleton_self m)
    simpa using hle 0
  · intro h2 k hk
    rw [support_monomial_one_eq (R := ℚ), Finset.mem_singleton] at hk; cases hk
    exact ⟨Finsupp.single 0 2, rfl, Finsupp.single_le_iff.mpr h2⟩

/-- Deleting `X 1` from `(X 0 ^ 2, X 0 * X 1)` yields `(X 0 ^ 2)`. -/
theorem monomialEraseVar_varDeletionWitnessIdeal_one :
    monomialEraseVar varDeletionWitnessIdeal 1 = varDeletionPureSqIdeal := by
  refine ((isMonomialIdeal_monomialEraseVar _ 1).ext_iff
    isMonomialIdeal_varDeletionPureSqIdeal).mpr fun m ↦ ?_
  rw [monomial_one_mem_monomialEraseVar_iff, monomial_one_mem_varDeletionPureSqIdeal_iff]
  constructor
  · rintro ⟨α, hα, hα1, hαm⟩
    rw [mem_monomialUpperSet_iff, monomial_one_mem_varDeletionWitnessIdeal_iff] at hα
    have hle0 := hαm 0; rcases hα with h2 | ⟨_, h1⟩ <;> omega
  · intro h2
    refine ⟨Finsupp.single 0 2, ?_, by simp, Finsupp.single_le_iff.mpr h2⟩
    rw [mem_monomialUpperSet_iff, monomial_one_mem_varDeletionWitnessIdeal_iff]
    exact Or.inl (by simp)

/-- Deleting `X 1` from `(X 0 ^ 2, X 0 * X 1) ^ 2` yields `(X 0 ^ 2) ^ 2`. -/
theorem monomialEraseVar_varDeletionWitnessIdeal_sq_one :
    monomialEraseVar (varDeletionWitnessIdeal ^ 2) 1 = varDeletionPureSqIdeal ^ 2 := by
  rw [isMonomialIdeal_varDeletionWitnessIdeal.monomialEraseVar_pow 2 1,
    monomialEraseVar_varDeletionWitnessIdeal_one]

/-- The variable support of `(X 0 ^ 2)` in `MvPolynomial (Fin 2) ℚ` is `{0}`. -/
theorem monomialIdealVarSupport_varDeletionPureSqIdeal :
    monomialIdealVarSupport varDeletionPureSqIdeal = {0} := by
  rw [varDeletionPureSqIdeal_def, X_pow_eq_monomial, monomialIdealVarSupport_span_monomial_one,
    Finsupp.support_single 0 (by decide : (2 : ℕ) ≠ 0), Finset.coe_singleton]

/-- Non-degeneracy witness: deleting `X 1` strictly changes `(X 0 ^ 2, X 0 * X 1)`. -/
theorem varDeletionWitnessIdeal_ne_varDeletionPureSqIdeal :
    varDeletionWitnessIdeal ≠ varDeletionPureSqIdeal := fun h ↦ by
  have hmem : monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (1 : ℚ) ∈
      varDeletionPureSqIdeal := by
    rw [← h]; exact monomial_one_mem_varDeletionWitnessIdeal_iff.mpr (Or.inr ⟨by simp, by simp⟩)
  rw [monomial_one_mem_varDeletionPureSqIdeal_iff] at hmem
  simp at hmem

/-- `varDeletionPureSqIdeal` is nonzero. -/
theorem varDeletionPureSqIdeal_ne_bot : varDeletionPureSqIdeal ≠ ⊥ := fun h ↦ by
  have hmem : monomial (Finsupp.single (0 : Fin 2) 2) (1 : ℚ) ∈
      (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) :=
    h ▸ monomial_one_mem_varDeletionPureSqIdeal_iff.mpr (by simp)
  exact (isMonicMonomial_monomial_one (R := ℚ) (Finsupp.single (0 : Fin 2) 2)).ne_zero
    (Ideal.mem_bot.mp hmem)

/-- `varDeletionWitnessIdeal` is a proper ideal of `MvPolynomial (Fin 2) ℚ`. -/
theorem varDeletionWitnessIdeal_ne_top : varDeletionWitnessIdeal ≠ ⊤ := fun h ↦ by
  have hmem : monomial (0 : Fin 2 →₀ ℕ) (1 : ℚ) ∈ varDeletionWitnessIdeal :=
    h ▸ Submodule.mem_top
  rw [monomial_one_mem_varDeletionWitnessIdeal_iff] at hmem
  simp at hmem
end Witnesses
end MvPolynomial
end

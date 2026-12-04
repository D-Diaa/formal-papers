module

public import PaperLib.RingTheory.Ideal.AssociatedSymbolicPower
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

/-!
# Associated-Prime Symbolic Powers of Monomial Ideals and Variable-Support Saturation

For a monomial ideal `I` in `MvPolynomial σ R`, saturation with respect to a coordinate prime
`coordVarIdeal R S` leaves `I` and all its powers `I ^ n` unchanged whenever every minimal
monomial generator of `I` involves only variables from `S`
(`MvPolynomial.IsMonomialIdeal.isSaturatedBy_coordVarIdeal_primeCompl`,
`MvPolynomial.IsMonomialIdeal.pow_isSaturatedBy_coordVarIdeal_primeCompl`). Over a reduced ring,
every primary monomial ideal whose radical is contained in `coordVarIdeal R S` has all minimal
monomial exponents supported in `S`
(`MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_isPrimary`), and this
support property is preserved under arbitrary intersections and powers.

Over an integral domain and finitely many variables `[Finite σ]`, every proper monomial ideal
admits a minimal primary decomposition consisting of monomial ideals whose radicals are coordinate
variable ideals
(`MvPolynomial.IsMonomialIdeal.exists_isMinimalPrimaryDecomposition_isMonomialIdeal`),
every associated prime of a monomial ideal has the form `coordVarIdeal R S`
(`MvPolynomial.IsMonomialIdeal.exists_coordVarIdeal_eq_of_mem_associatedPrimes`), and the
Cooper–Embree–Hà–Hoefel theorem (Theorem 3.7) gives the exact intersection formula for
`I.associatedSymbolicPow n` over `I.maximalAssociatedPrimes` for any minimal primary decomposition
(`IsMonomialIdeal.associatedSymbolicPow_eq_iInf_pow_maximal_of_isMinimalPrimaryDecomposition`),
showing in particular that `I.associatedSymbolicPow n` is a monomial ideal and collapses to `I ^ n`
whenever `I` has a unique maximal associated prime (e.g. when
`idealOfVars σ R ∈ I.associatedPrimes`).

Finally, over `ℚ[X, Y]` (`Fin 2`), `Ideal.embIdeal = (X^2, X Y)` is a monomial ideal satisfying
`Ideal.embIdeal.associatedSymbolicPow 2 = Ideal.embIdeal ^ 2 < Ideal.embIdeal.minimalSymbolicPow 2`,
separated explicitly by `X 0 ^ 2`.

## Main declarations

* `MvPolynomial.IsMonomialIdeal.eq_coordVarIdeal_of_isPrime`,
  `MvPolynomial.IsMonomialIdeal.radical_eq_coordVarIdeal_of_isPrimary`,
  `MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_isPrimary`,
  `MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_iInf_subset`,
  `MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_mul_subset`,
  `MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_pow_subset`,
  `MvPolynomial.IsMonomialIdeal.isSaturatedBy_coordVarIdeal_primeCompl`,
  `MvPolynomial.IsMonomialIdeal.pow_isSaturatedBy_coordVarIdeal_primeCompl`: coordinate primes and
  variable-support saturation for monomial ideals and their powers.
* `MvPolynomial.monomial_one_mem_coordVarIdeal_pow_iff`,
  `MvPolynomial.mem_coordVarIdeal_finset_pow_iff`: monomial and polynomial membership in powers of
  finite coordinate variable ideals.
* `MvPolynomial.IsMonomialIdeal.exists_isMinimalPrimaryDecomposition_isMonomialIdeal`,
  `MvPolynomial.IsMonomialIdeal.exists_coordVarIdeal_eq_of_mem_associatedPrimes`,
  `IsMonomialIdeal.associatedSymbolicPow_eq_iInf_pow_maximal_of_isMinimalPrimaryDecomposition`,
  `MvPolynomial.IsMonomialIdeal.associatedSymbolicPow_eq_iInf_pow_saturationBy_maximal`,
  `MvPolynomial.IsMonomialIdeal.isMonomialIdeal_associatedSymbolicPow`,
  `MvPolynomial.IsMonomialIdeal.associatedSymbolicPow_eq_pow_of_le_maximalAssociatedPrime`,
  `MvPolynomial.IsMonomialIdeal.associatedSymbolicPow_eq_pow_of_idealOfVars_mem_associatedPrimes`:
  minimal monomial primary decomposition, Cooper–Embree–Hà–Hoefel Theorem 3.7, and unique
  maximal-associated-prime collapse.
* `MvPolynomial.isMonomialIdeal_embIdeal`, `MvPolynomial.associatedSymbolicPow_two_embIdeal`,
  `MvPolynomial.X_zero_sq_mem_minimalSymbolicPow_two_embIdeal`,
  `MvPolynomial.X_zero_sq_notMem_associatedSymbolicPow_two_embIdeal`,
  `MvPolynomial.associatedSymbolicPow_two_lt_minimalSymbolicPow_embIdeal`: domain-authentic
  witnesses on `Ideal.embIdeal = (X^2, X Y)` in `ℚ[X, Y]`.
-/

@[expose] public section

namespace MvPolynomial

private local instance instIsPrimeCoordVarIdeal {σ R : Type*} [CommSemiring R] [Nontrivial R]
    [NoZeroDivisors R] (S : Set σ) : (coordVarIdeal R S).IsPrime :=
  isPrime_coordVarIdeal R S

/-! ### 1. Coordinate primes and variable-support saturation -/

section VariableSupportSaturation

section Semiring

variable {σ R : Type*} [CommSemiring R]

private lemma mem_coordVarIdeal_X_iff [Nontrivial R] {S : Set σ} {i : σ} :
    (X i : MvPolynomial σ R) ∈ coordVarIdeal R S ↔ i ∈ S := by
  classical
  refine ⟨fun h ↦ ?_, fun hi ↦ by rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨i, hi, rfl⟩⟩
  rw [mem_coordVarIdeal_iff, support_X] at h
  obtain ⟨j, hj, hji⟩ := h (Finsupp.single i 1) (Finset.mem_singleton_self _)
  by_contra hi
  exact hji (Finsupp.single_eq_of_ne (fun heq ↦ hi (heq ▸ hj)))

private lemma coeff_filter_mem_sum [DecidableEq σ] (f : MvPolynomial σ R) (p : σ → Prop)
    [DecidablePred p] (u m : σ →₀ ℕ) :
    (∑ d ∈ f.support with d.filter p = u, monomial d (f.coeff d)).coeff m =
      if m.filter p = u then f.coeff m else 0 := by
  rw [coeff_sum]
  split_ifs with hmu
  · by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro d _ hdm
        rw [coeff_monomial, ite_eq_right hdm]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hm, hmu⟩))
    · rw [notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [coeff_monomial]
      exact ite_eq_right fun heq : d = m ↦ hm (heq ▸ (Finset.mem_filter.mp hd).1)
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [coeff_monomial]
    exact ite_eq_right fun heq : d = m ↦ hmu (heq ▸ (Finset.mem_filter.mp hd).2)

private lemma filter_le_self (α : σ →₀ ℕ) (p : σ → Prop) [DecidablePred p] :
    α.filter p ≤ α := by
  intro i
  by_cases hi : p i
  · rw [Finsupp.filter_apply_pos p α hi]
  · rw [Finsupp.filter_apply_neg p α hi]
    exact Nat.zero_le _

private lemma filter_mono_exp (p : σ → Prop) [DecidablePred p] {α β : σ →₀ ℕ} (hle : α ≤ β) :
    α.filter p ≤ β.filter p := by
  intro i
  by_cases hi : p i
  · rw [Finsupp.filter_apply_pos p α hi, Finsupp.filter_apply_pos p β hi]
    exact hle i
  · rw [Finsupp.filter_apply_neg p α hi, Finsupp.filter_apply_neg p β hi]

private lemma erase_le_self (α : σ →₀ ℕ) (i : σ) : α.erase i ≤ α := by
  classical
  intro j
  by_cases h : j = i
  · subst h
    rw [Finsupp.erase_same]
    exact Nat.zero_le _
  · rw [Finsupp.erase_ne h]

private lemma le_filter_of_support_subset {α β : σ →₀ ℕ} {S : Set σ} [DecidablePred (· ∈ S)]
    (hsupp : (α.support : Set σ) ⊆ S) (hle : α ≤ β) :
    α ≤ β.filter (· ∈ S) := by
  intro i
  by_cases hi : i ∈ S
  · rw [Finsupp.filter_apply_pos (· ∈ S) β hi]
    exact hle i
  · have hα0 : α i = 0 := Finsupp.notMem_support_iff.mp (fun h ↦ hi (hsupp h))
    rw [hα0]
    exact Nat.zero_le _

/-- Every prime monomial ideal `P` equals the coordinate variable ideal generated by the variables
belonging to `P`. -/
theorem IsMonomialIdeal.eq_coordVarIdeal_of_isPrime' {P : Ideal (MvPolynomial σ R)}
    (hP_mon : IsMonomialIdeal P) (hP : P.IsPrime) :
    P = coordVarIdeal R {i : σ | (X i : MvPolynomial σ R) ∈ P} := by
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [mem_coordVarIdeal_iff]
    intro m hm
    have hm_mem : monomial m (1 : R) ∈ P := hP_mon.mem_iff.mp hf m hm
    rw [monomial_eq, C_1, one_mul] at hm_mem
    obtain ⟨i, hi_supp, hi_pow⟩ := hP.prod_mem_iff.mp hm_mem
    exact ⟨i, hP.mem_of_pow_mem (m i) hi_pow, Finsupp.mem_support_iff.mp hi_supp⟩
  · rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact hi

/-- If a family of monomial ideals `Q k` all have minimal monomial exponents supported in `S`, then
so does their intersection `⨅ k, Q k`. -/
theorem IsMonomialIdeal.minimalMonomialExponents_iInf_subset {κ : Sort*}
    {Q : κ → Ideal (MvPolynomial σ R)} {S : Set σ} (hQ : ∀ k, IsMonomialIdeal (Q k))
    (hsupp : ∀ k, ∀ α ∈ minimalMonomialExponents (Q k), (α.support : Set σ) ⊆ S) :
    ∀ α ∈ minimalMonomialExponents (⨅ k, Q k), (α.support : Set σ) ⊆ S := by
  classical
  intro α hα
  rcases subsingleton_or_nontrivial R with _ | _
  · have h0 : (0 : σ →₀ ℕ) ∈ monomialUpperSet (⨅ k, Q k) := by
      rw [mem_monomialUpperSet_iff, Subsingleton.elim (monomial 0 (1 : R)) 0]
      exact (⨅ k, Q k).zero_mem
    have hα0 : α = 0 := le_antisymm (hα.le_of_le h0 zero_le) zero_le
    rw [hα0, Finsupp.support_zero, Finset.coe_empty]
    exact Set.empty_subset S
  · let β : σ →₀ ℕ := α.filter (· ∈ S)
    have hβ_mem : β ∈ monomialUpperSet (⨅ k, Q k) := by
      rw [mem_monomialUpperSet_iff, Ideal.mem_iInf]
      intro k
      have hαk : monomial α (1 : R) ∈ Q k :=
        (Ideal.mem_iInf.mp (mem_monomialUpperSet_iff.mp hα.prop)) k
      rw [(hQ k).eq_span_minimalMonomialExponents, mem_ideal_span_monomial_image] at hαk ⊢
      obtain ⟨γ, hγ, hγα⟩ := hαk α (by rw [support_monomial, ite_eq_right one_ne_zero]; simp)
      intro m hm
      rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
      subst hm
      exact ⟨γ, hγ, le_filter_of_support_subset (hsupp k γ hγ) hγα⟩
    have hα_le_β : α ≤ β := hα.le_of_le hβ_mem (filter_le_self α (· ∈ S))
    intro i hi
    by_contra hiS
    have hle := hα_le_β i
    rw [Finsupp.filter_apply_neg (· ∈ S) α hiS] at hle
    exact Finsupp.mem_support_iff.mp hi (Nat.le_zero.mp hle)

end Semiring

section Nontrivial

variable {σ R : Type*} [CommSemiring R] [Nontrivial R]

/-- Over `[Nontrivial R]`, if two monomial ideals `I` and `J` have minimal monomial exponents
supported in `S`, then so does `I * J`. -/
theorem IsMonomialIdeal.minimalMonomialExponents_mul_subset
    {I J : Ideal (MvPolynomial σ R)} {S : Set σ} (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J)
    (hI_supp : ∀ α ∈ minimalMonomialExponents I, (α.support : Set σ) ⊆ S)
    (hJ_supp : ∀ α ∈ minimalMonomialExponents J, (α.support : Set σ) ⊆ S) :
    ∀ δ ∈ minimalMonomialExponents (I * J), (δ.support : Set σ) ⊆ S := by
  classical
  intro δ hδ
  obtain ⟨α₁, hα₁, α₂, hα₂, hadd⟩ :=
    (hI.mem_monomialUpperSet_mul_iff hJ).mp hδ.prop
  obtain ⟨β₁, hβ₁, hβ₁_le⟩ := exists_minimalMonomialExponents_le hα₁
  obtain ⟨β₂, hβ₂, hβ₂_le⟩ := exists_minimalMonomialExponents_le hα₂
  have hsum_supp : ((β₁ + β₂).support : Set σ) ⊆ S := by
    intro i hi
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi₁ | hi₂
    · exact hI_supp β₁ hβ₁ hi₁
    · exact hJ_supp β₂ hβ₂ hi₂
  have hle_filt : β₁ + β₂ ≤ δ.filter (· ∈ S) :=
    le_filter_of_support_subset hsum_supp ((add_le_add hβ₁_le hβ₂_le).trans hadd)
  have hfilt_mem : δ.filter (· ∈ S) ∈ monomialUpperSet (I * J) :=
    (hI.mem_monomialUpperSet_mul_iff hJ).mpr
      ⟨β₁, hβ₁.prop, β₂, hβ₂.prop, hle_filt⟩
  have hδ_le : δ ≤ δ.filter (· ∈ S) := hδ.le_of_le hfilt_mem (filter_le_self δ (· ∈ S))
  intro i hi
  by_contra hiS
  have hle := hδ_le i
  rw [Finsupp.filter_apply_neg (· ∈ S) δ hiS] at hle
  exact Finsupp.mem_support_iff.mp hi (Nat.le_zero.mp hle)

/-- Over `[Nontrivial R]`, if a monomial ideal `J` has minimal monomial exponents supported in `S`,
then every natural power `J ^ n` has minimal monomial exponents supported in `S`. -/
theorem IsMonomialIdeal.minimalMonomialExponents_pow_subset
    {J : Ideal (MvPolynomial σ R)} {S : Set σ} (hJ : IsMonomialIdeal J)
    (hsupp : ∀ α ∈ minimalMonomialExponents J, (α.support : Set σ) ⊆ S) (n : ℕ) :
    ∀ α ∈ minimalMonomialExponents (J ^ n), (α.support : Set σ) ⊆ S := by
  induction n with
  | zero =>
    intro α hα
    rw [pow_zero, Ideal.one_eq_top] at hα
    have h0 : (0 : σ →₀ ℕ) ∈ monomialUpperSet (⊤ : Ideal (MvPolynomial σ R)) := by
      rw [mem_monomialUpperSet_iff]
      exact Submodule.mem_top
    have hα0 : α = 0 := le_antisymm (hα.le_of_le h0 zero_le) zero_le
    rw [hα0, Finsupp.support_zero, Finset.coe_empty]
    exact Set.empty_subset S
  | succ n ih =>
    rw [pow_succ]
    exact (hJ.pow n).minimalMonomialExponents_mul_subset hJ ih hsupp

end Nontrivial

section Reduced

variable {σ R : Type*} [CommRing R] [IsReduced R]

/-- Over a reduced commutative ring, the radical of a primary monomial ideal `Q` equals the
coordinate variable ideal generated by `{X i | X i ∈ Q.radical}`. -/
theorem IsMonomialIdeal.radical_eq_coordVarIdeal_of_isPrimary
    {Q : Ideal (MvPolynomial σ R)} (hQ_mon : IsMonomialIdeal Q) (hQ : Q.IsPrimary) :
    Q.radical = coordVarIdeal R {i : σ | (X i : MvPolynomial σ R) ∈ Q.radical} :=
  hQ_mon.isMonomialIdeal_radical.eq_coordVarIdeal_of_isPrime' (Ideal.isPrime_radical hQ)

/-- Over `[CommRing R] [IsReduced R]`, if `Q` is a primary monomial ideal whose radical is contained
in `coordVarIdeal R S`, then every minimal monomial exponent of `Q` has support contained in `S`.
-/
theorem IsMonomialIdeal.minimalMonomialExponents_subset_of_isPrimary
    {Q : Ideal (MvPolynomial σ R)} {S : Set σ} (hQ_mon : IsMonomialIdeal Q)
    (hQ : Q.IsPrimary) (hrad : Q.radical ≤ coordVarIdeal R S) :
    ∀ α ∈ minimalMonomialExponents Q, (α.support : Set σ) ⊆ S := by
  classical
  have hNT : Nontrivial R := not_subsingleton_iff_nontrivial.mp fun _ ↦
    hQ.ne_top (Subsingleton.elim Q ⊤)
  have hrad_eq := hQ_mon.radical_eq_coordVarIdeal_of_isPrimary hQ
  have hsub : {i : σ | (X i : MvPolynomial σ R) ∈ Q.radical} ⊆ S := fun j hj ↦
    mem_coordVarIdeal_X_iff.mp (hrad hj)
  intro α hα i hi
  have hsplit : α.erase i + Finsupp.single i (α i) = α := by
    rw [← Finsupp.update_eq_erase_add_single, Finsupp.update_self]
  have hmul : monomial (α.erase i) (1 : R) * (X i ^ α i) = monomial α (1 : R) := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, hsplit]
  have hmem : monomial (α.erase i) (1 : R) * (X i ^ α i) ∈ Q := hmul ▸ hα.prop
  rcases (Ideal.isPrimary_iff.mp hQ).2 hmem with herase | hpow
  · exfalso
    have hle : α ≤ α.erase i := hα.le_of_le herase (erase_le_self α i)
    have hi0 := hle i
    rw [Finsupp.erase_same] at hi0
    exact Finsupp.mem_support_iff.mp hi (Nat.le_zero.mp hi0)
  · have hXi : (X i : MvPolynomial σ R) ∈ Q.radical :=
      (Ideal.isPrime_radical hQ).mem_of_pow_mem (α i) hpow
    have hXi_coord : (X i : MvPolynomial σ R) ∈
        coordVarIdeal R {j : σ | (X j : MvPolynomial σ R) ∈ Q.radical} :=
      hrad_eq ▸ hXi
    exact hsub (mem_coordVarIdeal_X_iff.mp hXi_coord)

end Reduced

section Domain

variable {σ R : Type*} [CommRing R] [IsDomain R]

/-- **Variable-support saturation for monomial ideals.** Over an integral domain `R` and arbitrary
variable set `σ`, if every minimal monomial exponent of a monomial ideal `I` has support contained
in `S : Set σ`, then `I` is saturated with respect to `(coordVarIdeal R S).primeCompl`. -/
theorem IsMonomialIdeal.isSaturatedBy_coordVarIdeal_primeCompl
    {I : Ideal (MvPolynomial σ R)} {S : Set σ} (hI : IsMonomialIdeal I)
    (hsupp : ∀ α ∈ minimalMonomialExponents I, (α.support : Set σ) ⊆ S) :
    I.IsSaturatedBy (@Ideal.primeCompl _ _ (coordVarIdeal R S) (isPrime_coordVarIdeal R S)) := by
  classical
  rw [Submodule.isSaturatedBy_def]
  intro g hg f hgf
  by_contra hf
  have hfg : f * g ∈ I := mul_comm g f ▸ hgf
  have hg_not : g ∉ coordVarIdeal R S := hg
  set B : Finset (σ →₀ ℕ) := f.support.filter (fun m ↦ monomial m (1 : R) ∉ I)
  have hB_nonempty : B.Nonempty := by
    rw [hI.mem_iff] at hf
    push Not at hf
    obtain ⟨m, hm, hmn⟩ := hf
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmn⟩⟩
  let sDeg : (σ →₀ ℕ) → ℕ := fun m ↦ (m.filter (· ∈ S)).degree
  obtain ⟨m₀, hm₀B, hm₀_min⟩ := B.exists_min_image sDeg hB_nonempty
  set u₀ : σ →₀ ℕ := m₀.filter (· ∈ S)
  have hu₀_notMem : monomial u₀ (1 : R) ∉ I := fun hmem ↦
    (Finset.mem_filter.mp hm₀B).2 (monomial_one_mem_of_le (filter_le_self m₀ (· ∈ S)) hmem)
  have hsDeg_add (a b : σ →₀ ℕ) : sDeg (a + b) = sDeg a + sDeg b := by
    change ((a + b).filter (· ∈ S)).degree = (a.filter (· ∈ S)).degree + (b.filter (· ∈ S)).degree
    rw [Finsupp.filter_add, map_add]
  have hu₀_filt : u₀.filter (· ∈ S) = u₀ := by
    ext i
    by_cases hi : i ∈ S
    · rw [Finsupp.filter_apply_pos (· ∈ S) u₀ hi]
    · rw [Finsupp.filter_apply_neg (· ∈ S) u₀ hi, Finsupp.filter_apply_neg (· ∈ S) m₀ hi]
  let f₀_slice := ∑ m ∈ f.support with m.filter (· ∈ S) = u₀, monomial m (f.coeff m)
  let g₀_slice := ∑ m ∈ g.support with m.filter (· ∈ S) = 0, monomial m (g.coeff m)
  have hf₀_ne : f₀_slice ≠ 0 := fun h0 ↦ by
    have hc : f₀_slice.coeff m₀ = 0 := congrArg (fun p : MvPolynomial σ R ↦ p.coeff m₀) h0
    rw [coeff_filter_mem_sum, ite_eq_left rfl] at hc
    exact mem_support_iff.mp (Finset.mem_filter.mp hm₀B).1 hc
  have hg₀_ne : g₀_slice ≠ 0 := by
    rw [mem_coordVarIdeal_iff] at hg_not
    push Not at hg_not
    obtain ⟨n₀, hn₀, hn₀_zero⟩ := hg_not
    have hn₀_filt : n₀.filter (· ∈ S) = 0 := by
      ext i
      by_cases hi : i ∈ S
      · rw [Finsupp.filter_apply_pos (· ∈ S) n₀ hi, Finsupp.zero_apply, hn₀_zero i hi]
      · rw [Finsupp.filter_apply_neg (· ∈ S) n₀ hi, Finsupp.zero_apply]
    intro h0
    have hc : g₀_slice.coeff n₀ = 0 := congrArg (fun p : MvPolynomial σ R ↦ p.coeff n₀) h0
    rw [coeff_filter_mem_sum, ite_eq_left hn₀_filt] at hc
    exact mem_support_iff.mp hn₀ hc
  obtain ⟨c, hc_supp⟩ :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp (mul_ne_zero hf₀_ne hg₀_ne))
  have hc_filt : c.filter (· ∈ S) = u₀ := by
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul f₀_slice g₀_slice hc_supp)
    have hm₁_f : m₁.filter (· ∈ S) = u₀ := by
      by_contra hne
      have hc1 := mem_support_iff.mp hm₁
      rw [coeff_filter_mem_sum, ite_eq_right hne] at hc1
      exact hc1 rfl
    have hm₂_f : m₂.filter (· ∈ S) = 0 := by
      by_contra hne
      have hc2 := mem_support_iff.mp hm₂
      rw [coeff_filter_mem_sum, ite_eq_right hne] at hc2
      exact hc2 rfl
    rw [Finsupp.filter_add, hm₁_f, hm₂_f, add_zero]
  have hcoeff_eq : (f * g).coeff c = (f₀_slice * g₀_slice).coeff c := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hpq_eq : pq.1 + pq.2 = c := Finset.mem_antidiagonal.mp hpq
    by_cases hp0 : f.coeff pq.1 = 0
    · change f.coeff pq.1 * g.coeff pq.2 = f₀_slice.coeff pq.1 * g₀_slice.coeff pq.2
      rw [coeff_filter_mem_sum, hp0, zero_mul]
      split_ifs <;> exact (zero_mul _).symm
    by_cases hq0 : g.coeff pq.2 = 0
    · change f.coeff pq.1 * g.coeff pq.2 = f₀_slice.coeff pq.1 * g₀_slice.coeff pq.2
      rw [coeff_filter_mem_sum (f := g), hq0, mul_zero]
      split_ifs <;> exact (mul_zero _).symm
    have hp_supp : pq.1 ∈ f.support := mem_support_iff.mpr hp0
    have hp_notMem : monomial pq.1 (1 : R) ∉ I := by
      intro hp_mem
      obtain ⟨α, hα, hα_le⟩ := exists_minimalMonomialExponents_le hp_mem
      have hα_filt : α ≤ pq.1.filter (· ∈ S) := le_filter_of_support_subset (hsupp α hα) hα_le
      have hpq1_le_c : pq.1 ≤ c := hpq_eq ▸ le_self_add
      have hfilt_le : pq.1.filter (· ∈ S) ≤ u₀ := by
        rw [← hc_filt]
        exact filter_mono_exp (· ∈ S) hpq1_le_c
      exact hu₀_notMem (monomial_one_mem_of_le (hα_filt.trans hfilt_le) hα.prop)
    have hp_B : pq.1 ∈ B := Finset.mem_filter.mpr ⟨hp_supp, hp_notMem⟩
    have hdeg_min : sDeg m₀ ≤ sDeg pq.1 := hm₀_min pq.1 hp_B
    have hdeg_sum : sDeg pq.1 + sDeg pq.2 = sDeg m₀ := by
      rw [← hsDeg_add, hpq_eq]
      change (c.filter (· ∈ S)).degree = u₀.degree
      rw [hc_filt]
    have hsDeg_pq2 : sDeg pq.2 = 0 := by omega
    have hpq2_filt : pq.2.filter (· ∈ S) = 0 := by
      ext i
      by_cases hi : i ∈ S
      · have hle : (pq.2.filter (· ∈ S)) i ≤ (pq.2.filter (· ∈ S)).degree := by
          rw [Finsupp.degree_apply]
          by_cases hmem : i ∈ (pq.2.filter (· ∈ S)).support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
          · rw [Finsupp.notMem_support_iff.mp hmem]
            exact Nat.zero_le _
        have hs0 : (pq.2.filter (· ∈ S)).degree = 0 := hsDeg_pq2
        rw [Finsupp.zero_apply]
        omega
      · rw [Finsupp.filter_apply_neg (· ∈ S) pq.2 hi, Finsupp.zero_apply]
    have hpq1_filt : pq.1.filter (· ∈ S) = u₀ := by
      have hsum : pq.1.filter (· ∈ S) + pq.2.filter (· ∈ S) = c.filter (· ∈ S) := by
        rw [← Finsupp.filter_add, hpq_eq]
      rwa [hpq2_filt, add_zero, hc_filt] at hsum
    change f.coeff pq.1 * g.coeff pq.2 = f₀_slice.coeff pq.1 * g₀_slice.coeff pq.2
    rw [coeff_filter_mem_sum, coeff_filter_mem_sum, ite_eq_left hpq1_filt, ite_eq_left hpq2_filt]
  have hc_fg_supp : c ∈ (f * g).support :=
    mem_support_iff.mpr (hcoeff_eq ▸ mem_support_iff.mp hc_supp)
  obtain ⟨α, hα, hα_le⟩ :=
    exists_minimalMonomialExponents_le (hI.mem_iff.mp hfg c hc_fg_supp)
  have hα_u₀ : α ≤ u₀ := hc_filt ▸ le_filter_of_support_subset (hsupp α hα) hα_le
  exact hu₀_notMem (monomial_one_mem_of_le hα_u₀ hα.prop)

/-- Over an integral domain `R`, if every minimal monomial exponent of a monomial ideal `J` has
support contained in `S : Set σ`, then every ordinary power `J ^ n` is saturated with respect to
`(coordVarIdeal R S).primeCompl`. -/
theorem IsMonomialIdeal.pow_isSaturatedBy_coordVarIdeal_primeCompl
    {J : Ideal (MvPolynomial σ R)} {S : Set σ} (hJ : IsMonomialIdeal J)
    (hsupp : ∀ α ∈ minimalMonomialExponents J, (α.support : Set σ) ⊆ S) (n : ℕ) :
    (J ^ n).IsSaturatedBy (@Ideal.primeCompl _ _ (coordVarIdeal R S) (isPrime_coordVarIdeal R S)) :=
  (hJ.pow n).isSaturatedBy_coordVarIdeal_primeCompl (hJ.minimalMonomialExponents_pow_subset hsupp n)

end Domain

end VariableSupportSaturation

/-! ### 2. Powers of coordinate variable ideals -/

section CoordVarPowers

variable {σ R : Type*} [CommSemiring R] [Nontrivial R]

/-- Over a nontrivial commutative semiring `R`, for any `S : Finset σ` and `n : ℕ`,
`monomial α 1 ∈ (coordVarIdeal R (S : Set σ)) ^ n` iff `n ≤ ∑ i ∈ S, α i`. -/
theorem monomial_one_mem_coordVarIdeal_pow_iff {S : Finset σ} {n : ℕ} {α : σ →₀ ℕ} :
    monomial α (1 : R) ∈ (coordVarIdeal R (S : Set σ)) ^ n ↔ n ≤ ∑ i ∈ S, α i := by
  classical
  induction n generalizing α with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mem_monomialUpperSet_iff,
      ((isMonomialIdeal_coordVarIdeal R (S : Set σ)).pow n).mem_monomialUpperSet_mul_iff
        (isMonomialIdeal_coordVarIdeal R (S : Set σ))]
    constructor
    · rintro ⟨β, hβ, γ, hγ, hle⟩
      have hnβ : n ≤ ∑ i ∈ S, β i := ih.mp hβ
      obtain ⟨i, hiS, hiγ⟩ := (mem_coordVarIdeal_iff R).mp hγ γ
        (by rw [support_monomial, ite_eq_right one_ne_zero]; simp)
      have h1γ : 1 ≤ ∑ j ∈ S, γ j :=
        (Nat.one_le_iff_ne_zero.mpr hiγ).trans
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hiS)
      have hsum_le : ∑ j ∈ S, (β j + γ j) ≤ ∑ j ∈ S, α j :=
        Finset.sum_le_sum fun j _ ↦ hle j
      rw [Finset.sum_add_distrib] at hsum_le
      omega
    · intro hle
      have hpos : 0 < ∑ i ∈ S, α i := Nat.lt_of_lt_of_le (Nat.succ_pos n) hle
      obtain ⟨i, hiS, hi_pos⟩ : ∃ i ∈ S, 0 < α i := by
        by_contra! hzero
        have hsum0 : ∑ i ∈ S, α i = 0 :=
          Finset.sum_eq_zero fun j hj ↦ Nat.le_zero.mp (hzero j hj)
        omega
      let β : σ →₀ ℕ := α - Finsupp.single i 1
      have hβ_add : β + Finsupp.single i 1 = α := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [β, Finsupp.single_eq_of_ne hj]
      have hsingle_sum : ∑ j ∈ S, (Finsupp.single i 1 : σ →₀ ℕ) j = 1 := by
        rw [Finset.sum_eq_single i]
        · rw [Finsupp.single_eq_same]
        · intro j _ hji
          rw [Finsupp.single_eq_of_ne hji]
        · exact fun hnot ↦ False.elim (hnot hiS)
      have hsum_eq : ∑ j ∈ S, β j + 1 = ∑ j ∈ S, α j := by
        rw [← hsingle_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ congrArg (· j) hβ_add
      refine ⟨β, ih.mpr (by omega), Finsupp.single i 1, ?_, hβ_add.le⟩
      rw [mem_monomialUpperSet_iff, ← X, coordVarIdeal_def]
      exact Ideal.subset_span ⟨i, hiS, rfl⟩

/-- Over a nontrivial commutative semiring `R`, for any `S : Finset σ` and `n : ℕ`,
`f ∈ (coordVarIdeal R (S : Set σ)) ^ n` iff `n ≤ ∑ i ∈ S, m i` for every `m ∈ f.support`. -/
private theorem mem_coordVarIdeal_finset_pow_iff {S : Finset σ} {n : ℕ} {f : MvPolynomial σ R} :
    f ∈ (coordVarIdeal R (S : Set σ)) ^ n ↔ ∀ m ∈ f.support, n ≤ ∑ i ∈ S, m i := by
  rw [((isMonomialIdeal_coordVarIdeal R (S : Set σ)).pow n).mem_iff]
  exact forall₂_congr fun _ _ ↦ monomial_one_mem_coordVarIdeal_pow_iff

end CoordVarPowers

/-! ### 3. Minimal monomial primary decomposition and Cooper–Embree–Hà–Hoefel Theorem 3.7 -/

section MonomialAssociatedSymbolic

variable {σ R : Type*} [CommRing R] [IsDomain R] [Finite σ]

/-- Over an integral domain and finitely many variables, every proper monomial ideal admits a
minimal primary decomposition consisting of monomial ideals whose radicals are coordinate variable
ideals. -/
theorem IsMonomialIdeal.exists_isMinimalPrimaryDecomposition_isMonomialIdeal
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤) :
    ∃ t : Finset (Ideal (MvPolynomial σ R)),
      I.IsMinimalPrimaryDecomposition t ∧
        (∀ ⦃Q⦄, Q ∈ t → IsMonomialIdeal Q) ∧
        (∀ ⦃Q⦄, Q ∈ t → ∃ S : Set σ, Q.radical = coordVarIdeal R S) := by
  classical
  obtain ⟨s_exp, _, hs_inf, hs_prim⟩ := hI.exists_finset_inf_purePowerIdeal_isPrimary hne
  let s : Finset (Ideal (MvPolynomial σ R)) := s_exp.image (purePowerIdeal R)
  have hs_eq : s.inf id = I := by
    rw [Finset.inf_image]
    exact hs_inf.symm
  have hs_prop : ∀ J ∈ s,
      J.IsPrimary ∧ IsMonomialIdeal J ∧ ∃ S : Set σ, J.radical = coordVarIdeal R S := by
    intro J hJ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hJ
    exact ⟨hs_prim a ha, isMonomialIdeal_purePowerIdeal R a,
      ⟨(a.support : Set σ), radical_purePowerIdeal R a⟩⟩
  let bucket (J : Ideal (MvPolynomial σ R)) : Finset (Ideal (MvPolynomial σ R)) :=
    s.filter (fun K ↦ K.radical = J.radical)
  have hbucket_pprim (J : Ideal (MvPolynomial σ R)) (hJs : J ∈ s) :
      ((bucket J).inf id).IsPPrimary J.radical := by
    refine Ideal.isPPrimary_finsetInf (f := id) (P := J.radical)
      ⟨J, Finset.mem_filter.mpr ⟨hJs, rfl⟩⟩ fun K hKb ↦ ?_
    have hKb' := Finset.mem_filter.mp hKb
    exact ⟨(hs_prop K hKb'.1).1, hKb'.2⟩
  let t₁ : Finset (Ideal (MvPolynomial σ R)) := s.image (fun J ↦ (bucket J).inf id)
  have ht₁_inf : t₁.inf id = I := by
    rw [← hs_eq]
    ext x
    simp only [t₁, Submodule.mem_finsetInf, id_eq, Finset.mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, Finset.mem_filter, bucket]
    exact ⟨fun h K hKs ↦ h K hKs K hKs rfl, fun h J _ K hKs _ ↦ h K hKs⟩
  have ht₁_prop : ∀ Q ∈ t₁,
      Q.IsPrimary ∧ IsMonomialIdeal Q ∧ ∃ S : Set σ, Q.radical = coordVarIdeal R S := by
    intro Q hQ
    obtain ⟨J, hJs, rfl⟩ := Finset.mem_image.mp hQ
    have hP_fin := hbucket_pprim J hJs
    have hmon_fin : IsMonomialIdeal ((bucket J).inf id) := by
      rw [Finset.inf_eq_iInf]
      exact isMonomialIdeal_iInf fun K ↦ isMonomialIdeal_iInf fun hKb ↦
        (hs_prop K (Finset.mem_filter.mp hKb).1).2.1
    obtain ⟨S, hS⟩ := (hs_prop J hJs).2.2
    exact ⟨hP_fin.isPrimary, hmon_fin, ⟨S, hP_fin.radical_eq.trans hS⟩⟩
  have ht₁_dist :
      (t₁ : Set (Ideal (MvPolynomial σ R))).Pairwise (Function.onFun (· ≠ ·) Ideal.radical) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne_Q hrad_eq
    obtain ⟨J₁, hJ₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
    obtain ⟨J₂, hJ₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
    have hJ_rad : J₁.radical = J₂.radical :=
      (hbucket_pprim J₁ hJ₁).radical_eq.symm.trans
        (hrad_eq.trans (hbucket_pprim J₂ hJ₂).radical_eq)
    have hbucket_eq : bucket J₁ = bucket J₂ := by
      ext K
      simp only [bucket, Finset.mem_filter, hJ_rad]
    exact hne_Q (congrArg (fun u : Finset (Ideal (MvPolynomial σ R)) ↦ u.inf id) hbucket_eq)
  obtain ⟨t, ht_sub, ht_inf, ht_min⟩ := Submodule.decomposition_erase_inf ht₁_inf
  refine ⟨t, Ideal.isMinimalPrimaryDecomposition_iff_ideal.mpr
    ⟨ht_inf, fun Q hQ ↦ (ht₁_prop Q (ht_sub hQ)).1, ht₁_dist.mono ht_sub, ht_min⟩,
    fun Q hQ ↦ (ht₁_prop Q (ht_sub hQ)).2.1, fun Q hQ ↦ (ht₁_prop Q (ht_sub hQ)).2.2⟩

/-- Over an integral domain and finitely many variables, every associated prime of a monomial
ideal `I` equals `coordVarIdeal R S` for some `S : Set σ`. -/
theorem IsMonomialIdeal.exists_coordVarIdeal_eq_of_mem_associatedPrimes
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I)
    {P : Ideal (MvPolynomial σ R)} (hP : P ∈ I.associatedPrimes) :
    ∃ S : Set σ, P = coordVarIdeal R S := by
  by_cases htop : I = ⊤
  · exfalso
    obtain ⟨hP_prime, x, hPx⟩ := hP
    have hcol : (⊤ : Ideal (MvPolynomial σ R)).colon ({x} : Set (MvPolynomial σ R)) = ⊤ := by
      ext y
      simp only [Submodule.mem_colon_singleton, Submodule.mem_top]
    rw [htop, hcol, Ideal.radical_top] at hPx
    exact hP_prime.ne_top hPx
  · obtain ⟨t, ht, _, ht_rad⟩ := hI.exists_isMinimalPrimaryDecomposition_isMonomialIdeal htop
    rw [← Ideal.image_radical_eq_associatedPrimes_ideal ht] at hP
    obtain ⟨Q, hQt, rfl⟩ := hP
    exact ht_rad hQt

private lemma filter_iInf_eq {A : Type*} [CommSemiring A]
    (t : Finset (Ideal A)) (p : Ideal A) :
    (⨅ Q ∈ {Q ∈ (t : Set (Ideal A)) | Q.radical ≤ p}, Q) =
      ⨅ (Q : Ideal A) (_ : Q ∈ t ∧ Q.radical ≤ p), Q := by
  ext x
  simp only [Ideal.mem_iInf, Set.mem_ofPred_eq, Finset.mem_coe]

private lemma saturationBy_eq_iInf_filter_of_isMinimalPrimaryDecomposition
    {A : Type*} [CommSemiring A] {I p : Ideal A} [p.IsPrime]
    {t : Finset (Ideal A)} (ht : I.IsMinimalPrimaryDecomposition t) :
    I.saturationBy p.primeCompl =
      ⨅ (Q : Ideal A) (_ : Q ∈ t ∧ Q.radical ≤ p), Q := by
  have h1 := Ideal.saturationBy_pow_eq_iInf_filter_of_isMinimalPrimaryDecomposition (p := p) ht 1
  rw [pow_one, pow_one, filter_iInf_eq] at h1
  have hsat : (⨅ (Q : Ideal A) (_ : Q ∈ t ∧ Q.radical ≤ p), Q).IsSaturatedBy p.primeCompl := by
    refine Submodule.isSaturatedBy_iInf fun Q ↦ Submodule.isSaturatedBy_iInf fun ⟨hQt, hQp⟩ ↦ ?_
    have hQprim : Q.IsPrimary := ht.primary hQt
    have hQprime : Q.radical.IsPrime := Ideal.isPrime_radical hQprim
    have hQp' : Q.IsPPrimary Q.radical := ⟨hQprim, rfl⟩
    have hpc : p.primeCompl ≤ Q.radical.primeCompl := fun _ hs hrad ↦ hs (hQp hrad)
    exact hQp'.isSaturatedBy_primeCompl.anti_submonoid hpc
  exact h1.trans (Submodule.isSaturatedBy_iff_saturationBy_eq_self.mp hsat)

/-- **Cooper–Embree–Hà–Hoefel component-grouping theorem.** Over an integral domain `R` and finitely
many variables `σ`, for any minimal primary decomposition `ht : I.IsMinimalPrimaryDecomposition t`
of a monomial ideal `I` and any `n : ℕ`, `I.associatedSymbolicPow n` equals the intersection over
maximal associated primes `m : I.maximalAssociatedPrimes` of the `n`-th powers of the
grouped primary components `⨅ (Q : Ideal _) (_ : Q ∈ t ∧ Q.radical ≤ m.1), Q`. -/
theorem IsMonomialIdeal.associatedSymbolicPow_eq_iInf_pow_maximal_of_isMinimalPrimaryDecomposition
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I)
    {t : Finset (Ideal (MvPolynomial σ R))} (ht : I.IsMinimalPrimaryDecomposition t) (n : ℕ) :
    I.associatedSymbolicPow n =
      ⨅ m : I.maximalAssociatedPrimes,
        (⨅ (Q : Ideal (MvPolynomial σ R)) (_ : Q ∈ t ∧ Q.radical ≤ m.1), Q) ^ n := by
  by_cases htop : I = ⊤
  · subst htop
    rw [Ideal.associatedSymbolicPow_top]
    refine le_antisymm (le_iInf fun m ↦ ?_) le_top
    exfalso
    exact Set.notMem_empty m.1 (Ideal.maximalAssociatedPrimes_top (R := MvPolynomial σ R) ▸ m.2)
  · obtain ⟨t₀, ht₀, ht₀_mon, _⟩ :=
      hI.exists_isMinimalPrimaryDecomposition_isMonomialIdeal htop
    have hsat : ∀ m : I.maximalAssociatedPrimes,
        ((⨅ Q ∈ {Q ∈ (t : Set (Ideal (MvPolynomial σ R))) | Q.radical ≤ m.1}, Q) ^ n).IsSaturatedBy
          m.1.primeCompl := by
      intro m
      set Jt := ⨅ (Q : Ideal (MvPolynomial σ R)) (_ : Q ∈ t ∧ Q.radical ≤ m.1), Q
      set Jt₀ := ⨅ (Q : Ideal (MvPolynomial σ R)) (_ : Q ∈ t₀ ∧ Q.radical ≤ m.1), Q
      have hJt_eq : Jt = Jt₀ :=
        (saturationBy_eq_iInf_filter_of_isMinimalPrimaryDecomposition ht).symm.trans
          (saturationBy_eq_iInf_filter_of_isMinimalPrimaryDecomposition ht₀)
      obtain ⟨S, hS⟩ := hI.exists_coordVarIdeal_eq_of_mem_associatedPrimes m.2.1
      have hJt₀_mon : IsMonomialIdeal Jt₀ :=
        isMonomialIdeal_iInf fun Q ↦ isMonomialIdeal_iInf fun hQ ↦ ht₀_mon hQ.1
      have hJt₀_supp : ∀ α ∈ minimalMonomialExponents Jt₀, (α.support : Set σ) ⊆ S := by
        refine IsMonomialIdeal.minimalMonomialExponents_iInf_subset
          (fun Q ↦ isMonomialIdeal_iInf fun hQ ↦ ht₀_mon hQ.1) fun Q α hα ↦ ?_
        have hα_mem : monomial α (1 : R) ∈ ⨅ (_ : Q ∈ t₀ ∧ Q.radical ≤ m.1), Q := hα.prop
        rw [Ideal.mem_iInf] at hα_mem
        by_cases hcond : Q ∈ t₀ ∧ Q.radical ≤ m.1
        · have hminQ : α ∈ minimalMonomialExponents Q := by
            refine ⟨hα_mem hcond, fun β hβ hβα ↦ hα.le_of_le ?_ hβα⟩
            rw [mem_monomialUpperSet_iff, Ideal.mem_iInf]
            intro _
            exact hβ
          exact (ht₀_mon hcond.1).minimalMonomialExponents_subset_of_isPrimary
            (ht₀.primary hcond.1) (hS ▸ hcond.2) α hminQ
        · have htopQ : (⨅ (_ : Q ∈ t₀ ∧ Q.radical ≤ m.1), Q) = ⊤ :=
            iInf_eq_top.mpr fun h ↦ absurd h hcond
          have h0 : (0 : σ →₀ ℕ) ∈ monomialUpperSet (⨅ (_ : Q ∈ t₀ ∧ Q.radical ≤ m.1), Q) := by
            rw [htopQ, mem_monomialUpperSet_iff]
            exact Submodule.mem_top
          have hα0 : α = 0 := le_antisymm (hα.le_of_le h0 zero_le) zero_le
          rw [hα0, Finsupp.support_zero, Finset.coe_empty]
          exact Set.empty_subset S
      have hsat₀ : (Jt₀ ^ n).IsSaturatedBy (coordVarIdeal R S).primeCompl :=
        hJt₀_mon.pow_isSaturatedBy_coordVarIdeal_primeCompl hJt₀_supp n
      rw [filter_iInf_eq]
      change (Jt ^ n).IsSaturatedBy m.1.primeCompl
      rw [hJt_eq, Submodule.isSaturatedBy_def]
      intro s hs f hf
      exact (Submodule.isSaturatedBy_def _ _).mp hsat₀
        (Ideal.mem_primeCompl_iff.mpr fun hmem ↦ hs (hS ▸ hmem)) hf
    have hmain := Ideal.associatedSymbolicPow_eq_iInf_pow_maximal_of_isSaturatedBy ht n hsat
    refine hmain.trans (iInf_congr fun m ↦ ?_)
    rw [filter_iInf_eq]

/-- Over an integral domain and finitely many variables, for any monomial ideal `I` and `n : ℕ`,
`I.associatedSymbolicPow n` equals the intersection of `(I.saturationBy m.1.primeCompl) ^ n` over
`m : I.maximalAssociatedPrimes`. -/
theorem IsMonomialIdeal.associatedSymbolicPow_eq_iInf_pow_saturationBy_maximal
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (n : ℕ) :
    I.associatedSymbolicPow n =
      ⨅ m : I.maximalAssociatedPrimes, (I.saturationBy m.1.primeCompl) ^ n := by
  by_cases htop : I = ⊤
  · subst htop
    rw [Ideal.associatedSymbolicPow_top]
    refine le_antisymm (le_iInf fun m ↦ ?_) le_top
    exfalso
    exact Set.notMem_empty m.1 (Ideal.maximalAssociatedPrimes_top (R := MvPolynomial σ R) ▸ m.2)
  · obtain ⟨t, ht, _, _⟩ := hI.exists_isMinimalPrimaryDecomposition_isMonomialIdeal htop
    rw [hI.associatedSymbolicPow_eq_iInf_pow_maximal_of_isMinimalPrimaryDecomposition ht n]
    refine iInf_congr fun m ↦ ?_
    rw [saturationBy_eq_iInf_filter_of_isMinimalPrimaryDecomposition ht]

/-- Over an integral domain and finitely many variables, every associated-prime symbolic power
`I.associatedSymbolicPow n` of a monomial ideal `I` is again a monomial ideal. -/
theorem IsMonomialIdeal.isMonomialIdeal_associatedSymbolicPow
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) (n : ℕ) :
    IsMonomialIdeal (I.associatedSymbolicPow n) := by
  by_cases htop : I = ⊤
  · subst htop
    rw [Ideal.associatedSymbolicPow_top]
    exact isMonomialIdeal_top
  · obtain ⟨t, ht, ht_mon, _⟩ := hI.exists_isMinimalPrimaryDecomposition_isMonomialIdeal htop
    rw [hI.associatedSymbolicPow_eq_iInf_pow_maximal_of_isMinimalPrimaryDecomposition ht n]
    exact isMonomialIdeal_iInf fun m ↦
      (isMonomialIdeal_iInf fun Q ↦ isMonomialIdeal_iInf fun hQ ↦ ht_mon hQ.1).pow n

/-- If a monomial ideal `I` has a unique maximal associated prime `P` (with
`P ∈ I.associatedPrimes` containing every associated prime of `I`), then
`I.associatedSymbolicPow n = I ^ n` for all `n`. -/
theorem IsMonomialIdeal.associatedSymbolicPow_eq_pow_of_le_maximalAssociatedPrime
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I)
    (hmax : ∃ P ∈ I.associatedPrimes, ∀ Q ∈ I.associatedPrimes, Q ≤ P) (n : ℕ) :
    I.associatedSymbolicPow n = I ^ n := by
  obtain ⟨P, hP_ass, hP_le⟩ := hmax
  have hne : I ≠ ⊤ := fun htop ↦ by
    obtain ⟨hP_prime, x, hPx⟩ := hP_ass
    have hcol : (⊤ : Ideal (MvPolynomial σ R)).colon ({x} : Set (MvPolynomial σ R)) = ⊤ := by
      ext y
      simp only [Submodule.mem_colon_singleton, Submodule.mem_top]
    rw [htop, hcol, Ideal.radical_top] at hPx
    exact hP_prime.ne_top hPx
  have hP_max : P ∈ I.maximalAssociatedPrimes := by
    rw [Ideal.mem_maximalAssociatedPrimes_iff]
    exact ⟨hP_ass, fun Q hQ _ ↦ hP_le Q hQ⟩
  obtain ⟨t, ht, _, _⟩ := hI.exists_isMinimalPrimaryDecomposition_isMonomialIdeal hne
  refine le_antisymm ?_ (Ideal.pow_le_associatedSymbolicPow I n)
  rw [hI.associatedSymbolicPow_eq_iInf_pow_maximal_of_isMinimalPrimaryDecomposition ht n]
  refine (iInf_le (fun m : I.maximalAssociatedPrimes ↦
    (⨅ (Q : Ideal (MvPolynomial σ R)) (_ : Q ∈ t ∧ Q.radical ≤ m.1), Q) ^ n)
      ⟨P, hP_max⟩).trans (Ideal.pow_right_mono ?_ n)
  refine le_trans ?_ ht.inf_eq.le
  rw [Finset.inf_eq_iInf]
  refine le_iInf fun (Q : Ideal (MvPolynomial σ R)) ↦ le_iInf fun hQt ↦ ?_
  have hQ_ass : Q.radical ∈ I.associatedPrimes := Ideal.radical_mem_associatedPrimes_of_mem ht hQt
  exact iInf_le_of_le Q (iInf_le _ ⟨hQt, hP_le Q.radical hQ_ass⟩)

/-- If the homogeneous maximal coordinate ideal `idealOfVars σ R` is an associated prime of a
monomial ideal `I`, then `I.associatedSymbolicPow n = I ^ n` for all `n : ℕ`. -/
theorem IsMonomialIdeal.associatedSymbolicPow_eq_pow_of_idealOfVars_mem_associatedPrimes
    {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I)
    (hmem : idealOfVars σ R ∈ I.associatedPrimes) (n : ℕ) :
    I.associatedSymbolicPow n = I ^ n := by
  refine hI.associatedSymbolicPow_eq_pow_of_le_maximalAssociatedPrime
    ⟨idealOfVars σ R, hmem, fun Q hQ ↦ ?_⟩ n
  obtain ⟨S, rfl⟩ := hI.exists_coordVarIdeal_eq_of_mem_associatedPrimes hQ
  exact (coordVarIdeal_mono R (Set.subset_univ S)).trans (coordVarIdeal_univ R).le

end MonomialAssociatedSymbolic

/-! ### 4. Domain-authentic separating witnesses on `ℚ[X, Y]` -/

section Witnesses

private lemma embIdeal_eq_span_monomial :
    Ideal.embIdeal =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1}) := by
  rw [Ideal.embIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  have hmul : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  rw [X_pow_eq_monomial, hmul]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  · rintro ⟨_, (rfl | rfl), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- On `ℚ[X, Y]`, `Ideal.embIdeal = (X^2, X Y)` is a monomial ideal. -/
theorem isMonomialIdeal_embIdeal : IsMonomialIdeal Ideal.embIdeal :=
  embIdeal_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _

private lemma radical_compEmb₁_eq_idealOfVars :
    Ideal.compEmb₁.radical = idealOfVars (Fin 2) ℚ := by
  refine le_antisymm ?_ ?_
  · rw [(isPrime_idealOfVars (Fin 2) ℚ).radical_le_iff, Ideal.compEmb₁_def, Ideal.span_le]
    rintro z (rfl | rfl)
    · rw [sq]
      exact (idealOfVars (Fin 2) ℚ).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self 0))
    · exact Ideal.subset_span (Set.mem_range_self 1)
  · rw [idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · refine Ideal.mem_radical_iff.mpr ⟨2, ?_⟩
      rw [Ideal.compEmb₁_def]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · refine Ideal.le_radical ?_
      rw [Ideal.compEmb₁_def]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- On `ℚ[X, Y]`, the second associated-prime symbolic power of `Ideal.embIdeal = (X^2, X Y)`
coincides with its ordinary square `Ideal.embIdeal ^ 2`. -/
theorem associatedSymbolicPow_two_embIdeal :
    Ideal.embIdeal.associatedSymbolicPow 2 = Ideal.embIdeal ^ 2 := by
  have hass : idealOfVars (Fin 2) ℚ ∈ Ideal.embIdeal.associatedPrimes :=
    radical_compEmb₁_eq_idealOfVars ▸
      Ideal.isEmbeddedComponent_embIdeal_compEmb₁.radical_mem_associatedPrimes
  exact isMonomialIdeal_embIdeal.associatedSymbolicPow_eq_pow_of_idealOfVars_mem_associatedPrimes
    hass 2

/-- On `ℚ[X, Y]`, `X 0 ^ 2` belongs to `(Ideal.embIdeal).minimalSymbolicPow 2`. -/
theorem X_zero_sq_mem_minimalSymbolicPow_two_embIdeal :
    (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 ∈ Ideal.embIdeal.minimalSymbolicPow 2 := by
  rw [Ideal.mem_minimalSymbolicPow_iff]
  intro p
  have hX0_sq : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 ∈ p.1 := by
    refine p.2.le ?_
    rw [Ideal.embIdeal_def]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∈ p.1 :=
    p.2.isPrime.mem_of_pow_mem 2 hX0_sq
  exact Ideal.pow_le_symbolicPow p.1 2 (Ideal.pow_mem_pow hX0 2)

/-- On `ℚ[X, Y]`, `X 0 ^ 2` does not belong to `(Ideal.embIdeal).associatedSymbolicPow 2`. -/
theorem X_zero_sq_notMem_associatedSymbolicPow_two_embIdeal :
    (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 ∉ Ideal.embIdeal.associatedSymbolicPow 2 := by
  rw [associatedSymbolicPow_two_embIdeal]
  intro hmem
  have h0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∈ idealOfVars (Fin 2) ℚ :=
    Ideal.subset_span ⟨(0 : Fin 2), rfl⟩
  have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∈ idealOfVars (Fin 2) ℚ :=
    Ideal.subset_span ⟨(1 : Fin 2), rfl⟩
  have hgen0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 ∈ idealOfVars (Fin 2) ℚ ^ 2 :=
    Ideal.pow_mem_pow h0 2
  have hgen1 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 ∈ idealOfVars (Fin 2) ℚ ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul h0 h1
  have hle : Ideal.embIdeal ≤ idealOfVars (Fin 2) ℚ ^ 2 := by
    rw [Ideal.embIdeal_def, Ideal.span_le]
    rintro z (rfl | rfl)
    · exact hgen0
    · exact hgen1
  have hpow4 : Ideal.embIdeal ^ 2 ≤ idealOfVars (Fin 2) ℚ ^ 4 := by
    calc
      Ideal.embIdeal ^ 2 ≤ (idealOfVars (Fin 2) ℚ ^ 2) ^ 2 := Ideal.pow_right_mono hle 2
      _ = idealOfVars (Fin 2) ℚ ^ 4 := by rw [← pow_mul]
  have hmem4 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 ∈ idealOfVars (Fin 2) ℚ ^ 4 :=
    hpow4 hmem
  rw [X_pow_eq_monomial, monomial_mem_pow_idealOfVars_iff 4 _ one_ne_zero,
    Finsupp.degree_single] at hmem4
  omega

/-- Strict separation at `n = 2` on `ℚ[X, Y]`:
`Ideal.embIdeal.associatedSymbolicPow 2 < Ideal.embIdeal.minimalSymbolicPow 2`. -/
theorem associatedSymbolicPow_two_lt_minimalSymbolicPow_embIdeal :
    Ideal.embIdeal.associatedSymbolicPow 2 < Ideal.embIdeal.minimalSymbolicPow 2 :=
  lt_of_le_not_ge
    (Ideal.associatedSymbolicPow_le_minimalSymbolicPow_of_isMinimalPrimaryDecomposition
      Ideal.isMinimalPrimaryDecomposition_embIdeal_fst 2)
    fun hle ↦
      X_zero_sq_notMem_associatedSymbolicPow_two_embIdeal
        (hle X_zero_sq_mem_minimalSymbolicPow_two_embIdeal)

end Witnesses

end MvPolynomial

end

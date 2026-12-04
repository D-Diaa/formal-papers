module

public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Hyperideal
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Operations

import Mathlib.Order.Zorn
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Prime Theory, Zero Divisors, and Ring Bridges for Multiplicative Hyperrings

This module develops foundational prime-ideal, zero-divisor, essentiality, regularity, and
ordinary-ring correspondence results on top of
`PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Hyperideal`:

1. **Generated hyperideals and prime avoidance**: product absorption `hmulSet_span_singleton_subset`
   and `hmulSet_cSpan_singleton_subset`, Krull's theorem (`Hyperideal.exists_max_isProper_ge`)
   yielding prime hyperideals above any proper hyperideal and `(1 : R) ∉ (⊥).primeRadical`, and
   McCoy-style finite prime avoidance (`Hyperideal.subset_biUnion_prime_of_isCHyperideal`) for
   hyperideals covered by a finite union of hyperideals of which all but at most two are prime
   $\mathbf{C}$-hyperideals.
2. **Non-zerodivisors and minimal prime hyperideals**: multiplicativity of `hyperNonZeroDivisors R`
   under `⊥.IsCHyperideal`, the theorem that every minimal prime $\mathbf{C}$-hyperideal consists
   entirely of zero divisors (`Hyperideal.IsMinimalPrime.subset_hyperZeroDivisors`), and the exact
   characterization `hyperZeroDivisors R = ⋃ P minimal prime, P` in reduced hyperrings.
3. **Essential hyperideals, primary zero hyperideals, and von Neumann regularity**:
   `Hyperideal.IsEssential`, `primeRadical_bot_eq_hyperZeroDivisors_of_isPrimary`, automatic
   reducedness of regular hyperrings (`isReducedHyperring_of_forall_isHyperRegular`), and
   invertibility of regular integral hyperdomains with scalar identity
   (`isInvertibleHyperring_of_regular_domain`).
4. **Ordinary-ring correspondence (`DiscreteMulHyper`)**: the order isomorphism
   `DiscreteMulHyper.idealOrderIso : Ideal A ≃o Hyperideal (DiscreteMulHyper A)` together with
   exact transfers for properness, primality, primarity, prime radicals, zero divisors, and
   non-zerodivisors.

## Main definitions

- `PaperLib.Hyperring.Hyperideal.IsEssential`: essential hyperideals (`I ≠ ⊥` meeting every
  nonzero hyperideal nontrivially).
- `PaperLib.Hyperring.DiscreteMulHyper.idealOrderIso`: canonical order isomorphism
  `Ideal A ≃o Hyperideal (DiscreteMulHyper A)`.

## Main results

- `PaperLib.Hyperring.Hyperideal.hmulSet_span_singleton_subset`,
  `PaperLib.Hyperring.Hyperideal.hmulSet_cSpan_singleton_subset`: singleton-generated hyperideal
  product absorption.
- `PaperLib.Hyperring.Hyperideal.exists_max_isProper_ge`,
  `PaperLib.Hyperring.Hyperideal.exists_isPrimeHyperideal_ge`,
  `PaperLib.Hyperring.Hyperideal.one_notMem_primeRadical_bot`: Krull's theorem and nontriviality of
  `r(0)`.
- `PaperLib.Hyperring.Hyperideal.subset_biUnion_prime_of_isCHyperideal`: finite prime avoidance for
  hyperideals.
- `PaperLib.Hyperring.Hyperideal.hmul_subset_hyperNonZeroDivisors`,
  `PaperLib.Hyperring.Hyperideal.IsMinimalPrime.subset_hyperZeroDivisors`,
  `PaperLib.Hyperring.Hyperideal.hyperZeroDivisors_eq_iUnion_isMinimalPrime_of_isReduced`:
  non-zerodivisor closure and minimal-prime zero-divisor theorems.
- `PaperLib.Hyperring.Hyperideal.primeRadical_bot_eq_hyperZeroDivisors_of_isPrimary`,
  `PaperLib.Hyperring.eq_zero_of_isHyperRegular_of_hmulPowSucc_eq_zero`,
  `PaperLib.Hyperring.isReducedHyperring_of_forall_isHyperRegular`,
  `PaperLib.Hyperring.forall_isHyperRegular_of_isInvertibleHyperring`,
  `PaperLib.Hyperring.isInvertibleHyperring_of_regular_domain`: primary zero hyperideals and
  regularity-invertibility criteria.
- `PaperLib.Hyperring.DiscreteMulHyper.isPrimeHyperideal_idealOrderIso_iff`,
  `PaperLib.Hyperring.DiscreteMulHyper.primeRadical_idealOrderIso`,
  `PaperLib.Hyperring.DiscreteMulHyper.isReducedHyperring_discrete_iff`: ideal, radical, and
  zero-divisor transfers between commutative rings and discrete multiplicative hyperrings.

## References

- R. Rota, *Strongly distributive multiplicative hyperrings*, J. Geom. **39** (1990), 130–138,
  `doi:10.1007/bf01222145`.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
- U. Dasgupta, *On prime and primary hyperideals of a multiplicative hyperring*,
  An. Ştiinţ. Univ. Al. I. Cuza Iaşi. Mat. (N.S.) **58** (2012), no. 1, 19–37,
  `doi:10.2478/v10157-011-0039-7`.
- R. Ameri, A. Kordi, and Š. Hošková-Mayerová, *Multiplicative hyperring of fractions and coprime
  hyperideals*, An. Ştiinţ. Univ. "Ovidius" Constanţa Ser. Mat. **25** (2017), no. 1, 5–23,
  `doi:10.1515/auom-2017-0001`.
-/

public section

namespace PaperLib.Hyperring

open scoped Pointwise

namespace Hyperideal

section SpanAndKrull
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R]

/-- If `x ∘ y ⊆ I`, then `(span {x}) ∘ (span {y}) ⊆ I`. -/
theorem hmulSet_span_singleton_subset {I : Hyperideal R} {x y : R}
    (hxy : HyperMul.hmul x y ⊆ (I : Set R)) :
    hmulSet (span {x} : Set R) (span {y} : Set R) ⊆ (I : Set R) := by
  have hy : span {y} ≤ I.colonElem x :=
    span_le.mpr (Set.singleton_subset_iff.mpr
      (mem_colonElem_iff.mpr (CommMultiplicativeHyperring.hmul_comm x y ▸ hxy)))
  have hx : span {x} ≤ I.colon (span {y}) := by
    refine span_le.mpr (Set.singleton_subset_iff.mpr fun t ht ↦ ?_)
    rw [CommMultiplicativeHyperring.hmul_comm]
    exact mem_colonElem_iff.mp (hy ht)
  rintro z hz
  rcases mem_hmulSet_iff.mp hz with ⟨u, hu, v, hv, hzu⟩
  exact mem_colon_iff.mp (hx hu) v hv hzu

/-- If `I` is a `C`-hyperideal and `x ∘ y ⊆ I`, then `(cSpan (span {x})) ∘ (cSpan (span {y}))
⊆ I`. -/
theorem hmulSet_cSpan_singleton_subset {I : Hyperideal R} (hI : I.IsCHyperideal) {x y : R}
    (hxy : HyperMul.hmul x y ⊆ (I : Set R)) :
    hmulSet ((span {x}).cSpan : Set R) ((span {y}).cSpan : Set R) ⊆ (I : Set R) := by
  have hcol1 : (I.colonElem x).IsCHyperideal := isCHyperideal_colonSet hI {x}
  have hy : (span {y}).cSpan ≤ I.colonElem x := by
    rw [cSpan_le_iff hcol1]
    exact span_le.mpr (Set.singleton_subset_iff.mpr
      (mem_colonElem_iff.mpr (CommMultiplicativeHyperring.hmul_comm x y ▸ hxy)))
  have hcol2 : (I.colon (span {y}).cSpan).IsCHyperideal := isCHyperideal_colonSet hI _
  have hx : (span {x}).cSpan ≤ I.colon (span {y}).cSpan := by
    rw [cSpan_le_iff hcol2]
    refine span_le.mpr (Set.singleton_subset_iff.mpr fun t ht ↦ ?_)
    rw [CommMultiplicativeHyperring.hmul_comm]
    exact mem_colonElem_iff.mp (hy ht)
  rintro z hz
  rcases mem_hmulSet_iff.mp hz with ⟨u, hu, v, hv, hzu⟩
  exact mem_colon_iff.mp (hx hu) v hv hzu

section Unital
variable [One R] [IsHyperringIdentity R]

/-- Every maximal proper hyperideal of a commutative multiplicative hyperring with weak identity `1`
is prime. -/
theorem isPrimeHyperideal_of_max_isProper {M : Hyperideal R} (hM : M.IsProper)
    (hmax : ∀ J : Hyperideal R, J.IsProper → M ≤ J → J = M) : M.IsPrimeHyperideal := by
  refine ⟨hM, fun a b hab ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨haM, hbM⟩
  have hcol_prop : (M.colonElem a).IsProper :=
    isProper_colonSet_of_not_subset (Set.singleton_subset_iff.not.mpr haM)
  have heq : M.colonElem a = M := hmax (M.colonElem a) hcol_prop (M.le_colonElem a)
  have hb_col : b ∈ M.colonElem a := by
    rw [mem_colonElem_iff, CommMultiplicativeHyperring.hmul_comm]
    exact hab
  exact hbM (heq ▸ hb_col)

/-- **Krull's theorem** for commutative multiplicative hyperrings with weak identity `1`: every
proper hyperideal is contained in a maximal proper (hence prime) hyperideal. -/
theorem exists_max_isProper_ge {I : Hyperideal R} (hI : I.IsProper) :
    ∃ M : Hyperideal R, I ≤ M ∧ M.IsProper ∧ ∀ J : Hyperideal R, J.IsProper → M ≤ J → J = M := by
  let Δ : Set (Hyperideal R) := {J : Hyperideal R | I ≤ J ∧ J.IsProper}
  have hIΔ : I ∈ Δ := ⟨le_rfl, hI⟩
  have hzorn : ∀ c ⊆ Δ, IsChain (· ≤ ·) c → ∃ ub ∈ Δ, ∀ J ∈ c, J ≤ ub := by
    intro c hcΔ hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨I, hIΔ, fun _ h ↦ absurd h (Set.notMem_empty _)⟩
    · have _instC : Nonempty c := hne.to_subtype
      have hdir : ∀ i j : c, ∃ k : c, i.1 ≤ k.1 ∧ j.1 ≤ k.1 := by
        intro i j
        rcases hchain.total i.2 j.2 with hij | hji
        · exact ⟨j, hij, le_rfl⟩
        · exact ⟨i, le_rfl, hji⟩
      let U := directedUnion (fun i : c ↦ i.1) hdir
      refine ⟨U, ⟨?_, ?_⟩, fun J hJ _ hz ↦ mem_directedUnion.mpr ⟨⟨J, hJ⟩, hz⟩⟩
      · exact fun _ hx ↦ mem_directedUnion.mpr ⟨⟨_, hne.some_mem⟩, (hcΔ hne.some_mem).1 hx⟩
      · rw [isProper_iff_one_not_mem]
        intro h1
        rcases mem_directedUnion.mp h1 with ⟨⟨J, hJ⟩, h1J⟩
        exact (isProper_iff_one_not_mem.mp (hcΔ hJ).2) h1J
  obtain ⟨M, hMΔ, hMmax⟩ := zorn_le₀ Δ hzorn
  exact ⟨M, hMΔ.1, hMΔ.2, fun J hJ hMJ ↦ le_antisymm (hMmax ⟨hMΔ.1.trans hMJ, hJ⟩ hMJ) hMJ⟩

/-- Every proper hyperideal of a commutative multiplicative hyperring with weak identity `1` is
contained in a prime hyperideal. -/
theorem exists_isPrimeHyperideal_ge {I : Hyperideal R} (hI : I.IsProper) :
    ∃ P : Hyperideal R, I ≤ P ∧ P.IsPrimeHyperideal := by
  obtain ⟨M, hIM, hMprop, hMmax⟩ := exists_max_isProper_ge hI
  exact ⟨M, hIM, isPrimeHyperideal_of_max_isProper hMprop hMmax⟩

/-- In a nontrivial commutative multiplicative hyperring with weak identity `1`, `(1 : R)` does not
belong to `(⊥ : Hyperideal R).primeRadical`. -/
theorem one_notMem_primeRadical_bot [Nontrivial R] [HyperringZeroAbsorb R] :
    (1 : R) ∉ (⊥ : Hyperideal R).primeRadical := by
  obtain ⟨P, _, hP⟩ := exists_isPrimeHyperideal_ge (isProper_bot (R := R))
  intro h1
  exact (isProper_iff_one_not_mem.mp hP.isProper) (mem_primeRadical_iff.mp h1 P hP bot_le)

/-- In a nontrivial commutative zero-absorbing multiplicative hyperring with weak identity `1`,
`(⊥ : Hyperideal R).primeRadical` is proper. -/
theorem isProper_primeRadical_bot [Nontrivial R] [HyperringZeroAbsorb R] :
    (⊥ : Hyperideal R).primeRadical.IsProper :=
  isProper_iff_one_not_mem.mpr one_notMem_primeRadical_bot

end Unital
end SpanAndKrull

section ListPerm
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R]

private lemma hmulList₁_swap (a b : R) (l : List R) :
    hmulList₁ a (b :: l) = hmulList₁ b (a :: l) := by
  induction l with
  | nil =>
    rw [hmulList₁_singleton, hmulList₁_singleton, CommMultiplicativeHyperring.hmul_comm]
  | cons _ _ _ =>
    rw [hmulList₁_cons, hmulList₁_cons, hmulList₁_cons, hmulList₁_cons,
      ← hmulSet_singleton_left, ← hmulSet_singleton_left,
      ← hmulSet_singleton_left, ← hmulSet_singleton_left,
      ← MultiplicativeHyperring.hmulSet_assoc, ← MultiplicativeHyperring.hmulSet_assoc,
      MultiplicativeHyperring.hmulSet_comm {a} {b}]

private lemma hmulList₁_cons_perm {r₁ r₂ : R} {l₁ l₂ : List R}
    (hp : (r₁ :: l₁).Perm (r₂ :: l₂)) : hmulList₁ r₁ l₁ = hmulList₁ r₂ l₂ := by
  have hmain : ∀ m₁ m₂ : List R, m₁.Perm m₂ →
      ∀ (a : R) (as : List R) (b : R) (bs : List R),
        m₁ = a :: as → m₂ = b :: bs → hmulList₁ a as = hmulList₁ b bs := by
    intro m₁ m₂ hm
    induction hm with
    | nil => intro _ _ _ _ h1 _; cases h1
    | @cons x m₁ m₂ hpm ih =>
      intro a as b bs ha hb
      cases ha; cases hb
      rcases m₁ with _ | ⟨x₁, xs₁⟩
      · rcases List.Perm.nil_eq hpm with rfl
        rfl
      · rcases m₂ with _ | ⟨x₂, xs₂⟩
        · exact absurd (List.Perm.nil_eq hpm.symm) (by simp)
        · rw [hmulList₁_cons, hmulList₁_cons, ih x₁ xs₁ x₂ xs₂ rfl rfl]
    | @swap x y m =>
      intro a as b bs ha hb
      cases ha; cases hb
      exact hmulList₁_swap y x m
    | @trans m₁ m₂ m₃ h12 h23 ih1 ih2 =>
      intro a as b bs ha hb
      subst ha; subst hb
      rcases m₂ with _ | ⟨c, cs⟩
      · exact absurd (List.Perm.nil_eq h12.symm) (by simp)
      · exact (ih1 a as c cs rfl rfl).trans (ih2 c cs b bs rfl rfl)
  exact hmain (r₁ :: l₁) (r₂ :: l₂) hp r₁ l₁ r₂ l₂ rfl rfl

end ListPerm

section PrimeAvoidance
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R]

private lemma not_mem_hmulList₁_of_isPrime_of_isCHyperideal {P : Hyperideal R}
    (hP : P.IsPrimeHyperideal) (hPC : P.IsCHyperideal) :
    ∀ (l : List R) (r : R), r ∉ P → (∀ x ∈ l, x ∉ P) → ∀ z ∈ hmulList₁ r l, z ∉ P
  | [], r, hr, _, z, hz => by
    rw [hmulList₁_nil, Set.mem_singleton_iff] at hz
    exact hz ▸ hr
  | a :: as, r, hr, hl, z, hz => by
    intro hzP
    have hsub : hmulList₁ r (a :: as) ⊆ (P : Set R) := hPC r (a :: as) ⟨z, hz, hzP⟩
    have haP : a ∉ P := hl a (by simp)
    have has : ∀ x ∈ as, x ∉ P := fun x hx ↦ hl x (by simp [hx])
    have hrest : ∀ w ∈ hmulList₁ a as, w ∉ P :=
      not_mem_hmulList₁_of_isPrime_of_isCHyperideal hP hPC as a haP has
    obtain ⟨w, hw⟩ := hmulList₁_nonempty a as
    have hrw : HyperMul.hmul r w ⊆ (P : Set R) := fun u hu ↦
      hsub (by rw [hmulList₁_cons]; exact mem_hmulLeft_iff.mpr ⟨w, hw, hu⟩)
    exact (hP.mem_or_mem hrw).elim hr (hrest w hw)

private lemma hmulList₁_mem_hyperideal_of_mem {I : Hyperideal R} :
    ∀ (l : List R) (r : R), (r ∈ I ∨ ∃ x ∈ l, x ∈ I) → hmulList₁ r l ⊆ (I : Set R)
  | [], r, hmem, z, hz => by
    rw [hmulList₁_nil, Set.mem_singleton_iff] at hz
    rcases hmem with hr | ⟨_, h, _⟩
    · exact hz ▸ hr
    · exact absurd h (by simp)
  | a :: as, r, hmem, z, hz => by
    rw [hmulList₁_cons, mem_hmulLeft_iff] at hz
    rcases hz with ⟨y, hy, hzy⟩
    rcases hmem with hr | ⟨x, hx, hxI⟩
    · exact I.hmul_subset_right hr y hzy
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hxs
      · have hsub := hmulList₁_mem_hyperideal_of_mem as x (Or.inl hxI) hy
        exact I.hmul_subset_left r hsub hzy
      · have hsub := hmulList₁_mem_hyperideal_of_mem as a (Or.inr ⟨x, hxs, hxI⟩) hy
        exact I.hmul_subset_left r hsub hzy

private lemma subgroup_subset_union_two {I J₁ J₂ : Hyperideal R}
    (h : (I : Set R) ⊆ (J₁ : Set R) ∪ (J₂ : Set R)) : I ≤ J₁ ∨ I ≤ J₂ := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  obtain ⟨x, hxI, hx1⟩ := IsConcreteLE.not_le_iff_exists.mp h1
  obtain ⟨y, hyI, hy2⟩ := IsConcreteLE.not_le_iff_exists.mp h2
  have hx2 : x ∈ J₂ := (h hxI).resolve_left hx1
  have hy1 : y ∈ J₁ := (h hyI).resolve_right hy2
  rcases h (I.add_mem hxI hyI) with hxy1 | hxy2
  · exact hx1 (by simpa using J₁.sub_mem hxy1 hy1)
  · exact hy2 (by simpa using J₂.sub_mem hxy2 hx2)

private lemma subset_biUnion_prime_aux {ι : Type*} (P : ι → Hyperideal R)
    (a b : ι) (I : Hyperideal R) :
    ∀ n : ℕ, ∀ s : Finset ι, s.card = n →
      (∀ i ∈ s, i ≠ a → i ≠ b → (P i).IsPrimeHyperideal ∧ (P i).IsCHyperideal) →
      (I : Set R) ⊆ ⋃ i ∈ s, (P i : Set R) → ∃ i ∈ s, I ≤ P i := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hprime hI
    rcases eq_or_ne s ∅ with rfl | hsne
    · have h0 := hI I.zero_mem
      simp at h0
    · by_cases hs1 : s.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs1
        refine ⟨i, Finset.mem_singleton_self i, fun x hx ↦ ?_⟩
        simpa using hI hx
      · by_cases hs2 : s.card = 2
        · obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp hs2
          have h2 : (I : Set R) ⊆ (P i : Set R) ∪ (P j : Set R) := by
            intro x hx
            have hx' := hI hx
            simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, exists_prop,
              exists_eq_or_imp, exists_eq_left, SetLike.mem_coe] at hx'
            exact hx'
          rcases subgroup_subset_union_two h2 with hi | hj
          · exact ⟨i, Finset.mem_insert_self i {j}, hi⟩
          · exact ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j), hj⟩
        · have hs3 : 3 ≤ s.card := by
            have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hsne)
            omega
          by_cases hdrop : ∃ j ∈ s, (I : Set R) ⊆ ⋃ i ∈ s.erase j, (P i : Set R)
          · obtain ⟨j, hj, hsub⟩ := hdrop
            have hlt : (s.erase j).card < n := by
              rw [← hcard]; exact Finset.card_erase_lt_of_mem hj
            obtain ⟨i, his, hi⟩ := ih (s.erase j).card hlt (s.erase j) rfl
              (fun i hi hia hib ↦ hprime i (Finset.erase_subset j s hi) hia hib) hsub
            exact ⟨i, Finset.erase_subset j s his, hi⟩
          · push Not at hdrop
            have hy : ∀ j ∈ s, ∃ y ∈ I, ∀ i ∈ s.erase j, y ∉ P i := by
              intro j hj
              obtain ⟨y, hyI, hyU⟩ := Set.not_subset.mp (hdrop j hj)
              simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop, not_exists, not_and]
                at hyU
              exact ⟨y, hyI, hyU⟩
            choose y hyI hyNot using hy
            have hne_ab : (s \ {a, b}).Nonempty := by
              rw [← Finset.card_pos]
              have hle := Finset.card_sdiff_add_card_inter s ({a, b} : Finset ι)
              have hinter : (s ∩ {a, b}).card ≤ 2 :=
                (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
              omega
            obtain ⟨t, ht⟩ := hne_ab
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
            rcases ht with ⟨hts, hta, htb⟩
            obtain ⟨ht_prime, ht_C⟩ := hprime t hts hta htb
            let s' := s.erase t
            have hs'_ne : s'.Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hts]
              omega
            have hl_ne : s'.toList ≠ [] := by
              intro hnil
              rcases hs'_ne with ⟨w, hw⟩
              have hmem : w ∈ s'.toList := Finset.mem_toList.mpr hw
              rw [hnil] at hmem
              simp at hmem
            rcases hlist : s'.toList with _ | ⟨u, us⟩
            · exact absurd hlist hl_ne
            · have hu_mem : u ∈ s' := Finset.mem_toList.mp (by rw [hlist]; simp)
              have hus_mem : ∀ v ∈ us, v ∈ s' := fun v hv ↦
                Finset.mem_toList.mp (by rw [hlist]; simp [hv])
              obtain ⟨z, hz⟩ := hmulList₁_nonempty (y u (Finset.erase_subset t s hu_mem))
                (us.map fun v ↦ if hv : v ∈ s then y v hv else 0)
              have hzI : z ∈ I := by
                have huI := hyI u (Finset.erase_subset t s hu_mem)
                exact hmulList₁_mem_hyperideal_of_mem _ _ (Or.inl huI) hz
              have hz_not_t : z ∉ P t := by
                refine not_mem_hmulList₁_of_isPrime_of_isCHyperideal ht_prime ht_C
                  (us.map fun v ↦ if hv : v ∈ s then y v hv else 0)
                  (y u (Finset.erase_subset t s hu_mem)) ?_ ?_ z hz
                · have htu : t ∈ s.erase u := Finset.mem_erase.mpr ⟨fun h ↦
                    (Finset.mem_erase.mp hu_mem).1 h.symm, hts⟩
                  exact hyNot u (Finset.erase_subset t s hu_mem) t htu
                · intro w hw
                  rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
                  have hv' : v ∈ s' := hus_mem v hv
                  have hvs : v ∈ s := Finset.erase_subset t s hv'
                  have h_if : (if hv : v ∈ s then y v hv else 0) = y v hvs := by
                    split_ifs; rfl
                  rw [h_if]
                  have htv : t ∈ s.erase v := Finset.mem_erase.mpr ⟨fun h ↦
                    (Finset.mem_erase.mp hv').1 h.symm, hts⟩
                  exact hyNot v hvs t htv
              have hz_in_s' : ∀ j ∈ s', z ∈ P j := by
                intro j hj
                have hj_list : j ∈ u :: us := by rw [← hlist]; exact Finset.mem_toList.mpr hj
                rcases List.mem_cons.mp hj_list with rfl | hjus
                · have hyj_in : y j (Finset.erase_subset t s hj) ∈ P j := by
                    rcases (by simpa using hI (hyI j (Finset.erase_subset t s hj)) :
                      ∃ i ∈ s, y j (Finset.erase_subset t s hj) ∈ P i) with ⟨i, his, hyji⟩
                    by_cases hij : i = j
                    · rwa [hij] at hyji
                    · exact absurd hyji (hyNot j (Finset.erase_subset t s hj) i
                        (Finset.mem_erase.mpr ⟨hij, his⟩))
                  exact hmulList₁_mem_hyperideal_of_mem _ _ (Or.inl hyj_in) hz
                · have hjs : j ∈ s := Finset.erase_subset t s hj
                  have hyj_in : y j hjs ∈ P j := by
                    rcases (by simpa using hI (hyI j hjs) :
                      ∃ i ∈ s, y j hjs ∈ P i) with ⟨i, his, hyji⟩
                    by_cases hij : i = j
                    · rwa [hij] at hyji
                    · exact absurd hyji (hyNot j hjs i (Finset.mem_erase.mpr ⟨hij, his⟩))
                  refine hmulList₁_mem_hyperideal_of_mem _ _ (Or.inr ⟨y j hjs, ?_, hyj_in⟩) hz
                  refine List.mem_map.mpr ⟨j, hjus, ?_⟩
                  split_ifs; rfl
              have hyt_in : y t hts ∈ P t := by
                rcases (by simpa using hI (hyI t hts) :
                  ∃ i ∈ s, y t hts ∈ P i) with ⟨i, his, hyti⟩
                by_cases hit : i = t
                · rwa [hit] at hyti
                · exact absurd hyti (hyNot t hts i (Finset.mem_erase.mpr ⟨hit, his⟩))
              have hsumI : y t hts + z ∈ I := I.add_mem (hyI t hts) hzI
              rcases (by simpa using hI hsumI : ∃ i ∈ s, y t hts + z ∈ P i) with ⟨i, his, hsumP⟩
              by_cases hit : i = t
              · subst hit
                exact False.elim (hz_not_t (by simpa using (P i).sub_mem hsumP hyt_in))
              · have his' : i ∈ s' := Finset.mem_erase.mpr ⟨hit, his⟩
                exact False.elim
                  (hyNot t hts i his' (by simpa using (P i).sub_mem hsumP (hz_in_s' i his')))

/-- **Prime Avoidance** for hyperideals: if `I` is covered by a finite union `⋃ i ∈ s, P i` of
hyperideals where all except at most two (`a, b`) are prime `C`-hyperideals, then `I ≤ P i` for
some `i ∈ s`. -/
theorem subset_biUnion_prime_of_isCHyperideal {ι : Type*} {s : Finset ι}
    {P : ι → Hyperideal R} (a b : ι)
    (hprime : ∀ i ∈ s, i ≠ a → i ≠ b → (P i).IsPrimeHyperideal ∧ (P i).IsCHyperideal)
    {I : Hyperideal R} (hI : (I : Set R) ⊆ ⋃ i ∈ s, (P i : Set R)) :
    ∃ i ∈ s, I ≤ P i :=
  subset_biUnion_prime_aux P a b I s.card s rfl hprime hI

end PrimeAvoidance

section MinimalPrimesAndZeroDivisors
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R]

/-- Under `HyperringZeroAbsorb R` and `IsHyperringIdentity R`, `1` is a non-zerodivisor. -/
lemma one_mem_hyperNonZeroDivisors [HyperringZeroAbsorb R] [One R] [IsHyperringIdentity R] :
    (1 : R) ∈ hyperNonZeroDivisors R := by
  rw [mem_hyperNonZeroDivisors_iff, isHyperNonZeroDivisor_def]
  ext z
  simp only [mem_hyperAnnSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    have hz0 : z ∈ ({0} : Set R) := hz ▸ IsHyperringIdentity.one_mem_hmul z
    exact Set.mem_singleton_iff.mp hz0
  · rintro rfl
    exact HyperringZeroAbsorb.hmul_zero 1

/-- Under `HyperringZeroAbsorb R` and `(⊥ : Hyperideal R).IsCHyperideal`, the set
`hyperNonZeroDivisors R` is closed under binary hypermultiplication. -/
theorem hmul_subset_hyperNonZeroDivisors [HyperringZeroAbsorb R]
    (hbot : (⊥ : Hyperideal R).IsCHyperideal) {x y : R} (hx : x ∈ hyperNonZeroDivisors R)
    (hy : y ∈ hyperNonZeroDivisors R) : HyperMul.hmul x y ⊆ hyperNonZeroDivisors R := by
  intro z hz
  rw [mem_hyperNonZeroDivisors_iff, isHyperNonZeroDivisor_def] at hx hy ⊢
  ext w
  simp only [mem_hyperAnnSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hzw
    have h0 : (0 : R) ∈ HyperMul.hmul z w := by rw [hzw]; rfl
    have hxyw : (0 : R) ∈ hmulLeft x (HyperMul.hmul y w) := by
      rw [hmulLeft_def, ← MultiplicativeHyperring.hmul_assoc]
      exact mem_hmulRight_iff.mpr ⟨z, hz, h0⟩
    rcases mem_hmulLeft_iff.mp hxyw with ⟨v, hv, hxv0⟩
    have hxv_sub : HyperMul.hmul x v ⊆ ((⊥ : Hyperideal R) : Set R) :=
      hbot.hmul_subset_of_inter ⟨0, hxv0, zero_mem _⟩
    have hxv_eq : HyperMul.hmul x v = ({0} : Set R) := by
      rw [coe_bot] at hxv_sub
      exact (Set.subset_singleton_iff_eq.mp hxv_sub).resolve_left
        (MultiplicativeHyperring.hmul_nonempty x v).ne_empty
    have hv0 : v = 0 := by
      have hvmem : v ∈ hyperAnnSet x := hxv_eq
      rw [hx] at hvmem
      exact Set.mem_singleton_iff.mp hvmem
    have hyw_sub : HyperMul.hmul y w ⊆ ((⊥ : Hyperideal R) : Set R) :=
      hbot.hmul_subset_of_inter ⟨0, hv0 ▸ hv, zero_mem _⟩
    have hyw_eq : HyperMul.hmul y w = ({0} : Set R) := by
      rw [coe_bot] at hyw_sub
      exact (Set.subset_singleton_iff_eq.mp hyw_sub).resolve_left
        (MultiplicativeHyperring.hmul_nonempty y w).ne_empty
    have hwmem : w ∈ hyperAnnSet y := hyw_eq
    rw [hy] at hwmem
    exact Set.mem_singleton_iff.mp hwmem
  · rintro rfl
    exact HyperringZeroAbsorb.hmul_zero z

/-- Under `HyperringZeroAbsorb R` and `⊥.IsCHyperideal`, any finite hyperproduct of
non-zerodivisors consists of non-zerodivisors. -/
theorem hmulList₁_subset_hyperNonZeroDivisors [HyperringZeroAbsorb R]
    (hbot : (⊥ : Hyperideal R).IsCHyperideal) :
    ∀ (l : List R) (r : R), r ∈ hyperNonZeroDivisors R →
      (∀ a ∈ l, a ∈ hyperNonZeroDivisors R) → hmulList₁ r l ⊆ hyperNonZeroDivisors R
  | [], r, hr, _, z, hz => by
    rw [hmulList₁_nil, Set.mem_singleton_iff] at hz
    exact hz ▸ hr
  | a :: as, r, hr, hl, z, hz => by
    rw [hmulList₁_cons, mem_hmulLeft_iff] at hz
    rcases hz with ⟨y, hy, hzy⟩
    have ha : a ∈ hyperNonZeroDivisors R := hl a (by simp)
    have has : ∀ x ∈ as, x ∈ hyperNonZeroDivisors R := fun x hx ↦ hl x (by simp [hx])
    have hy_nzd : y ∈ hyperNonZeroDivisors R :=
      hmulList₁_subset_hyperNonZeroDivisors hbot as a ha has hy
    exact hmul_subset_hyperNonZeroDivisors hbot hr hy_nzd hzy

private lemma exists_zeroDivisor_of_hmulRight_hmulPowSucc_eq_zero [HyperringZeroAbsorb R]
    {x : R} :
    ∀ (k : ℕ) (s : R), s ≠ 0 → hmulRight (hmulPowSucc x k) s = ({0} : Set R) →
      x ∈ hyperZeroDivisors R
  | 0, s, hs0, hmul0 => by
    rw [hmulPowSucc_zero, hmulRight_singleton] at hmul0
    exact ⟨s, hs0, hmul0⟩
  | k + 1, s, hs0, hmul0 => by
    by_cases hprev : hmulRight (hmulPowSucc x k) s = ({0} : Set R)
    · exact exists_zeroDivisor_of_hmulRight_hmulPowSucc_eq_zero k s hs0 hprev
    · have hex : ∃ u ∈ hmulRight (hmulPowSucc x k) s, u ≠ 0 := by
        by_contra hnone
        push Not at hnone
        apply hprev
        ext w
        simp only [Set.mem_singleton_iff]
        refine ⟨fun hw ↦ hnone w hw, ?_⟩
        rintro rfl
        rw [← hmulSet_singleton_right]
        obtain ⟨u, hu⟩ := MultiplicativeHyperring.hmulSet_nonempty
          (MultiplicativeHyperring.hmulPowSucc_nonempty x k) ⟨s, Set.mem_singleton s⟩
        rw [hmulSet_singleton_right] at hu
        have hu0 : u = 0 := hnone u hu
        rw [hu0, ← hmulSet_singleton_right] at hu
        exact hu
      obtain ⟨u, hu, hu0⟩ := hex
      have hux0 : HyperMul.hmul x u = ({0} : Set R) := by
        have hsub : HyperMul.hmul u x ⊆ ({0} : Set R) := by
          intro w hw
          have hw' : w ∈ hmulRight (hmulRight (hmulPowSucc x k) s) x :=
            mem_hmulRight_iff.mpr ⟨u, hu, hw⟩
          have heq : hmulRight (hmulRight (hmulPowSucc x k) s) x =
              hmulRight (hmulPowSucc x (k + 1)) s := by
            rw [← hmulSet_singleton_right, ← hmulSet_singleton_right,
              MultiplicativeHyperring.hmulSet_assoc,
              MultiplicativeHyperring.hmulSet_comm {s} {x},
              ← MultiplicativeHyperring.hmulSet_assoc, hmulSet_singleton_right,
              hmulPowSucc_succ, hmulSet_singleton_right]
          rw [heq, hmul0] at hw'
          exact hw'
        rw [Set.subset_singleton_iff_eq, CommMultiplicativeHyperring.hmul_comm] at hsub
        exact hsub.resolve_left (MultiplicativeHyperring.hmul_nonempty x u).ne_empty
      exact ⟨u, hu0, hux0⟩

/-- In a commutative zero-absorbing multiplicative hyperring with weak identity `1` where `⊥` is
a `C`-hyperideal, every minimal prime `C`-hyperideal consists entirely of zero divisors. -/
theorem IsMinimalPrime.subset_hyperZeroDivisors [HyperringZeroAbsorb R] [One R]
    [IsHyperringIdentity R] (hbot : (⊥ : Hyperideal R).IsCHyperideal) {P : Hyperideal R}
    (hPmin : P.IsMinimalPrime) (hPC : P.IsCHyperideal) :
    (P : Set R) ⊆ hyperZeroDivisors R := by
  classical
  have h1ne0 : (1 : R) ≠ 0 := fun h10 ↦
    (isProper_iff_one_not_mem.mp hPmin.1.isProper) (h10 ▸ P.zero_mem)
  intro x hxP
  let S : Set R := (P : Set R)ᶜ ∪ {x}
  let U : Set R := {z : R | ∃ (r : R) (l : List R),
    r ∈ S ∧ (∀ a ∈ l, a ∈ S) ∧ z ∈ hmulList₁ r l}
  have h1S : (1 : R) ∈ S := Or.inl (isProper_iff_one_not_mem.mp hPmin.1.isProper)
  have h1U : (1 : R) ∈ U := ⟨1, [], h1S, fun _ h ↦ absurd h (by simp), by simp⟩
  have hxU : x ∈ U := ⟨x, [], Or.inr rfl, fun _ h ↦ absurd h (by simp), by simp⟩
  have hU_mul : ∀ {u v : R}, u ∈ U → v ∈ U → HyperMul.hmul u v ⊆ U := by
    rintro u v ⟨r₁, l₁, hr₁, hl₁, hu⟩ ⟨r₂, l₂, hr₂, hl₂, hv⟩ w hw
    refine ⟨r₁, l₁ ++ r₂ :: l₂, hr₁, fun a ha ↦ ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons] at ha
      rcases ha with h1 | rfl | h2
      · exact hl₁ a h1
      · exact hr₂
      · exact hl₂ a h2
    · rw [← hmulSet_hmulList₁]
      exact mem_hmulSet_iff.mpr ⟨u, hu, v, hv, hw⟩
  have h0U : (0 : R) ∈ U := by
    by_contra h0not
    let Δ : Set (Hyperideal R) := {Q : Hyperideal R | Q.IsCHyperideal ∧ (Q : Set R) ∩ U = ∅}
    have hbotΔ : (⊥ : Hyperideal R) ∈ Δ := by
      refine ⟨hbot, ?_⟩
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hz0, hzU⟩
      rw [SetLike.mem_coe, mem_bot] at hz0
      exact h0not (hz0 ▸ hzU)
    have hzorn : ∀ c ⊆ Δ, IsChain (· ≤ ·) c → ∃ ub ∈ Δ, ∀ Q ∈ c, Q ≤ ub := by
      intro c hcΔ hchain
      rcases c.eq_empty_or_nonempty with rfl | hne
      · exact ⟨⊥, hbotΔ, fun _ h ↦ absurd h (Set.notMem_empty _)⟩
      · have _instC : Nonempty c := hne.to_subtype
        have hdir : ∀ i j : c, ∃ k : c, i.1 ≤ k.1 ∧ j.1 ≤ k.1 := by
          intro i j
          rcases hchain.total i.2 j.2 with hij | hji
          · exact ⟨j, hij, le_rfl⟩
          · exact ⟨i, le_rfl, hji⟩
        let M := directedUnion (fun i : c ↦ i.1) hdir
        refine ⟨M, ⟨isCHyperideal_directedUnion hdir fun i ↦ (hcΔ i.2).1, ?_⟩,
          fun Q hQ _ hz ↦ mem_directedUnion.mpr ⟨⟨Q, hQ⟩, hz⟩⟩
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨hzM, hzU⟩
        rcases mem_directedUnion.mp hzM with ⟨⟨Q, hQ⟩, hzQ⟩
        have hempty := (hcΔ hQ).2
        have hzQU : z ∈ (Q : Set R) ∩ U := ⟨hzQ, hzU⟩
        rw [hempty] at hzQU
        exact hzQU
    obtain ⟨Q, hQΔ, hQmax⟩ := zorn_le₀ Δ hzorn
    have hQprop : Q.IsProper := by
      rw [isProper_iff_one_not_mem]
      intro h1Q
      have h1mem : (1 : R) ∈ (Q : Set R) ∩ U := ⟨h1Q, h1U⟩
      rw [hQΔ.2] at h1mem
      exact h1mem
    have hQprime : Q.IsPrimeHyperideal := by
      refine ⟨hQprop, fun a b hab ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨haQ, hbQ⟩
      have hQa : Q < Q.cInsert a :=
        lt_of_le_of_ne (Q.le_cInsert a) fun heq ↦ haQ (heq ▸ Q.mem_cInsert_self a)
      have hQb : Q < Q.cInsert b :=
        lt_of_le_of_ne (Q.le_cInsert b) fun heq ↦ hbQ (heq ▸ Q.mem_cInsert_self b)
      have hmeet : ∀ y : R, Q < Q.cInsert y → ((Q.cInsert y : Set R) ∩ U).Nonempty := by
        intro y hQy
        by_contra hdisj
        rw [Set.not_nonempty_iff_eq_empty] at hdisj
        exact hQy.not_ge (hQmax ⟨Q.isCHyperideal_cInsert y, hdisj⟩ hQy.le)
      obtain ⟨u, huQ, huU⟩ := hmeet a hQa
      obtain ⟨v, hvQ, hvU⟩ := hmeet b hQb
      have huvQ : HyperMul.hmul u v ⊆ (Q : Set R) :=
        (subset_hmulSet_of_mem huQ hvQ).trans (hmulSet_cInsert_subset hQΔ.1 hab)
      have huvU : HyperMul.hmul u v ⊆ U := hU_mul huU hvU
      obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmul_nonempty u v
      have hwmem : w ∈ (Q : Set R) ∩ U := ⟨huvQ hw, huvU hw⟩
      rw [hQΔ.2] at hwmem
      exact hwmem
    have hQP : Q ≤ P := by
      intro y hyQ
      by_contra hyP
      have hyU : y ∈ U := ⟨y, [], Or.inl hyP, fun _ h ↦ absurd h (by simp), by simp⟩
      have hymem : y ∈ (Q : Set R) ∩ U := ⟨hyQ, hyU⟩
      rw [hQΔ.2] at hymem
      exact hymem
    have hQeqP : Q = P := hPmin.2.2 Q hQprime bot_le hQP
    have hxmem : x ∈ (Q : Set R) ∩ U := ⟨hQeqP ▸ hxP, hxU⟩
    rw [hQΔ.2] at hxmem
    exact hxmem
  rcases h0U with ⟨r, l, hrS, hlS, h0mem⟩
  have hsub0 : hmulList₁ r l ⊆ ((⊥ : Hyperideal R) : Set R) :=
    hbot r l ⟨0, h0mem, zero_mem _⟩
  have heq0 : hmulList₁ r l = ({0} : Set R) := by
    rw [coe_bot] at hsub0
    exact (Set.subset_singleton_iff_eq.mp hsub0).resolve_left (hmulList₁_nonempty r l).ne_empty
  let lp := (r :: l).filter (fun a ↦ decide (a ≠ x))
  let lx := (r :: l).filter (fun a ↦ decide (a = x))
  have hperm_aux : ∀ m : List R,
      m.Perm (m.filter (fun a ↦ decide (a = x)) ++ m.filter (fun a ↦ decide (a ≠ x))) := by
    intro m
    induction m with
    | nil => simp
    | cons a as ih =>
      by_cases hax : a = x
      · simp only [List.filter_cons, hax, decide_true, ↓reduceIte, ne_eq, not_true_eq_false,
          decide_false, Bool.false_eq_true, List.cons_append]
        exact ih.cons x
      · simp only [List.filter_cons, hax, decide_false, Bool.false_eq_true, ↓reduceIte,
          ne_eq, not_false_eq_true, decide_true]
        exact (ih.cons a).trans List.perm_middle.symm
  have hperm : (r :: l).Perm (lx ++ lp) := hperm_aux (r :: l)
  have hlx_ne : lx ≠ [] := by
    intro hlx_nil
    have hnone_x : ∀ a ∈ r :: l, a ≠ x := by
      intro a ha hax
      have hmem : a ∈ lx := List.mem_filter.mpr ⟨ha, decide_eq_true hax⟩
      rw [hlx_nil] at hmem
      simp at hmem
    have hnotP : ∀ a ∈ r :: l, a ∉ P := fun a ha ↦ by
      have haS : a ∈ S := by
        rcases List.mem_cons.mp ha with rfl | hal
        · exact hrS
        · exact hlS a hal
      rcases haS with haP | hax
      · exact haP
      · exact absurd hax (hnone_x a ha)
    have h0_not_P : (0 : R) ∉ P :=
      not_mem_hmulList₁_of_isPrime_of_isCHyperideal hPmin.1 hPC l r (hnotP r (by simp))
        (fun a ha ↦ hnotP a (by simp [ha])) 0 h0mem
    exact h0_not_P P.zero_mem
  rcases hlx : lx with _ | ⟨x₀, xs⟩
  · exact absurd hlx hlx_ne
  · have hx₀ : x₀ = x := by
      have hmem : x₀ ∈ lx := by rw [hlx]; simp
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    have hxs : ∀ a ∈ xs, a = x := fun a ha ↦ by
      have hmem : a ∈ lx := by rw [hlx]; simp [ha]
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    have hperm' : (r :: l).Perm (x₀ :: (xs ++ lp)) := by
      simpa [hlx] using hperm
    have heq0' : hmulList₁ x₀ (xs ++ lp) = ({0} : Set R) :=
      (hmulList₁_cons_perm hperm').symm.trans heq0
    have hlx_pow : hmulList₁ x₀ xs = hmulPowSucc x xs.length := by
      have hrep : xs = List.replicate xs.length x := List.eq_replicate_iff.mpr ⟨rfl, hxs⟩
      rw [hx₀]
      conv_lhs => rw [hrep]
      exact (hmulPowSucc_eq_hmulList₁ x xs.length).symm
    rcases hlp : lp with _ | ⟨s₀, ls⟩
    · by_cases hx0 : x = 0
      · rw [hx0]
        exact ⟨1, h1ne0, HyperringZeroAbsorb.zero_hmul 1⟩
      · rw [hlp, List.append_nil, hlx_pow] at heq0'
        rcases hx_eq : xs.length with _ | m
        · rw [hx_eq, hmulPowSucc_zero] at heq0'
          exact absurd (Set.mem_singleton_iff.mp (heq0' ▸ rfl)) hx0
        · have heq1 : hmulRight (hmulPowSucc x m) x = ({0} : Set R) := by
            simpa [hx_eq, hmulPowSucc_succ] using heq0'
          exact exists_zeroDivisor_of_hmulRight_hmulPowSucc_eq_zero m x hx0 heq1
    · have hnotP_lp : ∀ a ∈ s₀ :: ls, a ∉ P := by
        intro a ha
        have ha_lp : a ∈ lp := by rw [hlp]; exact ha
        have ha_mem := List.mem_filter.mp ha_lp
        have ha_rl : a ∈ r :: l := ha_mem.1
        have hax : a ≠ x := of_decide_eq_true ha_mem.2
        have haS : a ∈ S := by
          rcases List.mem_cons.mp ha_rl with rfl | hal
          · exact hrS
          · exact hlS a hal
        exact haS.resolve_right hax
      obtain ⟨s, hs⟩ := hmulList₁_nonempty s₀ ls
      have hs_notP : s ∉ P :=
        not_mem_hmulList₁_of_isPrime_of_isCHyperideal hPmin.1 hPC ls s₀
          (hnotP_lp s₀ (by simp)) (fun a ha ↦ hnotP_lp a (by simp [ha])) s hs
      have hs0 : s ≠ 0 := fun h ↦ hs_notP (h ▸ P.zero_mem)
      have heq_s : hmulRight (hmulPowSucc x xs.length) s = ({0} : Set R) := by
        have hsub : hmulRight (hmulPowSucc x xs.length) s ⊆ ({0} : Set R) := by
          intro w hw
          rw [← hmulSet_singleton_right] at hw
          have hw' : w ∈ hmulSet (hmulList₁ x₀ xs) (hmulList₁ s₀ ls) := by
            rw [hlx_pow]
            exact hmulSet_mono Set.Subset.rfl (Set.singleton_subset_iff.mpr hs) hw
          rw [hmulSet_hmulList₁, ← hlp, heq0'] at hw'
          exact hw'
        rw [Set.subset_singleton_iff_eq] at hsub
        rw [← hmulSet_singleton_right] at hsub ⊢
        exact hsub.resolve_left (MultiplicativeHyperring.hmulSet_nonempty
          (MultiplicativeHyperring.hmulPowSucc_nonempty x xs.length) ⟨s, rfl⟩).ne_empty
      exact exists_zeroDivisor_of_hmulRight_hmulPowSucc_eq_zero xs.length s hs0 heq_s

/-- In a reduced commutative zero-absorbing multiplicative hyperring with weak identity `1` where
all hyperideals are `C`-hyperideals, `hyperZeroDivisors R` equals the union of all minimal prime
hyperideals of `R`. -/
theorem hyperZeroDivisors_eq_iUnion_isMinimalPrime_of_isReduced [HyperringZeroAbsorb R] [One R]
    [IsHyperringIdentity R] (hbot : (⊥ : Hyperideal R).IsCHyperideal)
    (hC : ∀ J : Hyperideal R, J.IsCHyperideal) (hred : IsReducedHyperring R) {x : R} :
    x ∈ hyperZeroDivisors R ↔ ∃ P : Hyperideal R, P.IsMinimalPrime ∧ x ∈ P := by
  constructor
  · rintro ⟨y, hy0, hxy⟩
    have hrad : (⊥ : Hyperideal R).primeRadical = ⊥ :=
      (isReducedHyperring_iff_primeRadical_bot hbot).mp hred
    have hy_not_rad : y ∉ (⊥ : Hyperideal R).primeRadical := by
      rwa [hrad, mem_bot]
    rw [mem_primeRadical_iff] at hy_not_rad
    push Not at hy_not_rad
    rcases hy_not_rad with ⟨P₀, hP₀, _, hyP₀⟩
    obtain ⟨P, hPmin, hPP₀⟩ := exists_minimalPrimeOver_le hP₀ bot_le
    have hyP : y ∉ P := fun h ↦ hyP₀ (hPP₀ h)
    refine ⟨P, hPmin, ?_⟩
    have hsub : HyperMul.hmul x y ⊆ (P : Set R) := by
      rw [hxy, Set.singleton_subset_iff]
      exact P.zero_mem
    exact (hPmin.1.mem_or_mem hsub).resolve_right hyP
  · rintro ⟨P, hPmin, hxP⟩
    exact IsMinimalPrime.subset_hyperZeroDivisors hbot hPmin (hC P) hxP

end MinimalPrimesAndZeroDivisors

section EssentialAndRegularity
variable {R : Type*}

/-- A hyperideal `I` is essential if `I ≠ ⊥` and `I ⊓ J ≠ ⊥` for every nonzero hyperideal `J`. -/
@[expose] def IsEssential [AddCommGroup R] [HyperMul R] (I : Hyperideal R) : Prop :=
  I ≠ ⊥ ∧ ∀ J : Hyperideal R, J ≠ ⊥ → I ⊓ J ≠ ⊥

/-- Definitional unfolding of `Hyperideal.IsEssential`. -/
lemma isEssential_def [AddCommGroup R] [HyperMul R] (I : Hyperideal R) :
    I.IsEssential = (I ≠ ⊥ ∧ ∀ J : Hyperideal R, J ≠ ⊥ → I ⊓ J ≠ ⊥) := rfl

/-- Characterization of `Hyperideal.IsEssential`. -/
@[grind =] lemma isEssential_iff [AddCommGroup R] [HyperMul R] {I : Hyperideal R} :
    I.IsEssential ↔ I ≠ ⊥ ∧ ∀ J : Hyperideal R, J ≠ ⊥ → I ⊓ J ≠ ⊥ := Iff.rfl

/-- Under `HyperringZeroAbsorb R` and `⊥.IsCHyperideal`, if `⊥` is a primary hyperideal then
`r(⊥) = Z(R)`. -/
theorem primeRadical_bot_eq_hyperZeroDivisors_of_isPrimary [AddCommGroup R]
    [CommMultiplicativeHyperring R]
    [HyperringZeroAbsorb R] (hbot : (⊥ : Hyperideal R).IsCHyperideal)
    (hprim : (⊥ : Hyperideal R).IsPrimaryHyperideal) :
    ((⊥ : Hyperideal R).primeRadical : Set R) = hyperZeroDivisors R := by
  ext x
  simp only [SetLike.mem_coe, mem_primeRadical_iff_of_isCHyperideal hbot, mem_hyperZeroDivisors_iff,
    isHyperZeroDivisor_def]
  constructor
  · rintro ⟨n, hn⟩
    by_cases hx0 : x = 0
    · obtain ⟨y, hy⟩ := isProper_iff_exists_not_mem.mp hprim.1
      refine ⟨y, fun hy0 ↦ hy (hy0 ▸ (⊥ : Hyperideal R).zero_mem), ?_⟩
      rw [hx0, HyperringZeroAbsorb.zero_hmul]
    · rcases n with _ | m
      · have hxbot : x ∈ (⊥ : Hyperideal R) := hn (by simp)
        exact absurd (mem_bot.mp hxbot) hx0
      · have hpow0 : hmulRight (hmulPowSucc x m) x = ({0} : Set R) := by
          rw [← hmulPowSucc_succ]
          have hsub : hmulPowSucc x (m + 1) ⊆ ({0} : Set R) := by rwa [← coe_bot]
          exact (Set.subset_singleton_iff_eq.mp hsub).resolve_left
            (MultiplicativeHyperring.hmulPowSucc_nonempty x (m + 1)).ne_empty
        exact exists_zeroDivisor_of_hmulRight_hmulPowSucc_eq_zero m x hx0 hpow0
  · rintro ⟨y, hy0, hxy⟩
    have hyx : HyperMul.hmul y x ⊆ ((⊥ : Hyperideal R) : Set R) := by
      rw [CommMultiplicativeHyperring.hmul_comm, hxy, coe_bot]
    have hy_not_bot : y ∉ (⊥ : Hyperideal R) := by
      rw [mem_bot]; exact hy0
    have hxrad : x ∈ (⊥ : Hyperideal R).primeRadical :=
      (hprim.2 y x hyx).resolve_left hy_not_bot
    exact (mem_primeRadical_iff_of_isCHyperideal hbot).mp hxrad

end EssentialAndRegularity

end Hyperideal

section GlobalRegularity
variable {R : Type*}

private lemma mem_hmulSet_hmulPowSucc_self [AddCommGroup R] [MultiplicativeHyperring R] {r x : R}
    (hr : r ∈ hmulRight (HyperMul.hmul r r) x) :
    ∀ n : ℕ, r ∈ hmulSet (hmulPowSucc r (n + 1)) (hmulPowSucc x n)
  | 0 => by
    simpa [hmulPowSucc_one, hmulPowSucc_zero, hmulSet_singleton_right] using hr
  | n + 1 => by
    have ih := mem_hmulSet_hmulPowSucc_self hr n
    have hsub : hmulSet (hmulPowSucc r (n + 1)) (hmulPowSucc x n) ⊆
        hmulSet (hmulPowSucc r (n + 2)) (hmulPowSucc x (n + 1)) := by
      calc hmulSet (hmulPowSucc r (n + 1)) (hmulPowSucc x n)
          = hmulSet (hmulSet (hmulPowSucc r n) {r}) (hmulPowSucc x n) := by
            rw [hmulPowSucc_succ, hmulSet_singleton_right]
        _ ⊆ hmulSet (hmulSet (hmulPowSucc r n) (hmulSet (HyperMul.hmul r r) {x}))
            (hmulPowSucc x n) := by
            refine hmulSet_mono (hmulSet_mono Set.Subset.rfl ?_) Set.Subset.rfl
            rw [Set.singleton_subset_iff, hmulSet_singleton_right]
            exact hr
        _ = hmulSet (hmulSet (hmulSet (hmulPowSucc r n) (HyperMul.hmul r r)) {x})
            (hmulPowSucc x n) := by
            rw [← MultiplicativeHyperring.hmulSet_assoc (hmulPowSucc r n)]
        _ = hmulSet (hmulSet (hmulPowSucc r n) (HyperMul.hmul r r))
            (hmulSet {x} (hmulPowSucc x n)) := by
            rw [MultiplicativeHyperring.hmulSet_assoc]
        _ = hmulSet (hmulPowSucc r (n + 2)) (hmulPowSucc x (n + 1)) := by
            rw [← hmulPowSucc_one r, MultiplicativeHyperring.hmulPowSucc_add,
              ← hmulPowSucc_zero x, MultiplicativeHyperring.hmulPowSucc_add, zero_add]
    exact hsub ih

/-- In a zero-absorbing multiplicative hyperring, any regular element whose `(n + 1)`-th
hyperpower equals `{0}` is `0`. -/
theorem eq_zero_of_isHyperRegular_of_hmulPowSucc_eq_zero [AddCommGroup R] [MultiplicativeHyperring
    R]
    [HyperringZeroAbsorb R] {r : R} (hr : IsHyperRegular r) {n : ℕ}
    (hn : hmulPowSucc r n = ({0} : Set R)) : r = 0 := by
  rcases n with _ | m
  · rw [hmulPowSucc_zero, Set.singleton_eq_singleton_iff] at hn
    exact hn
  · rcases hr with ⟨x, hx⟩
    have hmem := mem_hmulSet_hmulPowSucc_self hx m
    rw [hn] at hmem
    rcases mem_hmulSet_iff.mp hmem with ⟨u, hu, _, _, hru⟩
    rw [Set.mem_singleton_iff.mp hu, HyperringZeroAbsorb.zero_hmul, Set.mem_singleton_iff] at hru
    exact hru

/-- Every zero-absorbing regular multiplicative hyperring is reduced. -/
theorem isReducedHyperring_of_forall_isHyperRegular [AddCommGroup R] [MultiplicativeHyperring R]
    [HyperringZeroAbsorb R] (hreg : ∀ r : R, IsHyperRegular r) : IsReducedHyperring R :=
  fun _ _ hn ↦ eq_zero_of_isHyperRegular_of_hmulPowSucc_eq_zero (hreg _) hn

/-- Every element of an invertible zero-absorbing multiplicative hyperring with weak identity `1`
is von Neumann regular. -/
theorem forall_isHyperRegular_of_isInvertibleHyperring [AddCommGroup R] [MultiplicativeHyperring R]
    [HyperringZeroAbsorb R] [One R] [IsHyperringIdentity R]
    (hinv : IsInvertibleHyperring R) : ∀ r : R, IsHyperRegular r := by
  intro r
  by_cases hr0 : r = 0
  · rw [hr0]; exact isHyperRegular_zero
  · obtain ⟨x, hrx, _⟩ := hinv r hr0
    refine ⟨x, ?_⟩
    rw [hmulRight_def, MultiplicativeHyperring.hmul_assoc, ← hmulLeft_def, mem_hmulLeft_iff]
    exact ⟨1, hrx, IsHyperringIdentity.mem_hmul_one r⟩

/-- Every regular commutative integral hyperdomain with scalar identity `1` is an invertible
hyperring. -/
theorem isInvertibleHyperring_of_regular_domain [AddCommGroup R] [CommMultiplicativeHyperring R]
    [One R]
    [IsScalarHyperringIdentity R] (hreg : ∀ r : R, IsHyperRegular r)
    (hdom : IsIntegralHyperdomain R) : IsInvertibleHyperring R := by
  intro r hr0
  rcases hreg r with ⟨x, hx⟩
  rw [hmulRight_def, MultiplicativeHyperring.hmul_assoc, ← hmulLeft_def, mem_hmulLeft_iff] at hx
  rcases hx with ⟨y, hy, hry⟩
  have hsub : HyperMul.hmul r y ⊆ HyperMul.hmul r (y - 1) + HyperMul.hmul r 1 := by
    have h := MultiplicativeHyperring.hmul_add_subset' r (y - 1) 1
    simpa [sub_add_cancel] using h
  rcases hsub hry with ⟨u, hu, v, hv, huv⟩
  rw [IsScalarHyperringIdentity.hmul_one, Set.mem_singleton_iff] at hv
  have hu0 : u = 0 := add_eq_right.mp (hv ▸ huv)
  have hy1 : y = 1 := by
    have h0 : (0 : R) ∈ HyperMul.hmul r (y - 1) := hu0 ▸ hu
    rcases hdom r (y - 1) h0 with rfl | hy0
    · exact absurd rfl hr0
    · exact sub_eq_zero.mp hy0
  have h1rx : (1 : R) ∈ HyperMul.hmul r x := hy1 ▸ hy
  exact ⟨x, h1rx, CommMultiplicativeHyperring.hmul_comm r x ▸ h1rx⟩

end GlobalRegularity

namespace DiscreteMulHyper

section IdealCorrespondence
variable {A : Type*} [CommRing A]

variable (A) in
/-- Canonical order isomorphism `Ideal A ≃o Hyperideal (DiscreteMulHyper A)` for any commutative
ring `A`. -/
@[expose] def idealOrderIso : Ideal A ≃o Hyperideal (DiscreteMulHyper A) where
  toFun I :=
    { carrier := {x : DiscreteMulHyper A | x.val ∈ I}
      zero_mem' := I.zero_mem
      add_mem' := fun ha hb ↦ I.add_mem ha hb
      neg_mem' := fun ha ↦ I.neg_mem ha
      hmul_mem_left' := fun {r _} hx z hzr ↦ by
        rw [hmul_mk, Set.mem_singleton_iff, DiscreteMulHyper.ext_iff] at hzr
        rw [Set.mem_ofPred_eq, hzr]
        exact I.mul_mem_left r.val hx
      hmul_mem_right' := fun {r _} hx z hzr ↦ by
        rw [hmul_mk, Set.mem_singleton_iff, DiscreteMulHyper.ext_iff] at hzr
        rw [Set.mem_ofPred_eq, hzr]
        exact I.mul_mem_right r.val hx }
  invFun I :=
    { carrier := {x : A | (⟨x⟩ : DiscreteMulHyper A) ∈ I}
      zero_mem' := I.zero_mem
      add_mem' := fun ha hb ↦ I.add_mem ha hb
      smul_mem' := fun r {_} hx ↦
        I.hmul_subset_left ⟨r⟩ hx (Set.mem_singleton (⟨r * _⟩ : DiscreteMulHyper A)) }
  left_inv I := Ideal.ext fun _ ↦ Iff.rfl
  right_inv I := SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' {I J} :=
    ⟨fun h x hx ↦ h (show (⟨x⟩ : DiscreteMulHyper A) ∈ {x : DiscreteMulHyper A | x.val ∈ I} from
      hx), fun h _ hx ↦ h hx⟩

/-- Membership characterization for `DiscreteMulHyper.idealOrderIso`. -/
@[simp, grind =] lemma mem_idealOrderIso_iff {I : Ideal A} {x : DiscreteMulHyper A} :
    x ∈ idealOrderIso A I ↔ x.val ∈ I := Iff.rfl

/-- Membership characterization for `(DiscreteMulHyper.idealOrderIso A).symm`. -/
@[simp, grind =] lemma mem_idealOrderIso_symm_iff {I : Hyperideal (DiscreteMulHyper A)} {x : A} :
    x ∈ (idealOrderIso A).symm I ↔ (⟨x⟩ : DiscreteMulHyper A) ∈ I := Iff.rfl

/-- Properness transfers across `DiscreteMulHyper.idealOrderIso`. -/
theorem isProper_idealOrderIso_iff {I : Ideal A} : (idealOrderIso A I).IsProper ↔ I ≠ ⊤ := by
  rw [Hyperideal.isProper_def, ne_eq, ne_eq, ← map_top (idealOrderIso A),
    (idealOrderIso A).injective.eq_iff]

/-- Primality transfers across `DiscreteMulHyper.idealOrderIso`. -/
theorem isPrimeHyperideal_idealOrderIso_iff {P : Ideal A} :
    (idealOrderIso A P).IsPrimeHyperideal ↔ P.IsPrime := by
  rw [Hyperideal.isPrimeHyperideal_iff, isProper_idealOrderIso_iff, Ideal.isPrime_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h x y hsub ↦ ?_⟩
  · have hsub : HyperMul.hmul (⟨x⟩ : DiscreteMulHyper A) ⟨y⟩ ⊆ (idealOrderIso A P : Set _) := by
      rintro z hz
      rw [hmul_mk, Set.mem_singleton_iff] at hz
      simpa [hz] using hxy
    simpa only [mem_idealOrderIso_iff] using h ⟨x⟩ ⟨y⟩ hsub
  · rcases x with ⟨x⟩; rcases y with ⟨y⟩
    have hxy : x * y ∈ P :=
      mem_idealOrderIso_iff.mp (hsub (Set.mem_singleton (⟨x * y⟩ : DiscreteMulHyper A)))
    simpa only [mem_idealOrderIso_iff] using h hxy

/-- Prime radicals correspond to `Ideal.radical` under `DiscreteMulHyper.idealOrderIso`. -/
theorem primeRadical_idealOrderIso (I : Ideal A) :
    (idealOrderIso A I).primeRadical = idealOrderIso A I.radical := by
  apply SetLike.ext
  rintro ⟨x⟩
  rw [Hyperideal.mem_primeRadical_iff_of_isCHyperideal (Hyperideal.isCHyperideal_discrete _),
    mem_idealOrderIso_iff, Ideal.mem_radical_iff]
  dsimp only [val]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    have hpow :
        (⟨x ^ (n + 1)⟩ : DiscreteMulHyper A) ∈ hmulPowSucc (⟨x⟩ : DiscreteMulHyper A) n := by
      rw [hmulPowSucc_mk]; rfl
    exact hn hpow
  · rintro ⟨n, hn⟩
    rcases n with _ | m
    · rw [pow_zero] at hn
      have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hn isUnit_one
      refine ⟨0, fun z _ ↦ ?_⟩
      simp [htop]
    · refine ⟨m, fun z hz ↦ ?_⟩
      rw [hmulPowSucc_mk, Set.mem_singleton_iff] at hz
      simpa [hz] using hn

/-- Primary hyperideals correspond to `Ideal.IsPrimary` under `DiscreteMulHyper.idealOrderIso`. -/
theorem isPrimaryHyperideal_idealOrderIso_iff {Q : Ideal A} :
    (idealOrderIso A Q).IsPrimaryHyperideal ↔ Q.IsPrimary := by
  rw [Hyperideal.isPrimaryHyperideal_def, isProper_idealOrderIso_iff, Ideal.isPrimary_iff,
    primeRadical_idealOrderIso]
  refine and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h x y hsub ↦ ?_⟩
  · have hsub : HyperMul.hmul (⟨x⟩ : DiscreteMulHyper A) ⟨y⟩ ⊆ (idealOrderIso A Q : Set _) := by
      rintro z hz
      rw [hmul_mk, Set.mem_singleton_iff] at hz
      simpa [hz] using hxy
    simpa only [mem_idealOrderIso_iff] using h ⟨x⟩ ⟨y⟩ hsub
  · rcases x with ⟨x⟩; rcases y with ⟨y⟩
    have hxy : x * y ∈ Q :=
      mem_idealOrderIso_iff.mp (hsub (Set.mem_singleton (⟨x * y⟩ : DiscreteMulHyper A)))
    simpa only [mem_idealOrderIso_iff] using h hxy

/-- Minimal prime hyperideals over `I` correspond to `I.minimalPrimes`. -/
theorem isMinimalPrimeOver_idealOrderIso_iff {P I : Ideal A} :
    (idealOrderIso A P).IsMinimalPrimeOver (idealOrderIso A I) ↔ P ∈ I.minimalPrimes := by
  constructor
  · rintro ⟨hP, hIP, hmin⟩
    refine ⟨⟨isPrimeHyperideal_idealOrderIso_iff.mp hP, (idealOrderIso A).le_iff_le.mp hIP⟩,
      fun Q hQ hle ↦ ?_⟩
    have hQeq := hmin (idealOrderIso A Q) (isPrimeHyperideal_idealOrderIso_iff.mpr hQ.1)
      ((idealOrderIso A).le_iff_le.mpr hQ.2) ((idealOrderIso A).le_iff_le.mpr hle)
    exact ((idealOrderIso A).injective hQeq).ge
  · rintro ⟨⟨hP, hIP⟩, hmin⟩
    refine ⟨isPrimeHyperideal_idealOrderIso_iff.mpr hP, (idealOrderIso A).le_iff_le.mpr hIP,
      fun Q hQ hIQ hQP ↦ ?_⟩
    let Q₀ : Ideal A := (idealOrderIso A).symm Q
    have hQ₀_prime : Q₀.IsPrime := by
      rw [← isPrimeHyperideal_idealOrderIso_iff]
      simpa only [Q₀, OrderIso.apply_symm_apply] using hQ
    have hQ₀_le : I ≤ Q₀ := by
      rw [← (idealOrderIso A).le_iff_le]
      simpa only [Q₀, OrderIso.apply_symm_apply] using hIQ
    have hQ₀P : Q₀ ≤ P := by
      rw [← (idealOrderIso A).le_iff_le]
      simpa only [Q₀, OrderIso.apply_symm_apply] using hQP
    have hPQ₀ : P ≤ Q₀ := hmin ⟨hQ₀_prime, hQ₀_le⟩ hQ₀P
    exact le_antisymm hQP (by
      rw [← (idealOrderIso A).le_iff_le] at hPQ₀
      simpa only [Q₀, OrderIso.apply_symm_apply] using hPQ₀)

/-- Minimal prime hyperideals of `DiscreteMulHyper A` correspond to `minimalPrimes A`. -/
theorem isMinimalPrime_idealOrderIso_iff {P : Ideal A} :
    (idealOrderIso A P).IsMinimalPrime ↔ P ∈ minimalPrimes A := by
  have h := isMinimalPrimeOver_idealOrderIso_iff (P := P) (I := ⊥)
  rwa [map_bot] at h

/-- Reducedness of `DiscreteMulHyper A` coincides with `IsReduced A`. -/
theorem isReducedHyperring_discrete_iff :
    IsReducedHyperring (DiscreteMulHyper A) ↔ IsReduced A := by
  rw [isReducedHyperring_iff, isReduced_iff]
  constructor
  · rintro h x ⟨n, hxn⟩
    rcases n with _ | m
    · rw [pow_zero] at hxn
      have hx0 : (0 : A) = 1 := hxn.symm
      calc
        x = x * 1 := (mul_one x).symm
        _ = x * 0 := by rw [← hx0]
        _ = 0 := mul_zero x
    · have hmk := h ⟨x⟩ m (by
        ext z
        simp only [hmulPowSucc_mk, Set.mem_singleton_iff, DiscreteMulHyper.ext_iff, val_zero]
        exact ⟨fun hz ↦ hz ▸ hxn, fun hz ↦ hz ▸ hxn.symm⟩)
      exact congrArg DiscreteMulHyper.val hmk
  · intro h ⟨x⟩ n hn
    have hxn : x ^ (n + 1) = 0 := by
      have hxmem : (⟨x ^ (n + 1)⟩ : DiscreteMulHyper A) ∈ ({0} : Set (DiscreteMulHyper A)) := by
        rw [← hn, hmulPowSucc_mk]; rfl
      exact congrArg DiscreteMulHyper.val (Set.mem_singleton_iff.mp hxmem)
    exact DiscreteMulHyper.ext (h x ⟨n + 1, hxn⟩)

/-- `DiscreteMulHyper A` is an integral hyperdomain iff `A` has no zero divisors. -/
theorem isIntegralHyperdomain_discrete_iff :
    IsIntegralHyperdomain (DiscreteMulHyper A) ↔ NoZeroDivisors A := by
  rw [isIntegralHyperdomain_iff]
  constructor
  · intro h
    refine { eq_zero_or_eq_zero_of_mul_eq_zero := fun {x y} hxy ↦ ?_ }
    have h0 : (0 : DiscreteMulHyper A) ∈ HyperMul.hmul (⟨x⟩ : DiscreteMulHyper A) ⟨y⟩ := by
      rw [hmul_mk, Set.mem_singleton_iff]
      exact DiscreteMulHyper.ext hxy.symm
    rcases h ⟨x⟩ ⟨y⟩ h0 with hx | hy
    · exact Or.inl (congrArg DiscreteMulHyper.val hx)
    · exact Or.inr (congrArg DiscreteMulHyper.val hy)
  · intro h ⟨x⟩ ⟨y⟩ h0
    rw [hmul_mk, Set.mem_singleton_iff, DiscreteMulHyper.ext_iff, val_zero] at h0
    rcases eq_zero_or_eq_zero_of_mul_eq_zero h0.symm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Non-zerodivisors in `DiscreteMulHyper A` coincide with `nonZeroDivisors A`. -/
theorem mem_hyperNonZeroDivisors_discrete_iff {x : A} :
    (⟨x⟩ : DiscreteMulHyper A) ∈ hyperNonZeroDivisors (DiscreteMulHyper A) ↔
      x ∈ nonZeroDivisors A := by
  rw [mem_hyperNonZeroDivisors_iff, isHyperNonZeroDivisor_def, mem_nonZeroDivisors_iff]
  constructor
  · intro h
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have hymem : (⟨y⟩ : DiscreteMulHyper A) ∈ hyperAnnSet (⟨x⟩ : DiscreteMulHyper A) := by
        rw [mem_hyperAnnSet_iff, hmul_mk, hy]
        rfl
      rw [h, Set.mem_singleton_iff] at hymem
      exact congrArg DiscreteMulHyper.val hymem
    · have hymem : (⟨y⟩ : DiscreteMulHyper A) ∈ hyperAnnSet (⟨x⟩ : DiscreteMulHyper A) := by
        rw [mem_hyperAnnSet_iff, hmul_mk, mul_comm, hy]
        rfl
      rw [h, Set.mem_singleton_iff] at hymem
      exact congrArg DiscreteMulHyper.val hymem
  · rintro ⟨hx, _⟩
    ext ⟨y⟩
    simp only [mem_hyperAnnSet_iff, hmul_mk, Set.singleton_eq_singleton_iff,
      DiscreteMulHyper.ext_iff, Set.mem_singleton_iff]
    exact ⟨fun hy ↦ hx y hy, fun hy ↦ by simp [hy]⟩

/-- Zero divisors in `DiscreteMulHyper A` coincide with elements outside `nonZeroDivisors A`. -/
theorem mem_hyperZeroDivisors_discrete_iff {x : A} :
    (⟨x⟩ : DiscreteMulHyper A) ∈ hyperZeroDivisors (DiscreteMulHyper A) ↔
      x ∉ nonZeroDivisors A := by
  rw [mem_hyperZeroDivisors_iff, ← not_not (a := IsHyperZeroDivisor _), not_iff_not,
    ← isHyperNonZeroDivisor_iff_not_zeroDivisor]
  exact mem_hyperNonZeroDivisors_discrete_iff

/-- Von Neumann regularity in `DiscreteMulHyper A` coincides with ordinary von Neumann regularity
`∃ y, x = x * x * y`. -/
theorem isHyperRegular_discrete_iff {x : A} :
    IsHyperRegular (⟨x⟩ : DiscreteMulHyper A) ↔ ∃ y : A, x = x * x * y := by
  rw [isHyperRegular_iff]
  constructor
  · rintro ⟨⟨y⟩, hy⟩
    rw [mem_hmulRight_iff] at hy
    rcases hy with ⟨⟨a⟩, ha, hxy⟩
    rw [hmul_mk, Set.mem_singleton_iff, DiscreteMulHyper.ext_iff] at ha hxy
    dsimp only at ha hxy
    exact ⟨y, hxy.trans (congrArg (· * y) ha)⟩
  · rintro ⟨y, hy⟩
    refine ⟨⟨y⟩, mem_hmulRight_iff.mpr ⟨⟨x * x⟩, rfl, ?_⟩⟩
    rw [hmul_mk, Set.mem_singleton_iff, DiscreteMulHyper.ext_iff]
    exact hy

/-- Essential hyperideals in `DiscreteMulHyper A` correspond to essential ideals of `A`. -/
theorem isEssential_idealOrderIso_iff {I : Ideal A} :
    (idealOrderIso A I).IsEssential ↔ I ≠ ⊥ ∧ ∀ J : Ideal A, J ≠ ⊥ → I ⊓ J ≠ ⊥ := by
  rw [Hyperideal.isEssential_iff]
  constructor
  · rintro ⟨hI, hinf⟩
    refine ⟨fun hbot ↦ hI (by rw [hbot, map_bot]), fun J hJ hinfJ ↦ ?_⟩
    apply hinf (idealOrderIso A J)
      (fun hbot ↦ hJ ((idealOrderIso A).injective (by simpa using hbot)))
    rw [← map_inf, hinfJ, map_bot]
  · rintro ⟨hI, hinf⟩
    refine ⟨fun hbot ↦ hI ((idealOrderIso A).injective (by simpa using hbot)), fun J hJ hinfJ ↦ ?_⟩
    apply hinf ((idealOrderIso A).symm J)
      (fun hbot ↦ hJ ((idealOrderIso A).symm.injective (by simpa using hbot)))
    apply (idealOrderIso A).injective
    rw [map_inf, OrderIso.apply_symm_apply, hinfJ, map_bot]

/-- Annihilator membership in `DiscreteMulHyper A`. -/
@[grind =] lemma mem_ann_discrete_iff {x y : A} :
    (⟨y⟩ : DiscreteMulHyper A) ∈ Hyperideal.ann (⟨x⟩ : DiscreteMulHyper A) ↔ x * y = 0 := by
  rw [Hyperideal.mem_ann_iff, hmul_mk, Set.singleton_eq_singleton_iff,
    DiscreteMulHyper.ext_iff, val_zero]

end IdealCorrespondence
end DiscreteMulHyper

end PaperLib.Hyperring

end

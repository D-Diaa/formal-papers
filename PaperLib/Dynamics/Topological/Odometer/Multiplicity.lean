module

public import PaperLib.Dynamics.Topological.Odometer.Downarowicz
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Topology.Instances.ENat

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Multiplicity Functions, Finitary Odometers, and Buescu--Stewart Conjugacy Classification

This module develops the arithmetic multiplicity invariant of $S$-adic odometers, finitary base
sequences and their infinite-prime products, and an unconditional first-principles proof of the
Buescu--Stewart classification theorem: two $S$-adic odometers $(\mathbb{Z}(s), +1)$ and
$(\mathbb{Z}(s'), +1)$ are topologically conjugate if and only if their multiplicity functions
agree at every prime $p$.

## Main definitions

- `PaperLib.Dynamics.Odometer.multiplicityFn`: the prime multiplicity function in
  $\mathbb{N}_\infty$.
- `PaperLib.Dynamics.Odometer.primeDivisorsOfSeq`, `PaperLib.Dynamics.Odometer.IsFinitary`,
  `PaperLib.Dynamics.Odometer.infinitePrimeDivisorsOfSeq`,
  `PaperLib.Dynamics.Odometer.infinitePrimeDivisorsProd`: prime divisors, finitary odometers, and
  infinite-prime products.
- `PaperLib.Dynamics.InvLimOdometer.transfer`,
  `PaperLib.Dynamics.InvLimOdometer.transferContinuousAddEquiv`: cofinal inverse-limit transfers.

## Main results

- `PaperLib.Dynamics.Odometer.padicValNat_partialProd`,
  `PaperLib.Dynamics.Odometer.multiplicityFn_eq_iSup_padicValNat_partialProd`,
  `PaperLib.Dynamics.Odometer.dvd_partialProd_iff_le_multiplicityFn`,
  `PaperLib.Dynamics.Odometer.forall_multiplicityFn_eq_iff_forall_dvd_partialProd`:
  $\mathbb{N}_\infty$ multiplicity and partial-product divisibility characterizations.
- `PaperLib.Dynamics.Odometer.isFinitary_constBaseSeq`,
  `PaperLib.Dynamics.Odometer.isFinitary_consBaseSeq`,
  `PaperLib.Dynamics.Odometer.nonempty_infinitePrimeDivisorsOfSeq`,
  `PaperLib.Dynamics.Odometer.two_le_infinitePrimeDivisorsProd`,
  `PaperLib.Dynamics.Odometer.squarefree_infinitePrimeDivisorsProd`: finitary base sequences and
  infinite-prime products.
- `PaperLib.Dynamics.Odometer.multiplicityFn_constBaseSeq`,
  `PaperLib.Dynamics.Odometer.multiplicityFn_consBaseSeq`: multiplicity formulas for constant and
  prefixed base sequences.
- `PaperLib.Dynamics.InvLimOdometer.exists_coord_zero_imp_eq_of_continuous_discrete`,
  `PaperLib.Dynamics.InvLimOdometer.isTopologicallyConjugate_addOne_iff_forall_dvd_partialProd`,
  `PaperLib.Dynamics.Odometer.isTopologicallyConjugate_addOne_iff_multiplicityFn_eq`:
  Buescu--Stewart conjugacy classification.
- `PaperLib.Dynamics.Odometer.multiplicityFn_comp_equiv`,
  `PaperLib.Dynamics.Odometer.isTopologicallyConjugate_addOne_comp_equiv`,
  `PaperLib.Dynamics.Odometer.exists_even_first_of_exists_even`: permutation invariance and
  even-first reduction.

## References

- Jorge Buescu and Ian Stewart, *Liapunov stability and adding machines*, Ergodic Theory Dynam.
  Systems **15** (1995), 271–290, DOI `10.1017/S0143385700008373`.
- Tomasz Downarowicz, *Survey of odometers and Toeplitz flows*, Algebraic and Topological Dynamics,
  Contemp. Math. **385**, Amer. Math. Soc. (2005), 7–37, DOI `10.1090/conm/385/07188`.
- Paul R. Halmos and John von Neumann, *Operator methods in classical mechanics, II*, Ann. of Math.
  **43** (1942), 332–350, DOI `10.2307/1968872`.
-/

public section

open Set Function
open _root_.Dynamics
open scoped Topology BigOperators

namespace PaperLib.Dynamics

namespace Odometer

section MultiplicityFn

/-- The multiplicity function $\mathfrak{m}_s(p) = \sum_{i=0}^\infty v_p(s_i) \in \mathbb{N}_\infty$
recording the total number of times `p` divides terms of the base sequence `s`. -/
@[expose]
noncomputable def multiplicityFn (s : ℕ → ℕ) (p : ℕ) : ℕ∞ :=
  ∑' i : ℕ, (padicValNat p (s i) : ℕ∞)

/-- Definitional unfolding of `Odometer.multiplicityFn`. -/
theorem multiplicityFn_def (s : ℕ → ℕ) (p : ℕ) :
    multiplicityFn s p = ∑' i : ℕ, (padicValNat p (s i) : ℕ∞) := rfl

/-- Supremum over finite subsets formula for `Odometer.multiplicityFn`, showing that the `ℕ∞`
series never collapses to `0` on divergent sums. -/
theorem multiplicityFn_eq_iSup_finset (s : ℕ → ℕ) (p : ℕ) :
    multiplicityFn s p = ⨆ F : Finset ℕ, ∑ i ∈ F, (padicValNat p (s i) : ℕ∞) := by
  rw [multiplicityFn_def]
  exact tsum_eq_iSup_sum

/-- Supremum over initial prefixes formula for `Odometer.multiplicityFn`. -/
theorem multiplicityFn_eq_iSup_range (s : ℕ → ℕ) (p : ℕ) :
    multiplicityFn s p = ⨆ k : ℕ, ((∑ i ∈ Finset.range k, padicValNat p (s i) : ℕ) : ℕ∞) := by
  rw [multiplicityFn_def,
    tsum_eq_iSup_sum' Finset.range (fun F ↦ ⟨F.sup id + 1, fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩)]
  refine iSup_congr fun k ↦ ?_
  rw [Nat.cast_sum]

/-- For a prime `p` and strictly positive base sequence `s`, the `p`-adic valuation of
`partialProd s k` equals the sum of `padicValNat p (s i)` for `i < k`. -/
theorem padicValNat_partialProd {s : ℕ → ℕ} (hs : ∀ i, 0 < s i) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    padicValNat p (partialProd s k) = ∑ i ∈ Finset.range k, padicValNat p (s i) := by
  have hne : ∀ i ∈ Finset.range k, s i ≠ 0 := fun i _ ↦ (hs i).ne'
  have hprod : (partialProd s k).factorization p = ∑ i ∈ Finset.range k, (s i).factorization p := by
    rw [partialProd_def, Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hpad : ∀ n : ℕ, padicValNat p n = n.factorization p := fun n ↦ by
    rw [Nat.padicValNat_def, Nat.factorization_def n hp]
  simpa only [hpad] using hprod

/-- For a prime `p` and strictly positive base sequence `s`, `multiplicityFn s p` is the supremum of
the `p`-adic valuations of the partial products `partialProd s k`. -/
theorem multiplicityFn_eq_iSup_padicValNat_partialProd {s : ℕ → ℕ} (hs : ∀ i, 0 < s i) {p : ℕ}
    (hp : p.Prime) :
    multiplicityFn s p = ⨆ k : ℕ, (padicValNat p (partialProd s k) : ℕ∞) := by
  rw [multiplicityFn_eq_iSup_range]
  exact iSup_congr fun k ↦ congrArg (Nat.cast : ℕ → ℕ∞) (padicValNat_partialProd hs hp k).symm

/-- For a prime `p` and strictly positive base sequence `s`, `n ≤ multiplicityFn s p` holds if and
only if `p ^ n` divides some partial product `partialProd s k`. -/
theorem natCast_le_multiplicityFn_iff_dvd_partialProd {s : ℕ → ℕ} (hs : ∀ i, 0 < s i) {p : ℕ}
    (hp : p.Prime) (n : ℕ) :
    (n : ℕ∞) ≤ multiplicityFn s p ↔ ∃ k : ℕ, p ^ n ∣ partialProd s k := by
  rw [multiplicityFn_eq_iSup_padicValNat_partialProd hs hp]
  constructor
  · intro hle
    by_cases htop : (⨆ k : ℕ, (padicValNat p (partialProd s k) : ℕ∞)) = ⊤
    · obtain ⟨k, hk⟩ := iSup_eq_top.mp htop (n : ℕ∞) (ENat.natCast_lt_top n)
      refine ⟨k, ?_⟩
      rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one (partialProd_ne_zero hs k),
        ← Nat.padicValNat_def]
      exact le_of_lt (Nat.cast_lt.mp hk)
    · obtain ⟨k, hk⟩ := ENat.exists_eq_iSup_of_lt_top (lt_top_iff_ne_top.mpr htop)
      refine ⟨k, ?_⟩
      rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one (partialProd_ne_zero hs k),
        ← Nat.padicValNat_def]
      exact Nat.cast_le.mp (hk ▸ hle)
  · rintro ⟨k, hk⟩
    have hle : n ≤ padicValNat p (partialProd s k) := by
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (partialProd_ne_zero hs k)).mp hk
    exact (Nat.cast_le.mpr hle).trans (le_iSup (fun j ↦ (padicValNat p (partialProd s j) : ℕ∞)) k)

/-- A positive integer `d` divides some partial product `partialProd s k` of an odometer base
sequence `s` if and only if `padicValNat p d ≤ multiplicityFn s p` for every prime `p`. -/
theorem dvd_partialProd_iff_le_multiplicityFn {s : ℕ → ℕ} (hs : IsBaseSeq s) {d : ℕ} (hd : 0 < d) :
    (∃ k : ℕ, d ∣ partialProd s k) ↔
      ∀ p : ℕ, p.Prime → (padicValNat p d : ℕ∞) ≤ multiplicityFn s p := by
  constructor
  · rintro ⟨k, hk⟩ p hp
    have hpow : p ^ padicValNat p d ∣ partialProd s k := by
      refine dvd_trans ?_ hk
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd p d
    exact (natCast_le_multiplicityFn_iff_dvd_partialProd hs.pos hp _).mpr ⟨k, hpow⟩
  · intro hle
    have hchoice : ∀ p ∈ d.primeFactors, ∃ k : ℕ, p ^ padicValNat p d ∣ partialProd s k := by
      intro p hp
      exact (natCast_le_multiplicityFn_iff_dvd_partialProd hs.pos
        (Nat.prime_of_mem_primeFactors hp) _).mp (hle p (Nat.prime_of_mem_primeFactors hp))
    classical
    choose f hf using fun p : d.primeFactors ↦ hchoice p.1 p.2
    let K : ℕ := d.primeFactors.attach.sup f
    refine ⟨K, ?_⟩
    rw [← Nat.factorization_le_iff_dvd hd.ne' (partialProd_ne_zero hs.pos K)]
    intro p
    by_cases hp : p ∈ d.primeFactors
    · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hfk : f ⟨p, hp⟩ ≤ K := Finset.le_sup (Finset.mem_attach _ ⟨p, hp⟩)
      have hdvd : p ^ padicValNat p d ∣ partialProd s K :=
        (hf ⟨p, hp⟩).trans (partialProd_dvd_of_le s hfk)
      have hle_val : padicValNat p d ≤ padicValNat p (partialProd s K) := by
        rw [Nat.padicValNat_def (n := partialProd s K)]
        exact (Nat.pow_dvd_iff_le_multiplicity hp_prime.ne_one
          (partialProd_ne_zero hs.pos K)).mp hdvd
      rwa [Nat.padicValNat_def, Nat.padicValNat_def, ← Nat.factorization_def d hp_prime,
        ← Nat.factorization_def (partialProd s K) hp_prime] at hle_val
    · have hz : d.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
        rwa [Nat.support_factorization])
      rw [hz]
      exact Nat.zero_le _

/-- Two odometer base sequences have equal multiplicity functions at all primes if and only if their
partial products are mutually cofinal under divisibility. -/
theorem forall_multiplicityFn_eq_iff_forall_dvd_partialProd {s s' : ℕ → ℕ} (hs : IsBaseSeq s)
    (hs' : IsBaseSeq s') :
    (∀ p : ℕ, p.Prime → multiplicityFn s p = multiplicityFn s' p) ↔
      (∀ k : ℕ, ∃ m : ℕ, partialProd s k ∣ partialProd s' m) ∧
      (∀ k : ℕ, ∃ m : ℕ, partialProd s' k ∣ partialProd s m) := by
  have hone_dir : ∀ {a b : ℕ → ℕ}, IsBaseSeq a → IsBaseSeq b →
      ((∀ p : ℕ, p.Prime → multiplicityFn a p ≤ multiplicityFn b p) ↔
        ∀ k : ℕ, ∃ m : ℕ, partialProd a k ∣ partialProd b m) := by
    intro a b ha hb
    constructor
    · intro hle k
      refine (dvd_partialProd_iff_le_multiplicityFn hb (partialProd_pos ha.pos k)).mpr fun p hp ↦ ?_
      have hpa : (padicValNat p (partialProd a k) : ℕ∞) ≤ multiplicityFn a p :=
        (natCast_le_multiplicityFn_iff_dvd_partialProd ha.pos hp _).mpr ⟨k, by
          rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p _⟩
      exact hpa.trans (hle p hp)
    · intro hcof p hp
      rw [multiplicityFn_eq_iSup_padicValNat_partialProd ha.pos hp]
      refine iSup_le fun k ↦ ?_
      obtain ⟨m, hm⟩ := hcof k
      exact (dvd_partialProd_iff_le_multiplicityFn hb (partialProd_pos ha.pos k)).mp ⟨m, hm⟩ p hp
  constructor
  · intro heq
    exact ⟨(hone_dir hs hs').mp fun p hp ↦ (heq p hp).le,
      (hone_dir hs' hs).mp fun p hp ↦ (heq p hp).ge⟩
  · rintro ⟨h1, h2⟩ p hp
    exact le_antisymm ((hone_dir hs hs').mpr h1 p hp) ((hone_dir hs' hs).mpr h2 p hp)

end MultiplicityFn

section PrimeDivisorsAndFinitary

/-- The set of primes dividing at least one term of the base sequence `s`. -/
@[expose]
def primeDivisorsOfSeq (s : ℕ → ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ i : ℕ, p ∣ s i}

/-- Definitional unfolding of `Odometer.primeDivisorsOfSeq`. -/
theorem primeDivisorsOfSeq_def (s : ℕ → ℕ) :
    primeDivisorsOfSeq s = {p : ℕ | p.Prime ∧ ∃ i : ℕ, p ∣ s i} := rfl

theorem mem_primeDivisorsOfSeq_iff {s : ℕ → ℕ} {p : ℕ} :
    p ∈ primeDivisorsOfSeq s ↔ p.Prime ∧ ∃ i : ℕ, p ∣ s i := Iff.rfl

/-- A prime belongs to `primeDivisorsOfSeq s` if and only if it divides some partial product
`partialProd s k`. -/
theorem mem_primeDivisorsOfSeq_iff_dvd_partialProd {s : ℕ → ℕ} {p : ℕ} :
    p ∈ primeDivisorsOfSeq s ↔ p.Prime ∧ ∃ k : ℕ, p ∣ partialProd s k := by
  rw [mem_primeDivisorsOfSeq_iff]
  refine and_congr_right fun hp ↦ ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    exact ⟨i + 1, hi.trans (dvd_partialProd_of_lt s (Nat.lt_succ_self i))⟩
  · rintro ⟨k, hk⟩
    rw [partialProd_def] at hk
    obtain ⟨i, _, hi⟩ := hp.prime.exists_mem_finset_dvd hk
    exact ⟨i, hi⟩

/-- For a strictly positive base sequence `s`, a prime `p` belongs to `primeDivisorsOfSeq s` if and
only if `multiplicityFn s p ≠ 0`. -/
theorem mem_primeDivisorsOfSeq_iff_multiplicityFn_ne_zero {s : ℕ → ℕ} (hs : ∀ i, 0 < s i)
    {p : ℕ} :
    p ∈ primeDivisorsOfSeq s ↔ p.Prime ∧ multiplicityFn s p ≠ 0 := by
  rw [mem_primeDivisorsOfSeq_iff_dvd_partialProd]
  refine and_congr_right fun hp ↦ ?_
  have h1 := natCast_le_multiplicityFn_iff_dvd_partialProd hs hp 1
  simp only [Nat.cast_one, pow_one] at h1
  rw [← h1]
  cases multiplicityFn s p with
  | top => simp
  | coe n =>
    simp only [Nat.one_le_cast, ne_eq, Nat.cast_eq_zero]
    omega

/-- A base sequence `s` (and its odometer) is *finitary* if the set of primes dividing its entries
is finite. -/
@[expose]
def IsFinitary (s : ℕ → ℕ) : Prop :=
  (primeDivisorsOfSeq s).Finite

/-- Definitional unfolding of `Odometer.IsFinitary`. -/
theorem isFinitary_def (s : ℕ → ℕ) : IsFinitary s = (primeDivisorsOfSeq s).Finite := rfl

@[simp, grind =]
theorem isFinitary_iff {s : ℕ → ℕ} : IsFinitary s ↔ (primeDivisorsOfSeq s).Finite := Iff.rfl

/-- Every constant base sequence `constBaseSeq n` with `0 < n` is finitary. -/
theorem isFinitary_constBaseSeq {n : ℕ} (hn : 0 < n) : IsFinitary (constBaseSeq n) := by
  rw [isFinitary_iff]
  refine (n.primeFactors.finite_toSet).subset fun p hp ↦ ?_
  rcases mem_primeDivisorsOfSeq_iff.mp hp with ⟨hprime, _, hdvd⟩
  rw [constBaseSeq_apply] at hdvd
  exact Finset.mem_coe.mpr (Nat.mem_primeFactors.mpr ⟨hprime, hdvd, hn.ne'⟩)

/-- Every cons base sequence `consBaseSeq m n` with `0 < m` and `0 < n` is finitary. -/
theorem isFinitary_consBaseSeq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsFinitary (consBaseSeq m n) := by
  rw [isFinitary_iff]
  refine ((m.primeFactors ∪ n.primeFactors).finite_toSet).subset fun p hp ↦ ?_
  rcases mem_primeDivisorsOfSeq_iff.mp hp with ⟨hprime, i, hdvd⟩
  cases i with
  | zero =>
    rw [consBaseSeq_zero] at hdvd
    exact Finset.mem_coe.mpr (Finset.mem_union_left _
      (Nat.mem_primeFactors.mpr ⟨hprime, hdvd, hm.ne'⟩))
  | succ _ =>
    rw [consBaseSeq_succ] at hdvd
    exact Finset.mem_coe.mpr (Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hprime, hdvd, hn.ne'⟩))

/-- Positive witness for `Odometer.IsFinitary` given by the dyadic odometer `constBaseSeq 2`. -/
theorem exists_isFinitary : ∃ s : ℕ → ℕ, IsBaseSeq s ∧ IsFinitary s :=
  ⟨constBaseSeq 2, isBaseSeq_constBaseSeq_iff.mpr le_rfl, isFinitary_constBaseSeq Nat.two_pos⟩

/-- The odometer base sequence `k ↦ k + 2` is not finitary, as every prime divides some entry. -/
theorem not_isFinitary_add_two : ¬ IsFinitary (fun k : ℕ ↦ k + 2) := by
  rw [isFinitary_iff]
  intro hfin
  have hsub : {p : ℕ | p.Prime} ⊆ primeDivisorsOfSeq (fun k : ℕ ↦ k + 2) := by
    intro p hp
    refine mem_primeDivisorsOfSeq_iff.mpr ⟨hp, p - 2, ?_⟩
    have hge := hp.two_le
    rw [show p - 2 + 2 = p by omega]
  exact Nat.infinite_setOfPred_prime (hfin.subset hsub)

/-- Negative witness for `Odometer.IsFinitary` given by the base sequence `k ↦ k + 2`. -/
theorem exists_not_isFinitary : ∃ s : ℕ → ℕ, IsBaseSeq s ∧ ¬ IsFinitary s :=
  ⟨fun k ↦ k + 2, isBaseSeq_iff.mpr fun k ↦ by omega, not_isFinitary_add_two⟩

/-- The set of primes that divide infinitely many entries of the base sequence `s`. -/
@[expose]
def infinitePrimeDivisorsOfSeq (s : ℕ → ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ {i : ℕ | p ∣ s i}.Infinite}

/-- Definitional unfolding of `Odometer.infinitePrimeDivisorsOfSeq`. -/
theorem infinitePrimeDivisorsOfSeq_def (s : ℕ → ℕ) :
    infinitePrimeDivisorsOfSeq s = {p : ℕ | p.Prime ∧ {i : ℕ | p ∣ s i}.Infinite} := rfl

@[simp, grind =]
theorem mem_infinitePrimeDivisorsOfSeq_iff {s : ℕ → ℕ} {p : ℕ} :
    p ∈ infinitePrimeDivisorsOfSeq s ↔ p.Prime ∧ {i : ℕ | p ∣ s i}.Infinite := Iff.rfl

/-- Every prime dividing infinitely many entries of `s` divides at least one entry of `s`. -/
theorem infinitePrimeDivisorsOfSeq_subset_primeDivisorsOfSeq (s : ℕ → ℕ) :
    infinitePrimeDivisorsOfSeq s ⊆ primeDivisorsOfSeq s := by
  intro p hp
  rcases mem_infinitePrimeDivisorsOfSeq_iff.mp hp with ⟨hprime, hinf⟩
  obtain ⟨i, hi⟩ := hinf.nonempty
  exact mem_primeDivisorsOfSeq_iff.mpr ⟨hprime, i, hi⟩

/-- For a finitary base sequence `s`, the set `infinitePrimeDivisorsOfSeq s` is finite. -/
theorem IsFinitary.finite_infinitePrimeDivisorsOfSeq {s : ℕ → ℕ} (hf : IsFinitary s) :
    (infinitePrimeDivisorsOfSeq s).Finite :=
  hf.subset (infinitePrimeDivisorsOfSeq_subset_primeDivisorsOfSeq s)

/-- Every finitary odometer base sequence has at least one prime dividing infinitely many terms. -/
theorem nonempty_infinitePrimeDivisorsOfSeq {s : ℕ → ℕ} (hs : IsBaseSeq s) (hf : IsFinitary s) :
    (infinitePrimeDivisorsOfSeq s).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hfin_each : ∀ p ∈ primeDivisorsOfSeq s, {i : ℕ | p ∣ s i}.Finite := by
    intro p hp
    by_contra hinf
    have hmem : p ∈ infinitePrimeDivisorsOfSeq s :=
      mem_infinitePrimeDivisorsOfSeq_iff.mpr ⟨(mem_primeDivisorsOfSeq_iff.mp hp).1, hinf⟩
    rw [hempty] at hmem
    exact hmem
  have hunion : (⋃ p ∈ primeDivisorsOfSeq s, {i : ℕ | p ∣ s i}).Finite :=
    hf.biUnion hfin_each
  have huniv : (Set.univ : Set ℕ) ⊆ ⋃ p ∈ primeDivisorsOfSeq s, {i : ℕ | p ∣ s i} := by
    intro i _
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by have := hs i; omega : s i ≠ 1)
    exact Set.mem_biUnion (mem_primeDivisorsOfSeq_iff.mpr ⟨hp, i, hpdvd⟩) hpdvd
  exact Set.infinite_univ (hunion.subset huniv)

/-- For a strictly positive base sequence `s`, a prime `p` belongs to `infinitePrimeDivisorsOfSeq s`
if and only if `multiplicityFn s p = ⊤`. -/
theorem mem_infinitePrimeDivisorsOfSeq_iff_multiplicityFn_eq_top {s : ℕ → ℕ} (hs : ∀ i, 0 < s i)
    {p : ℕ} :
    p ∈ infinitePrimeDivisorsOfSeq s ↔ p.Prime ∧ multiplicityFn s p = ⊤ := by
  rw [mem_infinitePrimeDivisorsOfSeq_iff]
  refine and_congr_right fun hp ↦ ?_
  have hpos_iff : ∀ i : ℕ, p ∣ s i ↔ 1 ≤ padicValNat p (s i) := fun i ↦ by
    have h1 := Nat.pow_dvd_iff_le_multiplicity (k := 1) hp.ne_one (hs i).ne'
    simpa only [pow_one, ← Nat.padicValNat_def] using h1
  constructor
  · intro hinf
    rw [multiplicityFn_eq_iSup_finset, iSup_eq_top]
    intro b hb
    lift b to ℕ using hb.ne_top
    obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq (b + 1)
    refine ⟨F, ?_⟩
    have hle : ((b + 1 : ℕ) : ℕ∞) ≤ ∑ i ∈ F, (padicValNat p (s i) : ℕ∞) := by
      rw [← Nat.cast_sum, Nat.cast_le, ← hFcard]
      calc
        F.card = ∑ _i ∈ F, 1 := by simp
        _ ≤ ∑ i ∈ F, padicValNat p (s i) :=
            Finset.sum_le_sum fun i hi ↦ (hpos_iff i).mp (hFsub hi)
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self b)) hle
  · intro htop
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let F : Finset ℕ := hfin.toFinset
    have hle_top : multiplicityFn s p ≤ ((∑ i ∈ F, padicValNat p (s i) : ℕ) : ℕ∞) := by
      rw [multiplicityFn_eq_iSup_finset]
      refine iSup_le fun G ↦ ?_
      rw [← Nat.cast_sum, Nat.cast_le]
      have hzero : ∀ i ∈ G, i ∉ F → padicValNat p (s i) = 0 := by
        intro i _ hiF
        have hndvd : ¬ p ∣ s i := by
          simpa [F] using hiF
        rw [Nat.padicValNat_def]
        exact multiplicity_eq_zero_of_not_dvd hndvd
      calc
        ∑ i ∈ G, padicValNat p (s i)
          = ∑ i ∈ G ∩ F, padicValNat p (s i) := by
            rw [← Finset.sum_subset Finset.inter_subset_left]
            intro i hiG hiGF
            exact hzero i hiG (fun hiF ↦ hiGF (Finset.mem_inter.mpr ⟨hiG, hiF⟩))
        _ ≤ ∑ i ∈ F, padicValNat p (s i) :=
            Finset.sum_le_sum_of_subset Finset.inter_subset_right
    rw [htop] at hle_top
    exact (ENat.natCast_lt_top _).not_ge hle_top

/-- The product of the primes that divide infinitely many entries of `s` (returning `1` if the set
is infinite). -/
@[expose]
noncomputable def infinitePrimeDivisorsProd (s : ℕ → ℕ) : ℕ :=
  ∏ᶠ p ∈ infinitePrimeDivisorsOfSeq s, p

/-- Definitional unfolding of `Odometer.infinitePrimeDivisorsProd`. -/
theorem infinitePrimeDivisorsProd_def (s : ℕ → ℕ) :
    infinitePrimeDivisorsProd s = ∏ᶠ p ∈ infinitePrimeDivisorsOfSeq s, p := rfl

/-- When `infinitePrimeDivisorsOfSeq s` is finite, `infinitePrimeDivisorsProd s` equals the finite
product over `hf.toFinset`. -/
theorem infinitePrimeDivisorsProd_eq_prod {s : ℕ → ℕ}
    (hf : (infinitePrimeDivisorsOfSeq s).Finite) :
    infinitePrimeDivisorsProd s = ∏ p ∈ hf.toFinset, p := by
  rw [infinitePrimeDivisorsProd_def]
  exact finprod_mem_eq_finite_toFinset_prod _ hf

/-- For a finitary base sequence `s`, a prime `p` divides `infinitePrimeDivisorsProd s` if and only
if `p ∈ infinitePrimeDivisorsOfSeq s`. -/
theorem prime_dvd_infinitePrimeDivisorsProd_iff {s : ℕ → ℕ} (hf : IsFinitary s) {p : ℕ}
    (hp : p.Prime) :
    p ∣ infinitePrimeDivisorsProd s ↔ p ∈ infinitePrimeDivisorsOfSeq s := by
  have hfin := hf.finite_infinitePrimeDivisorsOfSeq
  rw [infinitePrimeDivisorsProd_eq_prod hfin]
  constructor
  · intro hdvd
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
    have hq_mem : q ∈ infinitePrimeDivisorsOfSeq s := hfin.mem_toFinset.mp hq
    have hq_prime : q.Prime := (mem_infinitePrimeDivisorsOfSeq_iff.mp hq_mem).1
    obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
    exact hq_mem
  · intro hp_mem
    exact Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.mpr hp_mem)

private lemma infinitePrimeDivisorsProd_eq_one_of_infinite {s : ℕ → ℕ}
    (hinf : (infinitePrimeDivisorsOfSeq s).Infinite) :
    infinitePrimeDivisorsProd s = 1 := by
  have hmul : (infinitePrimeDivisorsOfSeq s ∩ Function.mulSupport (fun p : ℕ ↦ p)).Infinite := by
    have hsub : infinitePrimeDivisorsOfSeq s ⊆ Function.mulSupport (fun p : ℕ ↦ p) := by
      intro p hp
      exact (mem_infinitePrimeDivisorsOfSeq_iff.mp hp).1.ne_one
    rwa [Set.inter_eq_left.mpr hsub]
  rw [infinitePrimeDivisorsProd_def]
  exact finprod_mem_eq_one_of_infinite (f := fun p : ℕ ↦ p) hmul

/-- `infinitePrimeDivisorsProd s` is strictly positive for every sequence `s`. -/
theorem pos_infinitePrimeDivisorsProd (s : ℕ → ℕ) : 0 < infinitePrimeDivisorsProd s := by
  by_cases hfin : (infinitePrimeDivisorsOfSeq s).Finite
  · rw [infinitePrimeDivisorsProd_eq_prod hfin]
    exact Finset.prod_pos fun p hp ↦ (mem_infinitePrimeDivisorsOfSeq_iff.mp
      (hfin.mem_toFinset.mp hp)).1.pos
  · rw [infinitePrimeDivisorsProd_eq_one_of_infinite hfin]
    exact Nat.one_pos

/-- For every finitary odometer base sequence `s`, `2 ≤ infinitePrimeDivisorsProd s`. -/
theorem two_le_infinitePrimeDivisorsProd {s : ℕ → ℕ} (hs : IsBaseSeq s) (hf : IsFinitary s) :
    2 ≤ infinitePrimeDivisorsProd s := by
  obtain ⟨p, hp⟩ := nonempty_infinitePrimeDivisorsOfSeq hs hf
  have hprime : p.Prime := (mem_infinitePrimeDivisorsOfSeq_iff.mp hp).1
  have hdvd : p ∣ infinitePrimeDivisorsProd s :=
    (prime_dvd_infinitePrimeDivisorsProd_iff hf hprime).mpr hp
  exact hprime.two_le.trans (Nat.le_of_dvd (pos_infinitePrimeDivisorsProd s) hdvd)

/-- `infinitePrimeDivisorsProd s` is squarefree for every sequence `s`. -/
theorem squarefree_infinitePrimeDivisorsProd (s : ℕ → ℕ) :
    Squarefree (infinitePrimeDivisorsProd s) := by
  by_cases hfin : (infinitePrimeDivisorsOfSeq s).Finite
  · rw [infinitePrimeDivisorsProd_eq_prod hfin]
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
    · intro p hp q hq hpq
      have hp' := (mem_infinitePrimeDivisorsOfSeq_iff.mp (hfin.mem_toFinset.mp hp)).1
      have hq' := (mem_infinitePrimeDivisorsOfSeq_iff.mp (hfin.mem_toFinset.mp hq)).1
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp' hq').mpr hpq
      intro d hdp hdq
      have h1 : d ∣ 1 := by
        have hg : d ∣ p.gcd q := Nat.dvd_gcd hdp hdq
        rwa [hcop.gcd_eq_one] at hg
      exact isUnit_iff_eq_one.mpr (Nat.eq_one_of_dvd_one h1)
    · intro p hp
      exact (mem_infinitePrimeDivisorsOfSeq_iff.mp (hfin.mem_toFinset.mp hp)).1.squarefree
  · rw [infinitePrimeDivisorsProd_eq_one_of_infinite hfin]
    exact squarefree_one

end PrimeDivisorsAndFinitary

section CanonicalMultiplicityFormulas

/-- Multiplicity function of a constant base sequence `constBaseSeq n` (`0 < n`): at any prime `p`,
it is `⊤` if `p ∣ n` and `0` otherwise. -/
theorem multiplicityFn_constBaseSeq {n : ℕ} (hn : 0 < n) {p : ℕ} (hp : p.Prime) :
    multiplicityFn (constBaseSeq n) p = if p ∣ n then ⊤ else 0 := by
  by_cases hdvd : p ∣ n
  · rw [ite_eq_left hdvd]
    have hmem : p ∈ infinitePrimeDivisorsOfSeq (constBaseSeq n) := by
      refine mem_infinitePrimeDivisorsOfSeq_iff.mpr ⟨hp, ?_⟩
      simpa [constBaseSeq_apply, hdvd] using Set.infinite_univ
    exact (mem_infinitePrimeDivisorsOfSeq_iff_multiplicityFn_eq_top
      (fun _ ↦ by simpa using hn)).mp hmem |>.2
  · rw [ite_eq_right hdvd, multiplicityFn_def, tsum_eq_zero_iff]
    intro i
    rw [constBaseSeq_apply, Nat.cast_eq_zero, Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hdvd

/-- Multiplicity function of `consBaseSeq m n` (`0 < m`, `0 < n`): at any prime `p`, it is `⊤` if
`p ∣ n` and `padicValNat p m` otherwise. -/
theorem multiplicityFn_consBaseSeq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {p : ℕ} (hp : p.Prime) :
    multiplicityFn (consBaseSeq m n) p = if p ∣ n then ⊤ else (padicValNat p m : ℕ∞) := by
  have hpos : ∀ i, 0 < consBaseSeq m n i := fun i ↦ by cases i <;> simp [hm, hn]
  by_cases hdvd : p ∣ n
  · rw [ite_eq_left hdvd]
    have hmem : p ∈ infinitePrimeDivisorsOfSeq (consBaseSeq m n) := by
      refine mem_infinitePrimeDivisorsOfSeq_iff.mpr ⟨hp, ?_⟩
      refine Set.infinite_of_injective_forall_mem Nat.succ_injective fun k ↦ ?_
      simpa using hdvd
    exact (mem_infinitePrimeDivisorsOfSeq_iff_multiplicityFn_eq_top hpos).mp hmem |>.2
  · rw [ite_eq_right hdvd, multiplicityFn_def,
      tsum_eq_single 0 (fun i hi ↦ ?_)]
    · rw [consBaseSeq_zero]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [consBaseSeq_succ, Nat.cast_eq_zero, Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd hdvd

/-- Stripping all factors of a prime `p` from `m ≥ 1` preserves the multiplicity function of
`consBaseSeq m p` at every prime `q`. -/
theorem multiplicityFn_consBaseSeq_div_pow_padicValNat {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    {q : ℕ} (hq : q.Prime) :
    multiplicityFn (consBaseSeq (m / p ^ padicValNat p m) p) q =
      multiplicityFn (consBaseSeq m p) q := by
  have hmpos : 0 < m := hm
  have hpow_dvd : p ^ padicValNat p m ∣ m := by
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd p m
  have hdiv_pos : 0 < m / p ^ padicValNat p m :=
    Nat.div_pos (Nat.le_of_dvd hmpos hpow_dvd) (pow_pos hp.pos _)
  rw [multiplicityFn_consBaseSeq hdiv_pos hp.pos hq, multiplicityFn_consBaseSeq hmpos hp.pos hq]
  by_cases hqp : q ∣ p
  · rw [ite_eq_left hqp, ite_eq_left hqp]
  · rw [ite_eq_right hqp, ite_eq_right hqp]
    have hne : q ≠ p := fun heq ↦ hqp (heq ▸ dvd_rfl)
    set r := m / p ^ padicValNat p m
    set a := p ^ padicValNat p m
    have hmul : r * a = m := Nat.div_mul_cancel hpow_dvd
    have hfac : m.factorization q = r.factorization q + a.factorization q := by
      rw [← hmul, Nat.factorization_mul hdiv_pos.ne' (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply]
    have hpow_zero : a.factorization q = 0 := by
      rw [hp.factorization_pow, Finsupp.single_eq_of_ne hne]
    rw [hpow_zero, _root_.add_zero] at hfac
    have hpad : ∀ x : ℕ, padicValNat q x = x.factorization q := fun x ↦ by
      rw [Nat.padicValNat_def, Nat.factorization_def x hq]
    rw [hpad, hpad, hfac]

end CanonicalMultiplicityFormulas

end Odometer

section BuescuStewart

namespace InvLimOdometer

private lemma castHom_eq_of_dvd {s : ℕ → ℕ} (y : InvLimOdometer s) {d k : ℕ}
    (hd : d ∣ Odometer.partialProd s k) {k' : ℕ} (hd' : d ∣ Odometer.partialProd s k') :
    ZMod.castHom hd (ZMod d) ((y : ∀ j, ZMod (Odometer.partialProd s j)) k) =
      ZMod.castHom hd' (ZMod d) ((y : ∀ j, ZMod (Odometer.partialProd s j)) k') := by
  let M := max k k'
  have h1 : k ≤ M := le_max_left k k'
  have h2 : k' ≤ M := le_max_right k k'
  have hM1 := (mem_invLimOdometerSubgroup_iff.mp y.2).castHom_of_le h1
  have hM2 := (mem_invLimOdometerSubgroup_iff.mp y.2).castHom_of_le h2
  have hc1 := congrArg (fun f ↦ f ((y : ∀ j, ZMod (Odometer.partialProd s j)) M))
    (ZMod.castHom_comp hd (Odometer.partialProd_dvd_of_le s h1))
  have hc2 := congrArg (fun f ↦ f ((y : ∀ j, ZMod (Odometer.partialProd s j)) M))
    (ZMod.castHom_comp hd' (Odometer.partialProd_dvd_of_le s h2))
  simp only [RingHom.comp_apply, hM1, hM2] at hc1 hc2
  exact hc1.trans hc2.symm

/-- Inverse-limit transfer homomorphism `InvLimOdometer s' → InvLimOdometer s` induced by cofinality
`∀ k, ∃ m, partialProd s k ∣ partialProd s' m`. -/
@[expose]
noncomputable def transfer {s s' : ℕ → ℕ}
    (h : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s k ∣ Odometer.partialProd s' m)
    (y : InvLimOdometer s') : InvLimOdometer s :=
  ⟨fun k ↦
      ZMod.castHom (h k).choose_spec (ZMod (Odometer.partialProd s k))
        ((y : ∀ j, ZMod (Odometer.partialProd s' j)) (h k).choose),
    by
      rw [mem_invLimOdometerSubgroup_iff, isInvLimCompatible_iff]
      intro k
      have hcomp := congrArg
        (fun f ↦ f ((y : ∀ j, ZMod (Odometer.partialProd s' j)) (h (k + 1)).choose))
        (ZMod.castHom_comp (Odometer.partialProd_dvd_succ s k) (h (k + 1)).choose_spec)
      simp only [RingHom.comp_apply] at hcomp
      exact hcomp.trans (castHom_eq_of_dvd y _ _)⟩

/-- Coordinate formula for `InvLimOdometer.transfer`: independent of which witness `m` with
`partialProd s k ∣ partialProd s' m` is chosen. -/
theorem coe_transfer_apply_of_dvd {s s' : ℕ → ℕ}
    (h : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s k ∣ Odometer.partialProd s' m)
    (y : InvLimOdometer s') {k m : ℕ}
    (hm : Odometer.partialProd s k ∣ Odometer.partialProd s' m) :
    (transfer h y : ∀ j, ZMod (Odometer.partialProd s j)) k =
      ZMod.castHom hm (ZMod (Odometer.partialProd s k))
        ((y : ∀ j, ZMod (Odometer.partialProd s' j)) m) :=
  castHom_eq_of_dvd y (h k).choose_spec hm

/-- `InvLimOdometer.transfer h` is additive. -/
theorem transfer_add {s s' : ℕ → ℕ}
    (h : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s k ∣ Odometer.partialProd s' m)
    (y₁ y₂ : InvLimOdometer s') :
    transfer h (y₁ + y₂) = transfer h y₁ + transfer h y₂ := by
  ext k
  have hm := (h k).choose_spec
  rw [coe_transfer_apply_of_dvd h (y₁ + y₂) hm, AddSubgroup.coe_add, Pi.add_apply,
    AddSubgroup.coe_add, Pi.add_apply, map_add, coe_transfer_apply_of_dvd h y₁ hm,
    coe_transfer_apply_of_dvd h y₂ hm]

/-- `InvLimOdometer.transfer h` maps `InvLimOdometer.one s'` to `InvLimOdometer.one s`. -/
@[simp]
theorem transfer_one {s s' : ℕ → ℕ}
    (h : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s k ∣ Odometer.partialProd s' m) :
    transfer h (one s') = one s := by
  ext k
  rw [coe_transfer_apply_of_dvd h (one s') (h k).choose_spec, coe_one_apply, map_one,
    coe_one_apply]

/-- `InvLimOdometer.transfer h` is continuous. -/
@[fun_prop]
theorem continuous_transfer {s s' : ℕ → ℕ}
    (h : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s k ∣ Odometer.partialProd s' m) :
    Continuous (transfer h) := by
  refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
  have hcoord : Continuous fun y : InvLimOdometer s' ↦
      (y : ∀ j, ZMod (Odometer.partialProd s' j)) (h k).choose :=
    (continuous_apply (h k).choose).comp continuous_subtype_val
  exact continuous_of_discreteTopology.comp hcoord

/-- Composition identity for `InvLimOdometer.transfer`. -/
theorem transfer_comp {s₁ s₂ s₃ : ℕ → ℕ}
    (h₁₂ : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s₁ k ∣ Odometer.partialProd s₂ m)
    (h₂₃ : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s₂ k ∣ Odometer.partialProd s₃ m)
    (h₁₃ : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s₁ k ∣ Odometer.partialProd s₃ m)
    (y : InvLimOdometer s₃) :
    transfer h₁₂ (transfer h₂₃ y) = transfer h₁₃ y := by
  ext k
  let m₂ := (h₁₂ k).choose
  let m₃ := (h₂₃ m₂).choose
  have hd₁₂ : Odometer.partialProd s₁ k ∣ Odometer.partialProd s₂ m₂ := (h₁₂ k).choose_spec
  have hd₂₃ : Odometer.partialProd s₂ m₂ ∣ Odometer.partialProd s₃ m₃ := (h₂₃ m₂).choose_spec
  rw [coe_transfer_apply_of_dvd h₁₂ _ hd₁₂, coe_transfer_apply_of_dvd h₂₃ _ hd₂₃,
    coe_transfer_apply_of_dvd h₁₃ _ (hd₁₂.trans hd₂₃)]
  have hcomp := congrArg (fun f ↦ f ((y : ∀ j, ZMod (Odometer.partialProd s₃ j)) m₃))
    (ZMod.castHom_comp hd₁₂ hd₂₃)
  exact hcomp

/-- `InvLimOdometer.transfer` from a sequence to itself is the identity map. -/
theorem transfer_self {s : ℕ → ℕ}
    (h : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s k ∣ Odometer.partialProd s m)
    (y : InvLimOdometer s) :
    transfer h y = y := by
  ext k
  rw [coe_transfer_apply_of_dvd h y dvd_rfl, ZMod.castHom_self, RingHom.id_apply]

/-- Continuous additive group isomorphism `InvLimOdometer s ≃ₜ+ InvLimOdometer s'` constructed from
mutual cofinality of partial products under divisibility. -/
@[expose]
noncomputable def transferContinuousAddEquiv {s s' : ℕ → ℕ}
    (h₁ : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s k ∣ Odometer.partialProd s' m)
    (h₂ : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s' k ∣ Odometer.partialProd s m) :
    InvLimOdometer s ≃ₜ+ InvLimOdometer s' where
  toFun := transfer h₂
  invFun := transfer h₁
  left_inv y := by
    rw [transfer_comp h₁ h₂ (fun k ↦ ⟨k, dvd_rfl⟩), transfer_self]
  right_inv y := by
    rw [transfer_comp h₂ h₁ (fun k ↦ ⟨k, dvd_rfl⟩), transfer_self]
  map_add' := transfer_add h₂
  continuous_toFun := continuous_transfer h₂
  continuous_invFun := continuous_transfer h₁

@[simp, grind =]
theorem transferContinuousAddEquiv_apply {s s' : ℕ → ℕ}
    (h₁ : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s k ∣ Odometer.partialProd s' m)
    (h₂ : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s' k ∣ Odometer.partialProd s m)
    (y : InvLimOdometer s) :
    transferContinuousAddEquiv h₁ h₂ y = transfer h₂ y := rfl

@[simp, grind =]
theorem transferContinuousAddEquiv_symm_apply {s s' : ℕ → ℕ}
    (h₁ : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s k ∣ Odometer.partialProd s' m)
    (h₂ : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s' k ∣ Odometer.partialProd s m)
    (y : InvLimOdometer s') :
    (transferContinuousAddEquiv h₁ h₂).symm y = transfer h₁ y := rfl

/-- `transferContinuousAddEquiv` maps `InvLimOdometer.one s` to `InvLimOdometer.one s'`. -/
theorem transferContinuousAddEquiv_one {s s' : ℕ → ℕ}
    (h₁ : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s k ∣ Odometer.partialProd s' m)
    (h₂ : ∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s' k ∣ Odometer.partialProd s m) :
    transferContinuousAddEquiv h₁ h₂ (one s) = one s' :=
  transfer_one h₂

/-- Uniform local constancy of a continuous map from a compact inverse-limit odometer into a
discrete space: there exists a level `M` such that any two points agreeing at coordinate `M` have
the same image. -/
theorem exists_coord_zero_imp_eq_of_continuous_discrete {s : ℕ → ℕ} (hs : ∀ k, 0 < s k)
    {D : Type*} [TopologicalSpace D] [DiscreteTopology D] {f : InvLimOdometer s → D}
    (hf : Continuous f) :
    ∃ M : ℕ, ∀ x y : InvLimOdometer s,
      (x : ∀ j, ZMod (Odometer.partialProd s j)) M =
        (y : ∀ j, ZMod (Odometer.partialProd s j)) M → f x = f y := by
  have : CompactSpace (InvLimOdometer s) := compactSpace_invLimOdometer_of_pos hs
  have hloc : ∀ x : InvLimOdometer s, ∃ N : ℕ, ∀ y : InvLimOdometer s,
      (y : ∀ j, ZMod (Odometer.partialProd s j)) N =
        (x : ∀ j, ZMod (Odometer.partialProd s j)) N → f y = f x := by
    intro x
    have hopen : IsOpen (f ⁻¹' {f x}) := (isOpen_discrete {f x}).preimage hf
    rw [isOpen_induced_iff] at hopen
    obtain ⟨V, hV, hVeq⟩ := hopen
    have hxV : (x : ∀ j, ZMod (Odometer.partialProd s j)) ∈ V := by
      have : x ∈ f ⁻¹' {f x} := rfl
      rwa [← hVeq] at this
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hV _ hxV
    let N : ℕ := I.sup Nat.succ
    refine ⟨N, fun y hy ↦ ?_⟩
    have hyV : (y : ∀ j, ZMod (Odometer.partialProd s j)) ∈ V := by
      refine hIu fun j hj ↦ ?_
      have hjN : j ≤ N := (Finset.le_sup (f := Nat.succ) hj).trans' (Nat.le_succ j)
      have hyj : (y : ∀ i, ZMod (Odometer.partialProd s i)) j =
          (x : ∀ i, ZMod (Odometer.partialProd s i)) j := by
        rw [← (mem_invLimOdometerSubgroup_iff.mp y.2).castHom_of_le hjN,
          ← (mem_invLimOdometerSubgroup_iff.mp x.2).castHom_of_le hjN, hy]
      rw [hyj]
      exact (hu j hj).2
    have hymem : y ∈ f ⁻¹' {f x} := by rwa [← hVeq]
    exact hymem
  classical
  choose N hN using hloc
  let U : InvLimOdometer s → Set (InvLimOdometer s) := fun x ↦
    {y | (y : ∀ j, ZMod (Odometer.partialProd s j)) (N x) =
      (x : ∀ j, ZMod (Odometer.partialProd s j)) (N x)}
  have hUopen : ∀ x, IsOpen (U x) := fun x ↦ by
    have hc : Continuous fun y : InvLimOdometer s ↦
        (y : ∀ j, ZMod (Odometer.partialProd s j)) (N x) :=
      (continuous_apply (N x)).comp continuous_subtype_val
    have hpre : U x = (fun y : InvLimOdometer s ↦
        (y : ∀ j, ZMod (Odometer.partialProd s j)) (N x)) ⁻¹'
        {(x : ∀ j, ZMod (Odometer.partialProd s j)) (N x)} := rfl
    rw [hpre]
    exact (isOpen_discrete _).preimage hc
  have hcover : (Set.univ : Set (InvLimOdometer s)) ⊆ ⋃ x, U x :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, rfl⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hUopen hcover
  let M : ℕ := F.sup N
  refine ⟨M, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
  have hNzM : N z ≤ M := Finset.le_sup hzF
  have hyx_Nz : (y : ∀ j, ZMod (Odometer.partialProd s j)) (N z) =
      (x : ∀ j, ZMod (Odometer.partialProd s j)) (N z) := by
    rw [← (mem_invLimOdometerSubgroup_iff.mp y.2).castHom_of_le hNzM,
      ← (mem_invLimOdometerSubgroup_iff.mp x.2).castHom_of_le hNzM, hxy]
  exact (hN z x hxz).trans (hN z y (hyx_Nz.trans hxz)).symm

/-- Necessary divisibility condition for topological conjugacy of inverse-limit odometers: if
`InvLimOdometer.addOne s` and `InvLimOdometer.addOne s'` are topologically conjugate with `s`
strictly positive, then every partial product of `s'` divides some partial product of `s`. -/
theorem exists_partialProd_dvd_of_isTopologicallyConjugate_invLimAddOne {s s' : ℕ → ℕ}
    (hs : ∀ k, 0 < s k)
    (hconj : IsTopologicallyConjugate (addOne s) (addOne s')) (k : ℕ) :
    ∃ m : ℕ, Odometer.partialProd s' k ∣ Odometer.partialProd s m := by
  rcases isTopologicallyConjugate_iff.mp hconj with ⟨e, he⟩
  let proj : InvLimOdometer s → ZMod (Odometer.partialProd s' k) :=
    fun x ↦ (e x : ∀ j, ZMod (Odometer.partialProd s' j)) k
  have hproj : Continuous proj :=
    ((continuous_apply k).comp continuous_subtype_val).comp e.continuous
  obtain ⟨M, hM⟩ := exists_coord_zero_imp_eq_of_continuous_discrete hs hproj
  refine ⟨M, ?_⟩
  let P : ℕ := Odometer.partialProd s M
  have hcoord :
      (((addOne s)^[P] (0 : InvLimOdometer s) : ∀ j, ZMod (Odometer.partialProd s j)) M) =
        ((0 : InvLimOdometer s) : ∀ j, ZMod (Odometer.partialProd s j)) M := by
    rw [coe_iterate_zero_apply, ZMod.natCast_self]
    rfl
  have hpeq : proj ((addOne s)^[P] 0) = proj 0 := hM _ _ hcoord
  have hiter : e ((addOne s)^[P] 0) = (addOne s')^[P] (e 0) := (he.iterate P).eq 0
  have hadd : (e 0 : ∀ j, ZMod (Odometer.partialProd s' j)) k +
      (P : ZMod (Odometer.partialProd s' k)) =
      (e 0 : ∀ j, ZMod (Odometer.partialProd s' j)) k + 0 := by
    have h1 : ((addOne s')^[P] (e 0) : ∀ j, ZMod (Odometer.partialProd s' j)) k =
        (e 0 : ∀ j, ZMod (Odometer.partialProd s' j)) k := by
      simpa [proj, hiter] using hpeq
    simpa [coe_iterate_apply] using h1
  have hzero : (P : ZMod (Odometer.partialProd s' k)) = 0 := add_left_cancel hadd
  exact (ZMod.natCast_eq_zero_iff P (Odometer.partialProd s' k)).mp hzero

/-- **Buescu--Stewart characterization (inverse-limit form)**: two inverse-limit odometers over
strictly positive base sequences are topologically conjugate if and only if their partial products
are mutually cofinal under divisibility. -/
theorem isTopologicallyConjugate_addOne_iff_forall_dvd_partialProd {s s' : ℕ → ℕ}
    (hs : ∀ k, 0 < s k) (hs' : ∀ k, 0 < s' k) :
    IsTopologicallyConjugate (addOne s) (addOne s') ↔
      (∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s k ∣ Odometer.partialProd s' m) ∧
      (∀ k : ℕ, ∃ m : ℕ, Odometer.partialProd s' k ∣ Odometer.partialProd s m) := by
  constructor
  · intro hconj
    exact ⟨exists_partialProd_dvd_of_isTopologicallyConjugate_invLimAddOne hs' hconj.symm,
      exists_partialProd_dvd_of_isTopologicallyConjugate_invLimAddOne hs hconj⟩
  · rintro ⟨h1, h2⟩
    let e := transferContinuousAddEquiv h1 h2
    have hconj := e.isTopologicalConjugacy_addRight (transferContinuousAddEquiv_one h1 h2)
    refine isTopologicallyConjugate_iff.mpr ⟨e.toHomeomorph, ?_⟩
    rw [Homeomorph.isTopologicalConjugacy_iff] at hconj ⊢
    intro y
    rw [addOne_def, addOne_def]
    exact hconj y

end InvLimOdometer

namespace Odometer

/-- **Buescu--Stewart classification**: two $S$-adic odometers $(\mathbb{Z}(s), +1)$ and
$(\mathbb{Z}(s'), +1)$ are topologically conjugate if and only if their multiplicity functions
coincide at every prime $p$. -/
theorem isTopologicallyConjugate_addOne_iff_multiplicityFn_eq {s s' : ℕ → ℕ} (hs : IsBaseSeq s)
    (hs' : IsBaseSeq s') :
    IsTopologicallyConjugate (addOne s) (addOne s') ↔
      ∀ p : ℕ, p.Prime → multiplicityFn s p = multiplicityFn s' p := by
  have h1 := isTopologicallyConjugate_addOne_invLimAddOne hs
  have h2 := isTopologicallyConjugate_addOne_invLimAddOne hs'
  rw [forall_multiplicityFn_eq_iff_forall_dvd_partialProd hs hs',
    ← InvLimOdometer.isTopologicallyConjugate_addOne_iff_forall_dvd_partialProd hs.pos hs'.pos]
  exact ⟨fun h ↦ h1.symm.trans (h.trans h2), fun h ↦ h1.trans (h.trans h2.symm)⟩

end Odometer

end BuescuStewart

section PermutationAndEvenFirst

namespace Odometer

/-- The multiplicity function is invariant under any permutation `σ : ℕ ≃ ℕ` of the base
sequence. -/
theorem multiplicityFn_comp_equiv (s : ℕ → ℕ) (σ : ℕ ≃ ℕ) (p : ℕ) :
    multiplicityFn (s ∘ σ) p = multiplicityFn s p := by
  rw [multiplicityFn_def, multiplicityFn_def]
  exact tsum_comp_eq_tsum_of_equiv σ (fun i ↦ (padicValNat p (s i) : ℕ∞))

/-- Permuting the indices of an odometer base sequence yields an odometer base sequence. -/
theorem IsBaseSeq.comp_equiv {s : ℕ → ℕ} (hs : IsBaseSeq s) (σ : ℕ ≃ ℕ) :
    IsBaseSeq (s ∘ σ) :=
  fun k ↦ hs (σ k)

/-- Permuting the base sequence produces a topologically conjugate odometer. -/
theorem isTopologicallyConjugate_addOne_comp_equiv {s : ℕ → ℕ} (hs : IsBaseSeq s) (σ : ℕ ≃ ℕ) :
    IsTopologicallyConjugate (addOne (s ∘ σ)) (addOne s) :=
  (isTopologicallyConjugate_addOne_iff_multiplicityFn_eq (hs.comp_equiv σ) hs).mpr
    fun p _ ↦ multiplicityFn_comp_equiv s σ p

/-- If an odometer base sequence `s` has at least one even entry, then `(Odometer s, addOne s)` is
topologically conjugate to an odometer `(Odometer s', addOne s')` with `Even (s' 0)`. -/
theorem exists_even_first_of_exists_even {s : ℕ → ℕ} (hs : IsBaseSeq s)
    (heven : ∃ i : ℕ, Even (s i)) :
    ∃ s' : ℕ → ℕ, IsBaseSeq s' ∧ Even (s' 0) ∧
      IsTopologicallyConjugate (addOne s) (addOne s') := by
  obtain ⟨i, hi⟩ := heven
  let σ : ℕ ≃ ℕ := Equiv.swap 0 i
  refine ⟨s ∘ σ, hs.comp_equiv σ, ?_, (isTopologicallyConjugate_addOne_comp_equiv hs σ).symm⟩
  simpa [σ] using hi

end Odometer

end PermutationAndEvenFirst

section Witnesses

private theorem exists_buescu_stewart_conjugacy_witnesses :
    let s2 := Odometer.constBaseSeq 2
    let s4 := Odometer.constBaseSeq 4
    let s3 := Odometer.constBaseSeq 3
    Nontrivial (Odometer s2) ∧ Nontrivial (Odometer s3) ∧
      IsTopologicallyConjugate (Odometer.addOne s2) (Odometer.addOne s4) ∧
      ¬ IsTopologicallyConjugate (Odometer.addOne s2) (Odometer.addOne s3) := by
  dsimp only
  have hs2 : Odometer.IsBaseSeq (Odometer.constBaseSeq 2) :=
    Odometer.isBaseSeq_constBaseSeq_iff.mpr le_rfl
  have hs4 : Odometer.IsBaseSeq (Odometer.constBaseSeq 4) :=
    Odometer.isBaseSeq_constBaseSeq_iff.mpr (by decide)
  have hs3 : Odometer.IsBaseSeq (Odometer.constBaseSeq 3) :=
    Odometer.isBaseSeq_constBaseSeq_iff.mpr (by decide)
  refine ⟨⟨0, Odometer.one _, (Odometer.one_ne_zero hs2).symm⟩,
    ⟨0, Odometer.one _, (Odometer.one_ne_zero hs3).symm⟩, ?_, ?_⟩
  · rw [Odometer.isTopologicallyConjugate_addOne_iff_multiplicityFn_eq hs2 hs4]
    intro p hp
    rw [Odometer.multiplicityFn_constBaseSeq Nat.two_pos hp,
      Odometer.multiplicityFn_constBaseSeq (by decide : 0 < 4) hp]
    have hiff : p ∣ 2 ↔ p ∣ 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide]
      exact ⟨fun h ↦ h.trans (dvd_pow_self 2 (by decide)), hp.dvd_of_dvd_pow⟩
    by_cases h : p ∣ 2
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h4 ↦ h (hiff.mpr h4))]
  · rw [Odometer.isTopologicallyConjugate_addOne_iff_multiplicityFn_eq hs2 hs3]
    intro heq
    have h2 := heq 2 Nat.prime_two
    rw [Odometer.multiplicityFn_constBaseSeq Nat.two_pos Nat.prime_two,
      Odometer.multiplicityFn_constBaseSeq (by decide : 0 < 3) Nat.prime_two,
      ite_eq_left dvd_rfl, ite_eq_right (by decide : ¬ 2 ∣ 3)] at h2
    exact absurd h2 (by decide)

end Witnesses

end PaperLib.Dynamics

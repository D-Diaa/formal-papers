module

public import PaperLib.RingTheory.StanleyDepth.Basic
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.CoordinateSubspace
import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.Basic
import PaperLib.RingTheory.Depth.Exact
import PaperLib.RingTheory.Depth.Grade
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Size, Bigsize, and Graded Depth of Squarefree Monomial Ideals

Combinatorial minimal-prime covering invariants (`monomialSize` and `monomialBigsize`) of ideals in
multivariate polynomial rings, Mayer–Vietoris graded-depth exactness, and Lyubeznik's lower bound
on graded depth, proved under standard Lean axioms.

## Mathematical background

For a proper nonzero squarefree monomial ideal $I \subseteq S = K[x_i : i \in \sigma]$ over a field
$K$ on a finite variable set $\sigma$ with minimal prime ideals $P_1, \dots, P_s$, Lyubeznik
(*J. Pure Appl. Algebra* **51**, 1988) introduced $\mathrm{size}(I) = v + (|\sigma| - h) - 1$,
where $h$ is the number of variables in $\sum_{j=1}^s P_j$ and $v$ is the minimum number of minimal
primes of $I$ summing to $\sum_{j=1}^s P_j$, proving $\mathrm{depth}_S(I) \ge 1 + \mathrm{size}(I)$.
Replacing $v$ by the least $t \ge 1$ such that every $t$-element subset of minimal primes sums to
$\sum_{j=1}^s P_j$ defines $\mathrm{bigsize}(I) = t + (|\sigma| - h) - 1 \ge \mathrm{size}(I)$.

## Main declarations

- `MvPolynomial.minPrimeVarUnion`, `MvPolynomial.minPrimeCoverNum`,
  `MvPolynomial.minPrimeAllCoverNum`, `MvPolynomial.monomialSize`, `MvPolynomial.monomialBigsize`,
  `MvPolynomial.monomialSize_le_monomialBigsize`: minimal-prime variable support, covering numbers,
  size, and bigsize, with explicit irredundant coordinate-prime formulas.
- `MvPolynomial.mvPolyGradedDepth_quotient_map_rename_subtype`,
  `MvPolynomial.mvPolyGradedDepth_quotient_coordVarIdeal`,
  `MvPolynomial.mvPolyGradedDepth_self_eq_card`,
  `MvPolynomial.mvPolyGradedDepth_ideal_eq_quotient_add_one`,
  `MvPolynomial.mayerVietorisInl`, `MvPolynomial.mayerVietorisSub`,
  `MvPolynomial.exact_mayerVietoris`, `MvPolynomial.iInf_sup_eq_of_isMonomialIdeal`: graded depth
  under variable extension, coordinate primes, ideal-versus-quotient shift, Mayer–Vietoris short
  exact sequence, and distributivity of monomial ideals.
- `MvPolynomial.monomialSize_le_mvPolyGradedDepth_quotient`,
  `MvPolynomial.one_add_monomialSize_le_mvPolyGradedDepth_ideal`,
  `MvPolynomial.mvPolyGradedDepth_quotient_eq_zero_iff`: Lyubeznik's lower bound on graded depth.
-/

public section

namespace MvPolynomial

/-! ### 1. Minimal-prime variable support, covering numbers, size, and bigsize -/

section SizeAndBigsize

/-- Coordinate variable ideal commutes with indexed unions of variable subsets. -/
theorem coordVarIdeal_iUnion (R : Type*) [CommSemiring R] {ι : Sort*} {σ : Type*}
    (A : ι → Set σ) :
    coordVarIdeal R (⋃ i, A i) = ⨆ i, coordVarIdeal R (A i) := by
  simp only [coordVarIdeal_def, Set.image_iUnion, Ideal.span_iUnion]

variable {R : Type*} [CommRing R] {σ : Type*}

/-- Set of variables belonging to at least one minimal prime of `I`. -/
def minPrimeVarUnion (I : Ideal (MvPolynomial σ R)) : Set σ :=
  {i : σ | ∃ P ∈ I.minimalPrimes, (X i : MvPolynomial σ R) ∈ P}

/-- Definitional formula for `MvPolynomial.minPrimeVarUnion`. -/
lemma minPrimeVarUnion_def (I : Ideal (MvPolynomial σ R)) :
    minPrimeVarUnion I = {i : σ | ∃ P ∈ I.minimalPrimes, (X i : MvPolynomial σ R) ∈ P} := by rfl

/-- Membership criterion for `MvPolynomial.minPrimeVarUnion`. -/
@[simp, grind =]
theorem mem_minPrimeVarUnion_iff {I : Ideal (MvPolynomial σ R)} {i : σ} :
    i ∈ minPrimeVarUnion I ↔ ∃ P ∈ I.minimalPrimes, (X i : MvPolynomial σ R) ∈ P := by rfl

/-- Minimum positive cardinality of a finite subset of `I.minimalPrimes` whose supremum equals
`sSup I.minimalPrimes`. -/
noncomputable def minPrimeCoverNum (I : Ideal (MvPolynomial σ R)) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ ∃ Ps : Finset (Ideal (MvPolynomial σ R)),
    (↑Ps : Set (Ideal (MvPolynomial σ R))) ⊆ I.minimalPrimes ∧
    Ps.card = t ∧ ⨆ P ∈ Ps, P = sSup I.minimalPrimes}

/-- Definitional formula for `MvPolynomial.minPrimeCoverNum`. -/
lemma minPrimeCoverNum_def (I : Ideal (MvPolynomial σ R)) :
    minPrimeCoverNum I =
      sInf {t : ℕ | 1 ≤ t ∧ ∃ Ps : Finset (Ideal (MvPolynomial σ R)),
        (↑Ps : Set (Ideal (MvPolynomial σ R))) ⊆ I.minimalPrimes ∧
        Ps.card = t ∧ ⨆ P ∈ Ps, P = sSup I.minimalPrimes} := by rfl

/-- Minimum positive integer `e` such that every `e`-element subset of `I.minimalPrimes` has
supremum equal to `sSup I.minimalPrimes`. -/
noncomputable def minPrimeAllCoverNum (I : Ideal (MvPolynomial σ R)) : ℕ :=
  sInf {e : ℕ | 1 ≤ e ∧ ∀ Ps : Finset (Ideal (MvPolynomial σ R)),
    (↑Ps : Set (Ideal (MvPolynomial σ R))) ⊆ I.minimalPrimes →
    Ps.card = e → ⨆ P ∈ Ps, P = sSup I.minimalPrimes}

/-- Definitional formula for `MvPolynomial.minPrimeAllCoverNum`. -/
lemma minPrimeAllCoverNum_def (I : Ideal (MvPolynomial σ R)) :
    minPrimeAllCoverNum I =
      sInf {e : ℕ | 1 ≤ e ∧ ∀ Ps : Finset (Ideal (MvPolynomial σ R)),
        (↑Ps : Set (Ideal (MvPolynomial σ R))) ⊆ I.minimalPrimes →
        Ps.card = e → ⨆ P ∈ Ps, P = sSup I.minimalPrimes} := by rfl

/-- Lyubeznik's size invariant `v + |(minPrimeVarUnion I)ᶜ| - 1` of an ideal `I`. -/
noncomputable def monomialSize (I : Ideal (MvPolynomial σ R)) : ℕ :=
  minPrimeCoverNum I + Nat.card ↥(minPrimeVarUnion I)ᶜ - 1

/-- Definitional formula for `MvPolynomial.monomialSize`. -/
lemma monomialSize_def (I : Ideal (MvPolynomial σ R)) :
    monomialSize I = minPrimeCoverNum I + Nat.card ↥(minPrimeVarUnion I)ᶜ - 1 := by rfl

/-- The bigsize invariant `t + |(minPrimeVarUnion I)ᶜ| - 1` of an ideal `I`. -/
noncomputable def monomialBigsize (I : Ideal (MvPolynomial σ R)) : ℕ :=
  minPrimeAllCoverNum I + Nat.card ↥(minPrimeVarUnion I)ᶜ - 1

/-- Definitional formula for `MvPolynomial.monomialBigsize`. -/
lemma monomialBigsize_def (I : Ideal (MvPolynomial σ R)) :
    monomialBigsize I = minPrimeAllCoverNum I + Nat.card ↥(minPrimeVarUnion I)ᶜ - 1 := by rfl

/-- Over a Noetherian base ring on finitely many variables, every proper ideal satisfies
`1 ≤ minPrimeCoverNum I` and `minPrimeCoverNum I ≤ minPrimeAllCoverNum I`. -/
theorem one_le_minPrimeCoverNum_and_le_allCoverNum [IsNoetherianRing R] [Finite σ]
    {I : Ideal (MvPolynomial σ R)} (hI_top : I ≠ ⊤) :
    1 ≤ minPrimeCoverNum I ∧ minPrimeCoverNum I ≤ minPrimeAllCoverNum I := by
  have hfin : I.minimalPrimes.Finite := I.finite_minimalPrimes_of_isNoetherianRing
  have hne : I.minimalPrimes.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (mt (Ideal.minimalPrimes_eq_empty_iff I).mp hI_top)
  let Sall := hfin.toFinset
  have hSall_coe : (↑Sall : Set (Ideal (MvPolynomial σ R))) = I.minimalPrimes :=
    Set.Finite.coe_toFinset hfin
  have hSall_pos : 1 ≤ Sall.card :=
    Finset.one_le_card.mpr ((Set.Finite.toFinset_nonempty hfin).mpr hne)
  have hSall_sup : ⨆ P ∈ Sall, P = sSup I.minimalPrimes := by rw [sSup_eq_iSup]; simp [Sall]
  have hall_mem : Sall.card ∈ {e : ℕ | 1 ≤ e ∧ ∀ Ps : Finset (Ideal (MvPolynomial σ R)),
      (↑Ps : Set (Ideal (MvPolynomial σ R))) ⊆ I.minimalPrimes →
      Ps.card = e → ⨆ P ∈ Ps, P = sSup I.minimalPrimes} := by
    refine ⟨hSall_pos, fun Ps hPs hcard ↦ ?_⟩
    rw [Finset.eq_of_subset_of_card_le
      (Finset.coe_subset.mp (hPs.trans hSall_coe.symm.subset)) hcard.ge]
    exact hSall_sup
  have he_mem := Nat.sInf_mem ⟨Sall.card, hall_mem⟩
  obtain ⟨Ps, hPs_sub, hPs_card⟩ := Finset.exists_subset_card_eq (Nat.sInf_le hall_mem)
  have hPs_coe : (↑Ps : Set _) ⊆ I.minimalPrimes :=
    (Finset.coe_subset.mpr hPs_sub).trans hSall_coe.subset
  have hcov_mem : minPrimeAllCoverNum I ∈
      {t : ℕ | 1 ≤ t ∧ ∃ Ps : Finset (Ideal (MvPolynomial σ R)),
        (↑Ps : Set (Ideal (MvPolynomial σ R))) ⊆ I.minimalPrimes ∧
        Ps.card = t ∧ ⨆ P ∈ Ps, P = sSup I.minimalPrimes} :=
    ⟨he_mem.1, Ps, hPs_coe, hPs_card, he_mem.2 Ps hPs_coe hPs_card⟩
  refine ⟨by rw [minPrimeCoverNum_def]; exact (Nat.sInf_mem ⟨_, hcov_mem⟩).1, ?_⟩
  rw [minPrimeCoverNum_def, minPrimeAllCoverNum_def]
  exact Nat.sInf_le hcov_mem

/-- For any proper ideal over a Noetherian base ring on finitely many variables,
`monomialSize I ≤ monomialBigsize I`. -/
theorem monomialSize_le_monomialBigsize [IsNoetherianRing R] [Finite σ]
    {I : Ideal (MvPolynomial σ R)} (hI_top : I ≠ ⊤) :
    monomialSize I ≤ monomialBigsize I := by
  have h := (one_le_minPrimeCoverNum_and_le_allCoverNum hI_top).2
  rw [monomialSize_def, monomialBigsize_def]; omega

/-- Over a domain on finitely many variables, `sSup I.minimalPrimes` of a squarefree monomial ideal
`I` equals `coordVarIdeal R (minPrimeVarUnion I)`. -/
theorem sSup_minimalPrimes_eq_coordVarIdeal_minPrimeVarUnion [IsDomain R] [Finite σ]
    {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I) :
    sSup I.minimalPrimes = coordVarIdeal R (minPrimeVarUnion I) := by
  have hmin : I.minimalPrimes =
      (fun S : Set σ ↦ coordVarIdeal R Sᶜ) '' (stanleyReisnerComplex I).facets := by
    conv_lhs => rw [← isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hI]
    exact PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerIdeal R (stanleyReisnerComplex I)
  have hunion : minPrimeVarUnion I = ⋃ S ∈ (stanleyReisnerComplex I).facets, Sᶜ := by
    ext i
    simp only [mem_minPrimeVarUnion_iff, hmin, Set.mem_image, exists_exists_and_eq_and,
      PaperLib.MvPolynomial.X_mem_coordVarIdeal_iff, Set.mem_iUnion, exists_prop]
  rw [sSup_eq_iSup, hunion]
  simp only [hmin, iSup_image, coordVarIdeal_iUnion]

/-- For a squarefree monomial ideal `I` over a domain on finitely many variables, every
`P ∈ I.minimalPrimes` equals `coordVarIdeal R {i : σ | X i ∈ P}`. -/
theorem eq_coordVarIdeal_of_mem_minimalPrimes [IsDomain R] [Finite σ]
    {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I)
    {P : Ideal (MvPolynomial σ R)} (hP : P ∈ I.minimalPrimes) :
    P = coordVarIdeal R {i : σ | (X i : MvPolynomial σ R) ∈ P} := by
  have hmin : I.minimalPrimes =
      (fun S : Set σ ↦ coordVarIdeal R Sᶜ) '' (stanleyReisnerComplex I).facets := by
    conv_lhs => rw [← isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hI]
    exact PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerIdeal R (stanleyReisnerComplex I)
  rw [hmin] at hP
  obtain ⟨S, _, rfl⟩ := hP
  dsimp only; congr 1; ext i; exact (PaperLib.MvPolynomial.X_mem_coordVarIdeal_iff R).symm

private lemma exists_le_of_biInf_le_prime {α : Type*} {T : Finset α}
    {J : α → Ideal (MvPolynomial σ R)} {P : Ideal (MvPolynomial σ R)} (hP : P.IsPrime)
    (hle : (⨅ j ∈ T, J j) ≤ P) :
    ∃ j ∈ T, J j ≤ P := by
  classical
  have : P.IsPrime := hP
  by_contra! hnot
  have hex : ∀ x : {j // j ∈ T}, ∃ f : MvPolynomial σ R, f ∈ J x.1 ∧ f ∉ P := fun x ↦
    Set.not_subset.mp (hnot x.1 x.2)
  choose f hfJ hfP using hex
  have hprod_mem : (∏ x ∈ T.attach, f x) ∈ ⨅ j ∈ T, J j := by
    rw [Ideal.mem_iInf]; intro j; rw [Ideal.mem_iInf]; intro hjT
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem f (Finset.mem_attach T ⟨j, hjT⟩)
    exact hq ▸ Ideal.mul_mem_right q (J j) (hfJ ⟨j, hjT⟩)
  obtain ⟨x, _, hxP⟩ := Ideal.IsPrime.prod_mem_iff.mp (hle hprod_mem)
  exact hfP x hxP

/-- For an irredundant finite family `A : Fin s → Set σ` over a domain, `i ↦ coordVarIdeal R (A i)`
is injective and its range is `(⨅ i : Fin s, coordVarIdeal R (A i)).minimalPrimes`. -/
theorem minimalPrimes_iInf_coordVarIdeal [IsDomain R] {s : ℕ} {A : Fin s → Set σ}
    (hirr : ∀ i j : Fin s, i ≠ j → ¬ A i ⊆ A j) :
    Function.Injective (fun i : Fin s ↦ coordVarIdeal R (A i)) ∧
      (⨅ i : Fin s, coordVarIdeal R (A i)).minimalPrimes =
        Set.range (fun i : Fin s ↦ coordVarIdeal R (A i)) := by
  have hinj : Function.Injective (fun i : Fin s ↦ coordVarIdeal R (A i)) := fun i j hij ↦ by
    by_contra hne; exact hirr i j hne ((PaperLib.MvPolynomial.coordVarIdeal_inj R).mp hij).subset
  refine ⟨hinj, Set.Subset.antisymm (fun P hP ↦ ?_) ?_⟩
  · obtain ⟨i, _, hiP⟩ := exists_le_of_biInf_le_prime hP.1.1
      (T := Finset.univ) (by simpa using hP.1.2)
    exact ⟨i, (le_antisymm (hP.2 ⟨isPrime_coordVarIdeal R (A i), iInf_le _ i⟩ hiP) hiP).symm⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨⟨isPrime_coordVarIdeal R (A i), iInf_le _ i⟩, fun Q hQ hQi ↦ ?_⟩
    obtain ⟨j, _, hjQ⟩ := exists_le_of_biInf_le_prime hQ.1
      (T := Finset.univ) (by simpa using hQ.2)
    have hji : j = i := by
      by_contra hne
      exact hirr j i hne
        ((PaperLib.MvPolynomial.coordVarIdeal_le_coordVarIdeal_iff R).mp (hjQ.trans hQi))
    exact hji ▸ hjQ

/-- Explicit `minPrimeVarUnion`, `minPrimeCoverNum`, and `minPrimeAllCoverNum` formulas for an
irredundant finite coordinate-prime intersection `I = ⨅ i : Fin s, coordVarIdeal R (A i)`. -/
theorem minPrimeInvariants_iInf_coordVarIdeal [IsDomain R] {s : ℕ} {A : Fin s → Set σ}
    (hirr : ∀ i j : Fin s, i ≠ j → ¬ A i ⊆ A j) :
    let I := ⨅ i : Fin s, coordVarIdeal R (A i)
    minPrimeVarUnion I = (⋃ i : Fin s, A i) ∧
    minPrimeCoverNum I =
      sInf {t : ℕ | 1 ≤ t ∧ ∃ T : Finset (Fin s), T.card = t ∧ (⋃ i ∈ T, A i) = ⋃ i, A i} ∧
    minPrimeAllCoverNum I =
      sInf {e : ℕ | 1 ≤ e ∧ ∀ T : Finset (Fin s), T.card = e → (⋃ i ∈ T, A i) = ⋃ i, A i} := by
  classical
  intro I
  obtain ⟨hinj, hmin⟩ := minimalPrimes_iInf_coordVarIdeal (R := R) hirr
  have hmin' : I.minimalPrimes = Set.range (fun i : Fin s ↦ coordVarIdeal R (A i)) := hmin
  have hunion : minPrimeVarUnion I = ⋃ i : Fin s, A i := by
    ext v
    simp only [mem_minPrimeVarUnion_iff, hmin', Set.mem_range, exists_exists_eq_and,
      PaperLib.MvPolynomial.X_mem_coordVarIdeal_iff, Set.mem_iUnion]
  have hsSup : sSup I.minimalPrimes = coordVarIdeal R (⋃ i : Fin s, A i) := by
    rw [sSup_eq_iSup, hmin', iSup_range, coordVarIdeal_iUnion]
  let emb : Fin s ↪ Ideal (MvPolynomial σ R) := ⟨fun i ↦ coordVarIdeal R (A i), hinj⟩
  have hPs_iff : ∀ Ps : Finset (Ideal (MvPolynomial σ R)),
      (↑Ps : Set (Ideal (MvPolynomial σ R))) ⊆ I.minimalPrimes ↔
        ∃ T : Finset (Fin s), Ps = T.map emb := fun Ps ↦ by
    refine ⟨fun hsub ↦ ⟨Finset.univ.filter (fun i : Fin s ↦ emb i ∈ Ps), ?_⟩, ?_⟩
    · ext P
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hP ↦ ?_, fun ⟨i, hi, heq⟩ ↦ heq ▸ hi⟩
      obtain ⟨i, rfl⟩ := hmin' ▸ hsub hP
      exact ⟨i, hP, rfl⟩
    · rintro ⟨T, rfl⟩ P hP
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hP)
      exact hmin' ▸ ⟨i, rfl⟩
  have hsup_map : ∀ T : Finset (Fin s),
      (⨆ P ∈ T.map emb, P) = coordVarIdeal R (⋃ i ∈ T, A i) := fun T ↦ by
    rw [coordVarIdeal_iUnion]
    refine le_antisymm (iSup₂_le fun P hP ↦ ?_) (iSup_le fun i ↦ ?_)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hP
      exact le_iSup_of_le i (coordVarIdeal_mono R (Set.subset_iUnion (fun _ : i ∈ T ↦ A i) hi))
    · rw [coordVarIdeal_iUnion]
      exact iSup_le fun hi ↦ le_iSup₂_of_le (emb i) (Finset.mem_map_of_mem emb hi) le_rfl
  refine ⟨hunion, ?_, ?_⟩
  · rw [minPrimeCoverNum_def]; congr 1; ext t
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨Ps, hPs, rfl, hsup⟩
      obtain ⟨T, rfl⟩ := (hPs_iff Ps).mp hPs
      rw [hsup_map, hsSup, PaperLib.MvPolynomial.coordVarIdeal_inj] at hsup
      exact ⟨T, (Finset.card_map emb).symm, hsup⟩
    · rintro ⟨T, rfl, hU⟩
      exact ⟨T.map emb, (hPs_iff _).mpr ⟨T, rfl⟩, Finset.card_map emb, by rw [hsup_map, hsSup, hU]⟩
  · rw [minPrimeAllCoverNum_def]; congr 1; ext e
    refine and_congr_right fun _ ↦ ⟨fun hall T hcard ↦ ?_, fun hall Ps hPs hcard ↦ ?_⟩
    · have hsup := hall (T.map emb) ((hPs_iff _).mpr ⟨T, rfl⟩) ((Finset.card_map emb).trans hcard)
      rwa [hsup_map, hsSup, PaperLib.MvPolynomial.coordVarIdeal_inj] at hsup
    · obtain ⟨T, rfl⟩ := (hPs_iff Ps).mp hPs
      rw [Finset.card_map] at hcard
      rw [hsup_map, hsSup, hall T hcard]

/-- Combinatorial characterization of `monomialBigsize I = 2` for an irredundant intersection of
`s ≥ 3` coordinate primes covering all variables. -/
theorem monomialBigsize_iInf_coordVarIdeal_eq_two_iff [IsDomain R] {s : ℕ}
    (hs : 3 ≤ s) {A : Fin s → Set σ} (hirr : ∀ i j : Fin s, i ≠ j → ¬ A i ⊆ A j)
    (huniv : (⋃ i : Fin s, A i) = Set.univ) :
    monomialBigsize (⨅ i : Fin s, coordVarIdeal R (A i)) = 2 ↔
      (∀ i j k : Fin s, List.Pairwise (· ≠ ·) [i, j, k] → A i ∪ A j ∪ A k = Set.univ) ∧
      (∃ i j : Fin s, i ≠ j ∧ A i ∪ A j ≠ Set.univ) := by
  classical
  obtain ⟨hunion, _, hall⟩ := minPrimeInvariants_iInf_coordVarIdeal (R := R) hirr
  let I := ⨅ i : Fin s, coordVarIdeal R (A i)
  have hcompl : Nat.card ↥(minPrimeVarUnion I)ᶜ = 0 := by rw [hunion, huniv, Set.compl_univ]; simp
  let S_e : Set ℕ :=
    {e : ℕ | 1 ≤ e ∧ ∀ T : Finset (Fin s), T.card = e → (⋃ i ∈ T, A i) = ⋃ i, A i}
  have hs_mem : s ∈ S_e := ⟨by omega, fun T hcard ↦ by
    rw [Finset.eq_univ_of_card T (by simpa using hcard)]; simp⟩
  have h1_notMem : 1 ∉ S_e := by
    rintro ⟨_, h1⟩
    let i0 : Fin s := ⟨0, by omega⟩
    let i1 : Fin s := ⟨1, by omega⟩
    have h0 := h1 {i0} (by simp)
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, huniv] at h0
    exact hirr i1 i0 (by simp [i0, i1]) (h0 ▸ Set.subset_univ _)
  have h2_mem_iff : 2 ∈ S_e ↔ ∀ i j : Fin s, i ≠ j → A i ∪ A j = Set.univ := by
    simp only [S_e, Set.mem_ofPred_eq, Nat.one_le_of_lt (by decide : 1 < 2), true_and, huniv]
    refine ⟨fun h i j hij ↦ by simpa [Set.biUnion_pair] using h {i, j} (Finset.card_pair hij),
      fun h T hcard ↦ ?_⟩
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
    simpa [Set.biUnion_pair] using h i j hij
  have h3_mem_iff : 3 ∈ S_e ↔
      ∀ i j k : Fin s, List.Pairwise (· ≠ ·) [i, j, k] → A i ∪ A j ∪ A k = Set.univ := by
    simp only [S_e, Set.mem_ofPred_eq, Nat.one_le_of_lt (by decide : 1 < 3), true_and, huniv]
    refine ⟨fun h i j k hp ↦ ?_, fun h T hcard ↦ ?_⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hp
      have hcard : ({i, j, k} : Finset (Fin s)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hp.1.1, hp.1.2]), Finset.card_pair hp.2.1]
      simpa [Set.union_assoc] using h {i, j, k} hcard
    · obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hcard
      simpa [Set.union_assoc] using h i j k (by simp [hij, hik, hjk])
  have hmem := Nat.sInf_mem (s := S_e) ⟨s, hs_mem⟩
  have hmin_ge2 : 2 ≤ sInf S_e := by
    have hne1 : sInf S_e ≠ 1 := fun heq ↦ h1_notMem (heq ▸ hmem)
    have hge1 := hmem.1
    omega
  rw [monomialBigsize_def]
  change minPrimeAllCoverNum I + Nat.card ↥(minPrimeVarUnion I)ᶜ - 1 = 2 ↔ _
  rw [hcompl, add_zero, hall]
  change sInf S_e - 1 = 2 ↔ _
  rw [show (sInf S_e - 1 = 2 ↔ sInf S_e = 3) by omega, ← h3_mem_iff]
  refine ⟨fun heq ↦ ⟨heq ▸ hmem, ?_⟩, fun ⟨h3, i, j, hij, hne⟩ ↦ ?_⟩
  · by_contra! hall2
    have hle2 : sInf S_e ≤ 2 := Nat.sInf_le (h2_mem_iff.mpr hall2)
    omega
  · have hnot2 : 2 ∉ S_e := fun h2 ↦ hne (h2_mem_iff.mp h2 i j hij)
    have hle3 : sInf S_e ≤ 3 := Nat.sInf_le h3
    have hne2 : sInf S_e ≠ 2 := fun heq ↦ hnot2 (heq ▸ hmem)
    omega

end SizeAndBigsize

/-! ### 2. Graded depth under variable extension, coordinate primes, and Mayer–Vietoris -/

section GradedDepthAPI

open scoped Pointwise

universe u v

/-- Over a nontrivial commutative semiring, a monomial ideal is proper iff it is contained in
`coordVarIdeal R Set.univ`. -/
theorem IsMonomialIdeal.le_coordVarIdeal_univ_iff_ne_top {R : Type*} [CommSemiring R] [Nontrivial R]
    {σ : Type*} {I : Ideal (MvPolynomial σ R)} (hI : IsMonomialIdeal I) :
    I ≤ coordVarIdeal R (Set.univ : Set σ) ↔ I ≠ ⊤ := by
  refine ⟨fun hle htop ↦ ?_, fun hne f hf ↦ ?_⟩
  · rw [htop, top_le_iff] at hle
    have h1 : (1 : MvPolynomial σ R) ∈ coordVarIdeal R (Set.univ : Set σ) := hle ▸ Submodule.mem_top
    obtain ⟨i, _, hi⟩ := (mem_coordVarIdeal_iff R).mp h1 0 (by simp)
    simp at hi
  · rw [mem_coordVarIdeal_iff]; intro m hm
    have hm_ne : m ≠ 0 := by
      intro hm0; subst hm0
      exact hne (Ideal.eq_top_of_isUnit_mem I (isMonomialIdeal_iff.mp hI hf 0 hm) isUnit_one)
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
    exact ⟨i, Set.mem_univ i, Finsupp.mem_support_iff.mp hi⟩

private lemma isSMulRegular_quotient_map_rename_sup_coordVarIdeal {R : Type*} [CommRing R]
    {σ : Type*} {T B : Set σ} (I : Ideal (MvPolynomial ↥T R)) {i : σ} (hiT : i ∉ T)
    (hiB : i ∉ B) :
    IsSMulRegular
      (MvPolynomial σ R ⧸
        (Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I ⊔ coordVarIdeal R B))
      (X i : MvPolynomial σ R) := by
  classical
  let J : Ideal (MvPolynomial σ R) :=
    Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I ⊔ coordVarIdeal R B
  let φ : MvPolynomial σ R →ₐ[R] Polynomial (MvPolynomial σ R) :=
    aeval fun j : σ ↦ if j = i then Polynomial.X else Polynomial.C (X j)
  have hφ_rename : ∀ p : MvPolynomial ↥T R,
      φ (rename (Subtype.val : ↥T → σ) p) = Polynomial.C (rename (Subtype.val : ↥T → σ) p) := by
    intro p
    refine MvPolynomial.induction_on
      (motive := fun q ↦ φ (rename (Subtype.val : ↥T → σ) q) =
        Polynomial.C (rename (Subtype.val : ↥T → σ) q)) p
      (fun r ↦ by
        rw [rename_C, aeval_C, Polynomial.algebraMap_apply, algebraMap_eq])
      (fun p₁ p₂ hp₁ hp₂ ↦ by
        change φ (rename _ (p₁ + p₂)) = Polynomial.C (rename _ (p₁ + p₂))
        rw [map_add, map_add, hp₁, hp₂, Polynomial.C_add]) fun p₁ t hp₁ ↦ ?_
    change φ (rename _ (p₁ * X t)) = Polynomial.C (rename _ (p₁ * X t))
    have hti : t.1 ≠ i := fun heq ↦ hiT (heq ▸ t.2)
    rw [map_mul, rename_X, map_mul, hp₁, show φ (X t.1) = Polynomial.C (X t.1) by simp [φ, hti],
      ← Polynomial.C_mul]
  have hcoeff_mem : ∀ w ∈ J, ∀ n : ℕ, (φ w).coeff n ∈ J := by
    intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    have hu_c : ∀ n : ℕ, (φ u).coeff n ∈ J := by
      refine Submodule.span_induction (p := fun u _ ↦ ∀ n : ℕ, (φ u).coeff n ∈ J)
        (fun x hx n ↦ ?_) (fun n ↦ by simp)
        (fun x y _ _ hx hy n ↦ by rw [map_add, Polynomial.coeff_add]; exact J.add_mem (hx n) (hy n))
        (fun a x _ hx n ↦ by
          rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
          exact J.sum_mem fun c _ ↦ J.mul_mem_left _ (hx c.2)) hu
      obtain ⟨p, hp, rfl⟩ := hx
      change (φ (rename (Subtype.val : ↥T → σ) p)).coeff n ∈ J
      rw [hφ_rename, Polynomial.coeff_C]
      split_ifs
      · exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp)
      · exact J.zero_mem
    have hv_c : ∀ n : ℕ, (φ v).coeff n ∈ J := by
      rw [coordVarIdeal_def] at hv
      refine Submodule.span_induction (p := fun v _ ↦ ∀ n : ℕ, (φ v).coeff n ∈ J)
        (fun x hx n ↦ ?_) (fun n ↦ by simp)
        (fun x y _ _ hx hy n ↦ by rw [map_add, Polynomial.coeff_add]; exact J.add_mem (hx n) (hy n))
        (fun a x _ hx n ↦ by
          rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
          exact J.sum_mem fun c _ ↦ J.mul_mem_left _ (hx c.2)) hv
      obtain ⟨b, hb, rfl⟩ := hx
      have hbi : b ≠ i := fun heq ↦ hiB (heq ▸ hb)
      rw [show φ (X b) = Polynomial.C (X b) by simp [φ, hbi], Polynomial.coeff_C]
      split_ifs
      · exact Ideal.mem_sup_right (by rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨b, hb, rfl⟩)
      · exact J.zero_mem
    exact fun n ↦ by rw [map_add, Polynomial.coeff_add]; exact J.add_mem (hu_c n) (hv_c n)
  have heval_φ : ∀ f : MvPolynomial σ R,
      Polynomial.eval₂ (RingHom.id (MvPolynomial σ R)) (X i) (φ f) = f := by
    have hcomp : (Polynomial.eval₂RingHom (RingHom.id _) (X i)).comp φ.toRingHom =
        RingHom.id (MvPolynomial σ R) := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
      · simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          algHom_C, Polynomial.algebraMap_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          algebraMap_eq]
      · simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          φ, aeval_X, Polynomial.coe_eval₂RingHom]
        split_ifs with hji <;> simp [hji]
    exact fun f ↦ RingHom.congr_fun hcomp f
  intro q₁ q₂ hq
  induction q₁ using Submodule.Quotient.induction_on with | H p₁ =>
  induction q₂ using Submodule.Quotient.induction_on with | H p₂ =>
  change Ideal.Quotient.mk J (X i * p₁) = Ideal.Quotient.mk J (X i * p₂) at hq
  change Ideal.Quotient.mk J p₁ = Ideal.Quotient.mk J p₂
  rw [Ideal.Quotient.eq] at hq ⊢
  have hmul : X i * (p₁ - p₂) ∈ J := by rwa [mul_sub]
  have hfn : ∀ n : ℕ, (φ (p₁ - p₂)).coeff n ∈ J := fun n ↦ by
    have hstep := hcoeff_mem (X i * (p₁ - p₂)) hmul (n + 1)
    rwa [show φ (X i * (p₁ - p₂)) = Polynomial.X * φ (p₁ - p₂) by rw [map_mul]; simp [φ],
      Polynomial.coeff_X_mul] at hstep
  rw [← heval_φ (p₁ - p₂), Polynomial.eval₂_eq_sum]
  exact J.sum_mem fun n _ ↦ J.mul_mem_right ((X i) ^ n) (hfn n)

private noncomputable def quotSMulTopQuotientEquiv {R : Type*} [CommRing R] (J : Ideal R)
    (r : R) :
    QuotSMulTop r (R ⧸ J) ≃ₗ[R] R ⧸ (J ⊔ Ideal.span {r}) := by
  let π : (R ⧸ J) →ₗ[R] R ⧸ (J ⊔ Ideal.span {r}) :=
    J.liftQ (J ⊔ Ideal.span {r}).mkQ (by rw [Submodule.ker_mkQ]; exact le_sup_left)
  have hsurj : Function.Surjective π := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with | H x =>
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hker : LinearMap.ker π = r • (⊤ : Submodule R (R ⧸ J)) := by
    ext q
    induction q using Submodule.Quotient.induction_on with | H x =>
    rw [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists]
    change Ideal.Quotient.mk (J ⊔ Ideal.span {r}) x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun hx ↦ ?_, fun ⟨q', _, hq'⟩ ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      refine ⟨Ideal.Quotient.mk J c, Submodule.mem_top, ?_⟩
      change Ideal.Quotient.mk J (r * c) = Ideal.Quotient.mk J (a + c * r)
      rw [Ideal.Quotient.eq]
      exact (show r * c - (a + c * r) = -a by ring) ▸ J.neg_mem ha
    · induction q' using Submodule.Quotient.induction_on with | H c =>
      change Ideal.Quotient.mk J (r * c) = Ideal.Quotient.mk J x at hq'
      rw [Ideal.Quotient.eq] at hq'
      have hrc : r * c ∈ J ⊔ Ideal.span {r} :=
        Ideal.mem_sup_right (Ideal.mul_mem_right c _ (Ideal.mem_span_singleton_self r))
      have hsub := (J ⊔ Ideal.span {r}).sub_mem hrc (Ideal.mem_sup_left hq')
      rwa [sub_sub_cancel] at hsub
  exact (Submodule.quotEquivOfEq (r • (⊤ : Submodule R (R ⧸ J))) (LinearMap.ker π)
    hker.symm).trans (π.quotKerEquivOfSurjective hsurj)

section CoordProjScalarRestrict

private noncomputable local instance instAlgebraCoordProj (K : Type u) [CommRing K] {σ : Type v}
    (T : Set σ) : Algebra (MvPolynomial σ K) (MvPolynomial ↥T K) :=
  (PaperLib.MvPolynomial.coordProj K T).toRingHom.toAlgebra

private noncomputable local instance instModuleCoordProjQuot (K : Type u) [CommRing K] {σ : Type v}
    (T : Set σ) (I : Ideal (MvPolynomial ↥T K)) :
    Module (MvPolynomial σ K) (MvPolynomial ↥T K ⧸ I) :=
  Module.compHom (MvPolynomial ↥T K ⧸ I) (PaperLib.MvPolynomial.coordProj K T).toRingHom

private local instance instIsScalarTowerCoordProjQuot (K : Type u) [CommRing K] {σ : Type v}
    (T : Set σ) (I : Ideal (MvPolynomial ↥T K)) :
    IsScalarTower (MvPolynomial σ K) (MvPolynomial ↥T K) (MvPolynomial ↥T K ⧸ I) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

private lemma mvPolyGradedDepth_quotient_map_rename_sup_compl {K : Type u} {σ : Type v} [Field K]
    [Finite σ] (T : Set σ) (I : Ideal (MvPolynomial ↥T K)) :
    mvPolyGradedDepth K σ
      (MvPolynomial σ K ⧸
        (Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I ⊔ coordVarIdeal K Tᶜ)) =
      mvPolyGradedDepth K ↥T (MvPolynomial ↥T K ⧸ I) := by
  let S := MvPolynomial σ K
  let ST := MvPolynomial ↥T K
  let J : Ideal S := Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I ⊔ coordVarIdeal K Tᶜ
  let π : S →ₗ[S] (ST ⧸ I) :=
    { toFun := fun a ↦ Ideal.Quotient.mk I (PaperLib.MvPolynomial.coordProj K T a)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun r x ↦ by simp only [smul_eq_mul, RingHom.id_apply, map_mul]; rfl }
  have hπ_surj : Function.Surjective π := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with | H x =>
    obtain ⟨p, hp⟩ := PaperLib.MvPolynomial.coordProj_surjective K T x
    exact ⟨p, congrArg (Ideal.Quotient.mk I) hp⟩
  have hπ_ker : LinearMap.ker π = J := by
    ext a; rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk I (PaperLib.MvPolynomial.coordProj K T a) = 0 ↔ a ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · have h1 : rename (Subtype.val : ↥T → σ) (PaperLib.MvPolynomial.coordProj K T a) ∈
          Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I := Ideal.mem_map_of_mem _ hp
      have h2 : a - rename (Subtype.val : ↥T → σ) (PaperLib.MvPolynomial.coordProj K T a) ∈
          coordVarIdeal K Tᶜ := by
        rw [← PaperLib.MvPolynomial.ker_coordProj K T, RingHom.mem_ker, map_sub,
          PaperLib.MvPolynomial.coordProj_rename_subtypeVal, sub_self]
      have hsum := J.add_mem (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)
      rwa [add_sub_cancel] at hsum
    · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hp
      rw [map_add, PaperLib.MvPolynomial.coordProj_eq_zero_of_mem_coordVarIdeal_compl K hv,
        add_zero]
      refine Submodule.span_induction (p := fun u _ ↦ PaperLib.MvPolynomial.coordProj K T u ∈ I)
        (fun x hx ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact I.add_mem hx hy)
        (fun a' x _ hx ↦ by rw [smul_eq_mul, map_mul]; exact I.mul_mem_left _ hx) hu
      obtain ⟨q, hq, rfl⟩ := hx
      change PaperLib.MvPolynomial.coordProj K T (rename (Subtype.val : ↥T → σ) q) ∈ I
      rwa [PaperLib.MvPolynomial.coordProj_rename_subtypeVal]
  let eQuot : (S ⧸ J) ≃ₗ[S] (ST ⧸ I) :=
    (Submodule.quotEquivOfEq J (LinearMap.ker π) hπ_ker.symm).trans
      (π.quotKerEquivOfSurjective hπ_surj)
  have hmap_max : Ideal.map (algebraMap S ST) (coordVarIdeal K (Set.univ : Set σ)) =
      coordVarIdeal K (Set.univ : Set ↥T) := by
    change Ideal.map (PaperLib.MvPolynomial.coordProj K T).toRingHom
      (coordVarIdeal K (Set.univ : Set σ)) = _
    rw [coordVarIdeal_def, Ideal.map_span, coordVarIdeal_def]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨i, _, rfl⟩, rfl⟩
      by_cases hi : i ∈ T
      · change PaperLib.MvPolynomial.coordProj K T (X i) ∈ _
        rw [PaperLib.MvPolynomial.coordProj_X_mem K hi]
        exact Ideal.subset_span ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩
      · change PaperLib.MvPolynomial.coordProj K T (X i) ∈ _
        rw [PaperLib.MvPolynomial.coordProj_X_notMem K hi]
        exact Submodule.zero_mem _
    · rintro _ ⟨t, _, rfl⟩
      exact Ideal.subset_span
        ⟨X t.1, ⟨t.1, Set.mem_univ _, rfl⟩, PaperLib.MvPolynomial.coordProj_X_mem K t.2⟩
  rw [mvPolyGradedDepth_def, mvPolyGradedDepth_def,
    Ideal.depth_eq_of_linearEquiv (coordVarIdeal K (Set.univ : Set σ)) eQuot,
    Ideal.depth_restrictScalars_eq_map (A := S) (S := ST) (N := ST ⧸ I)
      (coordVarIdeal K (Set.univ : Set σ)),
    hmap_max]

end CoordProjScalarRestrict

/-- Under variable extension `T ⊆ σ` over a field on finitely many variables, the graded depth of
`MvPolynomial σ K ⧸ Ideal.map (rename Subtype.val) I` increases by `Nat.card ↥Tᶜ`. -/
theorem mvPolyGradedDepth_quotient_map_rename_subtype {K : Type u} {σ : Type v} [Field K]
    [Finite σ] (T : Set σ) (I : Ideal (MvPolynomial ↥T K)) :
    mvPolyGradedDepth K σ
      (MvPolynomial σ K ⧸ Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I) =
      mvPolyGradedDepth K ↥T (MvPolynomial ↥T K ⧸ I) + (Nat.card ↥Tᶜ : ℕ∞) := by
  classical
  have hgen : ∀ (k : ℕ) (B : Set σ), Disjoint T B → Nat.card ↥(T ∪ B)ᶜ = k →
      mvPolyGradedDepth K σ
        (MvPolynomial σ K ⧸
          (Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I ⊔ coordVarIdeal K B)) =
        mvPolyGradedDepth K ↥T (MvPolynomial ↥T K ⧸ I) + (k : ℕ∞) := by
    intro k
    induction k with
    | zero =>
      intro B hdisj hk
      have hempty : (T ∪ B)ᶜ = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have hpos : 0 < Nat.card ↥(T ∪ B)ᶜ := @Nat.card_pos _ ⟨⟨x, hx⟩⟩ _
        omega
      have hB : B = Tᶜ := by
        have huniv : T ∪ B = Set.univ := Set.compl_empty_iff.mp hempty
        ext x
        refine ⟨fun hxB hxT ↦ Set.disjoint_left.mp hdisj hxT hxB, fun hxTc ↦ ?_⟩
        rcases Set.eq_univ_iff_forall.mp huniv x with hxT | hxB
        · exact (hxTc hxT).elim
        · exact hxB
      subst hB
      simpa using mvPolyGradedDepth_quotient_map_rename_sup_compl T I
    | succ k ih =>
      intro B hdisj hk
      have hpos : 0 < Nat.card ↥(T ∪ B)ᶜ := by omega
      obtain ⟨⟨⟨i, hi⟩⟩, _⟩ := Nat.card_pos_iff.mp hpos
      have hiT : i ∉ T := fun h ↦ hi (Or.inl h)
      have hiB : i ∉ B := fun h ↦ hi (Or.inr h)
      let J := Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I ⊔ coordVarIdeal K B
      have hreg := isSMulRegular_quotient_map_rename_sup_coordVarIdeal I hiT hiB
      have hXi : (X i : MvPolynomial σ K) ∈ coordVarIdeal K (Set.univ : Set σ) :=
        (PaperLib.MvPolynomial.X_mem_coordVarIdeal_iff K).mpr (Set.mem_univ i)
      have hstep := Ideal.depth_quotSMulTop_succ_eq_depth
        (coordVarIdeal K (Set.univ : Set σ))
        (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ J)) hXi hreg
      have hsup_eq : J ⊔ Ideal.span ({(X i : MvPolynomial σ K)} : Set (MvPolynomial σ K)) =
          Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I ⊔
            coordVarIdeal K (insert i B) := by
        have hspan : Ideal.span ({(X i : MvPolynomial σ K)} : Set (MvPolynomial σ K)) =
            coordVarIdeal K ({i} : Set σ) := by rw [coordVarIdeal_def, Set.image_singleton]
        rw [show J = _ from rfl, sup_assoc, hspan, ← coordVarIdeal_union, Set.union_comm,
          Set.insert_eq]
      have hdisj' : Disjoint T (insert i B) := Set.disjoint_insert_right.mpr ⟨hiT, hdisj⟩
      have hcard' : Nat.card ↥(T ∪ insert i B)ᶜ = k := by
        have hcompl_eq : (T ∪ B)ᶜ = insert i (T ∪ insert i B)ᶜ := by
          ext x
          refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
          · by_cases hxi : x = i
            · exact Or.inl hxi
            · exact Or.inr fun hmem ↦ hx (hmem.elim Or.inl fun h ↦
                h.elim (fun h1 ↦ (hxi h1).elim) Or.inr)
          · rcases hx with rfl | hx'
            · exact hi
            · exact fun hmem ↦ hx' (hmem.elim Or.inl (Or.inr ∘ Or.inr))
        have hi_not : i ∉ (T ∪ insert i B)ᶜ := fun h ↦ h (Or.inr (Or.inl rfl))
        have hnc1 : (T ∪ B)ᶜ.ncard = k + 1 := by rw [← Nat.card_coe_set_eq, hk]
        rw [hcompl_eq, Set.ncard_insert_of_notMem hi_not] at hnc1
        rw [Nat.card_coe_set_eq]; omega
      rw [mvPolyGradedDepth_def, ← hstep,
        Ideal.depth_eq_of_linearEquiv _ (quotSMulTopQuotientEquiv J (X i)), hsup_eq]
      change mvPolyGradedDepth K σ _ + 1 = _
      rw [ih (insert i B) hdisj' hcard', add_assoc]
      norm_cast
  have h0 := hgen (Nat.card ↥Tᶜ) ∅ (Set.disjoint_empty T) (by simp)
  rwa [coordVarIdeal_empty, sup_bot_eq] at h0

/-- Over a field, the homogeneous maximal ideal quotient has graded depth `0`. -/
theorem mvPolyGradedDepth_quotient_coordVarIdeal_univ_eq_zero (K : Type u) (σ : Type v) [Field K] :
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ coordVarIdeal K (Set.univ : Set σ)) = 0 := by
  let 𝔪 := coordVarIdeal K (Set.univ : Set σ)
  have hmax : 𝔪.IsMaximal := isMaximal_coordVarIdeal_univ K σ
  have : Nontrivial (MvPolynomial σ K ⧸ 𝔪) := Ideal.Quotient.nontrivial_iff.mpr hmax.ne_top
  rw [mvPolyGradedDepth_def, Ideal.depth_eq_zero_iff_nontrivial_linearMap]
  refine ⟨⟨LinearMap.id, 0, fun h ↦ ?_⟩⟩
  have h1 := LinearMap.congr_fun h (1 : MvPolynomial σ K ⧸ 𝔪)
  simp only [LinearMap.id_apply, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

/-- Graded depth of any coordinate-prime quotient `MvPolynomial σ K ⧸ coordVarIdeal K A` equals
`Nat.card ↥Aᶜ`. -/
theorem mvPolyGradedDepth_quotient_coordVarIdeal {K : Type u} {σ : Type v} [Field K] [Finite σ]
    (A : Set σ) :
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ coordVarIdeal K A) = (Nat.card ↥Aᶜ : ℕ∞) := by
  have hmap : Ideal.map (rename (Subtype.val : ↥A → σ)).toRingHom
      (coordVarIdeal K (Set.univ : Set ↥A)) = coordVarIdeal K A := by
    rw [coordVarIdeal_def, Ideal.map_span, coordVarIdeal_def]; congr 1; ext p
    simp only [Set.mem_image, Set.mem_univ, true_and, exists_exists_eq_and]
    exact ⟨fun ⟨a, hp⟩ ↦ ⟨a.1, a.2, by simpa using hp⟩,
      fun ⟨i, hi, hp⟩ ↦ ⟨⟨i, hi⟩, by simpa using hp⟩⟩
  rw [← hmap, mvPolyGradedDepth_quotient_map_rename_subtype A (coordVarIdeal K Set.univ),
    mvPolyGradedDepth_quotient_coordVarIdeal_univ_eq_zero, zero_add]

/-- Graded depth of the polynomial ring `MvPolynomial σ K` over a field is `Nat.card σ`. -/
@[simp, grind =]
theorem mvPolyGradedDepth_self_eq_card (K : Type u) (σ : Type v) [Field K] [Finite σ] :
    mvPolyGradedDepth K σ (MvPolynomial σ K) = (Nat.card σ : ℕ∞) := by
  have heq := mvPolyGradedDepth_quotient_coordVarIdeal (K := K) (∅ : Set σ)
  rw [coordVarIdeal_empty, Set.compl_empty, Nat.card_congr (Equiv.Set.univ σ)] at heq
  rwa [mvPolyGradedDepth_congr (Submodule.quotEquivOfEqBot ⊥ rfl)] at heq

/-- Any nonzero ideal `I ≤ coordVarIdeal K Set.univ` has quotient graded depth strictly below
`Nat.card σ`. -/
theorem mvPolyGradedDepth_quotient_lt_card {K : Type u} {σ : Type v} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI_bot : I ≠ ⊥)
    (hI_le : I ≤ coordVarIdeal K (Set.univ : Set σ)) :
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I) < (Nat.card σ : ℕ∞) := by
  let S := MvPolynomial σ K
  let 𝔪 := coordVarIdeal K (Set.univ : Set σ)
  have hmax : 𝔪.IsMaximal := isMaximal_coordVarIdeal_univ K σ
  let Rloc := Localization.AtPrime 𝔪
  let Mloc := LocalizedModule 𝔪.primeCompl (S ⧸ I)
  have hM_nontriv : Nontrivial Mloc := by
    refine ⟨⟨LocalizedModule.mk (Ideal.Quotient.mk I 1) 1, 0, fun h ↦ ?_⟩⟩
    have h0 : (0 : Mloc) = LocalizedModule.mk 0 1 := by simp
    rw [h0, LocalizedModule.mk_eq] at h
    obtain ⟨u, hu⟩ := h
    have hu0 : u • Ideal.Quotient.mk I 1 = 0 := by
      simpa only [one_smul, smul_zero] using hu
    have hu' : Ideal.Quotient.mk I (u.1 * 1) = 0 := hu0
    exact u.2 (hI_le (mul_one u.1 ▸ Ideal.Quotient.eq_zero_iff_mem.mp hu'))
  obtain ⟨p, hp⟩ := @associatedPrimes.nonempty Rloc _ Mloc _ _ _ hM_nontriv
  obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_bot
  have hp_ne_bot : p ≠ ⊥ := by
    intro hp0
    have hf_mem : algebraMap S Rloc f ∈ p := by
      refine hp.annihilator_le (Submodule.mem_annihilator.mpr fun m _ ↦ ?_)
      rw [algebraMap_smul]
      induction m using LocalizedModule.induction_on with | h q t =>
      induction q using Submodule.Quotient.induction_on with | H g =>
      rw [LocalizedModule.smul'_mk]
      have hfg0 : f • (Submodule.Quotient.mk g : S ⧸ I) = 0 := by
        change Ideal.Quotient.mk I (f * g) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right g hfI)
      rw [hfg0, LocalizedModule.zero_mk]
    rw [hp0, Ideal.mem_bot] at hf_mem
    exact hf0 (IsLocalization.injective Rloc 𝔪.primeCompl_le_nonZeroDivisors
      (hf_mem.trans (map_zero _).symm))
  have hdim_loc : ringKrullDim Rloc = (Nat.card σ : WithBot ℕ∞) := by
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 Rloc
    have h2 : 𝔪.height = (Nat.card σ : ℕ∞) :=
      @MvPolynomial.height_eq_natCard_of_isMaximal K _ σ _ 𝔪 hmax
    rw [h1, h2]; rfl
  have hbot_prime : (⊥ : Ideal Rloc).IsPrime := inferInstance
  have hdim_lt : ringKrullDim (Rloc ⧸ p) + 1 ≤ (Nat.card σ : WithBot ℕ∞) := by
    have hstep := @TauCeti.ringKrullDim_quotient_add_one_le_of_lt Rloc _ ⊥ p hbot_prime
      (bot_lt_iff_ne_bot.mpr hp_ne_bot)
    have hquot_bot : ringKrullDim (Rloc ⧸ (⊥ : Ideal Rloc)) = ringKrullDim Rloc :=
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot Rloc)
    rwa [hquot_bot, hdim_loc] at hstep
  have hdepth_le : (mvPolyGradedDepth K σ (S ⧸ I) : WithBot ℕ∞) ≤ ringKrullDim (Rloc ⧸ p) := by
    rw [mvPolyGradedDepth_eq_localDepth]
    exact IsLocalRing.depth_le_ringKrullDim_quotient_of_isAssociatedPrime hp
  have hadd_le : (mvPolyGradedDepth K σ (S ⧸ I) : WithBot ℕ∞) + 1 ≤ (Nat.card σ : WithBot ℕ∞) :=
    (add_le_add_left hdepth_le 1).trans (by simpa [add_comm] using hdim_lt)
  cases hd : mvPolyGradedDepth K σ (S ⧸ I) with
  | top =>
    exfalso
    rw [hd] at hadd_le
    exact ENat.natCast_ne_top (Nat.card σ)
      (top_unique (by simpa using WithBot.coe_le_coe.mp hadd_le))
  | coe d =>
    rw [hd] at hadd_le
    have hnat : d + 1 ≤ Nat.card σ := by exact_mod_cast hadd_le
    exact ENat.natCast_lt_natCast.mpr hnat

/-- Short exact sequence shift `depth(I) = depth(S ⧸ I) + 1` for any nonzero ideal
`I ≤ coordVarIdeal K Set.univ`. -/
theorem mvPolyGradedDepth_ideal_eq_quotient_add_one {K : Type u} {σ : Type v} [Field K]
    [Finite σ] {I : Ideal (MvPolynomial σ K)} (hI_bot : I ≠ ⊥)
    (hI_le : I ≤ coordVarIdeal K (Set.univ : Set σ)) :
    mvPolyGradedDepth K σ I = mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I) + 1 := by
  have hlt : mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I) <
      mvPolyGradedDepth K σ (MvPolynomial σ K) := by
    rw [mvPolyGradedDepth_self_eq_card]; exact mvPolyGradedDepth_quotient_lt_card hI_bot hI_le
  exact Ideal.depth_fst_eq_succ_of_lt_of_exact (coordVarIdeal K (Set.univ : Set σ))
    I.subtype I.mkQ (LinearMap.exact_subtype_mkQ I) Subtype.val_injective
    (Submodule.mkQ_surjective I) hlt

/-- Short exact sequence shift `depth(I) = depth(S ⧸ I) + 1` for any proper nonzero monomial
ideal. -/
theorem IsMonomialIdeal.mvPolyGradedDepth_eq_quotient_add_one {K : Type u} {σ : Type v} [Field K]
    [Finite σ] {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (hI_bot : I ≠ ⊥)
    (hI_top : I ≠ ⊤) :
    mvPolyGradedDepth K σ I = mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I) + 1 :=
  mvPolyGradedDepth_ideal_eq_quotient_add_one hI_bot
    (hI.le_coordVarIdeal_univ_iff_ne_top.mpr hI_top)

/-- Graded depth of a nonzero coordinate prime `coordVarIdeal K A` equals `1 + Nat.card ↥Aᶜ`. -/
theorem mvPolyGradedDepth_coordVarIdeal {K : Type u} {σ : Type v} [Field K] [Finite σ]
    {A : Set σ} (hA : A.Nonempty) :
    mvPolyGradedDepth K σ (coordVarIdeal K A) = 1 + (Nat.card ↥Aᶜ : ℕ∞) := by
  have hbot : coordVarIdeal K A ≠ ⊥ := by
    obtain ⟨i, hi⟩ := hA; intro h0
    have hXi := (PaperLib.MvPolynomial.X_mem_coordVarIdeal_iff K).mpr hi
    rw [h0, Ideal.mem_bot] at hXi; exact X_ne_zero i hXi
  rw [mvPolyGradedDepth_ideal_eq_quotient_add_one hbot
    (coordVarIdeal_mono K (Set.subset_univ A)), mvPolyGradedDepth_quotient_coordVarIdeal, add_comm]

/-- Under variable extension `T ⊆ σ`, the graded depth of a proper nonzero monomial ideal increases
by `Nat.card ↥Tᶜ`. -/
theorem mvPolyGradedDepth_ideal_map_rename_subtype {K : Type u} {σ : Type v} [Field K]
    [Finite σ] (T : Set σ) {I : Ideal (MvPolynomial ↥T K)} (hI : IsMonomialIdeal I)
    (hI_bot : I ≠ ⊥) (hI_top : I ≠ ⊤) :
    mvPolyGradedDepth K σ (Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I) =
      mvPolyGradedDepth K ↥T I + (Nat.card ↥Tᶜ : ℕ∞) := by
  let Iext := Ideal.map (rename (Subtype.val : ↥T → σ)).toRingHom I
  have hIext_bot : Iext ≠ ⊥ := by
    obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_bot; intro h0
    have hmem : rename (Subtype.val : ↥T → σ) f ∈ Iext := Ideal.mem_map_of_mem _ hfI
    rw [h0, Ideal.mem_bot] at hmem
    exact hf0 (rename_injective _ Subtype.val_injective (hmem.trans (map_zero _).symm))
  have hIext_le : Iext ≤ coordVarIdeal K (Set.univ : Set σ) := by
    rw [Ideal.map_le_iff_le_comap]
    refine (hI.le_coordVarIdeal_univ_iff_ne_top.mpr hI_top).trans ?_
    rw [coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨t, _, rfl⟩
    change rename (Subtype.val : ↥T → σ) (X t) ∈ coordVarIdeal K Set.univ
    rw [rename_X]
    exact (PaperLib.MvPolynomial.X_mem_coordVarIdeal_iff K).mpr (Set.mem_univ t.1)
  rw [mvPolyGradedDepth_ideal_eq_quotient_add_one hIext_bot hIext_le,
    mvPolyGradedDepth_quotient_map_rename_subtype,
    hI.mvPolyGradedDepth_eq_quotient_add_one hI_bot hI_top]
  ac_rfl

/-- Diagonal inclusion `R ⧸ (I₁ ⊓ I₂) →ₗ[R] (R ⧸ I₁) × (R ⧸ I₂)` of the Mayer–Vietoris sequence. -/
def mayerVietorisInl {R : Type*} [CommRing R] (I₁ I₂ : Ideal R) :
    (R ⧸ (I₁ ⊓ I₂)) →ₗ[R] (R ⧸ I₁) × (R ⧸ I₂) :=
  (I₁ ⊓ I₂).liftQ (I₁.mkQ.prod I₂.mkQ) fun x hx ↦ by
    rw [LinearMap.mem_ker]
    exact Prod.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hx.1)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hx.2)

/-- Definitional formula for `MvPolynomial.mayerVietorisInl`. -/
lemma mayerVietorisInl_def {R : Type*} [CommRing R] (I₁ I₂ : Ideal R) :
    mayerVietorisInl I₁ I₂ =
      (I₁ ⊓ I₂).liftQ (I₁.mkQ.prod I₂.mkQ) (fun _ hx ↦ by
        rw [LinearMap.mem_ker]
        exact Prod.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hx.1)
          (Ideal.Quotient.eq_zero_iff_mem.mpr hx.2)) := by rfl

/-- Evaluation of `MvPolynomial.mayerVietorisInl` on a quotient class. -/
@[simp, grind =]
theorem mayerVietorisInl_mk {R : Type*} [CommRing R] (I₁ I₂ : Ideal R) (x : R) :
    mayerVietorisInl I₁ I₂ (Ideal.Quotient.mk (I₁ ⊓ I₂) x) =
      (Ideal.Quotient.mk I₁ x, Ideal.Quotient.mk I₂ x) := by rfl

/-- Difference projection `(R ⧸ I₁) × (R ⧸ I₂) →ₗ[R] R ⧸ (I₁ ⊔ I₂)` of the Mayer–Vietoris
sequence. -/
def mayerVietorisSub {R : Type*} [CommRing R] (I₁ I₂ : Ideal R) :
    ((R ⧸ I₁) × (R ⧸ I₂)) →ₗ[R] R ⧸ (I₁ ⊔ I₂) :=
  (I₁.liftQ (I₁ ⊔ I₂).mkQ (by rw [Submodule.ker_mkQ]; exact le_sup_left)).coprod
    (-I₂.liftQ (I₁ ⊔ I₂).mkQ (by rw [Submodule.ker_mkQ]; exact le_sup_right))

/-- Definitional formula for `MvPolynomial.mayerVietorisSub`. -/
lemma mayerVietorisSub_def {R : Type*} [CommRing R] (I₁ I₂ : Ideal R) :
    mayerVietorisSub I₁ I₂ =
      (I₁.liftQ (I₁ ⊔ I₂).mkQ (by rw [Submodule.ker_mkQ]; exact le_sup_left)).coprod
        (-I₂.liftQ (I₁ ⊔ I₂).mkQ (by rw [Submodule.ker_mkQ]; exact le_sup_right)) := by rfl

/-- Evaluation of `MvPolynomial.mayerVietorisSub` on a pair of quotient classes. -/
@[simp, grind =]
theorem mayerVietorisSub_mk {R : Type*} [CommRing R] (I₁ I₂ : Ideal R) (y z : R) :
    mayerVietorisSub I₁ I₂ (Ideal.Quotient.mk I₁ y, Ideal.Quotient.mk I₂ z) =
      Ideal.Quotient.mk (I₁ ⊔ I₂) (y - z) := by
  rw [mayerVietorisSub_def, LinearMap.coprod_apply, LinearMap.neg_apply]
  change Ideal.Quotient.mk (I₁ ⊔ I₂) y + -Ideal.Quotient.mk (I₁ ⊔ I₂) z = _
  rw [← sub_eq_add_neg, ← map_sub]

/-- Injectivity, exactness, and surjectivity of the Mayer–Vietoris short exact sequence
`0 → R ⧸ (I₁ ⊓ I₂) → (R ⧸ I₁) × (R ⧸ I₂) → R ⧸ (I₁ ⊔ I₂) → 0`. -/
theorem exact_mayerVietoris {R : Type*} [CommRing R] (I₁ I₂ : Ideal R) :
    Function.Injective (mayerVietorisInl I₁ I₂) ∧
      Function.Exact (mayerVietorisInl I₁ I₂) (mayerVietorisSub I₁ I₂) ∧
      Function.Surjective (mayerVietorisSub I₁ I₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using Submodule.Quotient.induction_on with | H x₁ =>
    induction q₂ using Submodule.Quotient.induction_on with | H x₂ =>
    change mayerVietorisInl I₁ I₂ (Ideal.Quotient.mk _ x₁) =
      mayerVietorisInl I₁ I₂ (Ideal.Quotient.mk _ x₂) at hq
    change Ideal.Quotient.mk _ x₁ = Ideal.Quotient.mk _ x₂
    simp only [mayerVietorisInl_mk, Prod.mk.injEq, Ideal.Quotient.eq] at hq
    exact Ideal.Quotient.eq.mpr hq
  · rintro ⟨q₁, q₂⟩
    induction q₁ using Submodule.Quotient.induction_on with | H y =>
    induction q₂ using Submodule.Quotient.induction_on with | H z =>
    change mayerVietorisSub I₁ I₂ (Ideal.Quotient.mk I₁ y, Ideal.Quotient.mk I₂ z) = 0 ↔
      ∃ q, mayerVietorisInl I₁ I₂ q = (Ideal.Quotient.mk I₁ y, Ideal.Quotient.mk I₂ z)
    rw [mayerVietorisSub_mk, Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun hyz ↦ ?_, ?_⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hyz
      refine ⟨Ideal.Quotient.mk (I₁ ⊓ I₂) (y - a), ?_⟩
      rw [mayerVietorisInl_mk, Prod.mk.injEq, Ideal.Quotient.eq, Ideal.Quotient.eq]
      exact ⟨by simpa using I₁.neg_mem ha,
        (show y - a - z = b by linear_combination -hab) ▸ hb⟩
    · rintro ⟨q, hq⟩
      induction q using Submodule.Quotient.induction_on with | H x =>
      change mayerVietorisInl I₁ I₂ (Ideal.Quotient.mk _ x) =
        (Ideal.Quotient.mk I₁ y, Ideal.Quotient.mk I₂ z) at hq
      rw [mayerVietorisInl_mk, Prod.mk.injEq, Ideal.Quotient.eq, Ideal.Quotient.eq] at hq
      rw [show y - z = -(x - y) + (x - z) by ring]
      exact Submodule.add_mem_sup (I₁.neg_mem hq.1) hq.2
  · intro q
    induction q using Submodule.Quotient.induction_on with | H w =>
    refine ⟨(Ideal.Quotient.mk I₁ w, Ideal.Quotient.mk I₂ 0), ?_⟩
    change mayerVietorisSub I₁ I₂ (Ideal.Quotient.mk I₁ w, Ideal.Quotient.mk I₂ 0) =
      Ideal.Quotient.mk (I₁ ⊔ I₂) w
    rw [mayerVietorisSub_mk, sub_zero]

/-- Mayer–Vietoris lower bound on graded depth of `MvPolynomial σ K ⧸ (I₁ ⊓ I₂)`. -/
theorem le_mvPolyGradedDepth_quotient_inf {K : Type u} {σ : Type v} [Field K]
    (I₁ I₂ : Ideal (MvPolynomial σ K)) :
    (mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I₁) ⊓
        mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I₂)) ⊓
      (mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ (I₁ ⊔ I₂)) + 1) ≤
      mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ (I₁ ⊓ I₂)) := by
  obtain ⟨hinj, hex, hsurj⟩ := exact_mayerVietoris I₁ I₂
  have h := Ideal.depth_min_snd_trd_add_one_le_fst_of_exact
    (coordVarIdeal K (Set.univ : Set σ)) (mayerVietorisInl I₁ I₂) (mayerVietorisSub I₁ I₂)
    hex hinj hsurj
  rwa [Ideal.depth_prod] at h

/-- Sharp Mayer–Vietoris depth formula when
`depth(S ⧸ (I₁ ⊔ I₂)) < depth(S ⧸ I₁) ⊓ depth(S ⧸ I₂)`. -/
theorem mvPolyGradedDepth_quotient_inf_eq_succ_of_lt {K : Type u} {σ : Type v} [Field K]
    (I₁ I₂ : Ideal (MvPolynomial σ K))
    (hlt : mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ (I₁ ⊔ I₂)) <
      mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I₁) ⊓
        mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I₂)) :
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ (I₁ ⊓ I₂)) =
      mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ (I₁ ⊔ I₂)) + 1 := by
  obtain ⟨hinj, hex, hsurj⟩ := exact_mayerVietoris I₁ I₂
  refine Ideal.depth_fst_eq_succ_of_lt_of_exact (coordVarIdeal K (Set.univ : Set σ))
    (mayerVietorisInl I₁ I₂) (mayerVietorisSub I₁ I₂) hex hinj hsurj ?_
  rwa [Ideal.depth_prod]

/-- Distributivity of arbitrary intersections of monomial ideals with binary ideal addition. -/
theorem iInf_sup_eq_of_isMonomialIdeal {R : Type*} [CommSemiring R] [Nontrivial R] {σ : Type*}
    {κ : Sort*} {I : κ → Ideal (MvPolynomial σ R)} {J : Ideal (MvPolynomial σ R)}
    (hI : ∀ k, IsMonomialIdeal (I k)) (hJ : IsMonomialIdeal J) :
    (⨅ k, I k) ⊔ J = ⨅ k, (I k ⊔ J) := by
  rw [((isMonomialIdeal_iInf hI).sup hJ).ext_iff (isMonomialIdeal_iInf fun k ↦ (hI k).sup hJ)]
  intro m
  rw [(isMonomialIdeal_iInf hI).monomial_mem_sup_iff hJ, Ideal.mem_iInf, Ideal.mem_iInf]
  have hor : (∀ k, monomial m (1 : R) ∈ I k) ∨ monomial m (1 : R) ∈ J ↔
      ∀ k, (monomial m (1 : R) ∈ I k ∨ monomial m (1 : R) ∈ J) := by
    by_cases hm : monomial m (1 : R) ∈ J <;> simp [hm]
  rw [hor]
  exact forall_congr' fun k ↦ ((hI k).monomial_mem_sup_iff hJ).symm

/-- Distributivity of finite intersections `⨅ i ∈ s, I i` of monomial ideals with `⊔ J`. -/
theorem biInf_sup_eq_of_isMonomialIdeal {R : Type*} [CommSemiring R] [Nontrivial R] {σ α : Type*}
    (s : Finset α) {I : α → Ideal (MvPolynomial σ R)} {J : Ideal (MvPolynomial σ R)}
    (hI : ∀ i ∈ s, IsMonomialIdeal (I i)) (hJ : IsMonomialIdeal J) :
    (⨅ i ∈ s, I i) ⊔ J = ⨅ i ∈ s, (I i ⊔ J) := by
  have heq1 : (⨅ i ∈ s, I i) = ⨅ x : {i // i ∈ s}, I x.1 := by simp [iInf_subtype]
  have heq2 : (⨅ i ∈ s, (I i ⊔ J)) = ⨅ x : {i // i ∈ s}, (I x.1 ⊔ J) := by simp [iInf_subtype]
  rw [heq1, heq2]; exact iInf_sup_eq_of_isMonomialIdeal (fun x ↦ hI x.1 x.2) hJ

end GradedDepthAPI

/-! ### 3. Lyubeznik's lower bound on graded depth -/

section LyubeznikBound

universe u v

private noncomputable def familyCoverNum {σ : Type*} {m : ℕ} (A : Fin m → Set σ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ ∃ J : Finset (Fin m), J.card = t ∧ (⋃ j ∈ J, A j) = ⋃ j, A j}

private lemma familyCoverNum_mem {σ : Type*} {m : ℕ} (hm : 1 ≤ m) (A : Fin m → Set σ) :
    1 ≤ familyCoverNum A ∧ ∃ J : Finset (Fin m),
      J.card = familyCoverNum A ∧ (⋃ j ∈ J, A j) = ⋃ j, A j := by
  exact Nat.sInf_mem (s := {t : ℕ | 1 ≤ t ∧ ∃ J : Finset (Fin m),
    J.card = t ∧ (⋃ j ∈ J, A j) = ⋃ j, A j}) ⟨m, hm, Finset.univ, by simp, by simp⟩

private lemma familyCoverNum_le {σ : Type*} {m : ℕ} {A : Fin m → Set σ} {t : ℕ} (ht : 1 ≤ t)
    (J : Finset (Fin m)) (hcard : J.card = t) (hcov : (⋃ j ∈ J, A j) = ⋃ j, A j) :
    familyCoverNum A ≤ t :=
  Nat.sInf_le ⟨ht, J, hcard, hcov⟩

private lemma familySize_le_mvPolyGradedDepth_quotient {K : Type u} {σ : Type v} [Field K]
    [Finite σ] :
    ∀ (m : ℕ), 1 ≤ m → ∀ (A : Fin m → Set σ),
      ((familyCoverNum A + Nat.card ↥(⋃ j : Fin m, A j)ᶜ - 1 : ℕ) : ℕ∞) ≤
        mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ ⨅ j : Fin m, coordVarIdeal K (A j))
  | 0, hm, _ => absurd hm (by omega)
  | 1, _, A => by
    have hcov1 : familyCoverNum A ≤ 1 :=
      familyCoverNum_le le_rfl {0} (by simp) (by ext x; simp)
    have h1 := (familyCoverNum_mem le_rfl A).1
    have hfv : familyCoverNum A = 1 := by omega
    have hiInf : (⨅ j : Fin 1, coordVarIdeal K (A j)) = coordVarIdeal K (A 0) := ciInf_unique
    have hunion : (⋃ j : Fin 1, A j) = A 0 := by ext x; simp
    rw [hfv, hunion, hiInf, mvPolyGradedDepth_quotient_coordVarIdeal]; simp
  | k + 2, _, A => by
    classical
    let m := k + 1
    have hm : 1 ≤ m := Nat.succ_pos k
    let A' : Fin m → Set σ := fun i ↦ A i.castSucc
    let B : Set σ := A (Fin.last m)
    let U : Set σ := ⋃ j : Fin (m + 1), A j
    let U' : Set σ := ⋃ i : Fin m, A' i
    have hU_eq : U = U' ∪ B := by
      ext x; simp only [U, U', B, A', Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ']
    let I' : Ideal (MvPolynomial σ K) := ⨅ i : Fin m, coordVarIdeal K (A' i)
    let P : Ideal (MvPolynomial σ K) := coordVarIdeal K B
    have hI_eq : (⨅ j : Fin (m + 1), coordVarIdeal K (A j)) = I' ⊓ P := by
      ext f
      simp only [Ideal.mem_iInf, Ideal.mem_inf, I', P, A', B, Fin.forall_fin_succ', and_comm]
    have hmap_union : ∀ J' : Finset (Fin m),
        (⋃ j ∈ J'.map Fin.castSuccEmb, A j) = ⋃ i ∈ J', A' i := fun J' ↦ by
      ext x; simp [A']
    rw [hI_eq]
    refine le_trans ?_ (le_mvPolyGradedDepth_quotient_inf I' P)
    refine le_inf (le_inf ?_ ?_) ?_
    · refine le_trans ?_ (familySize_le_mvPolyGradedDepth_quotient m hm A')
      rw [ENat.natCast_le_natCast]
      obtain ⟨h1', J', hJ'card, hJ'cov⟩ := familyCoverNum_mem hm A'
      by_cases hBU' : B ⊆ U'
      · have hUU' : U = U' := by rw [hU_eq, Set.union_eq_self_of_subset_right hBU']
        let J : Finset (Fin (m + 1)) := J'.map Fin.castSuccEmb
        have hcov : (⋃ j ∈ J, A j) = U := by
          rw [hmap_union, hJ'cov]; exact hUU'.symm
        have hv_le : familyCoverNum A ≤ familyCoverNum A' :=
          familyCoverNum_le h1' J (by simp [J, hJ'card]) hcov
        change familyCoverNum A + Nat.card ↥Uᶜ - 1 ≤ familyCoverNum A' + Nat.card ↥U'ᶜ - 1
        rw [hUU']; omega
      · obtain ⟨x₀, hxB, hxU'⟩ := Set.not_subset.mp hBU'
        let J : Finset (Fin (m + 1)) := insert (Fin.last m) (J'.map Fin.castSuccEmb)
        have hnotMem : Fin.last m ∉ J'.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
        have hJcard : J.card = familyCoverNum A' + 1 := by
          rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, hJ'card]
        have hcov : (⋃ j ∈ J, A j) = U := by
          rw [Finset.set_biUnion_insert, show A (Fin.last m) = B from rfl, hmap_union, hJ'cov,
            Set.union_comm]
          exact hU_eq.symm
        have hv_le := familyCoverNum_le (by omega) J hJcard hcov
        have hcompl_lt : Nat.card ↥Uᶜ < Nat.card ↥U'ᶜ := by
          have hsub : Uᶜ ⊂ U'ᶜ :=
            ⟨Set.compl_subset_compl.mpr (hU_eq ▸ Set.subset_union_left), fun h ↦
              (h hxU') (hU_eq ▸ Or.inr hxB)⟩
          have hlt_nc := Set.ncard_lt_ncard hsub (Set.toFinite _)
          rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hlt_nc
        change familyCoverNum A + Nat.card ↥Uᶜ - 1 ≤ familyCoverNum A' + Nat.card ↥U'ᶜ - 1
        omega
    · rw [show P = coordVarIdeal K B from rfl, mvPolyGradedDepth_quotient_coordVarIdeal,
        ENat.natCast_le_natCast]
      let D : Finset σ := (Set.toFinite (U \ B)).toFinset
      have hD_mem : ∀ x : ↥D, ∃ j : Fin (m + 1), x.1 ∈ A j := fun x ↦
        Set.mem_iUnion.mp ((Set.Finite.mem_toFinset _).mp x.2).1
      choose idx hidx using hD_mem
      let J : Finset (Fin (m + 1)) := insert (Fin.last m) (D.attach.image idx)
      have hJ_pos : 1 ≤ J.card := Finset.one_le_card.mpr ⟨Fin.last m, Finset.mem_insert_self _ _⟩
      have hJ_le : J.card ≤ 1 + D.card := by
        calc J.card ≤ 1 + (D.attach.image idx).card := by
              simpa [add_comm] using Finset.card_insert_le (Fin.last m) (D.attach.image idx)
          _ ≤ 1 + D.attach.card := Nat.add_le_add_left Finset.card_image_le 1
          _ = 1 + D.card := by simp
      have hJ_cov : (⋃ j ∈ J, A j) = U := by
        refine Set.Subset.antisymm (Set.iUnion₂_subset fun j _ ↦ Set.subset_iUnion A j)
          fun x hxU ↦ ?_
        by_cases hxB : x ∈ B
        · exact Set.mem_biUnion (Finset.mem_insert_self _ _) hxB
        · have hxD : x ∈ D := (Set.Finite.mem_toFinset _).mpr ⟨hxU, hxB⟩
          exact Set.mem_biUnion
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx (Finset.mem_attach D ⟨x, hxD⟩)))
            (hidx ⟨x, hxD⟩)
      have hv_le := (familyCoverNum_le hJ_pos J rfl hJ_cov).trans hJ_le
      have hBc : Nat.card ↥Bᶜ = Nat.card ↥Uᶜ + D.card := by
        have hBU : B ⊆ U := hU_eq ▸ Set.subset_union_right
        have hunion_compl : Bᶜ = Uᶜ ∪ (U \ B) := by
          ext x; have := @hBU x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]; tauto
        have hdisj : Disjoint Uᶜ (U \ B) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2.1
        have hncard := Set.ncard_union_eq hdisj (Set.toFinite Uᶜ) (Set.toFinite (U \ B))
        rw [← hunion_compl, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
          Set.ncard_eq_toFinset_card (U \ B) (Set.toFinite (U \ B))] at hncard
        exact hncard
      change familyCoverNum A + Nat.card ↥Uᶜ - 1 ≤ Nat.card ↥Bᶜ
      omega
    · let A'' : Fin m → Set σ := fun i ↦ A' i ∪ B
      have hsup_eq : I' ⊔ P = ⨅ i : Fin m, coordVarIdeal K (A'' i) := by
        change (⨅ i : Fin m, coordVarIdeal K (A' i)) ⊔ coordVarIdeal K B = _
        rw [iInf_sup_eq_of_isMonomialIdeal (fun i ↦ isMonomialIdeal_coordVarIdeal K (A' i))
          (isMonomialIdeal_coordVarIdeal K B)]
        exact iInf_congr fun i ↦ (coordVarIdeal_union K (A' i) B).symm
      have hU'' : (⋃ i : Fin m, A'' i) = U := by
        ext x
        rw [hU_eq]
        refine ⟨?_, ?_⟩
        · simp only [Set.mem_iUnion, A'', Set.mem_union, U']
          rintro ⟨i, hx | hx⟩
          · exact Or.inl ⟨i, hx⟩
          · exact Or.inr hx
        · simp only [Set.mem_union, Set.mem_iUnion, U', A'']
          rintro (⟨i, hx⟩ | hx)
          · exact ⟨i, Or.inl hx⟩
          · exact ⟨⟨0, hm⟩, Or.inr hx⟩
      rw [hsup_eq]
      have ih'' := familySize_le_mvPolyGradedDepth_quotient (K := K) m hm A''
      refine le_trans ?_ (by gcongr :
        ((familyCoverNum A'' + Nat.card ↥(⋃ j : Fin m, A'' j)ᶜ - 1 : ℕ) : ℕ∞) + 1 ≤
          mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ ⨅ j : Fin m, coordVarIdeal K (A'' j)) + 1)
      norm_cast
      obtain ⟨h1'', J'', hJ''card, hJ''cov⟩ := familyCoverNum_mem hm A''
      obtain ⟨i₀, hi₀⟩ := Finset.one_le_card.mp (hJ''card ▸ h1'')
      let J : Finset (Fin (m + 1)) := insert (Fin.last m) (J''.map Fin.castSuccEmb)
      have hnotMem : Fin.last m ∉ J''.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      have hJcard : J.card = familyCoverNum A'' + 1 := by
        rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, hJ''card]
      have hcov : (⋃ j ∈ J, A j) = U := by
        rw [Finset.set_biUnion_insert, show A (Fin.last m) = B from rfl, hmap_union, ← hU'',
          ← hJ''cov]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion, A'']
        refine ⟨?_, fun ⟨i, hi, hx⟩ ↦ hx.elim (fun hA' ↦ Or.inr ⟨i, hi, hA'⟩) Or.inl⟩
        rintro (hxB | ⟨i, hi, hxA'⟩)
        · exact ⟨i₀, hi₀, Or.inr hxB⟩
        · exact ⟨i, hi, Or.inl hxA'⟩
      have hv_le := familyCoverNum_le (by omega) J hJcard hcov
      rw [hU'']
      change familyCoverNum A + Nat.card ↥Uᶜ - 1 ≤
        (familyCoverNum A'' + Nat.card ↥Uᶜ - 1) + 1
      omega

/-- **Lyubeznik's Lower Bound (Quotient Form)**: for any proper squarefree monomial ideal `I ≠ ⊤`
over a field on finitely many variables, `monomialSize I ≤ mvPolyGradedDepth K σ (S ⧸ I)`. -/
theorem monomialSize_le_mvPolyGradedDepth_quotient {K : Type u} {σ : Type v} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I) (hI_top : I ≠ ⊤) :
    (monomialSize I : ℕ∞) ≤ mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I) := by
  classical
  have hfin : I.minimalPrimes.Finite := I.finite_minimalPrimes_of_isNoetherianRing
  have hne : I.minimalPrimes.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (mt (Ideal.minimalPrimes_eq_empty_iff I).mp hI_top)
  let Pset := hfin.toFinset
  have hPset_coe : (↑Pset : Set (Ideal (MvPolynomial σ K))) = I.minimalPrimes :=
    Set.Finite.coe_toFinset hfin
  have hs : 1 ≤ Fintype.card ↥Pset := by
    rw [Fintype.card_coe]
    exact Finset.one_le_card.mpr ((Set.Finite.toFinset_nonempty hfin).mpr hne)
  let eqv : Fin (Fintype.card ↥Pset) ≃ ↥Pset := (Fintype.equivFin ↥Pset).symm
  let A : Fin (Fintype.card ↥Pset) → Set σ := fun i ↦ {v : σ | (X v : MvPolynomial σ K) ∈ (eqv i).1}
  have hP_eq : ∀ i, (eqv i).1 = coordVarIdeal K (A i) := fun i ↦
    eq_coordVarIdeal_of_mem_minimalPrimes hI (hPset_coe ▸ (eqv i).2)
  have hirr : ∀ i j, i ≠ j → ¬ A i ⊆ A j := fun i j hij hsub ↦ by
    have hle : (eqv i).1 ≤ (eqv j).1 := hP_eq i ▸ hP_eq j ▸ coordVarIdeal_mono K hsub
    have hmin_i : (eqv i).1 ∈ I.minimalPrimes := hPset_coe ▸ (eqv i).2
    have hmin_j : (eqv j).1 ∈ I.minimalPrimes := hPset_coe ▸ (eqv j).2
    exact hij (eqv.injective (Subtype.ext (le_antisymm hle (hmin_j.2 hmin_i.1 hle))))
  have hI_eq : I = ⨅ i, coordVarIdeal K (A i) := by
    rw [← hI.isRadical.radical, ← Ideal.sInf_minimalPrimes, ← hPset_coe, sInf_eq_iInf]
    refine le_antisymm (le_iInf fun i ↦ hP_eq i ▸ iInf₂_le (eqv i).1 (eqv i).2)
      (le_iInf₂ fun P hP ↦ ?_)
    let i := eqv.symm ⟨P, hP⟩
    have hi : (eqv i).1 = P := congrArg Subtype.val (eqv.apply_symm_apply ⟨P, hP⟩)
    exact (iInf_le _ i).trans (by rw [← hP_eq i, hi])
  obtain ⟨hunion, hcov, _⟩ := minPrimeInvariants_iInf_coordVarIdeal (R := K) hirr
  rw [hI_eq, monomialSize_def, hunion, hcov]
  exact familySize_le_mvPolyGradedDepth_quotient _ hs A

/-- **Lyubeznik's Lower Bound (Ideal Form)**: for any proper nonzero squarefree monomial ideal `I`
over a field on finitely many variables, `1 + monomialSize I ≤ mvPolyGradedDepth K σ I`. -/
theorem one_add_monomialSize_le_mvPolyGradedDepth_ideal {K : Type u} {σ : Type v} [Field K]
    [Finite σ] {I : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I) (hI_bot : I ≠ ⊥)
    (hI_top : I ≠ ⊤) :
    1 + (monomialSize I : ℕ∞) ≤ mvPolyGradedDepth K σ I := by
  have hle := monomialSize_le_mvPolyGradedDepth_quotient hI hI_top
  rw [hI.isMonomialIdeal.mvPolyGradedDepth_eq_quotient_add_one hI_bot hI_top, add_comm]
  gcongr

/-- For a proper squarefree monomial ideal `I ≠ ⊤`, `monomialSize I = 0` iff
`I = coordVarIdeal K Set.univ`. -/
theorem monomialSize_eq_zero_iff {K : Type u} {σ : Type v} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I) (hI_top : I ≠ ⊤) :
    monomialSize I = 0 ↔ I = coordVarIdeal K (Set.univ : Set σ) := by
  classical
  refine ⟨fun h0 ↦ ?_, fun h_eq ↦ ?_⟩
  · have h1 := (one_le_minPrimeCoverNum_and_le_allCoverNum hI_top).1
    rw [monomialSize_def] at h0
    have hv1 : minPrimeCoverNum I = 1 := by omega
    have hcompl0 : Nat.card ↥(minPrimeVarUnion I)ᶜ = 0 := by omega
    have huniv : minPrimeVarUnion I = Set.univ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr (mt Set.compl_empty_iff.mp hne)
      have hpos : 0 < Nat.card ↥(minPrimeVarUnion I)ᶜ := @Nat.card_pos _ ⟨⟨x, hx⟩⟩ _
      omega
    have hfin : I.minimalPrimes.Finite := I.finite_minimalPrimes_of_isNoetherianRing
    have hne_min : I.minimalPrimes.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (mt (Ideal.minimalPrimes_eq_empty_iff I).mp hI_top)
    have hmem1 := Nat.sInf_mem (s := {t : ℕ | 1 ≤ t ∧ ∃ Ps : Finset (Ideal (MvPolynomial σ K)),
      (↑Ps : Set _) ⊆ I.minimalPrimes ∧ Ps.card = t ∧ ⨆ P ∈ Ps, P = sSup I.minimalPrimes})
      ⟨hfin.toFinset.card, Finset.one_le_card.mpr ((Set.Finite.toFinset_nonempty hfin).mpr
        hne_min), hfin.toFinset, (Set.Finite.coe_toFinset hfin).subset, rfl, by
        rw [sSup_eq_iSup]; simp⟩
    rw [← minPrimeCoverNum_def, hv1] at hmem1
    obtain ⟨_, Ps, hPs_sub, hPs_card, hPs_sup⟩ := hmem1
    obtain ⟨P, rfl⟩ := Finset.card_eq_one.mp hPs_card
    have hP_min : P ∈ I.minimalPrimes := hPs_sub (Finset.mem_coe.mpr (Finset.mem_singleton_self P))
    rw [Finset.iSup_singleton, sSup_minimalPrimes_eq_coordVarIdeal_minPrimeVarUnion hI, huniv]
      at hPs_sup
    subst hPs_sup
    refine le_antisymm (hI.isMonomialIdeal.le_coordVarIdeal_univ_iff_ne_top.mpr hI_top) ?_
    rw [← hI.isRadical.radical, ← Ideal.sInf_minimalPrimes]
    refine le_sInf fun Q hQ ↦ ?_
    have hQ_le : Q ≤ coordVarIdeal K (Set.univ : Set σ) := by
      rw [eq_coordVarIdeal_of_mem_minimalPrimes hI hQ]
      exact coordVarIdeal_mono K (Set.subset_univ _)
    exact hP_min.2 hQ.1 hQ_le
  · have h0 : mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I) = 0 := by
      rw [h_eq, mvPolyGradedDepth_quotient_coordVarIdeal_univ_eq_zero]
    have hle := monomialSize_le_mvPolyGradedDepth_quotient hI hI_top
    rw [h0] at hle
    simpa using hle

/-- For a proper squarefree monomial ideal `I ≠ ⊤`, `mvPolyGradedDepth K σ (S ⧸ I) = 0` iff
`I = coordVarIdeal K Set.univ`. -/
theorem mvPolyGradedDepth_quotient_eq_zero_iff {K : Type u} {σ : Type v} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I) (hI_top : I ≠ ⊤) :
    mvPolyGradedDepth K σ (MvPolynomial σ K ⧸ I) = 0 ↔
      I = coordVarIdeal K (Set.univ : Set σ) := by
  refine ⟨fun h0 ↦ ?_,
    fun h_eq ↦ h_eq ▸ mvPolyGradedDepth_quotient_coordVarIdeal_univ_eq_zero K σ⟩
  have hle := monomialSize_le_mvPolyGradedDepth_quotient hI hI_top
  rw [h0, nonpos_iff_eq_zero, Nat.cast_eq_zero] at hle
  exact (monomialSize_eq_zero_iff hI hI_top).mp hle

end LyubeznikBound

end MvPolynomial

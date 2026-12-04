module

public import PaperLib.Computability.ComputableStructure.Categoricity
public import PaperLib.Computability.TuringDegree.ConeAvoidance
public import Mathlib.Data.ENat.Lattice

import PaperLib.Computability.Halting.Completeness
import Mathlib.Data.Fintype.EquivFin
import TauCeti.Computability.RecursiveIn

/-!
# Isomorphism Spectra, Spectral Dimension, Computable Stability, and Uniform Categoricity

This module builds the spectral-dimension and uniformity layer of computable structure theory on
top of `PaperLib.Computability.ComputableStructure.Categoricity` and
`PaperLib.Computability.TuringDegree.ConeAvoidance`:

1. **Isomorphism spectra**: `isomorphismSpectrum L A B` (Turing degrees computing an isomorphism
   `A.carrier ≃[L] B.carrier`), upper-set closure, symmetry, reflexivity (`Set.univ`), total
   witnessing, computable-equivalence invariance, intersection formula for `categoricitySpectrum`,
   and the strong-degree characterization.
2. **Spectral dimension (`spectralDimension L M : ℕ∞`)**: finite spectral dimension
   `HasFiniteSpectralDimension L M k`, minimum dimension `spectralDimension`, exact `1`-dimension
   iff strong degree of categoricity, computable categoricity gives dimension `1`, the
   Bazhenov–Kalimullin–Yamaleev (2016) Theorem 3.1 (infinite spectral dimension yields a pair of
   computable copies whose isomorphism spectrum is not finitely generated), and the
   finite-automorphism corollary (`Infinite (M ≃[L] M)`).
3. **Computable stability**: `IsComputablyStable L M`, single-copy equivalence, implication to
   computable categoricity, and the separation `(ℕ, =)` (`Language.empty`) is computably
   categorical yet not computably stable.
4. **Uniform computable categoricity**: `IsUniformlyComputablyCategoricalIn L M d`,
   `uniformCategoricitySpectrum L M`, `IsDegreeOfUniformCategoricity L M d`, and sequence-uniform
   categoricity `IsUniformlyComputablyCategoricalWithin L M d C` with
   `IsUniformlyComputablyCategoricalIn.within` and
   `IsUniformlyComputablyCategoricalIn.mem_categoricitySpectrum`.

## Main declarations

- `PaperLib.FirstOrder.Language.isomorphismSpectrum`,
  `PaperLib.FirstOrder.Language.isomorphismSpectrum_symm`,
  `PaperLib.FirstOrder.Language.isomorphismSpectrum_self_eq_univ`,
  `PaperLib.FirstOrder.Language.categoricitySpectrum_eq_iInter_isomorphismSpectrum`,
  `PaperLib.FirstOrder.Language.isStrongDegreeOfCategoricity_iff_exists_isomorphismSpectrum`.
- `PaperLib.FirstOrder.Language.HasFiniteSpectralDimension`,
  `PaperLib.FirstOrder.Language.spectralDimension`,
  `PaperLib.FirstOrder.Language.one_le_spectralDimension`,
  `PaperLib.FirstOrder.Language.spectralDimension_eq_one_iff_isStrongDegreeOfCategoricity`,
  `PaperLib.FirstOrder.Language.infinite_equiv_of_infinite_spectralDimension`.
- `PaperLib.FirstOrder.Language.IsComputablyStable`,
  `PaperLib.FirstOrder.Language.not_isComputablyStable_nat_empty`.
- `PaperLib.FirstOrder.Language.IsUniformlyComputablyCategoricalIn`,
  `PaperLib.FirstOrder.Language.uniformCategoricitySpectrum`,
  `PaperLib.FirstOrder.Language.IsDegreeOfUniformCategoricity`,
  `PaperLib.FirstOrder.Language.IsUniformlyComputablyCategoricalWithin`.
-/

public section

open scoped Computability
open _root_.FirstOrder _root_.FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### 1. Isomorphism Spectra -/

section IsomorphismSpectra

/-- The **isomorphism spectrum** `isomorphismSpectrum L A B` of two computable copies `A, B` of
an `L`-structure: the set of Turing degrees computing an isomorphism `A.carrier ≃[L] B.carrier`. -/
@[expose]
def isomorphismSpectrum (L : Language.{0, 0}) [ComputableLanguage L]
    (A B : ComputableCopy L) : Set TuringDegree :=
  { d : TuringDegree | ∃ e : A.carrier ≃[L] B.carrier, A.isoDeg e ≤ d }

theorem isomorphismSpectrum_def (L : Language.{0, 0}) [ComputableLanguage L]
    (A B : ComputableCopy L) :
    isomorphismSpectrum L A B =
      { d : TuringDegree | ∃ e : A.carrier ≃[L] B.carrier, A.isoDeg e ≤ d } := rfl

@[grind =]
theorem mem_isomorphismSpectrum_iff (L : Language.{0, 0}) [ComputableLanguage L]
    (A B : ComputableCopy L) (d : TuringDegree) :
    d ∈ isomorphismSpectrum L A B ↔ ∃ e : A.carrier ≃[L] B.carrier, A.isoDeg e ≤ d :=
  Iff.rfl

theorem isUpperSet_isomorphismSpectrum (L : Language.{0, 0}) [ComputableLanguage L]
    (A B : ComputableCopy L) : IsUpperSet (isomorphismSpectrum L A B) :=
  fun _ _ hle ⟨e, he⟩ ↦ ⟨e, he.trans hle⟩

theorem isomorphismSpectrum_symm (L : Language.{0, 0}) [ComputableLanguage L]
    (A B : ComputableCopy L) :
    isomorphismSpectrum L B A = isomorphismSpectrum L A B := by
  ext d; simp only [mem_isomorphismSpectrum_iff]
  constructor
  · rintro ⟨e, he⟩; exact ⟨e.symm, by simpa using he⟩
  · rintro ⟨e, he⟩; exact ⟨e.symm, by simpa using he⟩

theorem isomorphismSpectrum_self_eq_univ (L : Language.{0, 0}) [ComputableLanguage L]
    (A : ComputableCopy L) : isomorphismSpectrum L A A = Set.univ := by
  ext d; simp only [mem_isomorphismSpectrum_iff, Set.mem_univ, iff_true]
  exact ⟨_root_.FirstOrder.Language.Equiv.refl L A.carrier, by simp⟩

theorem exists_isTotal_le_of_mem_isomorphismSpectrum (L : Language.{0, 0}) [ComputableLanguage L]
    (A B : ComputableCopy L) :
    ∀ d ∈ isomorphismSpectrum L A B,
      ∃ t ∈ isomorphismSpectrum L A B, t.IsTotal ∧ t ≤ d := by
  rintro d ⟨e, he⟩
  exact ⟨A.isoDeg e, ⟨e, le_rfl⟩, ComputableCopy.isoDeg_isTotal e, he⟩

theorem isomorphismSpectrum_eq_of_computable_equiv {L : Language.{0, 0}} [ComputableLanguage L]
    {A A' B B' : ComputableCopy L}
    (eA : A.carrier ≃[L] A'.carrier) (heA : A.isoDeg eA = ⊥)
    (eB : B.carrier ≃[L] B'.carrier) (heB : B.isoDeg eB = ⊥) :
    isomorphismSpectrum L A B = isomorphismSpectrum L A' B' := by
  let _ := A.str; let _ := A'.str; let _ := B.str; let _ := B'.str
  ext d; simp only [mem_isomorphismSpectrum_iff]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨eB.comp (e.comp eA.symm), ?_⟩
    have h1 : A'.isoDeg (eB.comp (e.comp eA.symm)) ≤
        A'.isoDeg (e.comp eA.symm) ⊔ B.isoDeg eB :=
      ComputableCopy.isoDeg_comp_le eB (e.comp eA.symm)
    have h2 : A'.isoDeg (e.comp eA.symm) ≤ A'.isoDeg eA.symm ⊔ A.isoDeg e :=
      ComputableCopy.isoDeg_comp_le e eA.symm
    have heAs : A'.isoDeg eA.symm = ⊥ := by simpa using heA
    rw [heB, sup_bot_eq] at h1
    rw [heAs, bot_sup_eq] at h2
    exact h1.trans (h2.trans he)
  · rintro ⟨e', he'⟩
    refine ⟨eB.symm.comp (e'.comp eA), ?_⟩
    have h1 : A.isoDeg (eB.symm.comp (e'.comp eA)) ≤
        A.isoDeg (e'.comp eA) ⊔ B'.isoDeg eB.symm :=
      ComputableCopy.isoDeg_comp_le eB.symm (e'.comp eA)
    have h2 : A.isoDeg (e'.comp eA) ≤ A.isoDeg eA ⊔ A'.isoDeg e' :=
      ComputableCopy.isoDeg_comp_le e' eA
    have heBs : B'.isoDeg eB.symm = ⊥ := by simpa using heB
    rw [heBs, sup_bot_eq] at h1
    rw [heA, bot_sup_eq] at h2
    exact h1.trans (h2.trans he')

theorem categoricitySpectrum_eq_iInter_isomorphismSpectrum (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [L.Structure M] :
    categoricitySpectrum L M =
      ⋂ (p : IsomorphicCopies L M × IsomorphicCopies L M),
        isomorphismSpectrum L p.1.1 p.2.1 := by
  ext d
  simp only [mem_categoricitySpectrum_iff, Set.mem_iInter, mem_isomorphismSpectrum_iff,
    Prod.forall]
  exact ⟨fun h A B ↦ h A.1 B.1 A.2 B.2,
    fun h A B hA hB ↦ h ⟨A, hA⟩ ⟨B, hB⟩⟩

theorem isStrongDegreeOfCategoricity_iff_exists_isomorphismSpectrum
    (L : Language.{0, 0}) [ComputableLanguage L] (M : Type*) [L.Structure M]
    (d : TuringDegree) :
    IsStrongDegreeOfCategoricity L M d ↔
      IsComputablyPresentable L M ∧ d ∈ categoricitySpectrum L M ∧
      ∃ A B : IsomorphicCopies L M, isomorphismSpectrum L A.1 B.1 = Set.Ici d := by
  constructor
  · rintro ⟨hd, A, B, hA, hB, hlow⟩
    refine ⟨⟨⟨A, hA⟩⟩, hd, ⟨A, hA⟩, ⟨B, hB⟩, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨e, he⟩ := (mem_isomorphismSpectrum_iff L A B x).mp hx
      exact (hlow e).trans he
    · intro x hx
      obtain ⟨e, he⟩ := (mem_categoricitySpectrum_iff L M d).mp hd A B hA hB
      exact ⟨e, he.trans hx⟩
  · rintro ⟨_, hd, A, B, hEq⟩
    refine ⟨hd, A.1, B.1, A.2, B.2, fun e ↦ ?_⟩
    have hmem : A.1.isoDeg e ∈ Set.Ici d := by
      rw [← hEq]; exact ⟨e, le_rfl⟩
    exact hmem

end IsomorphismSpectra

/-! ### 2. Spectral Dimension and Bazhenov–Kalimullin–Yamaleev (2016) -/

section SpectralDimension

/-- `M` has *finite spectral dimension `k`* if `1 ≤ k` and `categoricitySpectrum L M` is achieved
by a nonempty `Finset` of `k` pairs of computable copies of `M`. -/
@[expose]
def HasFiniteSpectralDimension (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (k : ℕ) : Prop :=
  1 ≤ k ∧
  ∃ S : Finset (IsomorphicCopies L M × IsomorphicCopies L M),
    S.Nonempty ∧ S.card = k ∧
    categoricitySpectrum L M = ⋂ p ∈ S, isomorphismSpectrum L p.1.1 p.2.1

theorem hasFiniteSpectralDimension_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (k : ℕ) :
    HasFiniteSpectralDimension L M k =
      (1 ≤ k ∧
        ∃ S : Finset (IsomorphicCopies L M × IsomorphicCopies L M),
          S.Nonempty ∧ S.card = k ∧
          categoricitySpectrum L M = ⋂ p ∈ S, isomorphismSpectrum L p.1.1 p.2.1) := rfl

/-- The **spectral dimension** `spectralDimension L M : ℕ∞` of a structure `M`, taking value `⊤`
when no finite family of pairs of computable copies witnesses `categoricitySpectrum L M`. -/
@[expose]
noncomputable def spectralDimension (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : ℕ∞ :=
  sInf { k : ℕ∞ | ∃ n : ℕ, k = n ∧ HasFiniteSpectralDimension L M n }

theorem spectralDimension_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    spectralDimension L M =
      sInf { k : ℕ∞ | ∃ n : ℕ, k = n ∧ HasFiniteSpectralDimension L M n } := rfl

theorem one_le_spectralDimension (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    1 ≤ spectralDimension L M := by
  rw [spectralDimension_def]
  refine le_sInf ?_
  rintro k ⟨n, rfl, hn⟩
  exact Nat.one_le_cast.mpr hn.1

theorem spectralDimension_le_of_hasFiniteSpectralDimension {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type*} [L.Structure M] {n : ℕ}
    (hn : HasFiniteSpectralDimension L M n) :
    spectralDimension L M ≤ n :=
  sInf_le (show (n : ℕ∞) ∈ { k : ℕ∞ | ∃ m : ℕ, k = m ∧ HasFiniteSpectralDimension L M m }
    from ⟨n, rfl, hn⟩)

theorem hasFiniteSpectralDimension_of_spectralDimension_eq_nat {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type*} [L.Structure M] {n : ℕ}
    (h : spectralDimension L M = n) :
    HasFiniteSpectralDimension L M n := by
  let S : Set ℕ∞ := { k : ℕ∞ | ∃ m : ℕ, k = m ∧ HasFiniteSpectralDimension L M m }
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    have htop : spectralDimension L M = ⊤ := by
      rw [spectralDimension_def]; change sInf S = ⊤; simp [hEmp]
    rw [htop] at h
    exact ENat.top_ne_natCast n h
  have hmem : (n : ℕ∞) ∈ S := by
    rw [← h]
    exact csInf_mem hS_ne
  obtain ⟨m, hm, hmFin⟩ := hmem
  obtain rfl : m = n := Nat.cast_injective hm.symm
  exact hmFin

theorem spectralDimension_eq_one_iff_hasFiniteSpectralDimension_one (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [L.Structure M] :
    spectralDimension L M = 1 ↔ HasFiniteSpectralDimension L M 1 := by
  constructor
  · intro h
    exact hasFiniteSpectralDimension_of_spectralDimension_eq_nat (n := 1) (by simpa using h)
  · intro h1
    have hle : spectralDimension L M ≤ 1 := by
      simpa using spectralDimension_le_of_hasFiniteSpectralDimension h1
    exact le_antisymm hle (one_le_spectralDimension L M)

theorem spectralDimension_eq_one_iff_isStrongDegreeOfCategoricity
    (L : Language.{0, 0}) [ComputableLanguage L] (M : Type*) [L.Structure M]
    (d : TuringDegree) (hd : IsDegreeOfCategoricity L M d) :
    spectralDimension L M = 1 ↔ IsStrongDegreeOfCategoricity L M d := by
  rw [spectralDimension_eq_one_iff_hasFiniteSpectralDimension_one,
    isStrongDegreeOfCategoricity_iff_exists_isomorphismSpectrum]
  have hcatEq : categoricitySpectrum L M = Set.Ici d :=
    (isDegreeOfCategoricity_iff_eq_Ici L M d).mp hd |>.2
  constructor
  · rintro ⟨_, S, _, hcard, hEq⟩
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    subst hp
    refine ⟨hd.1, hd.2.1, p.1, p.2, ?_⟩
    simpa [hcatEq] using hEq.symm
  · rintro ⟨_, _, A, B, hEq⟩
    refine ⟨le_rfl, {(A, B)}, Finset.singleton_nonempty _, Finset.card_singleton _, ?_⟩
    simp [hcatEq, hEq]

theorem isComputablyCategorical_spectralDimension_eq_one (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [L.Structure M]
    (hcat : IsComputablyCategorical L M) :
    spectralDimension L M = 1 := by
  have hdeg : IsDegreeOfCategoricity L M ⊥ := by
    rw [isDegreeOfCategoricity_iff_eq_Ici]
    refine ⟨hcat.1, Set.Subset.antisymm (fun x _ ↦ Set.mem_Ici.mpr bot_le) fun _ _ ↦ ?_⟩
    rw [mem_categoricitySpectrum_iff]
    intro B C hB hC
    obtain ⟨e, he⟩ := ((isComputablyCategorical_iff L M).mp hcat).2 B C hB hC
    exact ⟨e, he ▸ bot_le⟩
  have hstrong : IsStrongDegreeOfCategoricity L M ⊥ := by
    obtain ⟨A⟩ := hcat.1
    refine ⟨hdeg.2.1, A.1, A.1, A.2, A.2, fun _ ↦ bot_le⟩
  exact (spectralDimension_eq_one_iff_isStrongDegreeOfCategoricity L M ⊥ hdeg).mpr hstrong

private lemma countable_isomorphicCopies_prod (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    Countable (IsomorphicCopies L M × IsomorphicCopies L M) := inferInstance

/-- **Bazhenov–Kalimullin–Yamaleev (2016), Theorem 3.1**: if `M` has degree of categoricity `d`
and infinite spectral dimension (`spectralDimension L M = ⊤`), then there exists a pair of
computable copies `A, B` of `M` whose isomorphism spectrum `isomorphismSpectrum L A.1 B.1` is not
finitely generated. -/
theorem exists_computableCopy_not_isFinitelyGenerated_of_spectralDimension_eq_top
    (L : Language.{0, 0}) [ComputableLanguage L] (M : Type*) [L.Structure M]
    (d : TuringDegree) (hd : IsDegreeOfCategoricity L M d)
    (hdim : spectralDimension L M = ⊤) :
    ∃ A B : IsomorphicCopies L M,
      ¬ TuringDegree.IsFinitelyGenerated (isomorphismSpectrum L A.1 B.1) := by
  classical
  have : Nonempty (IsomorphicCopies L M) := hd.1
  have : Nonempty (IsomorphicCopies L M × IsomorphicCopies L M) :=
    ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩
  let _ : Countable (IsomorphicCopies L M × IsomorphicCopies L M) :=
    countable_isomorphicCopies_prod L M
  obtain ⟨f, hfSurj⟩ := exists_surjective_nat
    (IsomorphicCopies L M × IsomorphicCopies L M)
  let Z : ℕ → Set TuringDegree := fun i ↦ isomorphismSpectrum L (f i).1.1 (f i).2.1
  have htot : ∀ i, ∀ x ∈ Z i, ∃ t ∈ Z i, t.IsTotal ∧ t ≤ x :=
    fun i x hx ↦ exists_isTotal_le_of_mem_isomorphismSpectrum L (f i).1.1 (f i).2.1 x hx
  have hcatIci : categoricitySpectrum L M = Set.Ici d :=
    (isDegreeOfCategoricity_iff_eq_Ici L M d).mp hd |>.2
  have hinter : (⋂ i : ℕ, Z i) = Set.Ici d := by
    rw [← hcatIci, categoricitySpectrum_eq_iInter_isomorphismSpectrum]
    ext x; simp only [Set.mem_iInter, Z]
    exact ⟨fun h p ↦ let ⟨i, hi⟩ := hfSurj p; hi ▸ h i, fun h i ↦ h (f i)⟩
  have hinf : ∀ n : ℕ, (⋂ i ∈ Finset.range n, Z i) ≠ Set.Ici d := by
    intro n hEq
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.range_zero, Finset.notMem_empty, Set.iInter_of_empty,
        Set.iInter_univ] at hEq
      have hnot : ¬ (⊥ : TuringDegree) ∈ Set.Ici d := by
        intro hbot
        have hdbot : d = ⊥ := le_antisymm hbot bot_le
        subst hdbot
        have h1 : spectralDimension L M = 1 :=
          isComputablyCategorical_spectralDimension_eq_one L M ⟨hd.1, by
            simpa using (mem_categoricitySpectrum_iff L M ⊥).mp hd.2.1⟩
        rw [h1] at hdim
        exact absurd hdim (by simp)
      exact hnot (hEq ▸ Set.mem_univ ⊥)
    · let S : Finset (IsomorphicCopies L M × IsomorphicCopies L M) :=
        (Finset.range n).image f
      have hSne : S.Nonempty := ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩⟩
      have hS_eq : categoricitySpectrum L M = ⋂ p ∈ S, isomorphismSpectrum L p.1.1 p.2.1 := by
        rw [hcatIci, ← hEq]
        ext x
        simp only [Set.mem_iInter, S, Finset.mem_image, Finset.mem_range, forall_exists_index,
          and_imp, Z]
        exact ⟨fun h _ i hi hp ↦ hp ▸ h i hi, fun h i hi ↦ h (f i) i hi rfl⟩
      have hfin : HasFiniteSpectralDimension L M S.card :=
        ⟨Finset.one_le_card.mpr hSne, S, hSne, rfl, hS_eq⟩
      have hle : spectralDimension L M ≤ S.card :=
        spectralDimension_le_of_hasFiniteSpectralDimension hfin
      rw [hdim] at hle
      exact absurd hle (not_le_of_gt (ENat.natCast_lt_top S.card))
  obtain ⟨i, hi⟩ := TuringDegree.exists_not_isFinitelyGenerated_of_iInter_eq Z d htot hinter hinf
  exact ⟨(f i).1, (f i).2, hi⟩

/-- If `A` has finitely many automorphisms (`Finite (A.carrier ≃[L] A.carrier)`), then for every
isomorphic copy `B`, `A.carrier ≃[L] B.carrier` is finite and `isomorphismSpectrum L A B` is
finitely generated (a finite union of cones). -/
theorem isFinitelyGenerated_isomorphismSpectrum_of_finite_aut {L : Language.{0, 0}}
    [ComputableLanguage L] (A B : ComputableCopy L)
    (hFin : Finite (A.carrier ≃[L] A.carrier)) :
    Finite (A.carrier ≃[L] B.carrier) ∧
    TuringDegree.IsFinitelyGenerated (isomorphismSpectrum L A B) := by
  classical
  by_cases hne : Nonempty (A.carrier ≃[L] B.carrier)
  · obtain ⟨e₀⟩ := hne
    let emb : (A.carrier ≃[L] B.carrier) ≃ (A.carrier ≃[L] A.carrier) :=
      { toFun := fun e ↦ e₀.symm.comp e
        invFun := fun g ↦ e₀.comp g
        left_inv := fun e ↦ by ext x; simp
        right_inv := fun g ↦ by ext x; simp }
    have hFinB : Finite (A.carrier ≃[L] B.carrier) := Equiv.finite_iff emb |>.mpr hFin
    let _ : Fintype (A.carrier ≃[L] B.carrier) := Fintype.ofFinite _
    let X : Finset TuringDegree := Finset.univ.image (fun e : A.carrier ≃[L] B.carrier ↦ A.isoDeg e)
    refine ⟨hFinB, ?_⟩
    rw [TuringDegree.isFinitelyGenerated_iff]
    refine ⟨X, ?_⟩
    rw [TuringDegree.isGeneratedBy_iff]
    refine ⟨fun d hd ↦ ?_, Set.Subset.antisymm ?_ ?_⟩
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hd)
      exact ⟨e, le_rfl⟩
    · intro d ⟨e, he⟩
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_Ici, exists_prop, X, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨A.isoDeg e, ⟨e, rfl⟩, he⟩
    · intro d hd
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_Ici, exists_prop, X, Finset.mem_image,
        Finset.mem_univ, true_and] at hd
      obtain ⟨_, ⟨e, rfl⟩, he⟩ := hd
      exact ⟨e, he⟩
  · have hEmpB : IsEmpty (A.carrier ≃[L] B.carrier) := not_nonempty_iff.mp hne
    have hEmp : isomorphismSpectrum L A B = ∅ := by
      ext d; simp [mem_isomorphismSpectrum_iff, IsEmpty.exists_iff]
    exact ⟨Finite.of_subsingleton, hEmp ▸ TuringDegree.isFinitelyGenerated_empty⟩

/-- If `M` has degree of categoricity `d` and infinite spectral dimension
(`spectralDimension L M = ⊤`), then `M` has infinitely many automorphisms (`Infinite (M ≃[L] M)`).
-/
theorem infinite_equiv_of_infinite_spectralDimension (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [L.Structure M]
    (d : TuringDegree) (hd : IsDegreeOfCategoricity L M d)
    (hdim : spectralDimension L M = ⊤) :
    Infinite (M ≃[L] M) := by
  by_contra hnot
  have hFinM : Finite (M ≃[L] M) := not_infinite_iff_finite.mp hnot
  obtain ⟨A, B, hNotFG⟩ :=
    exists_computableCopy_not_isFinitelyGenerated_of_spectralDimension_eq_top
      L M d hd hdim
  obtain ⟨eA⟩ := A.2
  let eqAut : (A.1.carrier ≃[L] A.1.carrier) ≃ (M ≃[L] M) :=
    { toFun := fun f ↦ eA.symm.comp (f.comp eA)
      invFun := fun g ↦ eA.comp (g.comp eA.symm)
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp }
  have hFinA : Finite (A.1.carrier ≃[L] A.1.carrier) := (Equiv.finite_iff eqAut).mpr hFinM
  exact hNotFG (isFinitelyGenerated_isomorphismSpectrum_of_finite_aut A.1 B.1 hFinA).2

end SpectralDimension

/-! ### 3. Computable Stability -/

section ComputableStability

/-- A structure `M` is **computably stable** if it is computably presentable and *every*
isomorphism between *any* two computable copies of `M` is computable (`isoDeg = ⊥`). -/
@[expose]
def IsComputablyStable (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] : Prop :=
  IsComputablyPresentable L M ∧
  ∀ A B : IsomorphicCopies L M, ∀ e : A.1.carrier ≃[L] B.1.carrier, A.1.isoDeg e = ⊥

theorem isComputablyStable_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    IsComputablyStable L M =
      (IsComputablyPresentable L M ∧
        ∀ A B : IsomorphicCopies L M, ∀ e : A.1.carrier ≃[L] B.1.carrier, A.1.isoDeg e = ⊥) :=
  rfl

theorem isComputablyStable_iff_forall_from (L : Language.{0, 0}) [ComputableLanguage L]
    {M : Type*} [L.Structure M] (M₀ : IsomorphicCopies L M) :
    IsComputablyStable L M ↔
      ∀ B : IsomorphicCopies L M, ∀ e : M₀.1.carrier ≃[L] B.1.carrier, M₀.1.isoDeg e = ⊥ := by
  constructor
  · intro h B e; exact h.2 M₀ B e
  · intro h
    refine ⟨⟨M₀⟩, fun A B e ↦ ?_⟩
    obtain ⟨eA⟩ := A.2; obtain ⟨e₀⟩ := M₀.2
    let e0A : M₀.1.carrier ≃[L] A.1.carrier := eA.comp e₀.symm
    have he0A : M₀.1.isoDeg e0A = ⊥ := h A e0A
    have he0B : M₀.1.isoDeg (e.comp e0A) = ⊥ := h B (e.comp e0A)
    have hcomp : A.1.isoDeg ((e.comp e0A).comp e0A.symm) ≤
        A.1.isoDeg e0A.symm ⊔ M₀.1.isoDeg (e.comp e0A) :=
      ComputableCopy.isoDeg_comp_le (e.comp e0A) e0A.symm
    have hEq : (e.comp e0A).comp e0A.symm = e := by ext x; simp
    rw [hEq] at hcomp
    have hbot : A.1.isoDeg e0A.symm = ⊥ := by simpa using he0A
    rw [hbot, he0B, sup_bot_eq] at hcomp
    exact le_antisymm hcomp bot_le

theorem IsComputablyStable.isComputablyCategorical {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] (h : IsComputablyStable L M) :
    IsComputablyCategorical L M := by
  rw [isComputablyCategorical_iff]
  refine ⟨h.1, fun A B hA hB ↦ ?_⟩
  obtain ⟨eA⟩ := hA; obtain ⟨eB⟩ := hB
  exact ⟨eB.comp eA.symm, h.2 ⟨A, ⟨eA⟩⟩ ⟨B, ⟨eB⟩⟩ (eB.comp eA.symm)⟩

/-- For a computable `Primcodable` structure `M`, computable stability is equivalent to: every
isomorphism from `M` to any computable copy `B` is computable. -/
theorem isComputablyStable_iff_primcodable (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] [IsComputableStructure L M] :
    IsComputablyStable L M ↔
      ∀ (B : ComputableCopy L) (e : M ≃[L] B.carrier),
        codedMapDeg ⟨Encodable.encode, Encodable.encode_injective⟩
          ⟨Subtype.val, Subtype.val_injective⟩ e = ⊥ := by
  let M₀ : IsomorphicCopies L M :=
    ⟨ComputableCopy.ofPrimcodable L M, ⟨ComputableCopy.equivOfPrimcodable L M⟩⟩
  rw [isComputablyStable_iff_forall_from L M₀]
  let e₀ := ComputableCopy.equivOfPrimcodable L M
  have he₀ : codedMapDeg ⟨Encodable.encode, Encodable.encode_injective⟩
      ⟨Subtype.val, Subtype.val_injective⟩ e₀ = ⊥ :=
    ComputableCopy.codedMapDeg_equivOfPrimcodable M
  have he₀s : codedMapDeg ⟨Subtype.val, Subtype.val_injective⟩
      ⟨Encodable.encode, Encodable.encode_injective⟩ e₀.symm = ⊥ := by
    have hsym := codedMapDeg_symm (ι_M := ⟨Encodable.encode, Encodable.encode_injective⟩)
      (ι_N := ⟨Subtype.val, Subtype.val_injective⟩) e₀.toEquiv
      Primcodable.mem_range_encode.computablePred
      (by simpa using M₀.1.carrier_computable)
    exact hsym.trans he₀
  constructor
  · intro h B e
    have h1 := codedMapDeg_comp_le (ι_M := ⟨Encodable.encode, Encodable.encode_injective⟩)
      (ι_N := ⟨Subtype.val, Subtype.val_injective⟩)
      (ι_P := ⟨Subtype.val, Subtype.val_injective⟩) e₀ (e.comp e₀.symm)
    have hEqFun : (⇑(e.comp e₀.symm) ∘ ⇑e₀) = ⇑e := funext fun x ↦ by simp
    rw [hEqFun] at h1
    have h2 : M₀.1.isoDeg (e.comp e₀.symm) = ⊥ := h ⟨B, ⟨e⟩⟩ (e.comp e₀.symm)
    have h2' : codedMapDeg ⟨Subtype.val, Subtype.val_injective⟩
        ⟨Subtype.val, Subtype.val_injective⟩ (e.comp e₀.symm) = ⊥ := h2
    rw [he₀, h2', bot_sup_eq] at h1
    exact le_antisymm h1 bot_le
  · intro h B e
    have h1 := codedMapDeg_comp_le (ι_M := ⟨Subtype.val, Subtype.val_injective⟩)
      (ι_N := ⟨Encodable.encode, Encodable.encode_injective⟩)
      (ι_P := ⟨Subtype.val, Subtype.val_injective⟩) e₀.symm (e.comp e₀)
    have hEqFun : (⇑(e.comp e₀) ∘ ⇑e₀.symm) = ⇑e := funext fun x ↦ by simp
    rw [hEqFun] at h1
    have h2 : codedMapDeg ⟨Encodable.encode, Encodable.encode_injective⟩
        ⟨Subtype.val, Subtype.val_injective⟩ (e.comp e₀) = ⊥ := h B.1 (e.comp e₀)
    rw [he₀s, h2, bot_sup_eq] at h1
    exact le_antisymm h1 bot_le

section

/-- Canonical pure-equality `Language.empty`-structure on `ℕ`. -/
local instance natEmptyStructure : Language.empty.Structure ℕ :=
  _root_.FirstOrder.Language.emptyStructure

/-- `(ℕ, =)` (`Language.empty` on `ℕ`) is computably categorical yet **not** computably stable:
swapping pairs `(2 * k, 2 * k + 1)` where `k ∈ ∅'` yields a non-computable automorphism. -/
theorem not_isComputablyStable_nat_empty :
    ¬ IsComputablyStable Language.empty ℕ := by
  intro hstab
  have hbot := (isComputablyStable_iff_primcodable Language.empty ℕ).mp hstab
  let K : Set ℕ := (∅ : Set ℕ).jump
  let sw : ℕ ≃ ℕ :=
    { toFun := fun k ↦ by
        classical exact if k / 2 ∈ K then (if k % 2 = 0 then k + 1 else k - 1) else k
      invFun := fun k ↦ by
        classical exact if k / 2 ∈ K then (if k % 2 = 0 then k + 1 else k - 1) else k
      left_inv := fun k ↦ by
        classical
        by_cases hK : k / 2 ∈ K <;> simp only [hK, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one k with hm | hm
        · simp [hm, show (k + 1) / 2 = k / 2 by omega, hK, show (k + 1) % 2 ≠ 0 by omega]
        · have h0 : k % 2 ≠ 0 := by omega
          simp [h0, show (k - 1) / 2 = k / 2 by omega, hK, show (k - 1) % 2 = 0 by omega]
          omega
      right_inv := fun k ↦ by
        classical
        by_cases hK : k / 2 ∈ K <;> simp only [hK, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one k with hm | hm
        · simp [hm, show (k + 1) / 2 = k / 2 by omega, hK, show (k + 1) % 2 ≠ 0 by omega]
        · have h0 : k % 2 ≠ 0 := by omega
          simp [h0, show (k - 1) / 2 = k / 2 by omega, hK, show (k - 1) % 2 = 0 by omega]
          omega }
  let A := ComputableCopy.ofPrimcodable Language.empty ℕ
  let eA := ComputableCopy.equivOfPrimcodable Language.empty ℕ
  let swL : ℕ ≃[Language.empty] ℕ :=
    { toEquiv := sw, map_fun' := fun f ↦ Empty.elim f, map_rel' := fun r ↦ Empty.elim r }
  have hcomp_sw : Computable (sw : ℕ → ℕ) := by
    have hdeg := hbot A (eA.comp swL)
    rw [codedMapDeg_def, TuringDegree.ofFun_eq_bot_iff] at hdeg
    refine (Primrec.pred.to_comp.comp (hdeg.comp Computable.encode)).of_eq fun n ↦ ?_
    have happ := @codedMapFun_apply ℕ A.carrier
      ⟨Encodable.encode, Encodable.encode_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩
      (eA.comp swL) n
    dsimp only [Function.Embedding.coeFn_mk] at happ
    rw [happ]
    have hcoe : (eA (swL n) : ℕ) = sw n :=
      ComputableCopy.coe_equivOfPrimcodable_apply (L := Language.empty) (swL n)
    change ((eA (swL n) : ℕ) + 1).pred = sw n
    rw [hcoe]; simp
  have hK_comp : ComputablePred (· ∈ K) := by
    refine ((Primrec.eq.decide.to_comp.comp
      (hcomp_sw.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id))
      ((Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
        (Computable.const 1)))).computablePred_eq (Computable.const true)).of_eq fun k ↦ ?_
    classical
    dsimp only [sw]
    by_cases hk : k ∈ K <;> simp [hk, show (2 * k) / 2 = k by omega, show (2 * k) % 2 = 0 by omega]
  exact Set.not_computablePred_jump_empty hK_comp

end

end ComputableStability

/-! ### 4. Uniform Computable Categoricity and Uniform Categoricity Spectra -/

section UniformCategoricity

private lemma recursiveIn_comp_computable {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {O : Set (ℕ →. ℕ)} {g : β →. γ} {f : α → β}
    (hg : RecursiveIn O g) (hf : Computable f) : RecursiveIn O fun a ↦ g (f a) := by
  have hg' : Nat.RecursiveIn O fun n ↦
      Part.bind (Encodable.decode (α := β) n) fun b ↦ (g b).map Encodable.encode := hg
  have hf' : Nat.Partrec fun n ↦
      Part.bind (Encodable.decode (α := α) n) fun a ↦ Part.some (Encodable.encode (f a)) :=
    hf.partrec
  exact (Nat.RecursiveIn.comp hg' (Nat.Partrec.recursiveIn hf')).of_eq fun n ↦ by
    cases Encodable.decode (α := α) n <;> simp [Encodable.encodek]

private lemma recursiveIn_comp_computableIn {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {O : Set (ℕ →. ℕ)} {g : β →. γ} {f : α → β}
    (hg : RecursiveIn O g) (hf : ComputableIn O f) : RecursiveIn O fun a ↦ g (f a) := by
  have hg' : Nat.RecursiveIn O fun n ↦
      Part.bind (Encodable.decode (α := β) n) fun b ↦ (g b).map Encodable.encode := hg
  have hf' : Nat.RecursiveIn O fun n ↦
      Part.bind (Encodable.decode (α := α) n) fun a ↦ Part.some (Encodable.encode (f a)) := hf
  exact (Nat.RecursiveIn.comp hg' hf').of_eq fun n ↦ by
    cases Encodable.decode (α := α) n <;> simp [Encodable.encodek]

/-- A structure `M` is **uniformly `d`-computably categorical** if it is computably presentable
and for every (equivalently, some) computable copy `A` of `M`, there exist an oracle `O` of degree
`≤ d` and an `O`-partial recursive binary function `g : ℕ × ℕ →. ℕ` such that whenever `e` is a
code for the atomic diagram of a computable copy `B` of `M`, `a ↦ g (e, a.1)` is total on
`A.carrier` and gives an isomorphism `A.carrier ≃[L] B.carrier`. -/
@[expose]
def IsUniformlyComputablyCategoricalIn (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (d : TuringDegree) : Prop :=
  IsComputablyPresentable L M ∧
  ∀ A : IsomorphicCopies L M,
    ∃ O : ℕ →. ℕ, TuringDegree.ofPFun O ≤ d ∧
    ∃ g : ℕ × ℕ →. ℕ, RecursiveIn {O} g ∧
      ∀ (e : ℕ) (B : ComputableCopy L), Nonempty (M ≃[L] B.carrier) →
        (∀ c : ℕ, (Denumerable.ofNat Nat.Partrec.Code e).eval c =
          Part.some (B.diagram.indicator 1 c)) →
        ∃ ψ : A.1.carrier ≃[L] B.carrier, ∀ a : A.1.carrier, g (e, a.1) = Part.some (ψ a : ℕ)

theorem isUniformlyComputablyCategoricalIn_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (d : TuringDegree) :
    IsUniformlyComputablyCategoricalIn L M d =
      (IsComputablyPresentable L M ∧
        ∀ A : IsomorphicCopies L M,
          ∃ O : ℕ →. ℕ, TuringDegree.ofPFun O ≤ d ∧
          ∃ g : ℕ × ℕ →. ℕ, RecursiveIn {O} g ∧
            ∀ (e : ℕ) (B : ComputableCopy L), Nonempty (M ≃[L] B.carrier) →
              (∀ c : ℕ, (Denumerable.ofNat Nat.Partrec.Code e).eval c =
                Part.some (B.diagram.indicator 1 c)) →
              ∃ ψ : A.1.carrier ≃[L] B.carrier,
                ∀ a : A.1.carrier, g (e, a.1) = Part.some (ψ a : ℕ)) :=
  rfl

theorem IsUniformlyComputablyCategoricalIn.isComputablyPresentable {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type*} [L.Structure M] {d : TuringDegree}
    (h : IsUniformlyComputablyCategoricalIn L M d) :
    IsComputablyPresentable L M :=
  h.1

theorem isUniformlyComputablyCategoricalIn_iff_exists_copy (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [L.Structure M] (d : TuringDegree) :
    IsUniformlyComputablyCategoricalIn L M d ↔
      ∃ A : IsomorphicCopies L M,
        ∃ O : ℕ →. ℕ, TuringDegree.ofPFun O ≤ d ∧
        ∃ g : ℕ × ℕ →. ℕ, RecursiveIn {O} g ∧
          ∀ (e : ℕ) (B : ComputableCopy L), Nonempty (M ≃[L] B.carrier) →
            (∀ c : ℕ, (Denumerable.ofNat Nat.Partrec.Code e).eval c =
              Part.some (B.diagram.indicator 1 c)) →
            ∃ ψ : A.1.carrier ≃[L] B.carrier,
              ∀ a : A.1.carrier, g (e, a.1) = Part.some (ψ a : ℕ) := by
  classical
  constructor
  · intro h
    obtain ⟨A⟩ := h.1
    exact ⟨A, h.2 A⟩
  · rintro ⟨A₀, O, hO, g, hg, hspec⟩
    refine ⟨⟨A₀⟩, fun A ↦ ?_⟩
    have hchi : Computable (A.1.diagram.indicator 1 : ℕ → ℕ) :=
      (ComputablePred.ite (Computable.const 1) (Computable.const 0)
        A.1.computablePred_diagram).of_eq fun c ↦ by by_cases hc : c ∈ A.1.diagram <;> simp [hc]
    obtain ⟨cA, hcA⟩ := Nat.Partrec.Code.exists_code.mp hchi.partrec
    obtain ⟨φ, hφ⟩ := hspec (Encodable.encode cA) A.1 A.2 (fun n ↦ by simp [congrFun hcA n])
    have hφ_rec : RecursiveIn {O} (fun n : ℕ ↦ g (Encodable.encode cA, n)) :=
      recursiveIn_comp_computable hg ((Computable.const (Encodable.encode cA)).pair Computable.id)
    have hφ_deg : A₀.1.isoDeg φ ≤ TuringDegree.ofPFun O := by
      rw [ComputableCopy.isoDeg_def, codedMapDeg_def, TuringDegree.ofFun_le_ofPFun_iff]
      have htot : Nat.RecursiveIn {O} fun n : ℕ ↦
          bif decide (n ∈ A₀.1.carrier) then
            Part.map Nat.succ (g (Encodable.encode cA, n))
          else Part.some 0 := by
        have hrec := Nat.RecursiveIn.cond A₀.1.carrier_computable.decide.computableIn
          (hφ_rec.map_primrec Nat.Primrec.succ) Nat.Primrec.zero.recursiveIn
        simpa [Encodable.decode_nat, Encodable.encode_nat, Part.map_id'] using hrec
      refine htot.of_eq fun n ↦ ?_
      by_cases hn : n ∈ A₀.1.carrier
      · have happ := @codedMapFun_apply A₀.1.carrier A.1.carrier
          ⟨Subtype.val, Subtype.val_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩ φ ⟨n, hn⟩
        dsimp only [Function.Embedding.coeFn_mk] at happ
        simp [hn, hφ ⟨n, hn⟩, happ, Encodable.encode_nat]
      · simp [hn]
    have hφs_deg : A.1.isoDeg φ.symm ≤ TuringDegree.ofPFun O := by
      simpa [ComputableCopy.isoDeg_symm] using hφ_deg
    have hφs_comp : ComputableIn {O}
        (codedMapFun (⟨Subtype.val, Subtype.val_injective⟩ : A.1.carrier ↪ ℕ)
          (⟨Subtype.val, Subtype.val_injective⟩ : A₀.1.carrier ↪ ℕ) φ.symm) := by
      rw [ComputableCopy.isoDeg_def, codedMapDeg_def, TuringDegree.ofFun_le_ofPFun_iff] at hφs_deg
      exact hφs_deg
    let inv : ℕ → ℕ := fun n ↦
      (codedMapFun (⟨Subtype.val, Subtype.val_injective⟩ : A.1.carrier ↪ ℕ)
        (⟨Subtype.val, Subtype.val_injective⟩ : A₀.1.carrier ↪ ℕ) φ.symm n).pred
    have hinv : ComputableIn {O} inv := Primrec.pred.computableIn.comp hφs_comp
    have hpair : ComputableIn {O} fun p : ℕ × ℕ ↦ (p.1, inv p.2) :=
      Computable.fst.computableIn.pair (hinv.comp Computable.snd.computableIn)
    refine ⟨O, hO, fun p ↦ g (p.1, inv p.2), recursiveIn_comp_computableIn hg hpair,
      fun e B hB he ↦ ?_⟩
    obtain ⟨ψ, hψ⟩ := hspec e B hB he
    refine ⟨ψ.comp φ.symm, fun a ↦ ?_⟩
    have happ := @codedMapFun_apply A.1.carrier A₀.1.carrier
      ⟨Subtype.val, Subtype.val_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩ φ.symm a
    dsimp only [Function.Embedding.coeFn_mk] at happ
    have hinv_a : inv a.1 = (φ.symm a : ℕ) := by
      dsimp only [inv]
      change (codedMapFun ⟨Subtype.val, Subtype.val_injective⟩
        ⟨Subtype.val, Subtype.val_injective⟩ φ.symm a.1).pred = (φ.symm a : ℕ)
      rw [happ]; simp
    dsimp only
    rw [hinv_a]
    exact hψ (φ.symm a)

/-- For a computable `Primcodable` structure `M`, uniform `d`-computable categoricity is
equivalent to the existence of an oracle `O` of degree `≤ d` and an `O`-partial recursive
`g : ℕ × ℕ →. ℕ` uniform on codes of atomic diagrams of copies of `M`. -/
theorem isUniformlyComputablyCategoricalIn_iff_primcodable (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [Primcodable M] [L.Structure M]
    [IsComputableStructure L M] (d : TuringDegree) :
    IsUniformlyComputablyCategoricalIn L M d ↔
      ∃ O : ℕ →. ℕ, TuringDegree.ofPFun O ≤ d ∧
      ∃ g : ℕ × ℕ →. ℕ, RecursiveIn {O} g ∧
        ∀ (e : ℕ) (B : ComputableCopy L), Nonempty (M ≃[L] B.carrier) →
          (∀ c : ℕ, (Denumerable.ofNat Nat.Partrec.Code e).eval c =
            Part.some (B.diagram.indicator 1 c)) →
          ∃ ψ : M ≃[L] B.carrier, ∀ m : M, g (e, Encodable.encode m) = Part.some (ψ m : ℕ) := by
  let M₀ : IsomorphicCopies L M :=
    ⟨ComputableCopy.ofPrimcodable L M, ⟨ComputableCopy.equivOfPrimcodable L M⟩⟩
  let e₀ := ComputableCopy.equivOfPrimcodable L M
  constructor
  · intro h
    obtain ⟨O, hO, g, hg, hspec⟩ := h.2 M₀
    refine ⟨O, hO, g, hg, fun e B hB he ↦ ?_⟩
    obtain ⟨ψ, hψ⟩ := hspec e B hB he
    refine ⟨ψ.comp e₀, fun m ↦ ?_⟩
    have hcoe : (e₀ m : ℕ) = Encodable.encode m :=
      ComputableCopy.coe_equivOfPrimcodable_apply m
    rw [← hcoe]
    exact hψ (e₀ m)
  · rintro ⟨O, hO, g, hg, hspec⟩
    rw [isUniformlyComputablyCategoricalIn_iff_exists_copy]
    refine ⟨M₀, O, hO, g, hg, fun e B hB he ↦ ?_⟩
    obtain ⟨ψ, hψ⟩ := hspec e B hB he
    refine ⟨ψ.comp e₀.symm, fun a ↦ ?_⟩
    have henc : Encodable.encode (e₀.symm a) = a.1 :=
      (ComputableCopy.coe_equivOfPrimcodable_apply (L := L) (e₀.symm a)).symm.trans
        (congrArg Subtype.val (e₀.apply_symm_apply a))
    have hmem := hψ (e₀.symm a)
    rwa [henc] at hmem

theorem IsUniformlyComputablyCategoricalIn.mono {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [L.Structure M] {d₁ d₂ : TuringDegree}
    (hle : d₁ ≤ d₂) (h : IsUniformlyComputablyCategoricalIn L M d₁) :
    IsUniformlyComputablyCategoricalIn L M d₂ := by
  refine ⟨h.1, fun A ↦ ?_⟩
  obtain ⟨O, hO, g, hg, hspec⟩ := h.2 A
  exact ⟨O, hO.trans hle, g, hg, hspec⟩

/-- The **uniform categoricity spectrum** of a structure `M`. -/
@[expose]
def uniformCategoricitySpectrum (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    Set TuringDegree :=
  { d : TuringDegree | IsUniformlyComputablyCategoricalIn L M d }

theorem isUpperSet_uniformCategoricitySpectrum (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] :
    IsUpperSet (uniformCategoricitySpectrum L M) :=
  fun _ _ hle h ↦ h.mono hle

theorem uniformCategoricitySpectrum_eq_of_equiv {L : Language.{0, 0}} [ComputableLanguage L]
    {M N : Type*} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    uniformCategoricitySpectrum L M = uniformCategoricitySpectrum L N := by
  ext d
  simp only [uniformCategoricitySpectrum, Set.mem_ofPred_eq, isUniformlyComputablyCategoricalIn_def]
  have hPres : IsComputablyPresentable L M ↔ IsComputablyPresentable L N :=
    (isomorphicCopiesEquivOfEquiv e).nonempty_congr
  refine and_congr hPres ?_
  refine (isomorphicCopiesEquivOfEquiv e).forall_congr fun A ↦ ?_
  have hIso : ∀ B : ComputableCopy L, Nonempty (M ≃[L] B.carrier) ↔ Nonempty (N ≃[L] B.carrier) :=
    fun B ↦ ⟨fun ⟨f⟩ ↦ ⟨f.comp e.symm⟩, fun ⟨f⟩ ↦ ⟨f.comp e⟩⟩
  simp only [isomorphicCopiesEquivOfEquiv, hIso]
  exact Iff.rfl

/-- `d` is the **degree of uniform categoricity** of `M` if
`uniformCategoricitySpectrum L M = Set.Ici d`. -/
@[expose]
def IsDegreeOfUniformCategoricity (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (d : TuringDegree) : Prop :=
  d ∈ uniformCategoricitySpectrum L M ∧ ∀ c ∈ uniformCategoricitySpectrum L M, d ≤ c

theorem isDegreeOfUniformCategoricity_iff_eq_Ici (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [L.Structure M] (d : TuringDegree) :
    IsDegreeOfUniformCategoricity L M d ↔ uniformCategoricitySpectrum L M = Set.Ici d := by
  constructor
  · rintro ⟨hd, hmin⟩
    exact Set.Subset.antisymm (fun c hc ↦ hmin c hc)
      (fun c hc ↦ isUpperSet_uniformCategoricitySpectrum L M hc hd)
  · intro hEq
    exact ⟨by rw [hEq]; exact (le_rfl : d ≤ d), fun c hc ↦ by rw [hEq] at hc; exact hc⟩

/-- Sequence-uniform `d`-computable categoricity of a computable `Primcodable` structure `M`
within a sequence of computable copies `C : ℕ → ComputableCopy L`: `M` is computable and there
exist an oracle `O` of degree `≤ d` and a total `O`-computable map `h : ℕ × M → ℕ` such that for
each `i`, `h (i, ·)` is an isomorphism `M ≃[L] (C i).carrier`. -/
@[expose]
def IsUniformlyComputablyCategoricalWithin (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] (d : TuringDegree)
    (C : ℕ → ComputableCopy L) : Prop :=
  IsComputableStructure L M ∧
  ∃ O : ℕ →. ℕ, TuringDegree.ofPFun O ≤ d ∧
  ∃ h : ℕ → M → ℕ, ComputableIn {O} (fun p : ℕ × M ↦ h p.1 p.2) ∧
    ∀ i : ℕ, ∃ ψ : M ≃[L] (C i).carrier, ∀ m : M, (ψ m : ℕ) = h i m

theorem isUniformlyComputablyCategoricalWithin_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type*) [Primcodable M] [L.Structure M] (d : TuringDegree)
    (C : ℕ → ComputableCopy L) :
    IsUniformlyComputablyCategoricalWithin L M d C =
      (IsComputableStructure L M ∧
        ∃ O : ℕ →. ℕ, TuringDegree.ofPFun O ≤ d ∧
        ∃ h : ℕ → M → ℕ, ComputableIn {O} (fun p : ℕ × M ↦ h p.1 p.2) ∧
          ∀ i : ℕ, ∃ ψ : M ≃[L] (C i).carrier, ∀ m : M, (ψ m : ℕ) = h i m) :=
  rfl

theorem IsUniformlyComputablyCategoricalWithin.mono {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [Primcodable M] [L.Structure M] {d₁ d₂ : TuringDegree}
    {C : ℕ → ComputableCopy L} (hle : d₁ ≤ d₂)
    (h : IsUniformlyComputablyCategoricalWithin L M d₁ C) :
    IsUniformlyComputablyCategoricalWithin L M d₂ C := by
  obtain ⟨hM, O, hO, fn, hfn, hspec⟩ := h
  exact ⟨hM, O, hO.trans hle, fn, hfn, hspec⟩

/-- Every degree realizing uniform `d`-computable categoricity of a computable `Primcodable`
structure `M` also realizes `IsUniformlyComputablyCategoricalWithin` for any uniformly computable
sequence `C : ℕ → ComputableCopy L` of copies of `M`. -/
theorem IsUniformlyComputablyCategoricalIn.within {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type*} [Primcodable M] [L.Structure M] [hM : IsComputableStructure L M]
    {d : TuringDegree} (h : IsUniformlyComputablyCategoricalIn L M d)
    (C : ℕ → ComputableCopy L) (hIso : ∀ i : ℕ, Nonempty (M ≃[L] (C i).carrier))
    (hUnif : IsUniformlyComputableFamilyOn L Set.univ (fun i ↦ (C i).carrier)
      (fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩)) :
    IsUniformlyComputablyCategoricalWithin L M d C := by
  classical
  obtain ⟨O, hO, g, hg, hspec⟩ :=
    (isUniformlyComputablyCategoricalIn_iff_primcodable L M d).mp h
  obtain ⟨_, fCode, hfCode, hfSpec⟩ := (isUniformlyComputableFamilyOn_iff_exists_code Set.univ
    (fun i ↦ (C i).carrier) (fun _ ↦ ⟨Subtype.val, Subtype.val_injective⟩)).mp hUnif
  have hcode_fn : Computable fun p : ℕ × M ↦ (Encodable.encode (fCode p.1), Encodable.encode p.2) :=
    (Computable.encode.comp (hfCode.comp Computable.fst)).pair
      (Computable.encode.comp Computable.snd)
  have hg_rec : RecursiveIn {O} fun p : ℕ × M ↦
      g (Encodable.encode (fCode p.1), Encodable.encode p.2) :=
    recursiveIn_comp_computable hg hcode_fn
  let hOut : ℕ × M → ℕ := fun p ↦
    (g (Encodable.encode (fCode p.1), Encodable.encode p.2)).getOrElse 0
  have hh_spec : ∀ i : ℕ, ∃ ψ : M ≃[L] (C i).carrier,
      ∀ m : M, (ψ m : ℕ) = hOut (i, m) ∧
        g (Encodable.encode (fCode i), Encodable.encode m) = Part.some (ψ m : ℕ) := by
    intro i
    have hdiag : ∀ c : ℕ,
        (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode (fCode i))).eval c =
          Part.some ((C i).diagram.indicator 1 c) := fun c ↦ by
      rw [Denumerable.ofNat_encode]
      exact hfSpec i (Set.mem_univ i) c
    obtain ⟨ψ, hψ⟩ := hspec (Encodable.encode (fCode i)) (C i) (hIso i) hdiag
    refine ⟨ψ, fun m ↦ ⟨?_, hψ m⟩⟩
    dsimp only [hOut]
    rw [hψ m, Part.getOrElse_some]
  have hh_comp : ComputableIn {O} hOut :=
    hg_rec.of_eq_tot fun ⟨i, m⟩ ↦ by
      obtain ⟨ψ, hψ⟩ := hh_spec i
      rw [(hψ m).2, (hψ m).1]
      exact Part.mem_some _
  exact ⟨hM, O, hO, fun i m ↦ hOut (i, m), hh_comp, fun i ↦
    let ⟨ψ, hψ⟩ := hh_spec i
    ⟨ψ, fun m ↦ (hψ m).1⟩⟩

/-- Every degree in `uniformCategoricitySpectrum L M` lies in `categoricitySpectrum L M`. -/
theorem IsUniformlyComputablyCategoricalIn.mem_categoricitySpectrum {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type*} [L.Structure M]
    {d : TuringDegree} (h : IsUniformlyComputablyCategoricalIn L M d) :
    d ∈ categoricitySpectrum L M := by
  classical
  rw [mem_categoricitySpectrum_iff]
  intro A B hA hB
  obtain ⟨O, hO, g, hg, hspec⟩ := h.2 ⟨A, hA⟩
  have hchi : Computable (B.diagram.indicator 1 : ℕ → ℕ) :=
    (ComputablePred.ite (Computable.const 1) (Computable.const 0)
      B.computablePred_diagram).of_eq fun c ↦ by by_cases hc : c ∈ B.diagram <;> simp [hc]
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hchi.partrec
  obtain ⟨e, he⟩ := hspec (Encodable.encode c) B hB (fun n ↦ by simp [congrFun hc n])
  refine ⟨e, ?_⟩
  have hg_rec : RecursiveIn {O} (fun n : ℕ ↦ g (Encodable.encode c, n)) :=
    recursiveIn_comp_computable hg ((Computable.const (Encodable.encode c)).pair Computable.id)
  have he_deg : A.isoDeg e ≤ TuringDegree.ofPFun O := by
    rw [ComputableCopy.isoDeg_def, codedMapDeg_def, TuringDegree.ofFun_le_ofPFun_iff]
    have htot : Nat.RecursiveIn {O} fun n : ℕ ↦
        bif decide (n ∈ A.carrier) then
          Part.map Nat.succ (g (Encodable.encode c, n))
        else Part.some 0 := by
      have hrec := Nat.RecursiveIn.cond A.carrier_computable.decide.computableIn
        (hg_rec.map_primrec Nat.Primrec.succ) Nat.Primrec.zero.recursiveIn
      simpa [Encodable.decode_nat, Encodable.encode_nat, Part.map_id'] using hrec
    refine htot.of_eq fun n ↦ ?_
    by_cases hn : n ∈ A.carrier
    · have happ := @codedMapFun_apply A.carrier B.carrier
        ⟨Subtype.val, Subtype.val_injective⟩ ⟨Subtype.val, Subtype.val_injective⟩ e ⟨n, hn⟩
      dsimp only [Function.Embedding.coeFn_mk] at happ
      simp [hn, he ⟨n, hn⟩, happ, Encodable.encode_nat]
    · simp [hn]
  exact he_deg.trans hO

end UniformCategoricity

end PaperLib.FirstOrder.Language

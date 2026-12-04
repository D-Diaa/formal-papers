module

public import PaperLib.RingTheory.Ideal.ZIdeal
public import PaperLib.RingTheory.Ideal.KIdeal.Prime
public import Mathlib.Order.Irreducible
public import Mathlib.Order.ModularLattice

/-!
# $k$-Irreducible and $k$-Strongly Irreducible Ideals

This module develops irreducibility, strong irreducibility, finite irreducible decompositions,
minimal $k$-strongly irreducible overideals, and lattice-distributivity characterizations for
$k$-ideals (subtractive ideals) over semirings and commutative semirings, building on
`PaperLib.RingTheory.Ideal.ZIdeal` and `PaperLib.RingTheory.Ideal.KIdeal.Prime`:

1. **Irreducible and strongly irreducible ideals (`PaperLib.Ideal.IsIrreducible`,
   `PaperLib.Ideal.IsKIrreducible`, `PaperLib.Ideal.IsKStronglyIrreducible`,
   `PaperLib.Ideal.KIdeal.IsKIrreducible`, `PaperLib.Ideal.KIdeal.IsKStronglyIrreducible`)**:
   definitions, `_def`/`_iff` APIs, bridges to Mathlib's `InfIrred` and `InfPrime`, comparison
   with `Ideal.IsStronglyIrreducible`, and implications from $k$-maximal and $k$-prime ideals over
   commutative semirings.
2. **Elementwise criterion for $k$-strong irreducibility**: characterization via principal
   $k$-closures `kClosure (Ideal.span {a}) ⊓ kClosure (Ideal.span {b}) ≤ I` and via subtractive
   witness equations `x + r₁ * a = s₁ * a` and `x + r₂ * b = s₂ * b`.
3. **Irreducible intersections and weak Noetherian decompositions**: every $k$-ideal `I` equals
   the intersection of all $k$-irreducible ideals containing `I`, and over any weakly Noetherian
   semiring every $k$-ideal is a finite intersection of $k$-irreducible ideals.
4. **Splitting of $k$-primality**: over a commutative semiring, `PaperLib.Ideal.IsKPrime P` holds
   if and only if `PaperLib.Ideal.IsKSemiprime P ∧ PaperLib.Ideal.IsKStronglyIrreducible P`; in
   particular, for a $k$-strongly irreducible ideal `Q`, $k$-primality is equivalent to
   $k$-radicality (and to radicality).
5. **Minimal $k$-strongly irreducible overideals**: existence of minimal $k$-strongly irreducible
   overideals inside any $k$-strongly irreducible overideal (over arbitrary semirings) and over
   any proper $k$-ideal (over commutative semirings).
6. **Total order and distributivity characterizations**: every proper $k$-ideal is $k$-strongly
   irreducible if and only if `PaperLib.Ideal.KIdeal R` is totally ordered, and
   `PaperLib.Ideal.KIdeal R` is distributive (equivalently admits a `DistribLattice` structure
   extending its canonical lattice) if and only if every $k$-irreducible ideal of `R` is
   $k$-strongly irreducible.
7. **Semiring-equivalence transport and `ℕ` witnesses**: invariance under `RingEquiv`, together
   with separation witnesses on `ℕ` (`Ideal.span {(4 : ℕ)}` and `Ideal.span {(6 : ℕ)}`).

## Main declarations

* `PaperLib.Ideal.IsIrreducible`, `PaperLib.Ideal.isIrreducible_iff_infIrred`,
  `PaperLib.Ideal.IsKIrreducible`, `PaperLib.Ideal.IsKStronglyIrreducible`,
  `PaperLib.Ideal.IsStronglyIrreducible.isIrreducible`,
  `PaperLib.Ideal.isStronglyIrreducible_iff_infPrime`,
  `PaperLib.Ideal.IsStronglyIrreducible.isKStronglyIrreducible_of_isKIdeal`,
  `PaperLib.Ideal.IsKPrime.isKStronglyIrreducible`,
  `PaperLib.Ideal.IsKMaximal.isKStronglyIrreducible`.
* `PaperLib.Ideal.KIdeal.IsKIrreducible`, `PaperLib.Ideal.KIdeal.isKIrreducible_iff_infIrred`,
  `PaperLib.Ideal.KIdeal.isKIrreducible_iff_toIdeal`,
  `PaperLib.Ideal.KIdeal.IsKStronglyIrreducible`,
  `PaperLib.Ideal.KIdeal.isKStronglyIrreducible_iff_infPrime`,
  `PaperLib.Ideal.KIdeal.isKStronglyIrreducible_iff_toIdeal`,
  `PaperLib.Ideal.KIdeal.IsKPrime.isKStronglyIrreducible`,
  `PaperLib.Ideal.KIdeal.IsKMaximal.isKStronglyIrreducible`.
* `PaperLib.Ideal.isKStronglyIrreducible_iff_span_kClosure`,
  `PaperLib.Ideal.isKStronglyIrreducible_iff_elem`,
  `PaperLib.Ideal.KIdeal.isKStronglyIrreducible_iff_elem`.
* `PaperLib.Ideal.exists_isKIrreducible_le_notMem`, `PaperLib.Ideal.sInf_isKIrreducible_eq`,
  `PaperLib.Ideal.KIdeal.exists_isKIrreducible_le_notMem`,
  `PaperLib.Ideal.KIdeal.sInf_isKIrreducible_eq`,
  `PaperLib.Ring.IsWeaklyNoetherian.exists_finset_isKIrreducible_inf`,
  `PaperLib.Ring.IsWeaklyNoetherian.exists_finset_ideal_isKIrreducible_inf`.
* `PaperLib.Ideal.isKPrime_iff_isKSemiprime_and_isKStronglyIrreducible`,
  `PaperLib.Ideal.KIdeal.isKPrime_iff_isKSemiprime_and_isKStronglyIrreducible`,
  `PaperLib.Ideal.IsKStronglyIrreducible.isKPrime_iff_isKRadical`,
  `PaperLib.Ideal.KIdeal.IsKStronglyIrreducible.isKPrime_iff_isKRadical`.
* `PaperLib.Ideal.IsMinimalKStronglyIrreducible`,
  `PaperLib.Ideal.minimalKStronglyIrreducibles`,
  `PaperLib.Ideal.exists_minimalKStronglyIrreducible_le`,
  `PaperLib.Ideal.exists_le_isMinimalKStronglyIrreducible`,
  `PaperLib.Ideal.KIdeal.IsMinimalKStronglyIrreducible`,
  `PaperLib.Ideal.KIdeal.minimalKStronglyIrreducibles`,
  `PaperLib.Ideal.KIdeal.exists_minimalKStronglyIrreducible_le`,
  `PaperLib.Ideal.KIdeal.exists_le_isMinimalKStronglyIrreducible`.
* `PaperLib.Ideal.forall_isKStronglyIrreducible_iff_total`,
  `PaperLib.Ideal.KIdeal.forall_isKStronglyIrreducible_iff_total`,
  `PaperLib.Ideal.KIdeal.distrib_iff_forall_isKIrreducible_imp_isKStronglyIrreducible`,
  `PaperLib.Ideal.KIdeal.distribLattice_iff_forall_isKIrreducible_imp_isKStronglyIrreducible`,
  `PaperLib.Ideal.kIdeal_distrib_iff_forall_isKIrreducible_imp_isKStronglyIrreducible`.
* `PaperLib.RingEquiv.isKIdeal_map_iff`, `PaperLib.RingEquiv.isIrreducible_map_iff`,
  `PaperLib.RingEquiv.isKIrreducible_map_iff`,
  `PaperLib.RingEquiv.isKStronglyIrreducible_map_iff`,
  `PaperLib.Ideal.nat_isKStronglyIrreducible_span_four`,
  `PaperLib.Ideal.nat_isKIrreducible_span_four`,
  `PaperLib.Ideal.nat_not_isKSemiprime_span_four`,
  `PaperLib.Ideal.nat_not_isKIrreducible_span_six`.
-/

public section

namespace PaperLib

namespace Ideal

/-! ### 1. Irreducible and Strongly Irreducible Ideals -/

section IrreducibleSemiring

variable {R : Type*} [Semiring R]

/-- A left ideal `I : Ideal R` is *irreducible* if it is proper and whenever `A ⊓ B = I` for
left ideals `A, B : Ideal R`, one has `A = I` or `B = I`. -/
@[expose]
def IsIrreducible (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, A ⊓ B = I → A = I ∨ B = I

/-- Definitional unfolding of `PaperLib.Ideal.IsIrreducible`. -/
lemma isIrreducible_def (I : Ideal R) :
    IsIrreducible I ↔ I ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, A ⊓ B = I → A = I ∨ B = I :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Ideal.IsIrreducible`. -/
theorem isIrreducible_iff {I : Ideal R} :
    IsIrreducible I ↔ I ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, A ⊓ B = I → A = I ∨ B = I :=
  Iff.rfl

/-- Every irreducible ideal is proper. -/
theorem IsIrreducible.ne_top {I : Ideal R} (hI : IsIrreducible I) : I ≠ ⊤ :=
  hI.1

/-- If `I` is irreducible and `A ⊓ B = I`, then `A = I` or `B = I`. -/
theorem IsIrreducible.eq_or_eq {I A B : Ideal R} (hI : IsIrreducible I) (hAB : A ⊓ B = I) :
    A = I ∨ B = I :=
  hI.2 hAB

/-- The improper ideal `⊤` is not irreducible. -/
@[simp]
theorem not_isIrreducible_top : ¬ IsIrreducible (⊤ : Ideal R) :=
  fun h ↦ h.ne_top rfl

/-- `PaperLib.Ideal.IsIrreducible` coincides with order-theoretic inf-irreducibility `InfIrred` in
`Ideal R`. -/
theorem isIrreducible_iff_infIrred {I : Ideal R} : IsIrreducible I ↔ InfIrred I := by
  simp only [isIrreducible_iff, InfIrred, isMax_iff_eq_top]

/-- Strict-overideal characterization of `PaperLib.Ideal.IsIrreducible`. -/
theorem isIrreducible_iff_ne_top_and_lt {I : Ideal R} :
    IsIrreducible I ↔ I ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, I < A → I < B → A ⊓ B ≠ I := by
  refine and_congr_right fun _ ↦ ⟨fun h A B hIA hIB hAB ↦ ?_, fun h A B hAB ↦ ?_⟩
  · rcases h hAB with rfl | rfl
    · exact hIA.ne rfl
    · exact hIB.ne rfl
  · by_contra! hne
    have hIA : I < A := lt_of_le_of_ne (hAB ▸ inf_le_left) hne.1.symm
    have hIB : I < B := lt_of_le_of_ne (hAB ▸ inf_le_right) hne.2.symm
    exact h hIA hIB hAB

/-- If an irreducible ideal `I` equals a finite infimum `s.inf f`, then `f i = I` for some
`i ∈ s`. -/
theorem IsIrreducible.finset_inf_eq {ι : Type*} {s : Finset ι} {f : ι → Ideal R} {I : Ideal R}
    (hI : IsIrreducible I) (hs : s.inf f = I) : ∃ i ∈ s, f i = I :=
  (isIrreducible_iff_infIrred.mp hI).finset_inf_eq hs

/-- A left ideal `I : Ideal R` is *$k$-irreducible* if it is a proper $k$-ideal such that
whenever `A ⊓ B = I` for $k$-ideals `A, B : Ideal R`, one has `A = I` or `B = I`. -/
@[expose]
def IsKIrreducible (I : Ideal R) : Prop :=
  IsKIdeal I ∧ I ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, IsKIdeal A → IsKIdeal B → A ⊓ B = I → A = I ∨ B = I

/-- Definitional unfolding of `PaperLib.Ideal.IsKIrreducible`. -/
lemma isKIrreducible_def (I : Ideal R) :
    IsKIrreducible I ↔
      IsKIdeal I ∧ I ≠ ⊤ ∧
        ∀ ⦃A B : Ideal R⦄, IsKIdeal A → IsKIdeal B → A ⊓ B = I → A = I ∨ B = I :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Ideal.IsKIrreducible`. -/
theorem isKIrreducible_iff {I : Ideal R} :
    IsKIrreducible I ↔
      IsKIdeal I ∧ I ≠ ⊤ ∧
        ∀ ⦃A B : Ideal R⦄, IsKIdeal A → IsKIdeal B → A ⊓ B = I → A = I ∨ B = I :=
  Iff.rfl

/-- Every $k$-irreducible ideal is a $k$-ideal. -/
theorem IsKIrreducible.isKIdeal {I : Ideal R} (hI : IsKIrreducible I) : IsKIdeal I :=
  hI.1

/-- Every $k$-irreducible ideal is proper. -/
theorem IsKIrreducible.ne_top {I : Ideal R} (hI : IsKIrreducible I) : I ≠ ⊤ :=
  hI.2.1

/-- If `I` is $k$-irreducible and `A, B` are $k$-ideals with `A ⊓ B = I`, then `A = I` or
`B = I`. -/
theorem IsKIrreducible.eq_or_eq {I A B : Ideal R} (hI : IsKIrreducible I) (hA : IsKIdeal A)
    (hB : IsKIdeal B) (hAB : A ⊓ B = I) : A = I ∨ B = I :=
  hI.2.2 hA hB hAB

/-- The improper ideal `⊤` is not $k$-irreducible. -/
@[simp]
theorem not_isKIrreducible_top : ¬ IsKIrreducible (⊤ : Ideal R) :=
  fun h ↦ h.ne_top rfl

/-- Any irreducible ideal that is a $k$-ideal is $k$-irreducible. (The converse fails in general
commutative semirings.) -/
theorem IsIrreducible.isKIrreducible_of_isKIdeal {I : Ideal R} (hI : IsIrreducible I)
    (hIk : IsKIdeal I) : IsKIrreducible I :=
  ⟨hIk, hI.ne_top, fun _ _ _ _ hAB ↦ hI.eq_or_eq hAB⟩

/-- Strict-overideal characterization of `PaperLib.Ideal.IsKIrreducible`. -/
theorem isKIrreducible_iff_ne_top_and_lt {I : Ideal R} :
    IsKIrreducible I ↔
      IsKIdeal I ∧ I ≠ ⊤ ∧
        ∀ ⦃A B : Ideal R⦄, IsKIdeal A → IsKIdeal B → I < A → I < B → A ⊓ B ≠ I := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h A B hA hB hIA hIB hAB ↦ ?_, fun h A B hA hB hAB ↦ ?_⟩
  · rcases h hA hB hAB with rfl | rfl
    · exact hIA.ne rfl
    · exact hIB.ne rfl
  · by_contra! hne
    have hIA : I < A := lt_of_le_of_ne (hAB ▸ inf_le_left) hne.1.symm
    have hIB : I < B := lt_of_le_of_ne (hAB ▸ inf_le_right) hne.2.symm
    exact h hA hB hIA hIB hAB

/-- A left ideal `I : Ideal R` is *$k$-strongly irreducible* if it is a proper $k$-ideal such that
`A ⊓ B ≤ I` implies `A ≤ I` or `B ≤ I` for all $k$-ideals `A, B : Ideal R`. -/
@[expose]
def IsKStronglyIrreducible (I : Ideal R) : Prop :=
  IsKIdeal I ∧ I ≠ ⊤ ∧ ∀ ⦃A B : Ideal R⦄, IsKIdeal A → IsKIdeal B → A ⊓ B ≤ I → A ≤ I ∨ B ≤ I

/-- Definitional unfolding of `PaperLib.Ideal.IsKStronglyIrreducible`. -/
lemma isKStronglyIrreducible_def (I : Ideal R) :
    IsKStronglyIrreducible I ↔
      IsKIdeal I ∧ I ≠ ⊤ ∧
        ∀ ⦃A B : Ideal R⦄, IsKIdeal A → IsKIdeal B → A ⊓ B ≤ I → A ≤ I ∨ B ≤ I :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Ideal.IsKStronglyIrreducible`. -/
theorem isKStronglyIrreducible_iff {I : Ideal R} :
    IsKStronglyIrreducible I ↔
      IsKIdeal I ∧ I ≠ ⊤ ∧
        ∀ ⦃A B : Ideal R⦄, IsKIdeal A → IsKIdeal B → A ⊓ B ≤ I → A ≤ I ∨ B ≤ I :=
  Iff.rfl

/-- Every $k$-strongly irreducible ideal is a $k$-ideal. -/
theorem IsKStronglyIrreducible.isKIdeal {I : Ideal R} (hI : IsKStronglyIrreducible I) :
    IsKIdeal I :=
  hI.1

/-- Every $k$-strongly irreducible ideal is proper. -/
theorem IsKStronglyIrreducible.ne_top {I : Ideal R} (hI : IsKStronglyIrreducible I) : I ≠ ⊤ :=
  hI.2.1

/-- If `I` is $k$-strongly irreducible and `A, B` are $k$-ideals with `A ⊓ B ≤ I`, then
`A ≤ I ∨ B ≤ I`. -/
theorem IsKStronglyIrreducible.inf_le {I A B : Ideal R} (hI : IsKStronglyIrreducible I)
    (hA : IsKIdeal A) (hB : IsKIdeal B) (hAB : A ⊓ B ≤ I) : A ≤ I ∨ B ≤ I :=
  hI.2.2 hA hB hAB

/-- For a $k$-strongly irreducible ideal `I` and $k$-ideals `A, B`, `A ⊓ B ≤ I` holds if and
only if `A ≤ I ∨ B ≤ I`. -/
theorem IsKStronglyIrreducible.inf_le_iff {I A B : Ideal R} (hI : IsKStronglyIrreducible I)
    (hA : IsKIdeal A) (hB : IsKIdeal B) : A ⊓ B ≤ I ↔ A ≤ I ∨ B ≤ I :=
  ⟨hI.inf_le hA hB, fun h ↦ h.elim (inf_le_left.trans) (inf_le_right.trans)⟩

/-- The improper ideal `⊤` is not $k$-strongly irreducible. -/
@[simp]
theorem not_isKStronglyIrreducible_top : ¬ IsKStronglyIrreducible (⊤ : Ideal R) :=
  fun h ↦ h.ne_top rfl

/-- Every $k$-strongly irreducible ideal is $k$-irreducible. -/
theorem IsKStronglyIrreducible.isKIrreducible {I : Ideal R} (hI : IsKStronglyIrreducible I) :
    IsKIrreducible I :=
  ⟨hI.isKIdeal, hI.ne_top, fun _ _ hA hB hAB ↦
    (hI.inf_le hA hB hAB.le).imp
      (fun h ↦ le_antisymm h (hAB ▸ inf_le_left))
      (fun h ↦ le_antisymm h (hAB ▸ inf_le_right))⟩

end IrreducibleSemiring

section IrreducibleCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Every strongly irreducible ideal of a commutative semiring is irreducible. -/
theorem IsStronglyIrreducible.isIrreducible {I : Ideal R} (hI : I.IsStronglyIrreducible) :
    IsIrreducible I :=
  ⟨hI.ne_top, fun _ _ hAB ↦
    (hI.inf_le hAB.le).imp
      (fun h ↦ le_antisymm h (hAB ▸ inf_le_left))
      (fun h ↦ le_antisymm h (hAB ▸ inf_le_right))⟩

/-- `Ideal.IsStronglyIrreducible` coincides with order-theoretic inf-primality `InfPrime` in
`Ideal R`. -/
theorem isStronglyIrreducible_iff_infPrime {I : Ideal R} :
    I.IsStronglyIrreducible ↔ InfPrime I := by
  simp only [_root_.Ideal.isStronglyIrreducible_iff, InfPrime, isMax_iff_eq_top]

/-- Any strongly irreducible ideal that is a $k$-ideal is $k$-strongly irreducible. (The converse
fails in general commutative semirings.) -/
theorem IsStronglyIrreducible.isKStronglyIrreducible_of_isKIdeal {I : Ideal R}
    (hI : I.IsStronglyIrreducible) (hIk : IsKIdeal I) : IsKStronglyIrreducible I :=
  ⟨hIk, hI.ne_top, fun _ _ _ _ hAB ↦ hI.inf_le hAB⟩

/-- Over a commutative semiring, every $k$-prime ideal is $k$-strongly irreducible. -/
theorem IsKPrime.isKStronglyIrreducible {P : Ideal R} (hP : IsKPrime P) :
    IsKStronglyIrreducible P :=
  IsStronglyIrreducible.isKStronglyIrreducible_of_isKIdeal
    hP.isPrime.isStronglyIrreducible hP.isKIdeal

/-- Over a commutative semiring, every $k$-maximal ideal is $k$-strongly irreducible. -/
theorem IsKMaximal.isKStronglyIrreducible {M : Ideal R} (hM : IsKMaximal M) :
    IsKStronglyIrreducible M :=
  hM.isKPrime.isKStronglyIrreducible

end IrreducibleCommSemiring

namespace KIdeal

section Semiring

variable {R : Type*} [Semiring R]

/-- A bundled $k$-ideal `I : KIdeal R` is *$k$-irreducible* if `I ≠ ⊤` and `A ⊓ B = I` implies
`A = I` or `B = I` for all `A, B : KIdeal R`. -/
@[expose]
def IsKIrreducible (I : KIdeal R) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃A B : KIdeal R⦄, A ⊓ B = I → A = I ∨ B = I

/-- Definitional unfolding of `PaperLib.Ideal.KIdeal.IsKIrreducible`. -/
lemma isKIrreducible_def (I : KIdeal R) :
    I.IsKIrreducible ↔ I ≠ ⊤ ∧ ∀ ⦃A B : KIdeal R⦄, A ⊓ B = I → A = I ∨ B = I :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Ideal.KIdeal.IsKIrreducible`. -/
theorem isKIrreducible_iff {I : KIdeal R} :
    I.IsKIrreducible ↔ I ≠ ⊤ ∧ ∀ ⦃A B : KIdeal R⦄, A ⊓ B = I → A = I ∨ B = I :=
  Iff.rfl

/-- Every bundled $k$-irreducible ideal is proper. -/
theorem IsKIrreducible.ne_top {I : KIdeal R} (hI : I.IsKIrreducible) : I ≠ ⊤ :=
  hI.1

/-- If `I` is bundled $k$-irreducible and `A ⊓ B = I`, then `A = I` or `B = I`. -/
theorem IsKIrreducible.eq_or_eq {I A B : KIdeal R} (hI : I.IsKIrreducible) (hAB : A ⊓ B = I) :
    A = I ∨ B = I :=
  hI.2 hAB

/-- The improper bundled $k$-ideal `⊤` is not $k$-irreducible. -/
@[simp]
theorem not_isKIrreducible_top : ¬ (⊤ : KIdeal R).IsKIrreducible :=
  fun h ↦ h.ne_top rfl

/-- `PaperLib.Ideal.KIdeal.IsKIrreducible` coincides with order-theoretic inf-irreducibility
`InfIrred` in `KIdeal R`. -/
theorem isKIrreducible_iff_infIrred {I : KIdeal R} : I.IsKIrreducible ↔ InfIrred I := by
  simp only [isKIrreducible_iff, InfIrred, isMax_iff_eq_top]

/-- Strict-overideal characterization of `PaperLib.Ideal.KIdeal.IsKIrreducible`. -/
theorem isKIrreducible_iff_ne_top_and_lt {I : KIdeal R} :
    I.IsKIrreducible ↔ I ≠ ⊤ ∧ ∀ ⦃A B : KIdeal R⦄, I < A → I < B → A ⊓ B ≠ I := by
  refine and_congr_right fun _ ↦ ⟨fun h A B hIA hIB hAB ↦ ?_, fun h A B hAB ↦ ?_⟩
  · rcases h hAB with rfl | rfl
    · exact hIA.ne rfl
    · exact hIB.ne rfl
  · by_contra! hne
    have hIA : I < A := lt_of_le_of_ne (hAB ▸ inf_le_left) hne.1.symm
    have hIB : I < B := lt_of_le_of_ne (hAB ▸ inf_le_right) hne.2.symm
    exact h hIA hIB hAB

/-- A bundled $k$-ideal `I : KIdeal R` is $k$-irreducible iff `I.toIdeal` is $k$-irreducible. -/
theorem isKIrreducible_iff_toIdeal {I : KIdeal R} :
    I.IsKIrreducible ↔ Ideal.IsKIrreducible I.toIdeal :=
  ⟨fun ⟨hne, h⟩ ↦ ⟨I.isKIdeal', fun htop ↦ hne (toIdeal_inj.mp htop),
      fun A B hAk hBk hAB ↦ (h (A := ⟨A, hAk⟩) (B := ⟨B, hBk⟩)
        (toIdeal_injective hAB)).imp (congrArg toIdeal) (congrArg toIdeal)⟩,
   fun ⟨_, hne, h⟩ ↦ ⟨fun htop ↦ hne (congrArg toIdeal htop),
      fun A B hAB ↦ (h A.isKIdeal' B.isKIdeal' (congrArg toIdeal hAB)).imp
        (fun hA ↦ toIdeal_injective hA) (fun hB ↦ toIdeal_injective hB)⟩⟩

/-- Underlying-ideal projection of `PaperLib.Ideal.KIdeal.IsKIrreducible`. -/
theorem IsKIrreducible.toIdeal {I : KIdeal R} (hI : I.IsKIrreducible) :
    Ideal.IsKIrreducible I.toIdeal :=
  isKIrreducible_iff_toIdeal.mp hI

/-- If a bundled $k$-irreducible ideal `I` equals `s.inf f`, then `f i = I` for some `i ∈ s`. -/
theorem IsKIrreducible.finset_inf_eq {ι : Type*} {s : Finset ι} {f : ι → KIdeal R} {I : KIdeal R}
    (hI : I.IsKIrreducible) (hs : s.inf f = I) : ∃ i ∈ s, f i = I :=
  (isKIrreducible_iff_infIrred.mp hI).finset_inf_eq hs

/-- A bundled $k$-ideal `I : KIdeal R` is *$k$-strongly irreducible* if `I ≠ ⊤` and `A ⊓ B ≤ I`
implies `A ≤ I` or `B ≤ I` for all `A, B : KIdeal R`. -/
@[expose]
def IsKStronglyIrreducible (I : KIdeal R) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃A B : KIdeal R⦄, A ⊓ B ≤ I → A ≤ I ∨ B ≤ I

/-- Definitional unfolding of `PaperLib.Ideal.KIdeal.IsKStronglyIrreducible`. -/
lemma isKStronglyIrreducible_def (I : KIdeal R) :
    I.IsKStronglyIrreducible ↔ I ≠ ⊤ ∧ ∀ ⦃A B : KIdeal R⦄, A ⊓ B ≤ I → A ≤ I ∨ B ≤ I :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Ideal.KIdeal.IsKStronglyIrreducible`. -/
theorem isKStronglyIrreducible_iff {I : KIdeal R} :
    I.IsKStronglyIrreducible ↔ I ≠ ⊤ ∧ ∀ ⦃A B : KIdeal R⦄, A ⊓ B ≤ I → A ≤ I ∨ B ≤ I :=
  Iff.rfl

/-- Every bundled $k$-strongly irreducible ideal is proper. -/
theorem IsKStronglyIrreducible.ne_top {I : KIdeal R} (hI : I.IsKStronglyIrreducible) : I ≠ ⊤ :=
  hI.1

/-- If `I` is bundled $k$-strongly irreducible and `A ⊓ B ≤ I`, then `A ≤ I` or `B ≤ I`. -/
theorem IsKStronglyIrreducible.inf_le {I A B : KIdeal R} (hI : I.IsKStronglyIrreducible)
    (hAB : A ⊓ B ≤ I) : A ≤ I ∨ B ≤ I :=
  hI.2 hAB

/-- For a bundled $k$-strongly irreducible ideal `I`, `A ⊓ B ≤ I` holds iff `A ≤ I ∨ B ≤ I`. -/
theorem IsKStronglyIrreducible.inf_le_iff {I A B : KIdeal R} (hI : I.IsKStronglyIrreducible) :
    A ⊓ B ≤ I ↔ A ≤ I ∨ B ≤ I :=
  ⟨hI.inf_le, fun h ↦ h.elim (inf_le_left.trans) (inf_le_right.trans)⟩

/-- The improper bundled $k$-ideal `⊤` is not $k$-strongly irreducible. -/
@[simp]
theorem not_isKStronglyIrreducible_top : ¬ (⊤ : KIdeal R).IsKStronglyIrreducible :=
  fun h ↦ h.ne_top rfl

/-- `PaperLib.Ideal.KIdeal.IsKStronglyIrreducible` coincides with order-theoretic inf-primality
`InfPrime` in `KIdeal R`. -/
theorem isKStronglyIrreducible_iff_infPrime {I : KIdeal R} :
    I.IsKStronglyIrreducible ↔ InfPrime I := by
  simp only [isKStronglyIrreducible_iff, InfPrime, isMax_iff_eq_top]

/-- A bundled $k$-ideal `I : KIdeal R` is $k$-strongly irreducible iff `I.toIdeal` is
$k$-strongly irreducible. -/
theorem isKStronglyIrreducible_iff_toIdeal {I : KIdeal R} :
    I.IsKStronglyIrreducible ↔ Ideal.IsKStronglyIrreducible I.toIdeal :=
  ⟨fun ⟨hne, h⟩ ↦ ⟨I.isKIdeal', fun htop ↦ hne (toIdeal_inj.mp htop),
      fun A B hAk hBk hAB ↦ h (A := ⟨A, hAk⟩) (B := ⟨B, hBk⟩) hAB⟩,
   fun ⟨_, hne, h⟩ ↦ ⟨fun htop ↦ hne (congrArg toIdeal htop),
      fun A B hAB ↦ h A.isKIdeal' B.isKIdeal' hAB⟩⟩

/-- Underlying-ideal projection of `PaperLib.Ideal.KIdeal.IsKStronglyIrreducible`. -/
theorem IsKStronglyIrreducible.toIdeal {I : KIdeal R} (hI : I.IsKStronglyIrreducible) :
    Ideal.IsKStronglyIrreducible I.toIdeal :=
  isKStronglyIrreducible_iff_toIdeal.mp hI

/-- Every bundled $k$-strongly irreducible ideal is $k$-irreducible. -/
theorem IsKStronglyIrreducible.isKIrreducible {I : KIdeal R} (hI : I.IsKStronglyIrreducible) :
    I.IsKIrreducible :=
  isKIrreducible_iff_infIrred.mpr (isKStronglyIrreducible_iff_infPrime.mp hI).infIrred

/-- If a bundled $k$-strongly irreducible ideal `I` contains `s.inf f`, then `f i ≤ I` for some
`i ∈ s`. -/
theorem IsKStronglyIrreducible.finset_inf_le {ι : Type*} {s : Finset ι} {f : ι → KIdeal R}
    {I : KIdeal R} (hI : I.IsKStronglyIrreducible) (hs : s.inf f ≤ I) : ∃ i ∈ s, f i ≤ I :=
  ((isKStronglyIrreducible_iff_infPrime.mp hI).finset_inf_le).mp hs

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring, every bundled $k$-prime ideal is $k$-strongly irreducible. -/
theorem IsKPrime.isKStronglyIrreducible {P : KIdeal R} (hP : P.IsKPrime) :
    P.IsKStronglyIrreducible :=
  isKStronglyIrreducible_iff_toIdeal.mpr (isKPrime_iff_toIdeal.mp hP).isKStronglyIrreducible

/-- Over a commutative semiring, every bundled $k$-maximal ideal is $k$-strongly irreducible. -/
theorem IsKMaximal.isKStronglyIrreducible {M : KIdeal R} (hM : M.IsKMaximal) :
    M.IsKStronglyIrreducible :=
  hM.isKPrime.isKStronglyIrreducible

end CommSemiring

end KIdeal

/-- A finite intersection `s.inf f` of $k$-ideals is again a $k$-ideal. -/
theorem IsKIdeal.finset_inf {R ι : Type*} [Semiring R] {s : Finset ι} {f : ι → Ideal R}
    (hf : ∀ i ∈ s, IsKIdeal (f i)) : IsKIdeal (s.inf f) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.inf_empty]; exact isKIdeal_top
  | @insert i t _hi ih =>
    rw [Finset.inf_insert]
    exact (hf i (Finset.mem_insert_self i t)).inf
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- If a $k$-irreducible ideal `I` equals the finite infimum `s.inf f` of a family of $k$-ideals,
then `f i = I` for some `i ∈ s`. -/
theorem IsKIrreducible.finset_inf_eq {R ι : Type*} [Semiring R] {s : Finset ι}
    {f : ι → Ideal R} {I : Ideal R} (hI : IsKIrreducible I) (hf : ∀ i ∈ s, IsKIdeal (f i))
    (hs : s.inf f = I) : ∃ i ∈ s, f i = I := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.inf_empty] at hs; exact absurd hs.symm hI.ne_top
  | @insert i s _hi ih =>
    rw [Finset.inf_insert] at hs
    have hfi : IsKIdeal (f i) := hf i (Finset.mem_insert_self i s)
    have hsi : IsKIdeal (s.inf f) :=
      IsKIdeal.finset_inf fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rcases hI.eq_or_eq hfi hsi hs with h1 | h2
    · exact ⟨i, Finset.mem_insert_self i s, h1⟩
    · obtain ⟨j, hj, hfj⟩ := ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)) h2
      exact ⟨j, Finset.mem_insert_of_mem hj, hfj⟩

/-! ### 2. Elementwise Criterion for $k$-Strong Irreducibility -/

section Elementwise

variable {R : Type*} [CommSemiring R]

/-- Elementwise subtractive formula for `kClosure (Ideal.span {a})`. -/
theorem mem_kClosure_span_singleton {a x : R} :
    x ∈ kClosure (_root_.Ideal.span {a}) ↔ ∃ r s : R, x + r * a = s * a := by
  rw [mem_kClosure_iff_exists_add_eq]
  simp only [_root_.Ideal.mem_span_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨r, rfl⟩, _, ⟨s, rfl⟩, h⟩
    exact ⟨r, s, by simpa [mul_comm] using h⟩
  · rintro ⟨r, s, h⟩
    exact ⟨r * a, ⟨r, mul_comm r a⟩, s * a, ⟨s, mul_comm s a⟩, h⟩

/-- **Principal-$k$-closure criterion**: a proper $k$-ideal `I` of a commutative semiring is
$k$-strongly irreducible if and only if
`kClosure (Ideal.span {a}) ⊓ kClosure (Ideal.span {b}) ≤ I` implies `a ∈ I ∨ b ∈ I` for all
`a, b : R`. -/
theorem isKStronglyIrreducible_iff_span_kClosure {I : Ideal R} (hIk : IsKIdeal I) (hIne : I ≠ ⊤) :
    IsKStronglyIrreducible I ↔
      ∀ a b : R, kClosure (_root_.Ideal.span {a}) ⊓ kClosure (_root_.Ideal.span {b}) ≤ I →
        a ∈ I ∨ b ∈ I := by
  refine ⟨fun hI a b hle ↦ ?_, fun h ↦ ⟨hIk, hIne, fun A B hAk hBk hAB ↦ ?_⟩⟩
  · exact (hI.inf_le (kClosure_isKIdeal _) (kClosure_isKIdeal _) hle).imp
      (fun ha ↦ ha (le_kClosure _ (_root_.Ideal.subset_span rfl)))
      (fun hb ↦ hb (le_kClosure _ (_root_.Ideal.subset_span rfl)))
  · by_contra! hnot
    obtain ⟨a, haA, haI⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
    obtain ⟨b, hbB, hbI⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
    have hca : kClosure (_root_.Ideal.span {a}) ≤ A :=
      (kClosure_le_iff hAk).mpr (A.span_singleton_le_iff_mem.mpr haA)
    have hcb : kClosure (_root_.Ideal.span {b}) ≤ B :=
      (kClosure_le_iff hBk).mpr (B.span_singleton_le_iff_mem.mpr hbB)
    rcases h a b ((inf_le_inf hca hcb).trans hAB) with haI' | hbI'
    · exact haI haI'
    · exact hbI hbI'

/-- **Expanded elementwise criterion**: a proper $k$-ideal `I` of a commutative semiring is
$k$-strongly irreducible if and only if for all `a, b : R`, whenever every `x : R` satisfying
`∃ r₁ s₁, x + r₁ * a = s₁ * a` and `∃ r₂ s₂, x + r₂ * b = s₂ * b` lies in `I`, one has
`a ∈ I` or `b ∈ I`. -/
theorem isKStronglyIrreducible_iff_elem {I : Ideal R} (hIk : IsKIdeal I) (hIne : I ≠ ⊤) :
    IsKStronglyIrreducible I ↔
      ∀ a b : R,
        (∀ x : R, (∃ r₁ s₁ : R, x + r₁ * a = s₁ * a) →
          (∃ r₂ s₂ : R, x + r₂ * b = s₂ * b) → x ∈ I) →
        a ∈ I ∨ b ∈ I := by
  rw [isKStronglyIrreducible_iff_span_kClosure hIk hIne]
  refine forall₂_congr fun a b ↦ ?_
  have hle : kClosure (_root_.Ideal.span {a}) ⊓ kClosure (_root_.Ideal.span {b}) ≤ I ↔
      ∀ x : R, (∃ r₁ s₁ : R, x + r₁ * a = s₁ * a) →
        (∃ r₂ s₂ : R, x + r₂ * b = s₂ * b) → x ∈ I := by
    simp only [IsConcreteLE.le_iff, Submodule.mem_inf, mem_kClosure_span_singleton, and_imp]
  rw [hle]

/-- Bundled principal-$k$-closure criterion for `PaperLib.Ideal.KIdeal.IsKStronglyIrreducible`. -/
theorem KIdeal.isKStronglyIrreducible_iff_span_kClosure {I : KIdeal R} (hIne : I ≠ ⊤) :
    I.IsKStronglyIrreducible ↔
      ∀ a b : R, kClosure (_root_.Ideal.span {a}) ⊓ kClosure (_root_.Ideal.span {b}) ≤ I.toIdeal →
        a ∈ I ∨ b ∈ I := by
  rw [KIdeal.isKStronglyIrreducible_iff_toIdeal]
  exact Ideal.isKStronglyIrreducible_iff_span_kClosure I.isKIdeal'
    (fun htop ↦ hIne (toIdeal_inj.mp htop))

/-- Bundled elementwise criterion for `PaperLib.Ideal.KIdeal.IsKStronglyIrreducible`. -/
theorem KIdeal.isKStronglyIrreducible_iff_elem {I : KIdeal R} (hIne : I ≠ ⊤) :
    I.IsKStronglyIrreducible ↔
      ∀ a b : R,
        (∀ x : R, (∃ r₁ s₁ : R, x + r₁ * a = s₁ * a) →
          (∃ r₂ s₂ : R, x + r₂ * b = s₂ * b) → x ∈ I) →
        a ∈ I ∨ b ∈ I := by
  rw [KIdeal.isKStronglyIrreducible_iff_toIdeal]
  exact Ideal.isKStronglyIrreducible_iff_elem I.isKIdeal' (fun htop ↦ hIne (toIdeal_inj.mp htop))

end Elementwise

/-! ### 3. Irreducible Intersections and Weak Noetherian Finite Decompositions -/

section IrreducibleIntersection

variable {R : Type*} [Semiring R]

private lemma isKIdeal_sSup_of_directed {C : Set (Ideal R)} (hne : C.Nonempty)
    (hdir : DirectedOn (· ≤ ·) C) (hC : ∀ J ∈ C, IsKIdeal J) : IsKIdeal (sSup C) := by
  rw [isKIdeal_iff]
  intro x y hx hxy
  rw [Submodule.mem_sSup_of_directed hne hdir] at hx hxy ⊢
  obtain ⟨J₁, hJ₁, hxJ₁⟩ := hx
  obtain ⟨J₂, hJ₂, hxyJ₂⟩ := hxy
  obtain ⟨J, hJC, hJ₁J, hJ₂J⟩ := hdir J₁ hJ₁ J₂ hJ₂
  exact ⟨J, hJC, (hC J hJC).mem_of_add_mem_left (hJ₁J hxJ₁) (hJ₂J hxyJ₂)⟩

/-- **Separation by a $k$-irreducible overideal**: for any $k$-ideal `I` and element `x ∉ I`,
there exists a $k$-irreducible ideal `Q` containing `I` with `x ∉ Q`. -/
theorem exists_isKIrreducible_le_notMem {I : Ideal R} (hIk : IsKIdeal I) {x : R} (hx : x ∉ I) :
    ∃ Q : Ideal R, IsKIrreducible Q ∧ I ≤ Q ∧ x ∉ Q := by
  let ℱ : Set (Ideal R) := {J : Ideal R | I ≤ J ∧ IsKIdeal J ∧ x ∉ J}
  have hchain : ∀ C ⊆ ℱ, IsChain (· ≤ ·) C → ∀ J ∈ C, ∃ ub ∈ ℱ, ∀ K ∈ C, K ≤ ub := by
    intro C hCF hC J₀ hJ₀
    refine ⟨sSup C, ⟨(hCF hJ₀).1.trans (le_sSup hJ₀),
      isKIdeal_sSup_of_directed ⟨J₀, hJ₀⟩ hC.directedOn fun J hJC ↦ (hCF hJC).2.1,
      fun hxU ↦ ?_⟩, fun _ hK ↦ le_sSup hK⟩
    obtain ⟨J, hJC, hxJ⟩ :=
      (Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hC.directedOn).mp hxU
    exact (hCF hJC).2.2 hxJ
  obtain ⟨Q, hIQ, hQmax⟩ := zorn_le_nonempty₀ ℱ hchain I ⟨le_rfl, hIk, hx⟩
  have hQ_prop : Q ∈ ℱ := hQmax.prop
  have hQ_ne_top : Q ≠ ⊤ := fun htop ↦ hQ_prop.2.2 (htop ▸ Submodule.mem_top)
  refine ⟨Q, ⟨hQ_prop.2.1, hQ_ne_top, fun A B hAk hBk hAB ↦ ?_⟩, hIQ, hQ_prop.2.2⟩
  by_contra! hne
  have hx_mem_of_gt : ∀ ⦃K : Ideal R⦄, IsKIdeal K → Q < K → x ∈ K := by
    intro K hKk hQK
    by_contra hxK
    have hK_mem : K ∈ ℱ := ⟨hIQ.trans hQK.le, hKk, hxK⟩
    exact hQK.ne (hQmax.eq_of_le hK_mem hQK.le)
  have hxA : x ∈ A :=
    hx_mem_of_gt hAk (lt_of_le_of_ne (hAB ▸ inf_le_left) hne.1.symm)
  have hxB : x ∈ B :=
    hx_mem_of_gt hBk (lt_of_le_of_ne (hAB ▸ inf_le_right) hne.2.symm)
  exact hQ_prop.2.2 (hAB ▸ ⟨hxA, hxB⟩)

/-- **$k$-irreducible intersection theorem**: every $k$-ideal `I : Ideal R` equals the
intersection of all $k$-irreducible ideals containing `I` (vacuously `sInf ∅ = ⊤` when `I = ⊤`). -/
theorem sInf_isKIrreducible_eq {I : Ideal R} (hIk : IsKIdeal I) :
    sInf {Q : Ideal R | IsKIrreducible Q ∧ I ≤ Q} = I := by
  refine le_antisymm (fun x hx ↦ by_contra fun hxI ↦ ?_) (le_sInf fun _ hQ ↦ hQ.2)
  obtain ⟨Q, hQ, hIQ, hxQ⟩ := exists_isKIrreducible_le_notMem hIk hxI
  exact hxQ (Submodule.mem_sInf.mp hx Q ⟨hQ, hIQ⟩)

namespace KIdeal

/-- Bundled separation by a $k$-irreducible overideal: if `x ∉ I`, there exists a bundled
$k$-irreducible ideal `Q ≥ I` with `x ∉ Q`. -/
theorem exists_isKIrreducible_le_notMem {I : KIdeal R} {x : R} (hx : x ∉ I) :
    ∃ Q : KIdeal R, Q.IsKIrreducible ∧ I ≤ Q ∧ x ∉ Q := by
  obtain ⟨Q, hQ, hIQ, hxQ⟩ := Ideal.exists_isKIrreducible_le_notMem I.isKIdeal' hx
  exact ⟨⟨Q, hQ.isKIdeal⟩, isKIrreducible_iff_toIdeal.mpr hQ, hIQ, hxQ⟩

/-- Bundled $k$-irreducible intersection theorem: every `I : KIdeal R` equals the infimum of all
$k$-irreducible ideals containing `I`. -/
theorem sInf_isKIrreducible_eq (I : KIdeal R) :
    sInf {Q : KIdeal R | Q.IsKIrreducible ∧ I ≤ Q} = I := by
  refine le_antisymm (fun x hx ↦ by_contra fun hxI ↦ ?_) (le_sInf fun _ hQ ↦ hQ.2)
  obtain ⟨Q, hQ, hIQ, hxQ⟩ := exists_isKIrreducible_le_notMem hxI
  exact hxQ (mem_sInf.mp hx Q ⟨hQ, hIQ⟩)

end KIdeal

end IrreducibleIntersection

end Ideal

namespace Ring

section WeaklyNoetherian

variable {R : Type*} [Semiring R]

/-- **Weak Noetherian finite $k$-irreducible decomposition (bundled)**: in a weakly Noetherian
semiring, every `I : Ideal.KIdeal R` is a finite infimum of $k$-irreducible ideals. -/
theorem IsWeaklyNoetherian.exists_finset_isKIrreducible_inf [IsWeaklyNoetherian R]
    (I : Ideal.KIdeal R) :
    ∃ s : Finset (Ideal.KIdeal R),
      s.inf id = I ∧ ∀ ⦃Q : Ideal.KIdeal R⦄, Q ∈ s → Q.IsKIrreducible := by
  obtain ⟨s, hs_eq, hs_irr⟩ := exists_infIrred_decomposition I
  exact ⟨s, hs_eq, fun Q hQ ↦ Ideal.KIdeal.isKIrreducible_iff_infIrred.mpr (hs_irr hQ)⟩

/-- Every proper bundled $k$-ideal in a weakly Noetherian semiring is a nonempty finite infimum of
$k$-irreducible ideals. -/
theorem IsWeaklyNoetherian.exists_nonempty_finset_isKIrreducible_inf [IsWeaklyNoetherian R]
    {I : Ideal.KIdeal R} (hIne : I ≠ ⊤) :
    ∃ s : Finset (Ideal.KIdeal R),
      s.Nonempty ∧ s.inf id = I ∧ ∀ ⦃Q : Ideal.KIdeal R⦄, Q ∈ s → Q.IsKIrreducible := by
  obtain ⟨s, hs_eq, hs_irr⟩ := IsWeaklyNoetherian.exists_finset_isKIrreducible_inf I
  refine ⟨s, ?_, hs_eq, hs_irr⟩
  by_contra hs_empty
  rw [Finset.not_nonempty_iff_eq_empty] at hs_empty
  subst hs_empty
  simp only [Finset.inf_empty] at hs_eq
  exact hIne hs_eq.symm

private lemma finset_image_toIdeal_inf {s : Finset (Ideal.KIdeal R)} :
    (s.image Ideal.KIdeal.toIdeal).inf id = (s.inf id).toIdeal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert Q s _hQ ih =>
    simp only [Finset.image_insert, Finset.inf_insert, id_eq, Ideal.KIdeal.toIdeal_inf]
    exact congrArg (Q.toIdeal ⊓ ·) ih

/-- **Weak Noetherian finite $k$-irreducible decomposition (`Ideal` form)**: in a weakly
Noetherian semiring, every $k$-ideal `I : Ideal R` is a finite intersection of $k$-irreducible
ideals. -/
theorem IsWeaklyNoetherian.exists_finset_ideal_isKIrreducible_inf [IsWeaklyNoetherian R]
    {I : Ideal R} (hIk : Ideal.IsKIdeal I) :
    ∃ s : Finset (Ideal R), s.inf id = I ∧ ∀ ⦃Q : Ideal R⦄, Q ∈ s → Ideal.IsKIrreducible Q := by
  classical
  obtain ⟨s, hs_eq, hs_irr⟩ :=
    IsWeaklyNoetherian.exists_finset_isKIrreducible_inf ⟨I, hIk⟩
  refine ⟨s.image Ideal.KIdeal.toIdeal, ?_, fun Q hQ ↦ ?_⟩
  · rw [finset_image_toIdeal_inf, hs_eq, Ideal.KIdeal.toIdeal_mk]
  · obtain ⟨K, hKs, rfl⟩ := Finset.mem_image.mp hQ
    exact (hs_irr hKs).toIdeal

/-- Every proper $k$-ideal `I : Ideal R` in a weakly Noetherian semiring is a nonempty finite
intersection of $k$-irreducible ideals. -/
theorem IsWeaklyNoetherian.exists_nonempty_finset_ideal_isKIrreducible_inf [IsWeaklyNoetherian R]
    {I : Ideal R} (hIk : Ideal.IsKIdeal I) (hIne : I ≠ ⊤) :
    ∃ s : Finset (Ideal R),
      s.Nonempty ∧ s.inf id = I ∧ ∀ ⦃Q : Ideal R⦄, Q ∈ s → Ideal.IsKIrreducible Q := by
  obtain ⟨s, hs_eq, hs_irr⟩ := IsWeaklyNoetherian.exists_finset_ideal_isKIrreducible_inf hIk
  refine ⟨s, ?_, hs_eq, hs_irr⟩
  by_contra hs_empty
  rw [Finset.not_nonempty_iff_eq_empty] at hs_empty
  subst hs_empty
  simp only [Finset.inf_empty] at hs_eq
  exact hIne hs_eq.symm

end WeaklyNoetherian

end Ring

namespace Ideal

/-! ### 4. Splitting of $k$-Primality -/

section SplittingKPrime

variable {R : Type*} [CommSemiring R]

/-- **Splitting of $k$-primality**: an ideal `P : Ideal R` of a commutative semiring is
$k$-prime if and only if it is both $k$-semiprime and $k$-strongly irreducible. -/
theorem isKPrime_iff_isKSemiprime_and_isKStronglyIrreducible {P : Ideal R} :
    IsKPrime P ↔ IsKSemiprime P ∧ IsKStronglyIrreducible P := by
  refine ⟨fun hP ↦ ⟨hP.isKSemiprime, hP.isKStronglyIrreducible⟩, fun ⟨hsemi, hsi⟩ ↦ ?_⟩
  refine ⟨hsemi.isKIdeal, hsemi.ne_top, fun A B hAk hBk hAB ↦ ?_⟩
  have hsq : kClosure ((A ⊓ B) ^ 2) ≤ P := by
    refine (kClosure_mono ?_).trans hAB
    rw [pow_two]
    exact _root_.Ideal.mul_mono inf_le_left inf_le_right
  exact hsi.inf_le hAk hBk (hsemi.le_of_kSq_le (hAk.inf hBk) hsq)

/-- A $k$-strongly irreducible ideal is $k$-prime if and only if it is $k$-radical. -/
theorem IsKStronglyIrreducible.isKPrime_iff_isKRadical {Q : Ideal R}
    (hQ : IsKStronglyIrreducible Q) : IsKPrime Q ↔ IsKRadical Q := by
  have hsemi_iff : IsKSemiprime Q ↔ IsKRadical Q :=
    (isKSemiprime_tfae hQ.isKIdeal hQ.ne_top).out 1 3
  rw [isKPrime_iff_isKSemiprime_and_isKStronglyIrreducible, hsemi_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hQ⟩⟩

/-- A $k$-strongly irreducible ideal is $k$-prime if and only if it is radical. -/
theorem IsKStronglyIrreducible.isKPrime_iff_isRadical {Q : Ideal R}
    (hQ : IsKStronglyIrreducible Q) : IsKPrime Q ↔ Q.IsRadical := by
  have hsemi_iff : IsKSemiprime Q ↔ Q.IsRadical :=
    (isKSemiprime_tfae hQ.isKIdeal hQ.ne_top).out 1 4
  rw [isKPrime_iff_isKSemiprime_and_isKStronglyIrreducible, hsemi_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hQ⟩⟩

namespace KIdeal

/-- Bundled splitting of $k$-primality: `P : KIdeal R` is $k$-prime if and only if `P` is both
$k$-semiprime and $k$-strongly irreducible. -/
theorem isKPrime_iff_isKSemiprime_and_isKStronglyIrreducible {P : KIdeal R} :
    P.IsKPrime ↔ P.IsKSemiprime ∧ P.IsKStronglyIrreducible := by
  simp only [isKPrime_iff_toIdeal, isKSemiprime_iff_toIdeal, isKStronglyIrreducible_iff_toIdeal]
  exact Ideal.isKPrime_iff_isKSemiprime_and_isKStronglyIrreducible

/-- A bundled $k$-strongly irreducible ideal is $k$-prime if and only if it is $k$-radical. -/
theorem IsKStronglyIrreducible.isKPrime_iff_isKRadical {Q : KIdeal R}
    (hQ : Q.IsKStronglyIrreducible) : Q.IsKPrime ↔ Q.IsKRadical := by
  have hsemi_iff : Q.IsKSemiprime ↔ Q.IsKRadical :=
    (isKSemiprime_tfae hQ.ne_top).out 1 3
  rw [isKPrime_iff_isKSemiprime_and_isKStronglyIrreducible, hsemi_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hQ⟩⟩

/-- A bundled $k$-strongly irreducible ideal is $k$-prime if and only if `Q.toIdeal` is radical. -/
theorem IsKStronglyIrreducible.isKPrime_iff_isRadical_toIdeal {Q : KIdeal R}
    (hQ : Q.IsKStronglyIrreducible) : Q.IsKPrime ↔ Q.toIdeal.IsRadical := by
  have hsemi_iff : Q.IsKSemiprime ↔ Q.toIdeal.IsRadical :=
    (isKSemiprime_tfae hQ.ne_top).out 1 4
  rw [isKPrime_iff_isKSemiprime_and_isKStronglyIrreducible, hsemi_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hQ⟩⟩

end KIdeal

end SplittingKPrime

/-! ### 5. Minimal $k$-Strongly Irreducible Overideals -/

section MinimalKStronglyIrreducibleSemiring

variable {R : Type*} [Semiring R]

/-- `IsMinimalKStronglyIrreducible I Q` holds when `Q` is minimal among $k$-strongly irreducible
ideals containing `I`. -/
@[expose]
def IsMinimalKStronglyIrreducible (I Q : Ideal R) : Prop :=
  Minimal (fun P ↦ IsKStronglyIrreducible P ∧ I ≤ P) Q

/-- Definitional unfolding of `PaperLib.Ideal.IsMinimalKStronglyIrreducible`. -/
lemma isMinimalKStronglyIrreducible_def (I Q : Ideal R) :
    IsMinimalKStronglyIrreducible I Q ↔
      Minimal (fun P ↦ IsKStronglyIrreducible P ∧ I ≤ P) Q :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Ideal.IsMinimalKStronglyIrreducible`. -/
@[grind =]
theorem isMinimalKStronglyIrreducible_iff {I Q : Ideal R} :
    IsMinimalKStronglyIrreducible I Q ↔
      IsKStronglyIrreducible Q ∧ I ≤ Q ∧
        ∀ ⦃P : Ideal R⦄, IsKStronglyIrreducible P → I ≤ P → P ≤ Q → P = Q :=
  ⟨fun ⟨⟨hQ, hIQ⟩, hmin⟩ ↦ ⟨hQ, hIQ, fun _ hP hIP hPQ ↦ le_antisymm hPQ (hmin ⟨hP, hIP⟩ hPQ)⟩,
   fun ⟨hQ, hIQ, hmin⟩ ↦ ⟨⟨hQ, hIQ⟩, fun _ ⟨hP, hIP⟩ hPQ ↦ (hmin hP hIP hPQ).symm.le⟩⟩

/-- Every minimal $k$-strongly irreducible ideal over `I` is $k$-strongly irreducible. -/
theorem IsMinimalKStronglyIrreducible.isKStronglyIrreducible {I Q : Ideal R}
    (h : IsMinimalKStronglyIrreducible I Q) : IsKStronglyIrreducible Q :=
  h.1.1

/-- Every minimal $k$-strongly irreducible ideal over `I` contains `I`. -/
theorem IsMinimalKStronglyIrreducible.le {I Q : Ideal R}
    (h : IsMinimalKStronglyIrreducible I Q) : I ≤ Q :=
  h.1.2

/-- A minimal $k$-strongly irreducible ideal over `I` equals any $k$-strongly irreducible ideal
between `I` and itself. -/
theorem IsMinimalKStronglyIrreducible.eq_of_le {I Q P : Ideal R}
    (hQ : IsMinimalKStronglyIrreducible I Q) (hP : IsKStronglyIrreducible P)
    (hIP : I ≤ P) (hPQ : P ≤ Q) : P = Q :=
  (isMinimalKStronglyIrreducible_iff.mp hQ).2.2 hP hIP hPQ

/-- The set of minimal $k$-strongly irreducible ideals containing `I`. -/
abbrev minimalKStronglyIrreducibles (I : Ideal R) : Set (Ideal R) :=
  {Q : Ideal R | IsMinimalKStronglyIrreducible I Q}

/-- Membership characterization of `PaperLib.Ideal.minimalKStronglyIrreducibles`. -/
@[simp, grind =]
theorem mem_minimalKStronglyIrreducibles_iff {I Q : Ideal R} :
    Q ∈ minimalKStronglyIrreducibles I ↔ IsMinimalKStronglyIrreducible I Q :=
  Iff.rfl

/-- Taking $k$-closure preserves the set of minimal $k$-strongly irreducible overideals. -/
@[simp]
theorem minimalKStronglyIrreducibles_kClosure (I : Ideal R) :
    minimalKStronglyIrreducibles (kClosure I) = minimalKStronglyIrreducibles I := by
  ext Q
  simp only [mem_minimalKStronglyIrreducibles_iff, isMinimalKStronglyIrreducible_iff]
  refine ⟨fun ⟨hQ, hIQ, hmin⟩ ↦ ⟨hQ, (le_kClosure I).trans hIQ, fun P hP hIP hPQ ↦
      hmin hP ((kClosure_le_iff hP.isKIdeal).mpr hIP) hPQ⟩,
    fun ⟨hQ, hIQ, hmin⟩ ↦ ⟨hQ, (kClosure_le_iff hQ.isKIdeal).mpr hIQ, fun P hP hIP hPQ ↦
      hmin hP ((le_kClosure I).trans hIP) hPQ⟩⟩

/-- The improper ideal `⊤` has no minimal $k$-strongly irreducible overideals. -/
@[simp]
theorem minimalKStronglyIrreducibles_top : minimalKStronglyIrreducibles (⊤ : Ideal R) = ∅ := by
  ext Q
  simp only [Set.mem_empty_iff_false, iff_false, mem_minimalKStronglyIrreducibles_iff]
  exact fun hQ ↦ hQ.isKStronglyIrreducible.ne_top (top_le_iff.mp hQ.le)

/-- Every $k$-strongly irreducible ideal `Q` containing `I` contains a minimal $k$-strongly
irreducible ideal over `I`. -/
theorem exists_minimalKStronglyIrreducible_le {I Q : Ideal R} (hQ : IsKStronglyIrreducible Q)
    (hIQ : I ≤ Q) : ∃ P : Ideal R, IsMinimalKStronglyIrreducible I P ∧ P ≤ Q := by
  let S : Set (Ideal R)ᵒᵈ :=
    {P : (Ideal R)ᵒᵈ | IsKStronglyIrreducible (OrderDual.ofDual P) ∧ I ≤ OrderDual.ofDual P}
  suffices h : ∃ m, OrderDual.toDual Q ≤ m ∧ Maximal (· ∈ S) m by
    obtain ⟨P, hQP, hPmax⟩ := h
    exact ⟨OrderDual.ofDual P, ⟨hPmax.prop, fun R' hR' hle ↦ hPmax.le_of_ge hR' hle⟩, hQP⟩
  refine zorn_le_nonempty₀ S ?_ (OrderDual.toDual Q) ⟨hQ, hIQ⟩
  rintro (c : Set (Ideal R)) hc hc' Q' hQ'
  have hc_chain : IsChain (· ≤ ·) c := hc'.symm
  have hsInf_k : IsKIdeal (sInf c) := IsKIdeal.sInf fun x hx ↦ (hc hx).1.isKIdeal
  have hsInf_ne : sInf c ≠ ⊤ := fun htop ↦
    (hc hQ').1.ne_top (top_unique (htop ▸ sInf_le hQ'))
  refine ⟨OrderDual.toDual (sInf c), ⟨⟨hsInf_k, hsInf_ne, fun A B hAk hBk hAB ↦ ?_⟩, ?_⟩, ?_⟩
  · by_contra! hnot
    simp only [OrderDual.ofDual_toDual, le_sInf_iff, not_forall] at hnot
    obtain ⟨Q₁, hQ₁, hAQ₁⟩ := hnot.1
    obtain ⟨Q₂, hQ₂, hBQ₂⟩ := hnot.2
    rcases hc_chain.total hQ₁ hQ₂ with h12 | h21
    · have hBQ₁ : ¬ B ≤ Q₁ := fun hBQ₁' ↦ hBQ₂ (hBQ₁'.trans h12)
      rcases (hc hQ₁).1.inf_le hAk hBk (hAB.trans (sInf_le hQ₁)) with hA | hB
      · exact hAQ₁ hA
      · exact hBQ₁ hB
    · have hAQ₂ : ¬ A ≤ Q₂ := fun hAQ₂' ↦ hAQ₁ (hAQ₂'.trans h21)
      rcases (hc hQ₂).1.inf_le hAk hBk (hAB.trans (sInf_le hQ₂)) with hA | hB
      · exact hAQ₂ hA
      · exact hBQ₂ hB
  · rw [OrderDual.ofDual_toDual, le_sInf_iff]
    exact fun x hx ↦ (hc hx).2
  · intro z hz
    rw [OrderDual.le_toDual]
    exact sInf_le hz

namespace KIdeal

/-- `I.IsMinimalKStronglyIrreducible Q` holds when `Q` is minimal among bundled $k$-strongly
irreducible ideals containing `I`. -/
@[expose]
def IsMinimalKStronglyIrreducible (I Q : KIdeal R) : Prop :=
  Minimal (fun P ↦ P.IsKStronglyIrreducible ∧ I ≤ P) Q

/-- Definitional unfolding of `PaperLib.Ideal.KIdeal.IsMinimalKStronglyIrreducible`. -/
lemma isMinimalKStronglyIrreducible_def (I Q : KIdeal R) :
    I.IsMinimalKStronglyIrreducible Q ↔
      Minimal (fun P ↦ P.IsKStronglyIrreducible ∧ I ≤ P) Q :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Ideal.KIdeal.IsMinimalKStronglyIrreducible`. -/
@[grind =]
theorem isMinimalKStronglyIrreducible_iff {I Q : KIdeal R} :
    I.IsMinimalKStronglyIrreducible Q ↔
      Q.IsKStronglyIrreducible ∧ I ≤ Q ∧
        ∀ ⦃P : KIdeal R⦄, P.IsKStronglyIrreducible → I ≤ P → P ≤ Q → P = Q :=
  ⟨fun ⟨⟨hQ, hIQ⟩, hmin⟩ ↦ ⟨hQ, hIQ, fun _ hP hIP hPQ ↦ le_antisymm hPQ (hmin ⟨hP, hIP⟩ hPQ)⟩,
   fun ⟨hQ, hIQ, hmin⟩ ↦ ⟨⟨hQ, hIQ⟩, fun _ ⟨hP, hIP⟩ hPQ ↦ (hmin hP hIP hPQ).symm.le⟩⟩

/-- Every bundled minimal $k$-strongly irreducible ideal over `I` is $k$-strongly irreducible. -/
theorem IsMinimalKStronglyIrreducible.isKStronglyIrreducible {I Q : KIdeal R}
    (h : I.IsMinimalKStronglyIrreducible Q) : Q.IsKStronglyIrreducible :=
  h.1.1

/-- Every bundled minimal $k$-strongly irreducible ideal over `I` contains `I`. -/
theorem IsMinimalKStronglyIrreducible.le {I Q : KIdeal R}
    (h : I.IsMinimalKStronglyIrreducible Q) : I ≤ Q :=
  h.1.2

/-- A bundled minimal $k$-strongly irreducible ideal over `I` equals any bundled $k$-strongly
irreducible ideal between `I` and itself. -/
theorem IsMinimalKStronglyIrreducible.eq_of_le {I Q P : KIdeal R}
    (hQ : I.IsMinimalKStronglyIrreducible Q) (hP : P.IsKStronglyIrreducible)
    (hIP : I ≤ P) (hPQ : P ≤ Q) : P = Q :=
  (isMinimalKStronglyIrreducible_iff.mp hQ).2.2 hP hIP hPQ

/-- A bundled $k$-ideal `Q` is minimal $k$-strongly irreducible over `I` iff `Q.toIdeal` is
minimal $k$-strongly irreducible over `I.toIdeal`. -/
theorem isMinimalKStronglyIrreducible_iff_toIdeal {I Q : KIdeal R} :
    I.IsMinimalKStronglyIrreducible Q ↔
      Ideal.IsMinimalKStronglyIrreducible I.toIdeal Q.toIdeal := by
  rw [isMinimalKStronglyIrreducible_iff, Ideal.isMinimalKStronglyIrreducible_iff]
  simp only [isKStronglyIrreducible_iff_toIdeal]
  exact ⟨fun ⟨hQ, hIQ, hmin⟩ ↦ ⟨hQ, hIQ, fun P hP hIP hPQ ↦
      congrArg toIdeal (hmin hP (P := ⟨P, hP.isKIdeal⟩) hIP hPQ)⟩,
    fun ⟨hQ, hIQ, hmin⟩ ↦ ⟨hQ, hIQ, fun _ hP hIP hPQ ↦ toIdeal_injective (hmin hP hIP hPQ)⟩⟩

/-- The set of bundled minimal $k$-strongly irreducible ideals containing `I`. -/
abbrev minimalKStronglyIrreducibles (I : KIdeal R) : Set (KIdeal R) :=
  {Q : KIdeal R | I.IsMinimalKStronglyIrreducible Q}

/-- Membership characterization of `PaperLib.Ideal.KIdeal.minimalKStronglyIrreducibles`. -/
@[simp, grind =]
theorem mem_minimalKStronglyIrreducibles_iff {I Q : KIdeal R} :
    Q ∈ I.minimalKStronglyIrreducibles ↔ I.IsMinimalKStronglyIrreducible Q :=
  Iff.rfl

/-- Compatibility of `PaperLib.Ideal.KIdeal.minimalKStronglyIrreducibles` with `toIdeal`. -/
theorem mem_minimalKStronglyIrreducibles_iff_toIdeal {I Q : KIdeal R} :
    Q ∈ I.minimalKStronglyIrreducibles ↔ Q.toIdeal ∈ Ideal.minimalKStronglyIrreducibles I.toIdeal :=
  isMinimalKStronglyIrreducible_iff_toIdeal

/-- Every bundled $k$-strongly irreducible ideal containing `I` contains a bundled minimal
$k$-strongly irreducible ideal over `I`. -/
theorem exists_minimalKStronglyIrreducible_le {I Q : KIdeal R} (hQ : Q.IsKStronglyIrreducible)
    (hIQ : I ≤ Q) : ∃ P : KIdeal R, I.IsMinimalKStronglyIrreducible P ∧ P ≤ Q := by
  obtain ⟨P, hP, hPQ⟩ :=
    Ideal.exists_minimalKStronglyIrreducible_le (isKStronglyIrreducible_iff_toIdeal.mp hQ) hIQ
  exact ⟨⟨P, hP.isKStronglyIrreducible.isKIdeal⟩,
    isMinimalKStronglyIrreducible_iff_toIdeal.mpr hP, hPQ⟩

end KIdeal

end MinimalKStronglyIrreducibleSemiring

section MinimalKStronglyIrreducibleCommSemiring

variable {R : Type*} [CommSemiring R]

/-- **Existence of minimal $k$-strongly irreducible overideals**: every proper $k$-ideal `I` of a
commutative semiring is contained in a minimal $k$-strongly irreducible ideal over `I`. -/
theorem exists_le_isMinimalKStronglyIrreducible {I : Ideal R} (hIk : IsKIdeal I) (hIne : I ≠ ⊤) :
    ∃ Q : Ideal R, IsMinimalKStronglyIrreducible I Q := by
  obtain ⟨M, hM, hIM⟩ := exists_le_isKMaximal hIk hIne
  obtain ⟨Q, hQ, -⟩ := exists_minimalKStronglyIrreducible_le hM.isKStronglyIrreducible hIM
  exact ⟨Q, hQ⟩

/-- Any ideal `I : Ideal R` with proper $k$-closure lies in a minimal $k$-strongly irreducible
ideal over `I`. -/
theorem exists_le_isMinimalKStronglyIrreducible_of_kClosure_ne_top {I : Ideal R}
    (hI : kClosure I ≠ ⊤) : ∃ Q : Ideal R, IsMinimalKStronglyIrreducible I Q := by
  obtain ⟨Q, hQ⟩ := exists_le_isMinimalKStronglyIrreducible (kClosure_isKIdeal I) hI
  rw [← mem_minimalKStronglyIrreducibles_iff, minimalKStronglyIrreducibles_kClosure] at hQ
  exact ⟨Q, hQ⟩

/-- Over a nontrivial commutative semiring, `⊥` has a minimal $k$-strongly irreducible
overideal. -/
theorem nonempty_minimalKStronglyIrreducibles_of_nontrivial [Nontrivial R] :
    (minimalKStronglyIrreducibles (⊥ : Ideal R)).Nonempty :=
  exists_le_isMinimalKStronglyIrreducible isKIdeal_bot bot_ne_top

namespace KIdeal

/-- Every proper bundled $k$-ideal of a commutative semiring lies in a bundled minimal
$k$-strongly irreducible ideal over it. -/
theorem exists_le_isMinimalKStronglyIrreducible {I : KIdeal R} (hIne : I ≠ ⊤) :
    ∃ Q : KIdeal R, I.IsMinimalKStronglyIrreducible Q := by
  obtain ⟨M, hM, hIM⟩ := exists_le_isKMaximal hIne
  obtain ⟨Q, hQ, -⟩ := exists_minimalKStronglyIrreducible_le hM.isKStronglyIrreducible hIM
  exact ⟨Q, hQ⟩

/-- Over a nontrivial commutative semiring, `⊥ : KIdeal R` has a minimal $k$-strongly irreducible
overideal. -/
theorem nonempty_minimalKStronglyIrreducibles_of_nontrivial [Nontrivial R] :
    (⊥ : KIdeal R).minimalKStronglyIrreducibles.Nonempty :=
  exists_le_isMinimalKStronglyIrreducible fun h ↦
    bot_ne_top (α := Ideal R) (congrArg toIdeal h)

end KIdeal

end MinimalKStronglyIrreducibleCommSemiring

/-! ### 6. Total Order and Distributivity Characterizations -/

section TotalOrderAndDistributivity

variable {R : Type*} [Semiring R]

/-- **Total order characterization (`Ideal` form)**: every proper $k$-ideal of `R` is
$k$-strongly irreducible if and only if the $k$-ideals of `R` are totally ordered under
inclusion. -/
theorem forall_isKStronglyIrreducible_iff_total :
    (∀ I : Ideal R, IsKIdeal I → I ≠ ⊤ → IsKStronglyIrreducible I) ↔
      ∀ A B : Ideal R, IsKIdeal A → IsKIdeal B → A ≤ B ∨ B ≤ A := by
  refine ⟨fun h A B hA hB ↦ ?_, fun htot I hIk hIne ↦ ⟨hIk, hIne, fun A B hA hB hAB ↦ ?_⟩⟩
  · by_cases htop : A ⊓ B = ⊤
    · have hAtop : A = ⊤ := top_le_iff.mp (htop ▸ inf_le_left)
      have hBtop : B = ⊤ := top_le_iff.mp (htop ▸ inf_le_right)
      exact Or.inl (hAtop ▸ hBtop ▸ le_rfl)
    · exact ((h (A ⊓ B) (hA.inf hB) htop).inf_le hA hB le_rfl).imp
        (fun h1 ↦ h1.trans inf_le_right) (fun h2 ↦ h2.trans inf_le_left)
  · rcases htot A B hA hB with hAB' | hBA'
    · exact Or.inl ((inf_eq_left.mpr hAB') ▸ hAB)
    · exact Or.inr ((inf_eq_right.mpr hBA') ▸ hAB)

namespace KIdeal

/-- **Total order characterization (`KIdeal` form)**: every proper bundled $k$-ideal of `R` is
$k$-strongly irreducible if and only if `KIdeal R` is totally ordered. -/
theorem forall_isKStronglyIrreducible_iff_total :
    (∀ I : KIdeal R, I ≠ ⊤ → I.IsKStronglyIrreducible) ↔
      ∀ A B : KIdeal R, A ≤ B ∨ B ≤ A := by
  refine ⟨fun h A B ↦ ?_, fun htot I hIne ↦ ⟨hIne, fun A B hAB ↦ ?_⟩⟩
  · by_cases htop : A ⊓ B = ⊤
    · have hAtop : A = ⊤ := top_le_iff.mp (htop ▸ inf_le_left)
      have hBtop : B = ⊤ := top_le_iff.mp (htop ▸ inf_le_right)
      exact Or.inl (hAtop ▸ hBtop ▸ le_rfl)
    · exact ((h (A ⊓ B) htop).inf_le le_rfl).imp
        (fun h1 ↦ h1.trans inf_le_right) (fun h2 ↦ h2.trans inf_le_left)
  · rcases htot A B with hAB' | hBA'
    · exact Or.inl ((inf_eq_left.mpr hAB') ▸ hAB)
    · exact Or.inr ((inf_eq_right.mpr hBA') ▸ hAB)

/-- **Distributivity characterization (`KIdeal` join-over-meet form)**: `KIdeal R` is
distributive if and only if every $k$-irreducible ideal of `R` is $k$-strongly irreducible. -/
theorem distrib_iff_forall_isKIrreducible_imp_isKStronglyIrreducible :
    (∀ A B C : KIdeal R, A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C)) ↔
      ∀ I : KIdeal R, I.IsKIrreducible → I.IsKStronglyIrreducible := by
  refine ⟨fun hdist I hI ↦ ⟨hI.ne_top, fun A B hAB ↦ ?_⟩, fun h A B C ↦ ?_⟩
  · have heq : (I ⊔ A) ⊓ (I ⊔ B) = I := by
      rw [← hdist I A B, sup_eq_left.mpr hAB]
    exact (hI.eq_or_eq heq).imp (fun h1 ↦ sup_eq_left.mp h1) (fun h2 ↦ sup_eq_left.mp h2)
  · refine le_antisymm (le_inf (sup_le_sup_left inf_le_left A) (sup_le_sup_left inf_le_right A)) ?_
    set L : KIdeal R := A ⊔ (B ⊓ C)
    rw [← sInf_isKIrreducible_eq L]
    refine le_sInf fun Q ⟨hQ, hLQ⟩ ↦ ?_
    have hAQ : A ≤ Q := le_sup_left.trans hLQ
    have hBCQ : B ⊓ C ≤ Q := le_sup_right.trans hLQ
    rcases (h Q hQ).inf_le hBCQ with hBQ | hCQ
    · exact inf_le_left.trans (sup_le hAQ hBQ)
    · exact inf_le_right.trans (sup_le hAQ hCQ)

/-- **Distributivity characterization (`KIdeal` meet-over-join form)**: `KIdeal R` satisfies
`A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)` if and only if every $k$-irreducible ideal of `R` is
$k$-strongly irreducible. -/
theorem inf_sup_distrib_iff_forall_isKIrreducible_imp_isKStronglyIrreducible :
    (∀ A B C : KIdeal R, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)) ↔
      ∀ I : KIdeal R, I.IsKIrreducible → I.IsKStronglyIrreducible := by
  rw [← distrib_iff_forall_isKIrreducible_imp_isKStronglyIrreducible]
  refine ⟨fun h A B C ↦ ?_, fun h A B C ↦ ?_⟩
  · let d : DistribLattice (KIdeal R) := DistribLattice.ofInfSupLe fun x y z ↦ (h x y z).le
    exact @sup_inf_left (KIdeal R) d A B C
  · let d : DistribLattice (KIdeal R) :=
      { __ := instCompleteLattice.toLattice
        le_sup_inf := fun x y z ↦ (h x y z).ge }
    exact @inf_sup_left (KIdeal R) d A B C

/-- Construct a `DistribLattice (KIdeal R)` instance extending
`KIdeal.instCompleteLattice.toLattice` whenever every $k$-irreducible ideal of `R` is
$k$-strongly irreducible. -/
@[expose, instance_reducible]
def distribLatticeOfForallIsKIrreducible
    (h : ∀ I : KIdeal R, I.IsKIrreducible → I.IsKStronglyIrreducible) :
    DistribLattice (KIdeal R) where
  __ := instCompleteLattice.toLattice
  le_sup_inf A B C :=
    (distrib_iff_forall_isKIrreducible_imp_isKStronglyIrreducible.mpr h A B C).ge

/-- `KIdeal R` admits a `DistribLattice` structure extending its canonical lattice if and only
if every $k$-irreducible ideal of `R` is $k$-strongly irreducible. -/
theorem distribLattice_iff_forall_isKIrreducible_imp_isKStronglyIrreducible :
    (∃ d : DistribLattice (KIdeal R), d.toLattice = instCompleteLattice.toLattice) ↔
      ∀ I : KIdeal R, I.IsKIrreducible → I.IsKStronglyIrreducible := by
  refine ⟨?_, fun h ↦ ⟨distribLatticeOfForallIsKIrreducible h, rfl⟩⟩
  rintro ⟨d, hd⟩
  refine distrib_iff_forall_isKIrreducible_imp_isKStronglyIrreducible.mp fun A B C ↦ ?_
  have hd_law : ∀ X Y Z : KIdeal R,
      @Max.max _ d.toLattice.toMax X (@Min.min _ d.toLattice.toMin Y Z) =
        @Min.min _ d.toLattice.toMin (@Max.max _ d.toLattice.toMax X Y)
          (@Max.max _ d.toLattice.toMax X Z) :=
    fun X Y Z ↦ @sup_inf_left (KIdeal R) d X Y Z
  rw [hd] at hd_law
  exact hd_law A B C

/-- If every $k$-irreducible ideal of `R` is $k$-strongly irreducible, then `KIdeal R` is a
modular lattice. -/
theorem isModularLattice_of_forall_isKIrreducible
    (h : ∀ I : KIdeal R, I.IsKIrreducible → I.IsKStronglyIrreducible) :
    IsModularLattice (KIdeal R) :=
  @DistribLattice.instIsModularLattice (KIdeal R) (distribLatticeOfForallIsKIrreducible h)

end KIdeal

/-- **Distributivity characterization (`Ideal` form)**: the $k$-ideal lattice of `R` satisfies
`kClosure (A ⊔ (B ⊓ C)) = kClosure (A ⊔ B) ⊓ kClosure (A ⊔ C)` for all $k$-ideals `A, B, C`
if and only if every $k$-irreducible ideal of `R` is $k$-strongly irreducible. -/
theorem kIdeal_distrib_iff_forall_isKIrreducible_imp_isKStronglyIrreducible :
    (∀ ⦃A B C : Ideal R⦄, IsKIdeal A → IsKIdeal B → IsKIdeal C →
      kClosure (A ⊔ (B ⊓ C)) = kClosure (A ⊔ B) ⊓ kClosure (A ⊔ C)) ↔
      ∀ ⦃I : Ideal R⦄, IsKIrreducible I → IsKStronglyIrreducible I := by
  have h1 : (∀ ⦃A B C : Ideal R⦄, IsKIdeal A → IsKIdeal B → IsKIdeal C →
      kClosure (A ⊔ (B ⊓ C)) = kClosure (A ⊔ B) ⊓ kClosure (A ⊔ C)) ↔
      ∀ A B C : KIdeal R, A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C) :=
    ⟨fun h A B C ↦ KIdeal.toIdeal_injective <| by
        simpa only [KIdeal.toIdeal_sup, KIdeal.toIdeal_inf] using
          h A.isKIdeal' B.isKIdeal' C.isKIdeal',
     fun h A B C hA hB hC ↦ by
        have heq := congrArg KIdeal.toIdeal (h ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩)
        simpa only [KIdeal.toIdeal_sup, KIdeal.toIdeal_inf, KIdeal.toIdeal_mk] using heq⟩
  have h2 : (∀ ⦃I : Ideal R⦄, IsKIrreducible I → IsKStronglyIrreducible I) ↔
      ∀ I : KIdeal R, I.IsKIrreducible → I.IsKStronglyIrreducible :=
    ⟨fun h I hI ↦ KIdeal.isKStronglyIrreducible_iff_toIdeal.mpr (h hI.toIdeal),
     fun h I hI ↦ KIdeal.isKStronglyIrreducible_iff_toIdeal.mp
        (h (I := ⟨I, hI.isKIdeal⟩) (KIdeal.isKIrreducible_iff_toIdeal.mpr hI))⟩
  rw [h1, h2]
  exact KIdeal.distrib_iff_forall_isKIrreducible_imp_isKStronglyIrreducible

end TotalOrderAndDistributivity

end Ideal

/-! ### 7. Semiring-Equivalence Transport -/

section RingEquivTransfer

variable {R S : Type*} [Semiring R] [Semiring S]

private lemma map_symm_map_semiring (e : R ≃+* S) (I : Ideal R) :
    (I.map (e : R →+* S)).map (e.symm : S →+* R) = I :=
  _root_.Ideal.map_of_equiv e

private lemma map_map_symm_semiring (e : R ≃+* S) (J : Ideal S) :
    (J.map (e.symm : S →+* R)).map (e : R →+* S) = J := by
  rw [_root_.Ideal.map_map, ← _root_.RingEquiv.toRingHom_eq_coe,
    ← _root_.RingEquiv.toRingHom_eq_coe, _root_.RingEquiv.toRingHom_comp_symm_toRingHom,
    _root_.Ideal.map_id]

private lemma map_injective_semiring (e : R ≃+* S) :
    Function.Injective (_root_.Ideal.map (e : R →+* S)) :=
  fun _ _ h ↦ by
    simpa only [map_symm_map_semiring] using congrArg (_root_.Ideal.map (e.symm : S →+* R)) h

private lemma map_ne_top_semiring_iff (e : R ≃+* S) {I : Ideal R} :
    I.map (e : R →+* S) ≠ ⊤ ↔ I ≠ ⊤ :=
  not_congr
    ⟨fun h ↦ map_injective_semiring e (h.trans (_root_.Ideal.map_top _).symm),
      fun h ↦ h ▸ _root_.Ideal.map_top _⟩

private lemma map_inf_semiring (e : R ≃+* S) (A B : Ideal R) :
    (A ⊓ B).map (e : R →+* S) = A.map (e : R →+* S) ⊓ B.map (e : R →+* S) := by
  refine le_antisymm
    (le_inf (_root_.Ideal.map_mono inf_le_left) (_root_.Ideal.map_mono inf_le_right)) ?_
  have h1 : (A.map (e : R →+* S) ⊓ B.map (e : R →+* S)).map (e.symm : S →+* R) ≤ A :=
    (_root_.Ideal.map_mono (f := (e.symm : S →+* R)) inf_le_left).trans_eq
      (map_symm_map_semiring e A)
  have h2 : (A.map (e : R →+* S) ⊓ B.map (e : R →+* S)).map (e.symm : S →+* R) ≤ B :=
    (_root_.Ideal.map_mono (f := (e.symm : S →+* R)) inf_le_right).trans_eq
      (map_symm_map_semiring e B)
  simpa only [map_map_symm_semiring] using _root_.Ideal.map_mono (f := (e : R →+* S)) (le_inf h1 h2)

/-- Semiring equivalences preserve $k$-ideals. -/
theorem RingEquiv.isKIdeal_map_iff (e : R ≃+* S) {I : Ideal R} :
    Ideal.IsKIdeal (I.map (e : R →+* S)) ↔ Ideal.IsKIdeal I := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← map_symm_map_semiring e I, _root_.Ideal.map_comap_of_equiv e.symm]
    exact h.comap (e : R →+* S)
  · rw [_root_.Ideal.map_comap_of_equiv e]
    exact h.comap (e.symm : S →+* R)

private lemma isIrreducible_map_of_isIrreducible (e : R ≃+* S) {I : Ideal R}
    (hI : Ideal.IsIrreducible I) : Ideal.IsIrreducible (I.map (e : R →+* S)) := by
  refine ⟨(map_ne_top_semiring_iff e).mpr hI.ne_top, fun A B hAB ↦ ?_⟩
  have hAB' : A.map (e.symm : S →+* R) ⊓ B.map (e.symm : S →+* R) = I := by
    rw [← map_inf_semiring, hAB, map_symm_map_semiring]
  exact (hI.eq_or_eq hAB').imp
    (fun h ↦ by
      simpa only [map_map_symm_semiring] using congrArg (_root_.Ideal.map (e : R →+* S)) h)
    (fun h ↦ by
      simpa only [map_map_symm_semiring] using congrArg (_root_.Ideal.map (e : R →+* S)) h)

/-- Semiring equivalences preserve irreducible ideals. -/
theorem RingEquiv.isIrreducible_map_iff (e : R ≃+* S) {I : Ideal R} :
    Ideal.IsIrreducible (I.map (e : R →+* S)) ↔ Ideal.IsIrreducible I :=
  ⟨fun h ↦ map_symm_map_semiring e I ▸ isIrreducible_map_of_isIrreducible e.symm h,
    isIrreducible_map_of_isIrreducible e⟩

private lemma isKIrreducible_map_of_isKIrreducible (e : R ≃+* S) {I : Ideal R}
    (hI : Ideal.IsKIrreducible I) : Ideal.IsKIrreducible (I.map (e : R →+* S)) := by
  refine ⟨(RingEquiv.isKIdeal_map_iff e).mpr hI.isKIdeal,
    (map_ne_top_semiring_iff e).mpr hI.ne_top, fun A B hAk hBk hAB ↦ ?_⟩
  have hAB' : A.map (e.symm : S →+* R) ⊓ B.map (e.symm : S →+* R) = I := by
    rw [← map_inf_semiring, hAB, map_symm_map_semiring]
  exact (hI.eq_or_eq ((RingEquiv.isKIdeal_map_iff e.symm).mpr hAk)
      ((RingEquiv.isKIdeal_map_iff e.symm).mpr hBk) hAB').imp
    (fun h ↦ by
      simpa only [map_map_symm_semiring] using congrArg (_root_.Ideal.map (e : R →+* S)) h)
    (fun h ↦ by
      simpa only [map_map_symm_semiring] using congrArg (_root_.Ideal.map (e : R →+* S)) h)

/-- Semiring equivalences preserve $k$-irreducible ideals. -/
theorem RingEquiv.isKIrreducible_map_iff (e : R ≃+* S) {I : Ideal R} :
    Ideal.IsKIrreducible (I.map (e : R →+* S)) ↔ Ideal.IsKIrreducible I :=
  ⟨fun h ↦ map_symm_map_semiring e I ▸ isKIrreducible_map_of_isKIrreducible e.symm h,
    isKIrreducible_map_of_isKIrreducible e⟩

private lemma isKStronglyIrreducible_map_of_isKStronglyIrreducible (e : R ≃+* S) {I : Ideal R}
    (hI : Ideal.IsKStronglyIrreducible I) :
    Ideal.IsKStronglyIrreducible (I.map (e : R →+* S)) := by
  refine ⟨(RingEquiv.isKIdeal_map_iff e).mpr hI.isKIdeal,
    (map_ne_top_semiring_iff e).mpr hI.ne_top, fun A B hAk hBk hAB ↦ ?_⟩
  have hAB' : A.map (e.symm : S →+* R) ⊓ B.map (e.symm : S →+* R) ≤ I := by
    rw [← map_inf_semiring]
    exact (_root_.Ideal.map_mono (f := (e.symm : S →+* R)) hAB).trans_eq
      (map_symm_map_semiring e I)
  exact (hI.inf_le ((RingEquiv.isKIdeal_map_iff e.symm).mpr hAk)
      ((RingEquiv.isKIdeal_map_iff e.symm).mpr hBk) hAB').imp
    (fun h ↦ map_map_symm_semiring e A ▸ _root_.Ideal.map_mono (f := (e : R →+* S)) h)
    (fun h ↦ map_map_symm_semiring e B ▸ _root_.Ideal.map_mono (f := (e : R →+* S)) h)

/-- Semiring equivalences preserve $k$-strongly irreducible ideals. -/
theorem RingEquiv.isKStronglyIrreducible_map_iff (e : R ≃+* S) {I : Ideal R} :
    Ideal.IsKStronglyIrreducible (I.map (e : R →+* S)) ↔ Ideal.IsKStronglyIrreducible I :=
  ⟨fun h ↦ map_symm_map_semiring e I ▸
      isKStronglyIrreducible_map_of_isKStronglyIrreducible e.symm h,
    isKStronglyIrreducible_map_of_isKStronglyIrreducible e⟩

private lemma isMinimalKStronglyIrreducible_map_of_isMinimal (e : R ≃+* S) {I Q : Ideal R}
    (h : Ideal.IsMinimalKStronglyIrreducible I Q) :
    Ideal.IsMinimalKStronglyIrreducible (I.map (e : R →+* S)) (Q.map (e : R →+* S)) := by
  rw [Ideal.isMinimalKStronglyIrreducible_iff]
  refine ⟨(RingEquiv.isKStronglyIrreducible_map_iff e).mpr h.isKStronglyIrreducible,
    _root_.Ideal.map_mono h.le, fun P hP hIP hPQ ↦ ?_⟩
  have heq : P.map (e.symm : S →+* R) = Q := by
    refine h.eq_of_le ((RingEquiv.isKStronglyIrreducible_map_iff e.symm).mpr hP) ?_ ?_
    · exact map_symm_map_semiring e I ▸ _root_.Ideal.map_mono (f := (e.symm : S →+* R)) hIP
    · exact map_symm_map_semiring e Q ▸ _root_.Ideal.map_mono (f := (e.symm : S →+* R)) hPQ
  rw [← heq, map_map_symm_semiring]

/-- Semiring equivalences preserve minimal $k$-strongly irreducible overideals. -/
theorem RingEquiv.isMinimalKStronglyIrreducible_map_iff (e : R ≃+* S) {I Q : Ideal R} :
    Ideal.IsMinimalKStronglyIrreducible (I.map (e : R →+* S)) (Q.map (e : R →+* S)) ↔
      Ideal.IsMinimalKStronglyIrreducible I Q := by
  refine ⟨fun h ↦ ?_, isMinimalKStronglyIrreducible_map_of_isMinimal e⟩
  simpa only [map_symm_map_semiring] using isMinimalKStronglyIrreducible_map_of_isMinimal e.symm h

end RingEquivTransfer

/-! ### 8. Concrete Witnesses on `ℕ` -/

namespace Ideal

section Witnesses

private lemma nat_isKIdeal_span_singleton (d : ℕ) : IsKIdeal (_root_.Ideal.span {d}) := by
  intro x y hx hxy
  rw [_root_.Ideal.mem_span_singleton] at hx hxy ⊢
  exact (Nat.dvd_add_right hx).mp hxy

/-- In `ℕ`, the ideal `Ideal.span {(2 : ℕ)}` is $k$-strongly irreducible. -/
theorem nat_isKStronglyIrreducible_span_two :
    IsKStronglyIrreducible (_root_.Ideal.span {(2 : ℕ)}) :=
  nat_isKMaximal_span_two.isKStronglyIrreducible

/-- In `ℕ`, the ideal `Ideal.span {(2 : ℕ)}` is $k$-irreducible. -/
theorem nat_isKIrreducible_span_two : IsKIrreducible (_root_.Ideal.span {(2 : ℕ)}) :=
  nat_isKStronglyIrreducible_span_two.isKIrreducible

private lemma nat_not_four_dvd_two_mul_mul {x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    ¬ 4 ∣ 2 * (x * y) := by
  rintro ⟨q, hq⟩
  have hxy : x * y = 2 * q := Nat.mul_left_cancel (by decide : 0 < 2) (by omega)
  have hmod : (x * y) % 2 = 0 := Nat.mod_eq_zero_of_dvd ⟨q, hxy⟩
  rw [Nat.mul_mod, hx, hy] at hmod
  omega

private lemma nat_not_four_dvd_mul {x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    ¬ 4 ∣ x * y := by
  rintro ⟨q, hq⟩
  have hmod : (x * y) % 2 = 0 := by rw [hq]; omega
  rw [Nat.mul_mod, hx, hy] at hmod
  omega

/-- In `ℕ`, the ideal `Ideal.span {(4 : ℕ)}` is strongly irreducible. -/
theorem nat_isStronglyIrreducible_span_four :
    (_root_.Ideal.span {(4 : ℕ)}).IsStronglyIrreducible := by
  refine ⟨fun htop ↦ ?_, fun A B hAB ↦ ?_⟩
  · have h1 : (1 : ℕ) ∈ _root_.Ideal.span {(4 : ℕ)} := htop ▸ Submodule.mem_top
    rw [_root_.Ideal.mem_span_singleton] at h1
    omega
  · by_contra! hnot
    obtain ⟨a, haA, ha4⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
    obtain ⟨b, hbB, hb4⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
    rw [_root_.Ideal.mem_span_singleton] at ha4 hb4
    have hm_dvd : ∀ m : ℕ, m ∈ A → m ∈ B → 4 ∣ m := fun m hmA hmB ↦
      _root_.Ideal.mem_span_singleton.mp (hAB ⟨hmA, hmB⟩)
    by_cases ha2 : 2 ∣ a <;> by_cases hb2 : 2 ∣ b
    · obtain ⟨k, rfl⟩ := ha2
      obtain ⟨l, rfl⟩ := hb2
      have h4 : 4 ∣ 2 * (k * l) := hm_dvd (2 * (k * l))
        (by rw [show 2 * (k * l) = l * (2 * k) by ring]; exact A.mul_mem_left l haA)
        (by rw [show 2 * (k * l) = k * (2 * l) by ring]; exact B.mul_mem_left k hbB)
      exact nat_not_four_dvd_two_mul_mul (by omega) (by omega) h4
    · obtain ⟨k, rfl⟩ := ha2
      have h4 : 4 ∣ 2 * (k * b) := hm_dvd (2 * (k * b))
        (by rw [show 2 * (k * b) = b * (2 * k) by ring]; exact A.mul_mem_left b haA)
        (by rw [show 2 * (k * b) = (2 * k) * b by ring]; exact B.mul_mem_left (2 * k) hbB)
      exact nat_not_four_dvd_two_mul_mul (by omega) (by omega) h4
    · obtain ⟨l, rfl⟩ := hb2
      have h4 : 4 ∣ 2 * (a * l) := hm_dvd (2 * (a * l))
        (by rw [show 2 * (a * l) = (2 * l) * a by ring]; exact A.mul_mem_left (2 * l) haA)
        (by rw [show 2 * (a * l) = a * (2 * l) by ring]; exact B.mul_mem_left a hbB)
      exact nat_not_four_dvd_two_mul_mul (by omega) (by omega) h4
    · have h4 : 4 ∣ a * b := hm_dvd (a * b)
        (by rw [mul_comm]; exact A.mul_mem_left b haA) (B.mul_mem_left a hbB)
      exact nat_not_four_dvd_mul (by omega) (by omega) h4

/-- In `ℕ`, the ideal `Ideal.span {(4 : ℕ)}` is $k$-strongly irreducible. -/
theorem nat_isKStronglyIrreducible_span_four :
    IsKStronglyIrreducible (_root_.Ideal.span {(4 : ℕ)}) :=
  IsStronglyIrreducible.isKStronglyIrreducible_of_isKIdeal nat_isStronglyIrreducible_span_four
    (nat_isKIdeal_span_singleton 4)

/-- In `ℕ`, the ideal `Ideal.span {(4 : ℕ)}` is $k$-irreducible. -/
theorem nat_isKIrreducible_span_four : IsKIrreducible (_root_.Ideal.span {(4 : ℕ)}) :=
  nat_isKStronglyIrreducible_span_four.isKIrreducible

/-- In `ℕ`, the ideal `Ideal.span {(4 : ℕ)}` is not $k$-semiprime, separating $k$-strong
irreducibility from $k$-primality. -/
theorem nat_not_isKSemiprime_span_four : ¬ IsKSemiprime (_root_.Ideal.span {(4 : ℕ)}) := by
  intro h
  have h2 : (2 : ℕ) ∈ _root_.Ideal.span {(4 : ℕ)} :=
    h.isSemiprime.mem_of_sq_mem (_root_.Ideal.mem_span_singleton.mpr (by decide : 4 ∣ 2 ^ 2))
  rw [_root_.Ideal.mem_span_singleton] at h2
  omega

/-- In `ℕ`, the ideal `Ideal.span {(4 : ℕ)}` is not $k$-prime. -/
theorem nat_not_isKPrime_span_four : ¬ IsKPrime (_root_.Ideal.span {(4 : ℕ)}) :=
  fun h ↦ nat_not_isKSemiprime_span_four h.isKSemiprime

private lemma nat_span_two_inf_span_three :
    _root_.Ideal.span {(2 : ℕ)} ⊓ _root_.Ideal.span {(3 : ℕ)} = _root_.Ideal.span {(6 : ℕ)} := by
  ext x
  simp only [Submodule.mem_inf, _root_.Ideal.mem_span_singleton]
  omega

/-- In `ℕ`, `Ideal.span {(6 : ℕ)}` is not $k$-irreducible (though it is $k$-semiprime). -/
theorem nat_not_isKIrreducible_span_six : ¬ IsKIrreducible (_root_.Ideal.span {(6 : ℕ)}) := by
  intro h
  rcases h.eq_or_eq (nat_isKIdeal_span_singleton 2) (nat_isKIdeal_span_singleton 3)
      nat_span_two_inf_span_three with h26 | h36
  · have h2 : (2 : ℕ) ∈ _root_.Ideal.span {(6 : ℕ)} := h26 ▸ _root_.Ideal.subset_span rfl
    rw [_root_.Ideal.mem_span_singleton] at h2; omega
  · have h3 : (3 : ℕ) ∈ _root_.Ideal.span {(6 : ℕ)} := h36 ▸ _root_.Ideal.subset_span rfl
    rw [_root_.Ideal.mem_span_singleton] at h3; omega

/-- In `ℕ`, `Ideal.span {(6 : ℕ)}` is not $k$-strongly irreducible. -/
theorem nat_not_isKStronglyIrreducible_span_six :
    ¬ IsKStronglyIrreducible (_root_.Ideal.span {(6 : ℕ)}) :=
  fun h ↦ nat_not_isKIrreducible_span_six h.isKIrreducible

/-- In `ℕ`, `Ideal.span {(6 : ℕ)}` is neither irreducible nor strongly irreducible. -/
theorem nat_not_isIrreducible_span_six : ¬ IsIrreducible (_root_.Ideal.span {(6 : ℕ)}) :=
  fun h ↦ nat_not_isKIrreducible_span_six
    (h.isKIrreducible_of_isKIdeal (nat_isKIdeal_span_singleton 6))

/-- In `ℕ`, `Ideal.span {(6 : ℕ)}` is not strongly irreducible. -/
theorem nat_not_isStronglyIrreducible_span_six :
    ¬ (_root_.Ideal.span {(6 : ℕ)}).IsStronglyIrreducible :=
  fun h ↦ nat_not_isIrreducible_span_six (IsStronglyIrreducible.isIrreducible h)

/-- `KIdeal ℕ` is not totally ordered, as witnessed by `2ℕ` and `3ℕ`. -/
theorem nat_kIdeal_not_total : ¬ ∀ A B : KIdeal ℕ, A ≤ B ∨ B ≤ A := by
  intro htot
  rcases htot natEvenKIdeal natThreeKIdeal with h23 | h32
  · have h2 : (2 : ℕ) ∈ natThreeKIdeal := h23 (_root_.Ideal.subset_span rfl)
    change (2 : ℕ) ∈ _root_.Ideal.span {(3 : ℕ)} at h2
    rw [_root_.Ideal.mem_span_singleton] at h2; omega
  · have h3 : (3 : ℕ) ∈ natEvenKIdeal := h32 (_root_.Ideal.subset_span rfl)
    change (3 : ℕ) ∈ _root_.Ideal.span {(2 : ℕ)} at h3
    rw [_root_.Ideal.mem_span_singleton] at h3; omega

end Witnesses

end Ideal

end PaperLib

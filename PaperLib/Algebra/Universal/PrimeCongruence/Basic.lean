module

public import PaperLib.Algebra.Universal.ModularCommutator

/-!
# Prime, Minimal Prime, Maximal, Two-Class, and Radical Congruences, and $m$-Systems

This module develops the algebraic core of prime congruence spectral theory in universal algebra
over `FirstOrder.Language`, following Freese–McKenzie (1987) and Agliano (1993):

- **Spectral classes and $m$-systems**: prime congruences `Congruence.IsPrime`, the prime spectrum
  set `primeSpectrumSet` and poset `PrimeSpectrum`, minimal prime congruences
  `Congruence.IsMinimalPrime` and `minimalPrimeSpectrumSet`, maximal congruences
  `maximalSpectrumSet`, two-class congruences `twoClassCongruenceSet`, radical congruences
  `Congruence.radical` and `Congruence.IsRadical`, and $m$-systems `IsMSystem`.
- **Principal criterion, $m$-system complements, and lattice specializations**:
  `Congruence.isPrime_iff_forall_principal`, `Congruence.isPrime_iff_isMSystem_compl`,
  meet-primality (`Congruence.isPrime_iff_infPrime`), linear-order spectra
  (`primeSpectrumSet_eq_compl_singleton_top_of_total`), meet-irreducibility
  (`Congruence.isPrime_iff_infIrred`, `IsJonssonTermSeqOn.isPrime_iff_infIrred`,
  `isPrime_iff_infIrred_of_isCongruenceDistributiveClass`), and finite unique upper covers
  (`Congruence.infIrred_iff_existsUnique_covBy`, `Congruence.isPrime_iff_existsUnique_covBy`).
- **Two-class pullbacks, maximal-implies-prime, Boolean spectra, and antichains**:
  `twoClassCongruenceSet_subset_maximalSpectrumSet`,
  `preimage_comap_singleton_top_of_isSemidegenerateClass`,
  `image_comap_twoClassCongruenceSet_subset_of_preimage_top`,
  `image_comap_twoClassCongruenceSet_subset_of_isSemidegenerateClass`,
  `IsDayTermSeqOn.maximalSpectrumSet_subset_primeSpectrumSet`,
  `maximalSpectrumSet_subset_primeSpectrumSet_of_isSemidegenerateClass`,
  `maximalSpectrumSet_subset_primeSpectrumSet_of_isCongruenceDistributive`,
  `maximalSpectrumSet_subset_primeSpectrumSet_of_isCongruenceDistributiveClass`,
  `primeSpectrumSet_subset_maximalSpectrumSet_of_complemented`,
  `primeSpectrumSet_eq_maximalSpectrumSet_of_boolean`,
  `isAntichain_primeSpectrumSet_of_eq_maximalSpectrumSet`, and
  `primeSpectrumSet_eq_maximalSpectrumSet_iff_isAntichain`.
- **$m$-system pushforwards, Agliano's separation lemma, radical laws, and minimal primes**:
  `Congruence.commutator_principal_map_rel`, `IsMSystem.image_hom`,
  `exists_maximal_avoiding`, `exists_maximal_avoiding_isMSystem`,
  `IsDayTermSeqOn.isPrime_of_maximal_avoiding_isMSystem`,
  `IsDayTermSeqOn.exists_isPrime_avoiding_isMSystem`, radical congruence laws
  (`Congruence.le_radical`, `Congruence.radical_mono`, `Congruence.radical_idem`,
  `Congruence.radical_top`, `Congruence.IsPrime.radical_eq`,
  `Congruence.isRadical_iff_eq_sInf_prime`, `Congruence.radical_commutator`,
  `Congruence.radical_inf`, `IsDayTermSeqOn.mem_radical_iff_forall_isMSystem`), and minimal prime
  existence (`Congruence.exists_minimal_isPrime_between`, `Congruence.exists_isMinimalPrime_le`).

## Main declarations

- `FirstOrder.Language.Congruence.IsPrime`, `FirstOrder.Language.primeSpectrumSet`,
  `FirstOrder.Language.PrimeSpectrum`, `FirstOrder.Language.Congruence.IsMinimalPrime`,
  `FirstOrder.Language.minimalPrimeSpectrumSet`, `FirstOrder.Language.maximalSpectrumSet`,
  `FirstOrder.Language.twoClassCongruenceSet`, `FirstOrder.Language.Congruence.radical`,
  `FirstOrder.Language.Congruence.IsRadical`, `FirstOrder.Language.IsMSystem`.
- `FirstOrder.Language.Congruence.isPrime_iff_forall_principal`,
  `FirstOrder.Language.Congruence.isPrime_iff_isMSystem_compl`,
  `FirstOrder.Language.Congruence.isPrime_iff_infPrime`,
  `FirstOrder.Language.Congruence.isPrime_iff_ne_top_of_total`,
  `FirstOrder.Language.primeSpectrumSet_eq_compl_singleton_top_of_total`,
  `FirstOrder.Language.Congruence.isPrime_iff_infIrred`,
  `FirstOrder.Language.Congruence.isPrime_iff_existsUnique_covBy`.
- `FirstOrder.Language.twoClassCongruenceSet_subset_maximalSpectrumSet`,
  `FirstOrder.Language.preimage_comap_singleton_top_of_isSemidegenerateClass`,
  `FirstOrder.Language.image_comap_twoClassCongruenceSet_subset_of_preimage_top`,
  `FirstOrder.Language.image_comap_twoClassCongruenceSet_subset_of_isSemidegenerateClass`,
  `FirstOrder.Language.IsDayTermSeqOn.maximalSpectrumSet_subset_primeSpectrumSet`,
  `FirstOrder.Language.maximalSpectrumSet_subset_primeSpectrumSet_of_isSemidegenerateClass`,
  `FirstOrder.Language.maximalSpectrumSet_subset_primeSpectrumSet_of_isCongruenceDistributive`,
  `FirstOrder.Language.maximalSpectrumSet_subset_primeSpectrumSet_of_isCongruenceDistributiveClass`,
  `FirstOrder.Language.primeSpectrumSet_subset_maximalSpectrumSet_of_complemented`,
  `FirstOrder.Language.primeSpectrumSet_eq_maximalSpectrumSet_of_boolean`,
  `FirstOrder.Language.isAntichain_primeSpectrumSet_of_eq_maximalSpectrumSet`,
  `FirstOrder.Language.primeSpectrumSet_eq_maximalSpectrumSet_iff_isAntichain`.
- `FirstOrder.Language.Congruence.commutator_principal_map_rel`,
  `FirstOrder.Language.IsMSystem.image_hom`,
  `FirstOrder.Language.exists_maximal_avoiding`,
  `FirstOrder.Language.exists_maximal_avoiding_isMSystem`,
  `FirstOrder.Language.IsDayTermSeqOn.isPrime_of_maximal_avoiding_isMSystem`,
  `FirstOrder.Language.Congruence.radical_commutator`,
  `FirstOrder.Language.Congruence.radical_inf`,
  `FirstOrder.Language.IsDayTermSeqOn.mem_radical_iff_forall_isMSystem`,
  `FirstOrder.Language.Congruence.exists_minimal_isPrime_between`,
  `FirstOrder.Language.Congruence.exists_isMinimalPrime_le`.
-/

@[expose] public section

universe u v w w'

open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### Prime, Minimal Prime, Maximal, Two-Class, and Radical Congruences, and $m$-Systems -/

namespace Congruence

section PrimeDef

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- A congruence `ϕ` on an `L`-structure `M` is *prime* if `ϕ ≠ ⊤` and whenever
`[α, β]_M ≤ ϕ`, either `α ≤ ϕ` or `β ≤ ϕ`. -/
def IsPrime (ϕ : L.Congruence M) : Prop :=
  ϕ ≠ ⊤ ∧ ∀ α β : L.Congruence M, α.commutator β ≤ ϕ → α ≤ ϕ ∨ β ≤ ϕ

/-- Definitional unfolding of `Congruence.IsPrime`. -/
theorem isPrime_def (ϕ : L.Congruence M) :
    ϕ.IsPrime = (ϕ ≠ ⊤ ∧ ∀ α β : L.Congruence M, α.commutator β ≤ ϕ → α ≤ ϕ ∨ β ≤ ϕ) := rfl

@[grind =] theorem isPrime_iff {ϕ : L.Congruence M} :
    ϕ.IsPrime ↔ ϕ ≠ ⊤ ∧ ∀ α β : L.Congruence M, α.commutator β ≤ ϕ → α ≤ ϕ ∨ β ≤ ϕ := Iff.rfl

/-- Every prime congruence is proper (`ϕ ≠ ⊤`). -/
theorem IsPrime.ne_top {ϕ : L.Congruence M} (hϕ : ϕ.IsPrime) : ϕ ≠ ⊤ := hϕ.1

/-- Primality elimination: if `ϕ` is prime and `[α, β]_M ≤ ϕ`, then `α ≤ ϕ` or `β ≤ ϕ`. -/
theorem IsPrime.le_or_le {ϕ α β : L.Congruence M} (hϕ : ϕ.IsPrime) (h : α.commutator β ≤ ϕ) :
    α ≤ ϕ ∨ β ≤ ϕ := hϕ.2 α β h

@[simp] theorem not_isPrime_top : ¬ (⊤ : L.Congruence M).IsPrime := fun h ↦ h.1 rfl

end PrimeDef
end Congruence

/-- The set `Spec(M) ⊆ Con_L(M)` of all prime congruences of an `L`-structure `M`. -/
def primeSpectrumSet (L : Language.{u, v}) (M : Type w) [L.Structure M] : Set (L.Congruence M) :=
  {ϕ | ϕ.IsPrime}

/-- Definitional unfolding of `primeSpectrumSet L M`. -/
theorem primeSpectrumSet_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    primeSpectrumSet L M = {ϕ | ϕ.IsPrime} := rfl

@[simp, grind =] theorem mem_primeSpectrumSet_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {ϕ : L.Congruence M} : ϕ ∈ primeSpectrumSet L M ↔ ϕ.IsPrime := Iff.rfl

/-- The prime congruence spectrum `L.PrimeSpectrum M` (`Spec(M)`) of an `L`-structure `M`,
equipped with the congruence-inclusion partial order. -/
def PrimeSpectrum (L : Language.{u, v}) (M : Type w) [L.Structure M] : Type w :=
  {ϕ : L.Congruence M // ϕ.IsPrime}

/-- Definitional unfolding of `L.PrimeSpectrum M` as the subtype of prime congruences. -/
theorem primeSpectrum_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    L.PrimeSpectrum M = {ϕ : L.Congruence M // ϕ.IsPrime} := rfl

namespace PrimeSpectrum
section PartialOrder
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Underlying congruence in `L.Congruence M` of a point of `L.PrimeSpectrum M`. -/
@[coe] def toCongruence (p : L.PrimeSpectrum M) : L.Congruence M := p.1

/-- Definitional unfolding of `PrimeSpectrum.toCongruence`. -/
theorem toCongruence_def (p : L.PrimeSpectrum M) : p.toCongruence = p.1 := rfl

/-- Canonical coercion from `L.PrimeSpectrum M` to `L.Congruence M`. -/
instance instCoeOut : CoeOut (L.PrimeSpectrum M) (L.Congruence M) := ⟨toCongruence⟩

/-- Coercion from `L.PrimeSpectrum M` to `L.Congruence M` is injective. -/
theorem coe_injective : Function.Injective ((↑) : L.PrimeSpectrum M → L.Congruence M) :=
  fun _ _ h ↦ Subtype.ext h

@[ext] theorem ext {p q : L.PrimeSpectrum M}
    (h : (p : L.Congruence M) = (q : L.Congruence M)) : p = q := Subtype.ext h

@[simp, norm_cast] theorem coe_mk (ϕ : L.Congruence M) (hϕ : ϕ.IsPrime) :
    ((⟨ϕ, hϕ⟩ : L.PrimeSpectrum M) : L.Congruence M) = ϕ := rfl

@[simp, norm_cast, grind =] theorem coe_inj {p q : L.PrimeSpectrum M} :
    (p : L.Congruence M) = (q : L.Congruence M) ↔ p = q := Subtype.ext_iff.symm

@[simp] theorem coe_isPrime (p : L.PrimeSpectrum M) : (p : L.Congruence M).IsPrime := p.2

/-- Partial order on `L.PrimeSpectrum M` induced by inclusion of congruences. -/
instance instPartialOrder : PartialOrder (L.PrimeSpectrum M) where
  le p q := (p : L.Congruence M) ≤ (q : L.Congruence M)
  lt p q := (p : L.Congruence M) < (q : L.Congruence M)
  le_refl p := le_refl (p : L.Congruence M)
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)

@[simp, norm_cast, grind =] theorem coe_le_coe {p q : L.PrimeSpectrum M} :
    (p : L.Congruence M) ≤ (q : L.Congruence M) ↔ p ≤ q := Iff.rfl

@[simp, norm_cast, grind =] theorem coe_lt_coe {p q : L.PrimeSpectrum M} :
    (p : L.Congruence M) < (q : L.Congruence M) ↔ p < q := Iff.rfl

end PartialOrder
end PrimeSpectrum

namespace Congruence
section MinimalPrimeDef
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- A congruence `ϕ` is a *minimal prime congruence* if it is prime and minimal among prime
congruences under inclusion. -/
def IsMinimalPrime (ϕ : L.Congruence M) : Prop :=
  ϕ.IsPrime ∧ ∀ ψ : L.Congruence M, ψ.IsPrime → ψ ≤ ϕ → ϕ ≤ ψ

/-- Definitional unfolding of `Congruence.IsMinimalPrime`. -/
theorem isMinimalPrime_def (ϕ : L.Congruence M) :
    ϕ.IsMinimalPrime = (ϕ.IsPrime ∧ ∀ ψ : L.Congruence M, ψ.IsPrime → ψ ≤ ϕ → ϕ ≤ ψ) := rfl

@[grind =] theorem isMinimalPrime_iff {ϕ : L.Congruence M} :
    ϕ.IsMinimalPrime ↔ ϕ.IsPrime ∧ ∀ ψ : L.Congruence M, ψ.IsPrime → ψ ≤ ϕ → ϕ ≤ ψ := Iff.rfl

/-- Every minimal prime congruence is prime. -/
theorem IsMinimalPrime.isPrime {ϕ : L.Congruence M} (hϕ : ϕ.IsMinimalPrime) : ϕ.IsPrime := hϕ.1

/-- Any prime congruence below a minimal prime congruence equals it. -/
theorem IsMinimalPrime.eq_of_le {ϕ ψ : L.Congruence M} (hϕ : ϕ.IsMinimalPrime) (hψ : ψ.IsPrime)
    (hle : ψ ≤ ϕ) : ψ = ϕ := le_antisymm hle (hϕ.2 ψ hψ hle)

/-- `ϕ.IsMinimalPrime` is equivalent to `Minimal (· ∈ primeSpectrumSet L M) ϕ`. -/
theorem isMinimalPrime_iff_minimal {ϕ : L.Congruence M} :
    ϕ.IsMinimalPrime ↔ Minimal (· ∈ primeSpectrumSet L M) ϕ := Iff.rfl

end MinimalPrimeDef
end Congruence

/-- The set `Min(M) ⊆ Con_L(M)` of all minimal prime congruences of an `L`-structure `M`. -/
def minimalPrimeSpectrumSet (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Set (L.Congruence M) := {ϕ | ϕ.IsMinimalPrime}

/-- Definitional unfolding of `minimalPrimeSpectrumSet L M`. -/
theorem minimalPrimeSpectrumSet_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    minimalPrimeSpectrumSet L M = {ϕ | ϕ.IsMinimalPrime} := rfl

/-- Membership in `minimalPrimeSpectrumSet L M` is minimal primality. -/
@[simp, grind =] theorem mem_minimalPrimeSpectrumSet_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {ϕ : L.Congruence M} :
    ϕ ∈ minimalPrimeSpectrumSet L M ↔ ϕ.IsMinimalPrime := Iff.rfl

/-- Every minimal prime congruence lies in `primeSpectrumSet L M`. -/
theorem minimalPrimeSpectrumSet_subset_primeSpectrumSet {L : Language.{u, v}} {M : Type w}
    [L.Structure M] : minimalPrimeSpectrumSet L M ⊆ primeSpectrumSet L M := fun _ h ↦ h.isPrime

/-- The set `Max(M) ⊆ Con_L(M)` of maximal proper congruences (coatoms of `L.Congruence M`). -/
def maximalSpectrumSet (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Set (L.Congruence M) := {ϕ | IsCoatom ϕ}

/-- Definitional unfolding of `maximalSpectrumSet L M`. -/
theorem maximalSpectrumSet_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    maximalSpectrumSet L M = {ϕ | IsCoatom ϕ} := rfl

/-- Membership in `maximalSpectrumSet L M` is being a coatom of `L.Congruence M`. -/
@[simp, grind =] theorem mem_maximalSpectrumSet_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {ϕ : L.Congruence M} :
    ϕ ∈ maximalSpectrumSet L M ↔ IsCoatom ϕ := Iff.rfl

/-- The set `Con_2(M) ⊆ Con_L(M)` of two-class congruences, i.e. congruences `θ` with
`Nat.card θ.Quotient = 2`. -/
def twoClassCongruenceSet (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Set (L.Congruence M) := {θ | Nat.card θ.Quotient = 2}

/-- Definitional unfolding of `twoClassCongruenceSet L M`. -/
theorem twoClassCongruenceSet_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    twoClassCongruenceSet L M = {θ | Nat.card θ.Quotient = 2} := rfl

/-- Membership in `twoClassCongruenceSet L M` is `Nat.card θ.Quotient = 2`. -/
@[simp, grind =] theorem mem_twoClassCongruenceSet_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {θ : L.Congruence M} :
    θ ∈ twoClassCongruenceSet L M ↔ Nat.card θ.Quotient = 2 := Iff.rfl

namespace Congruence

section RadicalDef

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The radical congruence `ρ_M(θ) = sInf {ϕ ∈ Spec(M) | θ ≤ ϕ}` of `θ : L.Congruence M`. -/
def radical (θ : L.Congruence M) : L.Congruence M :=
  sInf {ϕ : L.Congruence M | ϕ.IsPrime ∧ θ ≤ ϕ}

/-- Definitional unfolding of `Congruence.radical`. -/
theorem radical_def (θ : L.Congruence M) :
    θ.radical = sInf {ϕ : L.Congruence M | ϕ.IsPrime ∧ θ ≤ ϕ} := rfl

/-- Pointwise relation characterization of `θ.radical`. -/
@[simp, grind =] theorem radical_rel (θ : L.Congruence M) {x y : M} :
    θ.radical x y ↔ ∀ ϕ : L.Congruence M, ϕ.IsPrime → θ ≤ ϕ → ϕ x y := by
  rw [radical_def, sInf_rel]
  exact ⟨fun h ϕ hϕ hle ↦ h ϕ ⟨hϕ, hle⟩, fun h ϕ ⟨hϕ, hle⟩ ↦ h ϕ hϕ hle⟩

/-- A congruence `θ` is *radical* if `θ.radical = θ`. -/
def IsRadical (θ : L.Congruence M) : Prop := θ.radical = θ

/-- Definitional unfolding of `Congruence.IsRadical`. -/
theorem isRadical_def (θ : L.Congruence M) : θ.IsRadical = (θ.radical = θ) := rfl

/-- Characterization of `Congruence.IsRadical`. -/
@[grind =] theorem isRadical_iff {θ : L.Congruence M} : θ.IsRadical ↔ θ.radical = θ := Iff.rfl

end RadicalDef

end Congruence

/-- A subset `S ⊆ M × M` is an *$m$-system* of an `L`-structure `M` if `S` is nonempty and for
all `(a, b), (c, d) ∈ S` there exists `(u, v) ∈ S` lying in `[Cg(a, b), Cg(c, d)]_M`. -/
def IsMSystem (L : Language.{u, v}) (M : Type w) [L.Structure M] (S : Set (M × M)) : Prop :=
  S.Nonempty ∧
  ∀ p ∈ S, ∀ q ∈ S,
    ∃ r ∈ S, (Congruence.principal (L := L) p.1 p.2).commutator
      (Congruence.principal (L := L) q.1 q.2) r.1 r.2

/-- Definitional unfolding of `IsMSystem L M S`. -/
theorem isMSystem_def (L : Language.{u, v}) (M : Type w) [L.Structure M] (S : Set (M × M)) :
    IsMSystem L M S =
      (S.Nonempty ∧
       ∀ p ∈ S, ∀ q ∈ S,
         ∃ r ∈ S, (Congruence.principal (L := L) p.1 p.2).commutator
           (Congruence.principal (L := L) q.1 q.2) r.1 r.2) := rfl

/-- Characterization of `IsMSystem L M S`. -/
@[grind =] theorem isMSystem_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {S : Set (M × M)} :
    IsMSystem L M S ↔
      S.Nonempty ∧
      ∀ p ∈ S, ∀ q ∈ S,
        ∃ r ∈ S, (Congruence.principal (L := L) p.1 p.2).commutator
          (Congruence.principal (L := L) q.1 q.2) r.1 r.2 := Iff.rfl

/-! ### Principal Criterion, $m$-System Complements, and Lattice Specializations -/

section PrincipalAndLattice

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

namespace Congruence

/-- **Principal Primality Criterion**: a congruence `ϕ` is prime iff `ϕ ≠ ⊤` and whenever
`[Cg(a, b), Cg(c, d)]_M ≤ ϕ`, either `ϕ a b` or `ϕ c d`. -/
theorem isPrime_iff_forall_principal {ϕ : L.Congruence M} :
    ϕ.IsPrime ↔
      ϕ ≠ ⊤ ∧
      ∀ a b c d : M,
        (principal (L := L) a b).commutator (principal (L := L) c d) ≤ ϕ → ϕ a b ∨ ϕ c d := by
  refine ⟨fun ⟨hne, hp⟩ ↦ ⟨hne, fun a b c d h ↦ ?_⟩, fun ⟨hne, hp⟩ ↦ ⟨hne, fun α β h ↦ ?_⟩⟩
  · simpa only [principal_le_iff] using hp _ _ h
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hα, hβ⟩
    rw [le_def] at hα hβ
    push Not at hα hβ
    obtain ⟨a, b, hab, hϕab⟩ := hα
    obtain ⟨c, d, hcd, hϕcd⟩ := hβ
    have hle : (principal (L := L) a b).commutator (principal (L := L) c d) ≤ ϕ :=
      (commutator_mono (principal_le_iff.mpr hab) (principal_le_iff.mpr hcd)).trans h
    exact (hp a b c d hle).elim hϕab hϕcd

/-- **Complement $m$-System Characterization**: a congruence `ϕ` is prime iff its complement
`{(a, b) ∈ M × M | ¬ ϕ a b}` is an $m$-system of `M`. -/
theorem isPrime_iff_isMSystem_compl {ϕ : L.Congruence M} :
    ϕ.IsPrime ↔ IsMSystem L M {p : M × M | ¬ ϕ p.1 p.2} := by
  rw [isPrime_iff_forall_principal, isMSystem_iff]
  have hne : ϕ ≠ ⊤ ↔ ({p : M × M | ¬ ϕ p.1 p.2}).Nonempty := by
    constructor
    · intro h
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply h
      refine Congruence.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      by_contra hxy
      exact Set.eq_empty_iff_forall_notMem.mp hempty (x, y) hxy
    · rintro ⟨⟨a, b⟩, hab⟩ htop
      exact hab (htop ▸ trivial)
  refine and_congr hne ⟨fun hp p hp' q hq' ↦ ?_, fun hm a b c d hle ↦ ?_⟩
  · by_contra hnone
    push Not at hnone
    have hle : (principal (L := L) p.1 p.2).commutator (principal (L := L) q.1 q.2) ≤ ϕ :=
      fun u v huv ↦ by_contra fun hnot ↦ hnone (u, v) hnot huv
    exact (hp p.1 p.2 q.1 q.2 hle).elim hp' hq'
  · by_contra hnot
    push Not at hnot
    obtain ⟨r, hrnot, hrcomm⟩ := hm (a, b) hnot.1 (c, d) hnot.2
    exact hrnot (hle hrcomm)

/-- When the commutator coincides with congruence meet (`[α, β]_M = α ⊓ β`), prime congruences
are precisely meet-prime elements (`InfPrime`) of `L.Congruence M`. -/
theorem isPrime_iff_infPrime (hcomm : ∀ α β : L.Congruence M, α.commutator β = α ⊓ β)
    {ϕ : L.Congruence M} : ϕ.IsPrime ↔ InfPrime ϕ := by
  rw [isPrime_iff, InfPrime, isMax_iff_eq_top]
  exact and_congr_right fun _ ↦
    ⟨fun h α β hle ↦ h α β (by rwa [hcomm]), fun h α β hle ↦ h (by rwa [← hcomm])⟩

/-- When `[·, ·]_M = ⊓` and `L.Congruence M` is totally ordered, a congruence is prime iff it
is proper (`ϕ ≠ ⊤`). -/
theorem isPrime_iff_ne_top_of_total (hcomm : ∀ α β : L.Congruence M, α.commutator β = α ⊓ β)
    (htot : ∀ α β : L.Congruence M, α ≤ β ∨ β ≤ α) {ϕ : L.Congruence M} :
    ϕ.IsPrime ↔ ϕ ≠ ⊤ := by
  rw [isPrime_iff_infPrime hcomm, InfPrime, isMax_iff_eq_top]
  refine ⟨And.left, fun hne ↦ ⟨hne, fun α β hle ↦ ?_⟩⟩
  rcases htot α β with hαβ | hβα
  · exact Or.inl ((le_inf le_rfl hαβ).trans hle)
  · exact Or.inr ((le_inf hβα le_rfl).trans hle)

/-- When `L.Congruence M` is distributive and `[·, ·]_M = ⊓`, prime congruences coincide with
meet-irreducible elements (`InfIrred`) of `L.Congruence M`. -/
theorem isPrime_iff_infIrred (hdist : IsCongruenceDistributive L M)
    (hcomm : ∀ α β : L.Congruence M, α.commutator β = α ⊓ β) {ϕ : L.Congruence M} :
    ϕ.IsPrime ↔ InfIrred ϕ := by
  rw [isPrime_iff_infPrime hcomm]
  refine ⟨InfPrime.infIrred, fun ⟨hmax, hirred⟩ ↦ ⟨hmax, fun α β hle ↦ ?_⟩⟩
  have hsup : (α ⊔ ϕ) ⊓ (β ⊔ ϕ) = ϕ := by
    rw [← hdist.sup_inf_right, sup_eq_right.mpr hle]
  rcases hirred hsup with hα | hβ
  · exact Or.inl (sup_eq_right.mp hα)
  · exact Or.inr (sup_eq_right.mp hβ)

/-- On any structure with finitely many congruences, a congruence `ϕ` is meet-irreducible
(`InfIrred ϕ`) iff it has a unique upper cover `ψ` (`ϕ ⋖ ψ`). -/
theorem infIrred_iff_existsUnique_covBy [Finite (L.Congruence M)] {ϕ : L.Congruence M} :
    InfIrred ϕ ↔ ∃! ψ : L.Congruence M, ϕ ⋖ ψ := by
  have hex_cov : ∀ θ : L.Congruence M, ϕ < θ → ∃ ψ : L.Congruence M, ϕ ⋖ ψ ∧ ψ ≤ θ := by
    intro θ hθ
    obtain ⟨ψ, ⟨hϕψ, hψθ⟩, hmin⟩ :=
      (wellFounded_lt (α := L.Congruence M)).has_min
        {η : L.Congruence M | ϕ < η ∧ η ≤ θ} ⟨θ, hθ, le_rfl⟩
    exact ⟨ψ, ⟨hϕψ, fun η hϕη hηψ ↦ hmin η ⟨hϕη, hηψ.le.trans hψθ⟩ hηψ⟩, hψθ⟩
  constructor
  · intro ⟨hmax, hirred⟩
    have hne : ϕ ≠ ⊤ := mt isMax_iff_eq_top.mpr hmax
    obtain ⟨ψ, hcov, -⟩ := hex_cov ⊤ (lt_top_iff_ne_top.mpr hne)
    refine ⟨ψ, hcov, fun ψ' hcov' ↦ ?_⟩
    by_contra hne'
    have hinf_lt : ψ ⊓ ψ' < ψ := by
      refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
      have hle : ψ ≤ ψ' := heq ▸ inf_le_right
      exact hcov'.2 hcov.1 (lt_of_le_of_ne hle (Ne.symm hne'))
    have hinf_eq : ψ ⊓ ψ' = ϕ :=
      le_antisymm (by_contra fun hnot ↦ hcov.2 (lt_of_le_of_ne (le_inf hcov.1.le hcov'.1.le)
        (fun h ↦ hnot h.symm.le)) hinf_lt) (le_inf hcov.1.le hcov'.1.le)
    rcases hirred hinf_eq with rfl | rfl
    · exact hcov.1.false
    · exact hcov'.1.false
  · rintro ⟨ψ, hcov, huniq⟩
    refine ⟨mt isMax_iff_eq_top.mp (ne_top_of_lt hcov.1), fun α β hinf ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have hϕα : ϕ < α := lt_of_le_of_ne (hinf ▸ inf_le_left) (Ne.symm hnot.1)
    have hϕβ : ϕ < β := lt_of_le_of_ne (hinf ▸ inf_le_right) (Ne.symm hnot.2)
    obtain ⟨ψ₁, hcov₁, hψ₁α⟩ := hex_cov α hϕα
    obtain ⟨ψ₂, hcov₂, hψ₂β⟩ := hex_cov β hϕβ
    rw [huniq ψ₁ hcov₁] at hψ₁α
    rw [huniq ψ₂ hcov₂] at hψ₂β
    have hle : ψ ≤ ϕ := hinf ▸ le_inf hψ₁α hψ₂β
    exact hcov.1.not_ge hle

/-- On a congruence-distributive structure with finitely many congruences and `[·, ·]_M = ⊓`,
a congruence is prime iff it has a unique upper cover. -/
theorem isPrime_iff_existsUnique_covBy [Finite (L.Congruence M)]
    (hdist : IsCongruenceDistributive L M)
    (hcomm : ∀ α β : L.Congruence M, α.commutator β = α ⊓ β) {ϕ : L.Congruence M} :
    ϕ.IsPrime ↔ ∃! ψ : L.Congruence M, ϕ ⋖ ψ :=
  (isPrime_iff_infIrred hdist hcomm).trans infIrred_iff_existsUnique_covBy

end Congruence

/-- When `[·, ·]_M = ⊓` and `L.Congruence M` is totally ordered,
`primeSpectrumSet L M = {⊤}ᶜ`. -/
theorem primeSpectrumSet_eq_compl_singleton_top_of_total
    (hcomm : ∀ α β : L.Congruence M, α.commutator β = α ⊓ β)
    (htot : ∀ α β : L.Congruence M, α ≤ β ∨ β ≤ α) :
    primeSpectrumSet L M = {⊤}ᶜ := by
  ext ϕ
  exact Congruence.isPrime_iff_ne_top_of_total hcomm htot

/-- Under Jónsson terms on `M`, prime congruences coincide with meet-irreducible congruences. -/
theorem IsJonssonTermSeqOn.isPrime_iff_infIrred {n : ℕ} {d : Fin (n + 1) → L.Term (Fin 3)}
    (hd : IsJonssonTermSeqOn L M d) {ϕ : L.Congruence M} :
    ϕ.IsPrime ↔ InfIrred ϕ :=
  Congruence.isPrime_iff_infIrred hd.isCongruenceDistributive hd.commutator_eq_inf

/-- In any congruence-distributive variety `classHSP K` over an algebraic language `L`, prime
congruences of any `M ∈ classHSP K` coincide with meet-irreducible congruences. -/
theorem isPrime_iff_infIrred_of_isCongruenceDistributiveClass [L.IsAlgebraic]
    {K : Set (Bundled.{max u w} L.Structure)}
    (hdist : IsCongruenceDistributiveClass (classHSP K))
    {M : Bundled.{max u w} L.Structure} (hM : M ∈ classHSP K) {ϕ : L.Congruence M} :
    ϕ.IsPrime ↔ InfIrred ϕ :=
  Congruence.isPrime_iff_infIrred (hdist M hM)
    (commutator_eq_inf_of_isCongruenceDistributiveClass hdist hM)

end PrincipalAndLattice

/-! ### Two-Class Pullbacks, Maximal-Implies-Prime, Boolean Spectra, and Antichains -/

section TwoClassMaximalAntichain

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Every two-class congruence is a coatom (maximal proper congruence) of `L.Congruence M`. -/
theorem twoClassCongruenceSet_subset_maximalSpectrumSet :
    twoClassCongruenceSet L M ⊆ maximalSpectrumSet L M := by
  intro θ hθ
  rw [mem_twoClassCongruenceSet_iff] at hθ
  rw [mem_maximalSpectrumSet_iff]
  have hne : θ ≠ ⊤ := by
    intro htop
    have : Subsingleton θ.Quotient := (Congruence.subsingleton_quotient_iff θ).mpr htop
    cases nonempty_fintype θ.Quotient
    have hle : Nat.card θ.Quotient ≤ 1 := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  refine ⟨hne, fun α hlt ↦ ?_⟩
  have hnotle : ¬ α ≤ θ := hlt.not_ge
  rw [Congruence.le_def] at hnotle
  push Not at hnotle
  obtain ⟨a, b, hab, hθab⟩ := hnotle
  classical
  have : Finite θ.Quotient := Nat.finite_of_card_ne_zero (by omega)
  cases nonempty_fintype θ.Quotient
  have hcard : Fintype.card θ.Quotient = 2 := by rwa [Nat.card_eq_fintype_card] at hθ
  have hqne : θ.quotMk a ≠ θ.quotMk b := fun h ↦ hθab (Congruence.quotMk_eq_iff.mp h)
  have huniv : ({θ.quotMk a, θ.quotMk b} : Finset θ.Quotient) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hqne, hcard])
  have hrel_a : ∀ x : M, α x a := fun x ↦ by
    have hmem : θ.quotMk x ∈ ({θ.quotMk a, θ.quotMk b} : Finset θ.Quotient) := by
      rw [huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Congruence.quotMk_eq_iff] at hmem
    rcases hmem with hxa | hxb
    · exact hlt.le hxa
    · exact α.trans (hlt.le hxb) (α.symm hab)
  exact Congruence.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ α.trans (hrel_a x) (α.symm (hrel_a y))⟩

/-- If `M` is nonempty and `B` belongs to a semidegenerate equational variety `V`, then for any
`L`-homomorphism `f : M →[L] B`, the only congruence on `B` pulling back to `⊤_M` is `⊤_B`. -/
theorem preimage_comap_singleton_top_of_isSemidegenerateClass
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hsemi : IsSemidegenerateClass V) {A : Type w'} [L.Structure A] [hne : Nonempty A]
    {B : Bundled.{w} L.Structure} (hB : B ∈ V) (f : A →[L] B) :
    (Congruence.comap f) ⁻¹' {⊤} = {⊤} := by
  ext ψ
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun htop ↦ ?_, fun h ↦ h ▸ Congruence.comap_top f⟩
  have hQ : Bundled.of (c := L.Structure) ψ.Quotient ∈ V := hV.quotient_mem hB ψ
  let S : L.Substructure ψ.Quotient := (ψ.quotMk.comp f).range
  obtain ⟨a₀⟩ := hne
  have hSne : (S : Set ψ.Quotient).Nonempty := ⟨ψ.quotMk (f a₀), a₀, rfl⟩
  have hSsub : Subsingleton S := ⟨by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    have hxy : ψ.comap f x y := htop ▸ trivial
    exact Subtype.ext (Congruence.quotMk_eq_iff.mpr hxy)⟩
  have hQsub : Subsingleton ψ.Quotient := hsemi _ hQ S hSne hSsub
  exact (Congruence.subsingleton_quotient_iff ψ).mp hQsub

/-- Along any `f : M →[L] N` whose pullback preimage of `{⊤_M}` is `{⊤_N}`, pulling back
preserves two-class congruences: `f*(Con_2(N)) ⊆ Con_2(M)`. -/
theorem image_comap_twoClassCongruenceSet_subset_of_preimage_top (f : M →[L] N)
    (htop : (Congruence.comap f) ⁻¹' {⊤} = {⊤}) :
    (Congruence.comap f) '' twoClassCongruenceSet L N ⊆ twoClassCongruenceSet L M := by
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [mem_twoClassCongruenceSet_iff] at hψ ⊢
  have hψ_ne : ψ ≠ ⊤ := by
    intro h
    have : Subsingleton ψ.Quotient := (Congruence.subsingleton_quotient_iff ψ).mpr h
    cases nonempty_fintype ψ.Quotient
    have hle : Nat.card ψ.Quotient ≤ 1 := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  have hcom_ne : ψ.comap f ≠ ⊤ := by
    intro h
    have hmem : ψ ∈ (Congruence.comap f) ⁻¹' {⊤} := h
    rw [htop, Set.mem_singleton_iff] at hmem
    exact hψ_ne hmem
  have : Nontrivial (ψ.comap f).Quotient := (Congruence.nontrivial_quotient_iff _).mpr hcom_ne
  have : Finite ψ.Quotient := Nat.finite_of_card_ne_zero (by omega)
  let g : (ψ.comap f).Quotient →[L] ψ.Quotient :=
    (ψ.comap f).lift (ψ.quotMk.comp f) (fun _ _ h ↦ Congruence.quotMk_eq_iff.mpr h)
  have hg_inj : Function.Injective g :=
    (Congruence.injective_lift_iff _).mpr <|
      Congruence.ext fun x y ↦ by simp
  have : Finite (ψ.comap f).Quotient := Finite.of_injective g hg_inj
  have hle : Nat.card (ψ.comap f).Quotient ≤ 2 :=
    (Nat.card_le_card_of_injective g hg_inj).trans hψ.le
  have hgt : 1 < Nat.card (ψ.comap f).Quotient := Finite.one_lt_card
  omega

/-- If `A` is nonempty and `B` belongs to a semidegenerate equational variety `V`, then pullback
along any `f : A →[L] B` maps two-class congruences of `B` into two-class congruences of `A`. -/
theorem image_comap_twoClassCongruenceSet_subset_of_isSemidegenerateClass
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hsemi : IsSemidegenerateClass V) {A : Type w'} [L.Structure A] [Nonempty A]
    {B : Bundled.{w} L.Structure} (hB : B ∈ V) (f : A →[L] B) :
    (Congruence.comap f) '' twoClassCongruenceSet L B ⊆ twoClassCongruenceSet L A :=
  image_comap_twoClassCongruenceSet_subset_of_preimage_top f
    (preimage_comap_singleton_top_of_isSemidegenerateClass hV hsemi hB f)

/-- Under Day shifting terms on `M` and `[⊤, ⊤]_M = ⊤`, every maximal proper congruence (coatom)
of `M` is prime. -/
theorem IsDayTermSeqOn.isPrime_of_isCoatom {n : ℕ} {m : Fin (n + 1) → L.Term (Fin 4)}
    (hm : IsDayTermSeqOn L M m) (htop : (⊤ : L.Congruence M).commutator ⊤ = ⊤)
    {μ : L.Congruence M} (hμ : IsCoatom μ) : μ.IsPrime := by
  refine ⟨hμ.1, fun α β hcomm ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hαtop : α ⊔ μ = ⊤ := hμ.2 (α ⊔ μ) (lt_of_le_of_ne le_sup_right fun h ↦
    hnot.1 (sup_eq_right.mp h.symm))
  have hβtop : β ⊔ μ = ⊤ := hμ.2 (β ⊔ μ) (lt_of_le_of_ne le_sup_right fun h ↦
    hnot.2 (sup_eq_right.mp h.symm))
  have hle : (⊤ : L.Congruence M) ≤ μ := by
    calc (⊤ : L.Congruence M) = (⊤ : L.Congruence M).commutator ⊤ := htop.symm
      _ = (α ⊔ μ).commutator (β ⊔ μ) := by rw [hαtop, hβtop]
      _ = α.commutator β ⊔ α.commutator μ ⊔ (μ.commutator β ⊔ μ.commutator μ) := by
            rw [hm.commutator_sup_left, hm.commutator_sup_right, hm.commutator_sup_right]
      _ ≤ μ := sup_le
            (sup_le hcomm (Congruence.commutator_le_right α μ))
            (sup_le (Congruence.commutator_le_left μ β) (Congruence.commutator_le_left μ μ))
  exact hμ.1 (top_le_iff.mp hle)

/-- Under Day shifting terms on `M` and `[⊤, ⊤]_M = ⊤`, `Max(M) ⊆ Spec(M)`. -/
theorem IsDayTermSeqOn.maximalSpectrumSet_subset_primeSpectrumSet {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} (hm : IsDayTermSeqOn L M m)
    (htop : (⊤ : L.Congruence M).commutator ⊤ = ⊤) :
    maximalSpectrumSet L M ⊆ primeSpectrumSet L M :=
  fun _ hμ ↦ hm.isPrime_of_isCoatom htop hμ

/-- In any semidegenerate congruence-modular variety `classHSP K` over an algebraic language `L`,
`Max(M) ⊆ Spec(M)` for every `M ∈ classHSP K`. -/
theorem maximalSpectrumSet_subset_primeSpectrumSet_of_isSemidegenerateClass [L.IsAlgebraic]
    {K : Set (Bundled.{max u w} L.Structure)} (hmod : IsCongruenceModularClass (classHSP K))
    (hsemi : IsSemidegenerateClass (classHSP K)) {M : Bundled.{max u w} L.Structure}
    (hM : M ∈ classHSP K) : maximalSpectrumSet L M ⊆ primeSpectrumSet L M := by
  obtain ⟨_, _, hm⟩ := (isCongruenceModularClass_classHSP_iff K).mp hmod
  exact (hm.isDayTermSeqOn_of_mem_classHSP hM).maximalSpectrumSet_subset_primeSpectrumSet
    (commutator_top_eq_top_of_isSemidegenerateClass hmod hsemi hM)

/-- On any congruence-distributive `L`-structure `M` with `[·, ·]_M = ⊓`, `Max(M) ⊆ Spec(M)`. -/
theorem maximalSpectrumSet_subset_primeSpectrumSet_of_isCongruenceDistributive
    (hdist : IsCongruenceDistributive L M)
    (hcomm : ∀ α β : L.Congruence M, α.commutator β = α ⊓ β) :
    maximalSpectrumSet L M ⊆ primeSpectrumSet L M := by
  intro μ hμ
  rw [mem_maximalSpectrumSet_iff] at hμ
  refine ⟨hμ.1, fun α β hle ↦ ?_⟩
  rw [hcomm] at hle
  by_contra hnot
  push Not at hnot
  have hαtop : α ⊔ μ = ⊤ := hμ.2 (α ⊔ μ) (lt_of_le_of_ne le_sup_right fun h ↦
    hnot.1 (sup_eq_right.mp h.symm))
  have hβtop : β ⊔ μ = ⊤ := hμ.2 (β ⊔ μ) (lt_of_le_of_ne le_sup_right fun h ↦
    hnot.2 (sup_eq_right.mp h.symm))
  have htop_le : (⊤ : L.Congruence M) ≤ μ := by
    calc (⊤ : L.Congruence M) = (α ⊔ μ) ⊓ (β ⊔ μ) := by rw [hαtop, hβtop, top_inf_eq]
      _ = (α ⊓ β) ⊔ μ := (hdist.sup_inf_right α β μ).symm
      _ ≤ μ := sup_le hle le_rfl
  exact hμ.1 (top_le_iff.mp htop_le)

/-- Under Jónsson terms on `M`, `Max(M) ⊆ Spec(M)`. -/
theorem IsJonssonTermSeqOn.maximalSpectrumSet_subset_primeSpectrumSet {n : ℕ}
    {d : Fin (n + 1) → L.Term (Fin 3)} (hd : IsJonssonTermSeqOn L M d) :
    maximalSpectrumSet L M ⊆ primeSpectrumSet L M :=
  maximalSpectrumSet_subset_primeSpectrumSet_of_isCongruenceDistributive
    hd.isCongruenceDistributive hd.commutator_eq_inf

/-- In any congruence-distributive variety `classHSP K` over an algebraic language `L`,
`Max(M) ⊆ Spec(M)` for every `M ∈ classHSP K`. -/
theorem maximalSpectrumSet_subset_primeSpectrumSet_of_isCongruenceDistributiveClass [L.IsAlgebraic]
    {K : Set (Bundled.{max u w} L.Structure)}
    (hdist : IsCongruenceDistributiveClass (classHSP K))
    {M : Bundled.{max u w} L.Structure} (hM : M ∈ classHSP K) :
    maximalSpectrumSet L M ⊆ primeSpectrumSet L M :=
  maximalSpectrumSet_subset_primeSpectrumSet_of_isCongruenceDistributive (hdist M hM)
    (commutator_eq_inf_of_isCongruenceDistributiveClass hdist hM)

/-- If `[·, ·]_M = ⊓` and `L.Congruence M` is complemented, then every prime congruence is
maximal: `Spec(M) ⊆ Max(M)`. -/
theorem primeSpectrumSet_subset_maximalSpectrumSet_of_complemented
    [ComplementedLattice (L.Congruence M)]
    (hcomm : ∀ α β : L.Congruence M, α.commutator β = α ⊓ β) :
    primeSpectrumSet L M ⊆ maximalSpectrumSet L M := by
  intro ϕ hϕ
  rw [mem_primeSpectrumSet_iff] at hϕ
  rw [mem_maximalSpectrumSet_iff]
  refine ⟨hϕ.ne_top, fun α hlt ↦ ?_⟩
  obtain ⟨α', hcompl⟩ := exists_isCompl α
  have hcomm_bot : α.commutator α' ≤ ϕ := by
    rw [hcomm, hcompl.inf_eq_bot]; exact bot_le
  rcases hϕ.le_or_le hcomm_bot with hα | hα'
  · exact (hlt.not_ge hα).elim
  · exact top_le_iff.mp (hcompl.sup_eq_top ▸ sup_le le_rfl (hα'.trans hlt.le))

/-- If `L.Congruence M` is Boolean (complemented and distributive) and `[·, ·]_M = ⊓`, then
`Spec(M) = Max(M)`. -/
theorem primeSpectrumSet_eq_maximalSpectrumSet_of_boolean
    [ComplementedLattice (L.Congruence M)] (hdist : IsCongruenceDistributive L M)
    (hcomm : ∀ α β : L.Congruence M, α.commutator β = α ⊓ β) :
    primeSpectrumSet L M = maximalSpectrumSet L M :=
  Set.Subset.antisymm (primeSpectrumSet_subset_maximalSpectrumSet_of_complemented hcomm)
    (maximalSpectrumSet_subset_primeSpectrumSet_of_isCongruenceDistributive hdist hcomm)

/-- If `Spec(M) = Max(M)`, then `Spec(M)` is an antichain under congruence inclusion. -/
theorem isAntichain_primeSpectrumSet_of_eq_maximalSpectrumSet
    (heq : primeSpectrumSet L M = maximalSpectrumSet L M) :
    IsAntichain (· ≤ ·) (primeSpectrumSet L M) := by
  intro a ha b hb hne hle
  rw [heq, mem_maximalSpectrumSet_iff] at ha hb
  exact hb.1 (ha.2 b (lt_of_le_of_ne hle hne))

/-- If `Spec(M)` is an antichain under inclusion, then every prime congruence is minimal:
`Min(M) = Spec(M)`. -/
theorem minimalPrimeSpectrumSet_eq_primeSpectrumSet_of_isAntichain
    (hant : IsAntichain (· ≤ ·) (primeSpectrumSet L M)) :
    minimalPrimeSpectrumSet L M = primeSpectrumSet L M :=
  Set.Subset.antisymm minimalPrimeSpectrumSet_subset_primeSpectrumSet fun _ hϕ ↦
    ⟨hϕ, fun _ hψ hle ↦ (hant.eq hψ hϕ hle).ge⟩

/-- When `Max(M) ⊆ Spec(M)` and `L.Congruence M` is coatomic, `Spec(M) = Max(M)` holds if and
only if `Spec(M)` is an antichain under inclusion. -/
theorem primeSpectrumSet_eq_maximalSpectrumSet_iff_isAntichain
    (hmax : maximalSpectrumSet L M ⊆ primeSpectrumSet L M) [IsCoatomic (L.Congruence M)] :
    primeSpectrumSet L M = maximalSpectrumSet L M ↔ IsAntichain (· ≤ ·) (primeSpectrumSet L M) := by
  refine ⟨isAntichain_primeSpectrumSet_of_eq_maximalSpectrumSet, fun hant ↦ ?_⟩
  refine Set.Subset.antisymm (fun ϕ hϕ ↦ ?_) hmax
  obtain rfl | ⟨μ, hμ, hϕμ⟩ := IsCoatomic.eq_top_or_exists_le_coatom ϕ
  · exact (Congruence.not_isPrime_top hϕ).elim
  · rw [hant.eq hϕ (hmax hμ) hϕμ]
    exact hμ

end TwoClassMaximalAntichain

/-! ### $m$-System Pushforwards and Agliano's Separation Lemma -/

section MSystemAndAgliano

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Any `L`-homomorphism `f : M →[L] N` pushes principal commutator relations forward:
`(u, v) ∈ [Cg_M(a, b), Cg_M(c, d)]_M` implies `(f u, f v) ∈ [Cg_N(f a, f b), Cg_N(f c, f d)]_N`. -/
theorem Congruence.commutator_principal_map_rel (f : M →[L] N) {a b c d u v : M}
    (h : (Congruence.principal (L := L) a b).commutator (Congruence.principal (L := L) c d) u v) :
    (Congruence.principal (L := L) (f a) (f b)).commutator
      (Congruence.principal (L := L) (f c) (f d)) (f u) (f v) := by
  have hle := Congruence.map_commutator_le f
    (Congruence.principal (L := L) a b) (Congruence.principal (L := L) c d)
  rw [Congruence.map_principal, Congruence.map_principal] at hle
  exact hle (Congruence.rel_map_of_rel h)

/-- The image `(f × f)(S)` of any $m$-system `S` of `M` under an `L`-homomorphism `f : M →[L] N`
is an $m$-system of `N`. -/
theorem IsMSystem.image_hom {S : Set (M × M)} (hS : IsMSystem L M S) (f : M →[L] N) :
    IsMSystem L N (Prod.map f f '' S) := by
  refine ⟨hS.1.image _, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  obtain ⟨r, hr, hcomm⟩ := hS.2 p hp q hq
  exact ⟨Prod.map f f r, ⟨r, hr, rfl⟩, Congruence.commutator_principal_map_rel f hcomm⟩

/-- **Zorn Existence of Maximal Avoiding Congruences**: for any congruence `α` and subset
`S ⊆ M × M` disjoint from `α`, the family `{θ ≥ α | θ ∩ S = ∅}` has a maximal element (with no
compactness hypothesis on `⊤`). -/
theorem exists_maximal_avoiding (α : L.Congruence M) (S : Set (M × M))
    (hα : ∀ p ∈ S, ¬ α p.1 p.2) :
    ∃ ϕ : L.Congruence M, Maximal (fun θ : L.Congruence M ↦ α ≤ θ ∧ ∀ p ∈ S, ¬ θ p.1 p.2) ϕ := by
  let F : Set (L.Congruence M) := {θ | α ≤ θ ∧ ∀ p ∈ S, ¬ θ p.1 p.2}
  have hF_α : α ∈ F := ⟨le_rfl, hα⟩
  have hchain : ∀ c ⊆ F, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ F, ∀ θ ∈ c, θ ≤ ub := by
    intro c hcF hch y hy
    refine ⟨sSup c, ⟨(hcF hy).1.trans (le_sSup hy), ?_⟩, fun θ hθ ↦ le_sSup hθ⟩
    intro p hp hrel
    obtain ⟨θ, hθc, hθp⟩ :=
      (Congruence.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).mp hrel
    exact (hcF hθc).2 p hp hθp
  obtain ⟨ϕ, _, hmax⟩ := zorn_le_nonempty₀ F hchain α hF_α
  exact ⟨ϕ, hmax⟩

/-- Every `α : L.Congruence M` disjoint from an $m$-system `S` extends to a maximal proper
congruence disjoint from `S`. -/
theorem exists_maximal_avoiding_isMSystem (α : L.Congruence M) {S : Set (M × M)}
    (hS : IsMSystem L M S) (hα : ∀ p ∈ S, ¬ α p.1 p.2) :
    ∃ ϕ : L.Congruence M,
      Maximal (fun θ : L.Congruence M ↦ α ≤ θ ∧ ∀ p ∈ S, ¬ θ p.1 p.2) ϕ ∧ ϕ ≠ ⊤ := by
  obtain ⟨ϕ, hmax⟩ := exists_maximal_avoiding α S hα
  refine ⟨ϕ, hmax, fun htop ↦ ?_⟩
  obtain ⟨p, hp⟩ := hS.1
  exact hmax.1.2 p hp (htop ▸ trivial)

/-- **Agliano's Separation Lemma**: under Day shifting terms on `M`, every maximal congruence in
`{θ ≥ α | θ ∩ S = ∅}` avoiding an $m$-system `S` is prime. -/
theorem IsDayTermSeqOn.isPrime_of_maximal_avoiding_isMSystem {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} (hm : IsDayTermSeqOn L M m)
    {α : L.Congruence M} {S : Set (M × M)} (hS : IsMSystem L M S) {ϕ : L.Congruence M}
    (hmax : Maximal (fun θ : L.Congruence M ↦ α ≤ θ ∧ ∀ p ∈ S, ¬ θ p.1 p.2) ϕ) :
    ϕ.IsPrime := by
  refine ⟨fun htop ↦ ?_, fun β₁ β₂ hcomm ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hS.1
    exact hmax.1.2 p hp (htop ▸ trivial)
  · by_contra hnot
    push Not at hnot
    have hex_hit : ∀ β : L.Congruence M, ¬ β ≤ ϕ → ∃ p ∈ S, (ϕ ⊔ β) p.1 p.2 := by
      intro β hβ
      by_contra hnone
      push Not at hnone
      have hmem : α ≤ ϕ ⊔ β ∧ ∀ p ∈ S, ¬ (ϕ ⊔ β) p.1 p.2 := ⟨hmax.1.1.trans le_sup_left, hnone⟩
      exact hβ (le_sup_right.trans (hmax.2 hmem le_sup_left))
    obtain ⟨p, hpS, hp⟩ := hex_hit β₁ hnot.1
    obtain ⟨q, hqS, hq⟩ := hex_hit β₂ hnot.2
    obtain ⟨r, hrS, hr⟩ := hS.2 p hpS q hqS
    have hle : (Congruence.principal (L := L) p.1 p.2).commutator
        (Congruence.principal (L := L) q.1 q.2) ≤ ϕ := by
      calc (Congruence.principal (L := L) p.1 p.2).commutator
              (Congruence.principal (L := L) q.1 q.2)
          ≤ (ϕ ⊔ β₁).commutator (ϕ ⊔ β₂) :=
            Congruence.commutator_mono (Congruence.principal_le_iff.mpr hp)
              (Congruence.principal_le_iff.mpr hq)
        _ = ϕ.commutator ϕ ⊔ ϕ.commutator β₂ ⊔ (β₁.commutator ϕ ⊔ β₁.commutator β₂) := by
            rw [hm.commutator_sup_left, hm.commutator_sup_right, hm.commutator_sup_right]
        _ ≤ ϕ := sup_le
            (sup_le (Congruence.commutator_le_left ϕ ϕ) (Congruence.commutator_le_left ϕ β₂))
            (sup_le (Congruence.commutator_le_right β₁ ϕ) hcomm)
    exact hmax.1.2 r hrS (hle hr)

/-- Under Day shifting terms on `M`, any congruence `α` disjoint from an $m$-system `S` is
contained in a prime congruence `ϕ` disjoint from `S`. -/
theorem IsDayTermSeqOn.exists_isPrime_avoiding_isMSystem {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} (hm : IsDayTermSeqOn L M m)
    {α : L.Congruence M} {S : Set (M × M)} (hS : IsMSystem L M S)
    (hα : ∀ p ∈ S, ¬ α p.1 p.2) :
    ∃ ϕ : L.Congruence M, ϕ.IsPrime ∧ α ≤ ϕ ∧ ∀ p ∈ S, ¬ ϕ p.1 p.2 := by
  obtain ⟨ϕ, hmax⟩ := exists_maximal_avoiding α S hα
  exact ⟨ϕ, hm.isPrime_of_maximal_avoiding_isMSystem hS hmax, hmax.1.1, hmax.1.2⟩

end MSystemAndAgliano

/-! ### Radical Congruence Laws and Existence of Minimal Primes -/

section RadicalAndMinimalPrimes

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

namespace Congruence

/-- Every congruence is contained in its radical: `θ ≤ θ.radical`. -/
theorem le_radical (θ : L.Congruence M) : θ ≤ θ.radical :=
  le_sInf fun _ h ↦ h.2

/-- Taking radicals is monotone: `θ₁ ≤ θ₂ → θ₁.radical ≤ θ₂.radical`. -/
theorem radical_mono : Monotone (radical (L := L) (M := M)) := fun _ _ h ↦
  sInf_le_sInf fun _ ⟨hϕ, hle⟩ ↦ ⟨hϕ, h.trans hle⟩

/-- Taking radicals is idempotent: `θ.radical.radical = θ.radical`. -/
@[simp] theorem radical_idem (θ : L.Congruence M) : θ.radical.radical = θ.radical :=
  le_antisymm (le_sInf fun _ ⟨hϕ, hle⟩ ↦ sInf_le ⟨hϕ, sInf_le ⟨hϕ, hle⟩⟩) (le_radical _)

/-- The radical of `⊤` is `⊤`. -/
@[simp] theorem radical_top : (⊤ : L.Congruence M).radical = ⊤ :=
  top_le_iff.mp (le_radical ⊤)

/-- Every prime congruence equals its own radical. -/
theorem IsPrime.radical_eq {ϕ : L.Congruence M} (hϕ : ϕ.IsPrime) : ϕ.radical = ϕ :=
  le_antisymm (sInf_le ⟨hϕ, le_rfl⟩) (le_radical ϕ)

/-- Every prime congruence is radical. -/
theorem IsPrime.isRadical {ϕ : L.Congruence M} (hϕ : ϕ.IsPrime) : ϕ.IsRadical :=
  hϕ.radical_eq

/-- The radical of any congruence is radical. -/
@[simp] theorem isRadical_radical (θ : L.Congruence M) : θ.radical.IsRadical :=
  radical_idem θ

/-- A congruence is radical iff it is an infimum of prime congruences. -/
theorem isRadical_iff_eq_sInf_prime {θ : L.Congruence M} :
    θ.IsRadical ↔ ∃ S : Set (L.Congruence M), (∀ ϕ ∈ S, ϕ.IsPrime) ∧ θ = sInf S := by
  refine ⟨fun hθ ↦ ⟨{ϕ | ϕ.IsPrime ∧ θ ≤ ϕ}, fun _ h ↦ h.1, hθ.symm⟩, ?_⟩
  rintro ⟨S, hS, rfl⟩
  exact le_antisymm (le_sInf fun ϕ hϕ ↦ sInf_le ⟨hS ϕ hϕ, sInf_le hϕ⟩) (le_radical _)

/-- Radical of a commutator equals the meet of the radicals:
`(α.commutator β).radical = α.radical ⊓ β.radical`. -/
theorem radical_commutator (α β : L.Congruence M) :
    (α.commutator β).radical = α.radical ⊓ β.radical := by
  refine le_antisymm
    (le_inf (radical_mono (commutator_le_left α β)) (radical_mono (commutator_le_right α β))) ?_
  refine le_sInf fun ϕ ⟨hϕ, hle⟩ ↦ ?_
  rcases hϕ.le_or_le hle with hα | hβ
  · exact inf_le_left.trans (sInf_le ⟨hϕ, hα⟩)
  · exact inf_le_right.trans (sInf_le ⟨hϕ, hβ⟩)

/-- Radical distributes over binary meet: `(α ⊓ β).radical = α.radical ⊓ β.radical`. -/
theorem radical_inf (α β : L.Congruence M) :
    (α ⊓ β).radical = α.radical ⊓ β.radical := by
  refine le_antisymm
    (le_inf (radical_mono inf_le_left) (radical_mono inf_le_right)) ?_
  rw [← radical_commutator α β]
  exact radical_mono (commutator_le_inf α β)

/-- **Relative Minimal Prime Existence**: for every `α ≤ ϕ` with `ϕ` prime, there exists a
congruence `ψ ≤ ϕ` minimal among prime congruences above `α`. -/
theorem exists_minimal_isPrime_between {α ϕ : L.Congruence M} (hϕ : ϕ.IsPrime) (hα : α ≤ ϕ) :
    ∃ ψ : L.Congruence M, Minimal (fun η : L.Congruence M ↦ η.IsPrime ∧ α ≤ η) ψ ∧ ψ ≤ ϕ := by
  let P : Set (L.Congruence M) := {η | η.IsPrime ∧ α ≤ η ∧ η ≤ ϕ}
  have hϕP : ϕ ∈ P := ⟨hϕ, hα, le_rfl⟩
  have hchain : ∀ c ⊆ P, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ lb ∈ P, ∀ η ∈ c, lb ≤ η := by
    intro c hcP hch y hy
    refine ⟨sInf c, ⟨?_, le_sInf fun η hη ↦ (hcP hη).2.1, (sInf_le hy).trans (hcP hy).2.2⟩,
      fun η hη ↦ sInf_le hη⟩
    rw [isPrime_iff_forall_principal]
    refine ⟨fun htop ↦ hϕ.ne_top (top_le_iff.mp (htop ▸ (sInf_le hy).trans (hcP hy).2.2)),
      fun a b x z hle ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    rw [sInf_rel, sInf_rel] at hnot
    push Not at hnot
    obtain ⟨⟨η₁, hη₁c, hη₁ab⟩, ⟨η₂, hη₂c, hη₂xz⟩⟩ := hnot
    have hcommon : ∃ η₀ ∈ c, ¬ η₀ a b ∧ ¬ η₀ x z := by
      rcases hch.total hη₁c hη₂c with h12 | h21
      · exact ⟨η₂, hη₂c, fun h ↦ hη₁ab (h12 h), hη₂xz⟩
      · exact ⟨η₁, hη₁c, hη₁ab, fun h ↦ hη₂xz (h21 h)⟩
    obtain ⟨η₀, hη₀c, hη₀ab, hη₀xz⟩ := hcommon
    have hle₀ : (principal (L := L) a b).commutator (principal (L := L) x z) ≤ η₀ :=
      hle.trans (sInf_le hη₀c)
    exact ((isPrime_iff_forall_principal.mp (hcP hη₀c).1).2 a b x z hle₀).elim hη₀ab hη₀xz
  obtain ⟨ψ, hψϕ, hmin⟩ := zorn_ge_nonempty₀ P hchain ϕ hϕP
  refine ⟨ψ, ⟨⟨hmin.1.1, hmin.1.2.1⟩, fun η ⟨hηp, hαη⟩ hηψ ↦ ?_⟩, hψϕ⟩
  exact hmin.2 ⟨hηp, hαη, hηψ.trans hψϕ⟩ hηψ

/-- **Existence of Minimal Prime Congruences**: every prime congruence `ϕ` contains a minimal
prime congruence `ψ ≤ ϕ`. -/
theorem exists_isMinimalPrime_le {ϕ : L.Congruence M} (hϕ : ϕ.IsPrime) :
    ∃ ψ : L.Congruence M, ψ.IsMinimalPrime ∧ ψ ≤ ϕ := by
  obtain ⟨ψ, ⟨⟨hψp, _⟩, hmin⟩, hψϕ⟩ := exists_minimal_isPrime_between hϕ bot_le
  exact ⟨ψ, ⟨hψp, fun η hη hηψ ↦ hmin ⟨hη, bot_le⟩ hηψ⟩, hψϕ⟩

end Congruence

/-- **$m$-System Characterization of Radical Congruences**: under Day shifting terms on `M`,
`(a, b) ∈ θ.radical` iff every $m$-system of `M` containing `(a, b)` meets `θ`. -/
theorem IsDayTermSeqOn.mem_radical_iff_forall_isMSystem {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} (hm : IsDayTermSeqOn L M m)
    {θ : L.Congruence M} {a b : M} :
    θ.radical a b ↔ ∀ S : Set (M × M), IsMSystem L M S → (a, b) ∈ S → ∃ p ∈ S, θ p.1 p.2 := by
  constructor
  · intro hrad S hS hab
    by_contra hnone
    push Not at hnone
    obtain ⟨ϕ, hϕp, hθϕ, hϕS⟩ := hm.exists_isPrime_avoiding_isMSystem hS hnone
    exact hϕS (a, b) hab ((Congruence.radical_rel θ).mp hrad ϕ hϕp hθϕ)
  · intro h
    rw [Congruence.radical_rel]
    intro ϕ hϕ hθϕ
    by_contra hnot
    have hS : IsMSystem L M {p : M × M | ¬ ϕ p.1 p.2} :=
      Congruence.isPrime_iff_isMSystem_compl.mp hϕ
    obtain ⟨p, hpS, hpθ⟩ := h _ hS hnot
    exact hpS (hθϕ hpθ)

end RadicalAndMinimalPrimes

end FirstOrder.Language

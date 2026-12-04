module

public import PaperLib.RingTheory.Spectrum.Maximal

import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Maximal-Spectrum Krull Dimension and Bass–Serre Dimension

This module develops the order-theoretic characterization of the maximal-spectrum (Jacobson) Krull
dimension `topologicalKrullDim (MaximalSpectrum R)` and the reusable theory of the Bass–Serre
dimension `Ring.bassSerreDim R` of a commutative ring `R`, culminating in Bak's Bass–Serre
dimension induction lemma and concrete `[Nontrivial]` witnesses:

1. **Jacobson-prime order anti-isomorphism and maximal-spectrum Krull dimension**: a prime ideal
   `P` of a commutative ring `R` is a *Jacobson prime* (`Ideal.IsJacobsonPrime P`) if
   `P.jacobson = P`. The maximal zero locus `MaximalSpectrum.zeroLocus` and maximal vanishing ideal
   `MaximalSpectrum.vanishingIdeal` restrict to an order anti-isomorphism
   `MaximalSpectrum.irreducibleClosedsOrderIsoJacobsonPrimes` between
   `TopologicalSpace.IrreducibleCloseds (MaximalSpectrum R)` and
   `{P : Ideal R // P.IsJacobsonPrime}`, yielding
   `topologicalKrullDim (MaximalSpectrum R) = Order.krullDim {P : Ideal R // P.IsJacobsonPrime}`,
   the comparison `topologicalKrullDim (MaximalSpectrum R) ≤ ringKrullDim R` (with equality over
   Jacobson rings), and `NoetherianSpace (MaximalSpectrum R)` for every Noetherian ring `R`.
2. **Bass–Serre dimension (`Ring.HasBassSerreDimLE` and `Ring.bassSerreDim`)**: a commutative ring
   `R` has Bass–Serre dimension at most `d : WithBot ℕ∞` (`Ring.HasBassSerreDimLE R d`) if
   `MaximalSpectrum R` is covered by finitely many irreducible Noetherian subspaces of topological
   Krull dimension at most `d`, and `Ring.bassSerreDim R` is the infimum of all such `d`. We
   establish monotonicity, attainment at every finite bound `δ : ℕ`, the bottom characterization
   `Ring.bassSerreDim R = ⊥ ↔ Subsingleton R`, the Noetherian inequalities
   `Ring.bassSerreDim R ≤ topologicalKrullDim (MaximalSpectrum R) ≤ ringKrullDim R`, invariance
   under ring isomorphisms, monotonicity under surjective ring homomorphisms and quotients, and
   `Ring.bassSerreDim K = 0` for every field `K`.
3. **Bak's Bass–Serre dimension induction lemma**: whenever `Ring.bassSerreDim R ≤ δ` for `δ : ℕ`,
   there exists a finite set `P : Finset (MaximalSpectrum R)` of maximal ideals such that for every
   `s : R` avoiding every ideal in `P`, the quotient `R ⧸ Ideal.span {s}` has strictly smaller
   Bass–Serre dimension `< δ` (and `s` is a unit when `δ = 0`), together with the explicit
   `δ = 0` unit criterion and `δ + 1 ↦ δ` step-down corollary.
4. **Concrete `[Nontrivial]` witnesses**: `Ring.bassSerreDim ℚ = 0`, `Ring.bassSerreDim ℤ = 1`,
   `MaximalSpectrum.topologicalKrullDim_int : topologicalKrullDim (MaximalSpectrum ℤ) = 1`, and the
   strict separation `Ring.bassSerreDim ℚ < Ring.bassSerreDim ℤ`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `Ideal.IsJacobsonPrime`, `Ideal.isJacobsonPrime_def`, `Ideal.isJacobsonPrime_iff`,
  `Ideal.IsJacobsonPrime.isPrime`, `Ideal.IsJacobsonPrime.jacobson_eq`,
  `Ideal.IsMaximal.isJacobsonPrime`, `Ideal.IsPrime.isJacobsonPrime`,
  `RingEquiv.isJacobsonPrime_comap_iff`.
* `MaximalSpectrum.isJacobsonPrime_vanishingIdeal`,
  `MaximalSpectrum.isIrreducible_zeroLocus_of_isJacobsonPrime`,
  `MaximalSpectrum.irreducibleClosedsOrderIsoJacobsonPrimes`,
  `MaximalSpectrum.irreducibleClosedsOrderIsoJacobsonPrimes_apply_val`,
  `MaximalSpectrum.coe_irreducibleClosedsOrderIsoJacobsonPrimes_symm_apply`,
  `MaximalSpectrum.topologicalKrullDim_eq_krullDim_jacobsonPrime`,
  `MaximalSpectrum.topologicalKrullDim_le_ringKrullDim`,
  `MaximalSpectrum.topologicalKrullDim_eq_ringKrullDim_of_isJacobsonRing`,
  `MaximalSpectrum.noetherianSpace_of_isNoetherianRing`.
* `Ring.HasBassSerreDimLE`, `Ring.hasBassSerreDimLE_def`, `Ring.hasBassSerreDimLE_iff`,
  `Ring.hasBassSerreDimLE_mono`, `Ring.hasBassSerreDimLE_of_surjective`,
  `Ring.hasBassSerreDimLE_congr`, `Ring.bassSerreDim`, `Ring.bassSerreDim_def`,
  `Ring.bassSerreDim_le_of_hasBassSerreDimLE`, `Ring.hasBassSerreDimLE_of_bassSerreDim_le_nat`,
  `Ring.bassSerreDim_le_nat_iff`, `Ring.bassSerreDim_eq_bot_iff`, `Ring.zero_le_bassSerreDim_iff`,
  `Ring.bassSerreDim_le_topologicalKrullDim_maximalSpectrum`, `Ring.bassSerreDim_le_ringKrullDim`,
  `Ring.bassSerreDim_le_of_surjective`, `Ring.bassSerreDim_congr`,
  `Ring.bassSerreDim_quotient_le`, `Ring.bassSerreDim_field`.
* `Ring.exists_finset_maximalIdeal_bassSerreDim_quotient_lt`,
  `Ring.exists_finset_maximalIdeal_isUnit_of_bassSerreDim_le_zero`,
  `Ring.exists_finset_maximalIdeal_bassSerreDim_quotient_le_of_succ`.
* `Ring.bassSerreDim_rat`, `Ring.bassSerreDim_int`, `MaximalSpectrum.topologicalKrullDim_int`,
  `Ring.bassSerreDim_rat_lt_int`.
-/

open Order Set TopologicalSpace Topology

/-! ### 1. Jacobson Primes and Maximal-Spectrum Krull Dimension -/

namespace Ideal

section JacobsonPrime

variable {R : Type*} [CommRing R]

/-- A *Jacobson prime* (also called a *J-prime*) of a commutative ring `R` is a prime ideal `P`
that coincides with its Jacobson radical `P.jacobson` (i.e., `P` is an intersection of maximal
ideals). -/
@[expose] public def IsJacobsonPrime (P : Ideal R) : Prop :=
  P.IsPrime ∧ P.jacobson = P

/-- Definitional unfolding of `Ideal.IsJacobsonPrime`. -/
public theorem isJacobsonPrime_def (P : Ideal R) :
    P.IsJacobsonPrime = (P.IsPrime ∧ P.jacobson = P) := rfl

/-- Unfolding equivalence for `Ideal.IsJacobsonPrime`. -/
@[simp, grind =] public theorem isJacobsonPrime_iff {P : Ideal R} :
    P.IsJacobsonPrime ↔ P.IsPrime ∧ P.jacobson = P := Iff.rfl

/-- Every Jacobson prime ideal is prime. -/
public theorem IsJacobsonPrime.isPrime {P : Ideal R} (hP : P.IsJacobsonPrime) : P.IsPrime := hP.1

/-- Every Jacobson prime ideal equals its Jacobson radical. -/
public theorem IsJacobsonPrime.jacobson_eq {P : Ideal R} (hP : P.IsJacobsonPrime) :
    P.jacobson = P := hP.2

/-- Every maximal ideal of a commutative ring is a Jacobson prime ideal. -/
public theorem IsMaximal.isJacobsonPrime {M : Ideal R} (hM : M.IsMaximal) : M.IsJacobsonPrime :=
  ⟨hM.isPrime, le_antisymm (sInf_le ⟨le_rfl, hM⟩) Ideal.le_jacobson⟩

/-- Over a Jacobson ring, every prime ideal is a Jacobson prime ideal. -/
public theorem IsPrime.isJacobsonPrime [IsJacobsonRing R] {P : Ideal R} (hP : P.IsPrime) :
    P.IsJacobsonPrime :=
  ⟨hP, isJacobsonRing_iff_prime_eq.mp inferInstance P hP⟩

end JacobsonPrime

end Ideal

/-- Contraction along a ring isomorphism preserves and reflects `Ideal.IsJacobsonPrime`. -/
public theorem RingEquiv.isJacobsonPrime_comap_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {P : Ideal S} :
    (P.comap e.toRingHom).IsJacobsonPrime ↔ P.IsJacobsonPrime := by
  have hjac : (P.comap e.toRingHom).jacobson = P.jacobson.comap e.toRingHom := by
    ext r
    simp only [Ideal.mem_comap, Ideal.jacobson, Submodule.mem_sInf, Set.mem_ofPred_eq, and_imp]
    constructor
    · intro h M hPM hM
      have hM' : (Ideal.comap e.toRingHom M).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective
      exact h (Ideal.comap e.toRingHom M) (Ideal.comap_mono hPM) hM'
    · intro h M hPM hM
      have hM' : (Ideal.comap e.symm.toRingHom M).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective e.symm.toRingHom e.symm.surjective
      have hle : P ≤ Ideal.comap e.symm.toRingHom M := fun s hs ↦ by
        have : e.symm s ∈ P.comap e.toRingHom := Ideal.mem_comap.mpr (by simpa using hs)
        exact hPM this
      simpa using h (Ideal.comap e.symm.toRingHom M) hle hM'
  refine and_congr ?_ ?_
  · exact ⟨fun h ↦ by
      have := Ideal.comap_isPrime e.symm.toRingHom (P.comap e.toRingHom)
      simpa [Ideal.comap_comap] using this,
      fun _ ↦ Ideal.comap_isPrime e.toRingHom P⟩
  · rw [hjac]
    exact (Ideal.comap_injective_of_surjective e.toRingHom e.surjective).eq_iff

namespace MaximalSpectrum

section JacobsonPrimeCorrespondence

variable {R : Type*} [CommRing R]

/-- The maximal vanishing ideal of any irreducible closed subset `Z` of `MaximalSpectrum R` is a
Jacobson prime ideal. -/
public theorem isJacobsonPrime_vanishingIdeal {Z : Set (MaximalSpectrum R)} (hZ : IsClosed Z)
    (hIrr : IsIrreducible Z) : (vanishingIdeal Z).IsJacobsonPrime := by
  have hcl : zeroLocus (vanishingIdeal Z : Set R) = Z := by
    rw [zeroLocus_vanishingIdeal_eq_closure, hZ.closure_eq]
  have hjac : (vanishingIdeal Z).jacobson = vanishingIdeal Z := by
    rw [← vanishingIdeal_zeroLocus_eq_jacobson, hcl]
  refine ⟨⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩, hjac⟩
  · have hemp : Z = ∅ := hcl ▸ (zeroLocus_eq_empty_iff.mpr htop)
    exact hIrr.nonempty.ne_empty hemp
  · have hsub : Z ⊆ zeroLocus {a} ∪ zeroLocus {b} := fun m hm ↦ by
      have hmab : a * b ∈ m.asIdeal := mem_vanishingIdeal.mp hab m hm
      rcases m.isMaximal.isPrime.mem_or_mem hmab with ha | hb
      · exact Or.inl (Set.singleton_subset_iff.mpr ha)
      · exact Or.inr (Set.singleton_subset_iff.mpr hb)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hIrr.isPreirreducible
        (zeroLocus {a}) (zeroLocus {b}) (isClosed_zeroLocus _) (isClosed_zeroLocus _) hsub with
      ha | hb
    · exact Or.inl <| Set.singleton_subset_iff.mp
        (subset_zeroLocus_iff_subset_vanishingIdeal.mp ha)
    · exact Or.inr <| Set.singleton_subset_iff.mp
        (subset_zeroLocus_iff_subset_vanishingIdeal.mp hb)

/-- For every Jacobson prime ideal `P` of a commutative ring `R`, the maximal zero locus
`zeroLocus (P : Set R)` is an irreducible closed subset of `MaximalSpectrum R`. -/
public theorem isIrreducible_zeroLocus_of_isJacobsonPrime {P : Ideal R} (hP : P.IsJacobsonPrime) :
    IsIrreducible (zeroLocus (P : Set R)) := by
  refine ⟨Set.nonempty_iff_ne_empty.mpr (mt zeroLocus_eq_empty_iff.mp hP.isPrime.ne_top),
    isPreirreducible_iff_isClosed_union_isClosed.mpr fun Z₁ Z₂ hZ₁ hZ₂ hsub ↦ ?_⟩
  obtain ⟨I₁, rfl⟩ := isClosed_iff_zeroLocus_ideal.mp hZ₁
  obtain ⟨I₂, rfl⟩ := isClosed_iff_zeroLocus_ideal.mp hZ₂
  rw [← zeroLocus_mul] at hsub
  have hmul : I₁ * I₂ ≤ P := by
    have hle := subset_zeroLocus_iff_le_vanishingIdeal.mp hsub
    rwa [vanishingIdeal_zeroLocus_eq_jacobson, hP.jacobson_eq] at hle
  rcases hP.isPrime.mul_le.mp hmul with h₁ | h₂
  · exact Or.inl fun _ hm ↦ Set.Subset.trans h₁ hm
  · exact Or.inr fun _ hm ↦ Set.Subset.trans h₂ hm

variable (R) in
/-- **Jacobson-prime order anti-isomorphism**: `MaximalSpectrum.vanishingIdeal` and
`MaximalSpectrum.zeroLocus` restrict to mutually inverse order anti-isomorphisms between
`TopologicalSpace.IrreducibleCloseds (MaximalSpectrum R)` and
`{P : Ideal R // P.IsJacobsonPrime}`. -/
@[expose] public def irreducibleClosedsOrderIsoJacobsonPrimes :
    IrreducibleCloseds (MaximalSpectrum R) ≃o {P : Ideal R // P.IsJacobsonPrime}ᵒᵈ where
  toFun Z := OrderDual.toDual
    ⟨vanishingIdeal (Z : Set (MaximalSpectrum R)),
      isJacobsonPrime_vanishingIdeal Z.isClosed Z.isIrreducible⟩
  invFun P :=
    ⟨zeroLocus ((OrderDual.ofDual P).1 : Set R),
      isIrreducible_zeroLocus_of_isJacobsonPrime (OrderDual.ofDual P).2,
      isClosed_zeroLocus _⟩
  left_inv Z := IrreducibleCloseds.ext <| by
    change zeroLocus (vanishingIdeal (Z : Set (MaximalSpectrum R)) : Set R) = Z
    rw [zeroLocus_vanishingIdeal_eq_closure, Z.isClosed.closure_eq]
  right_inv P := by
    apply OrderDual.ofDual_inj.mp
    apply Subtype.ext
    change vanishingIdeal (zeroLocus ((OrderDual.ofDual P).1 : Set R)) = (OrderDual.ofDual P).1
    rw [vanishingIdeal_zeroLocus_eq_jacobson, (OrderDual.ofDual P).2.jacobson_eq]
  map_rel_iff' {Z₁ Z₂} := by
    change vanishingIdeal (Z₂ : Set (MaximalSpectrum R)) ≤
      vanishingIdeal (Z₁ : Set (MaximalSpectrum R)) ↔
        (Z₁ : Set (MaximalSpectrum R)) ⊆ (Z₂ : Set (MaximalSpectrum R))
    rw [← subset_zeroLocus_iff_le_vanishingIdeal, zeroLocus_vanishingIdeal_eq_closure,
      Z₂.isClosed.closure_eq]

/-- Forward action of `irreducibleClosedsOrderIsoJacobsonPrimes R` sends an irreducible closed set
`Z` to its vanishing ideal `vanishingIdeal Z`. -/
@[simp, grind =] public theorem irreducibleClosedsOrderIsoJacobsonPrimes_apply_val
    (Z : IrreducibleCloseds (MaximalSpectrum R)) :
    (OrderDual.ofDual (irreducibleClosedsOrderIsoJacobsonPrimes R Z)).1 =
      vanishingIdeal (Z : Set (MaximalSpectrum R)) := rfl

/-- Inverse action of `irreducibleClosedsOrderIsoJacobsonPrimes R` sends a Jacobson prime ideal `P`
to its maximal zero locus `zeroLocus P`. -/
@[simp, grind =] public theorem coe_irreducibleClosedsOrderIsoJacobsonPrimes_symm_apply
    (P : {P : Ideal R // P.IsJacobsonPrime}ᵒᵈ) :
    ((irreducibleClosedsOrderIsoJacobsonPrimes R).symm P : Set (MaximalSpectrum R)) =
      zeroLocus ((OrderDual.ofDual P).1 : Set R) := rfl

/-- The topological Krull dimension of `MaximalSpectrum R` equals the order-theoretic Krull
dimension of the poset of Jacobson prime ideals of `R`. -/
public theorem topologicalKrullDim_eq_krullDim_jacobsonPrime :
    topologicalKrullDim (MaximalSpectrum R) =
      Order.krullDim {P : Ideal R // P.IsJacobsonPrime} := by
  rw [topologicalKrullDim,
    Order.krullDim_eq_of_orderIso (irreducibleClosedsOrderIsoJacobsonPrimes R),
    Order.krullDim_orderDual]

/-- The topological Krull dimension of `MaximalSpectrum R` is at most the ring Krull dimension
`ringKrullDim R`. -/
public theorem topologicalKrullDim_le_ringKrullDim :
    topologicalKrullDim (MaximalSpectrum R) ≤ ringKrullDim R := by
  rw [topologicalKrullDim_eq_krullDim_jacobsonPrime, ringKrullDim]
  exact Order.krullDim_le_of_strictMono (fun P : {P : Ideal R // P.IsJacobsonPrime} ↦
    (⟨P.1, P.2.isPrime⟩ : PrimeSpectrum R)) fun _ _ h ↦ h

/-- Over a Jacobson ring `R`, `topologicalKrullDim (MaximalSpectrum R)` coincides with
`ringKrullDim R`. -/
public theorem topologicalKrullDim_eq_ringKrullDim_of_isJacobsonRing [IsJacobsonRing R] :
    topologicalKrullDim (MaximalSpectrum R) = ringKrullDim R := by
  rw [topologicalKrullDim_eq_krullDim_jacobsonPrime, ringKrullDim]
  exact Order.krullDim_eq_of_orderIso
    { toFun := fun P ↦ ⟨P.1, P.2.isPrime⟩
      invFun := fun p ↦ ⟨p.asIdeal, p.isPrime.isJacobsonPrime⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ PrimeSpectrum.ext rfl
      map_rel_iff' := Iff.rfl }

/-- For any Noetherian commutative ring `R`, `MaximalSpectrum R` is a Noetherian topological
space. -/
public theorem noetherianSpace_of_isNoetherianRing [IsNoetherianRing R] :
    NoetherianSpace (MaximalSpectrum R) :=
  isEmbedding_toPrimeSpectrum.isInducing.noetherianSpace

end JacobsonPrimeCorrespondence

end MaximalSpectrum

/-! ### 2. Bass–Serre Dimension of a Commutative Ring -/

namespace Ring

private lemma topologicalKrullDim_nonneg_of_nonempty {X : Type*} [TopologicalSpace X]
    [Nonempty X] : (0 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Nonempty (IrreducibleCloseds X) :=
    ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact Order.krullDim_nonneg

private lemma isEmpty_of_topologicalKrullDim_lt_zero {X : Type*} [TopologicalSpace X]
    (h : topologicalKrullDim X < 0) : IsEmpty X := by
  by_contra hne
  rw [not_isEmpty_iff] at hne
  exact not_lt_of_ge topologicalKrullDim_nonneg_of_nonempty h

private lemma withBot_enat_le_nat_of_lt_succ {a : WithBot ℕ∞} {δ : ℕ}
    (h : a < ((δ + 1 : ℕ) : WithBot ℕ∞)) : a ≤ (δ : WithBot ℕ∞) := by
  cases a with
  | bot => exact bot_le
  | coe v =>
    cases v with
    | top =>
      exfalso
      exact not_lt_of_ge le_top h
    | coe n =>
      have hn : n < δ + 1 := by exact_mod_cast h
      exact_mod_cast Nat.le_of_lt_succ hn

private lemma withBot_enat_succ_le_of_nat_lt {a : WithBot ℕ∞} {δ : ℕ}
    (h : (δ : WithBot ℕ∞) < a) : ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ a := by
  cases a with
  | bot => exact (not_lt_of_ge bot_le h).elim
  | coe v =>
    cases v with
    | top => exact le_top
    | coe n =>
      have hn : δ < n := by exact_mod_cast h
      exact_mod_cast Nat.succ_le_of_lt hn

section BassSerreDim

variable {R : Type*} [CommRing R]

variable (R) in
/-- A commutative ring `R` has *Bass–Serre dimension at most `d`* if `MaximalSpectrum R` is
covered by finitely many irreducible Noetherian subspaces of topological Krull dimension at most
`d`. -/
def HasBassSerreDimLE (d : WithBot ℕ∞) : Prop :=
  ∃ ℱ : Finset (Set (MaximalSpectrum R)),
    (⋃ s ∈ ℱ, s) = Set.univ ∧
    ∀ s ∈ ℱ, IsIrreducible s ∧ NoetherianSpace s ∧ topologicalKrullDim s ≤ d

variable (R) in
/-- Definitional unfolding of `Ring.HasBassSerreDimLE`. -/
theorem hasBassSerreDimLE_def (d : WithBot ℕ∞) :
    HasBassSerreDimLE R d =
      (∃ ℱ : Finset (Set (MaximalSpectrum R)),
        (⋃ s ∈ ℱ, s) = Set.univ ∧
        ∀ s ∈ ℱ, IsIrreducible s ∧ NoetherianSpace s ∧ topologicalKrullDim s ≤ d) := rfl

/-- Unfolding equivalence for `Ring.HasBassSerreDimLE`. -/
@[simp, grind =] theorem hasBassSerreDimLE_iff {d : WithBot ℕ∞} :
    HasBassSerreDimLE R d ↔
      ∃ ℱ : Finset (Set (MaximalSpectrum R)),
        (⋃ s ∈ ℱ, s) = Set.univ ∧
        ∀ s ∈ ℱ, IsIrreducible s ∧ NoetherianSpace s ∧ topologicalKrullDim s ≤ d := Iff.rfl

/-- `Ring.HasBassSerreDimLE R` is monotone in the upper bound `d`. -/
theorem hasBassSerreDimLE_mono {d₁ d₂ : WithBot ℕ∞} (h : d₁ ≤ d₂) :
    HasBassSerreDimLE R d₁ → HasBassSerreDimLE R d₂ := by
  rintro ⟨ℱ, hcov, hℱ⟩
  exact ⟨ℱ, hcov, fun s hs ↦
    let ⟨h1, h2, h3⟩ := hℱ s hs
    ⟨h1, h2, h3.trans h⟩⟩

variable (R) in
/-- The *Bass–Serre dimension* `Ring.bassSerreDim R : WithBot ℕ∞` of a commutative ring `R` is the
infimum of all `d : WithBot ℕ∞` such that `MaximalSpectrum R` is a finite union of irreducible
Noetherian subspaces of topological Krull dimension at most `d`. -/
noncomputable def bassSerreDim : WithBot ℕ∞ :=
  sInf {d : WithBot ℕ∞ | HasBassSerreDimLE R d}

variable (R) in
/-- Definitional unfolding of `Ring.bassSerreDim`. -/
theorem bassSerreDim_def :
    bassSerreDim R = sInf {d : WithBot ℕ∞ | HasBassSerreDimLE R d} := rfl

/-- Any finite irreducible Noetherian cover of `MaximalSpectrum R` of dimension at most `d` bounds
`Ring.bassSerreDim R ≤ d`. -/
theorem bassSerreDim_le_of_hasBassSerreDimLE {d : WithBot ℕ∞} (h : HasBassSerreDimLE R d) :
    bassSerreDim R ≤ d :=
  sInf_le h

/-- At any finite natural-number bound `δ : ℕ`, `Ring.bassSerreDim R ≤ δ` implies
`Ring.HasBassSerreDimLE R δ`. -/
theorem hasBassSerreDimLE_of_bassSerreDim_le_nat {δ : ℕ}
    (h : bassSerreDim R ≤ (δ : WithBot ℕ∞)) : HasBassSerreDimLE R δ := by
  by_contra hnot
  have hle : ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ bassSerreDim R := by
    refine le_sInf fun d hd ↦ ?_
    have hlt : (δ : WithBot ℕ∞) < d := lt_of_not_ge fun hdle ↦
      hnot (hasBassSerreDimLE_mono hdle hd)
    exact withBot_enat_succ_le_of_nat_lt hlt
  have hcontra : ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ (δ : WithBot ℕ∞) := hle.trans h
  have hnat : δ + 1 ≤ δ := by exact_mod_cast hcontra
  omega

/-- For any `δ : ℕ`, `Ring.bassSerreDim R ≤ δ` holds if and only if `Ring.HasBassSerreDimLE R δ`.
-/
theorem bassSerreDim_le_nat_iff {δ : ℕ} :
    bassSerreDim R ≤ (δ : WithBot ℕ∞) ↔ HasBassSerreDimLE R δ :=
  ⟨hasBassSerreDimLE_of_bassSerreDim_le_nat, bassSerreDim_le_of_hasBassSerreDimLE⟩

/-- A commutative ring `R` has `Ring.bassSerreDim R = ⊥` if and only if `R` is a subsingleton. -/
@[simp] theorem bassSerreDim_eq_bot_iff : bassSerreDim R = ⊥ ↔ Subsingleton R := by
  constructor
  · intro hbot
    by_contra hnot
    rw [not_subsingleton_iff_nontrivial] at hnot
    obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    have h0 : (0 : WithBot ℕ∞) ≤ bassSerreDim R := by
      refine le_sInf fun d hd ↦ ?_
      obtain ⟨ℱ, hcov, hℱ⟩ := hd
      have hmem : (⟨m, hm⟩ : MaximalSpectrum R) ∈ ⋃ s ∈ ℱ, s := hcov.symm ▸ Set.mem_univ _
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨s, hs, hms⟩ := hmem
      have : Nonempty s := ⟨⟨⟨m, hm⟩, hms⟩⟩
      exact topologicalKrullDim_nonneg_of_nonempty.trans (hℱ s hs).2.2
    rw [hbot] at h0
    exact not_lt_of_ge h0 (WithBot.bot_lt_coe _)
  · intro _
    refine le_bot_iff.mp (bassSerreDim_le_of_hasBassSerreDimLE ?_)
    refine ⟨∅, Set.eq_univ_of_forall fun m ↦ ?_, fun _ hs ↦ (Finset.notMem_empty _ hs).elim⟩
    exact (m.isMaximal.ne_top (Subsingleton.elim _ _)).elim

/-- A commutative ring `R` has `0 ≤ Ring.bassSerreDim R` if and only if `R` is nontrivial. -/
theorem zero_le_bassSerreDim_iff : (0 : WithBot ℕ∞) ≤ bassSerreDim R ↔ Nontrivial R := by
  constructor
  · intro h0
    rw [← not_subsingleton_iff_nontrivial, ← bassSerreDim_eq_bot_iff]
    intro hbot
    rw [hbot] at h0
    exact not_lt_of_ge h0 (WithBot.bot_lt_coe _)
  · intro hnt
    cases h : bassSerreDim R with
    | bot => exact absurd (bassSerreDim_eq_bot_iff.mp h) (not_subsingleton_iff_nontrivial.mpr hnt)
    | coe v => exact WithBot.coe_le_coe.mpr bot_le

/-- A finite cover of `MaximalSpectrum R` by Noetherian subspaces of topological Krull dimension at
most `d` (not assumed irreducible) refines to a finite irreducible cover witnessing
`HasBassSerreDimLE R d`. -/
private lemma hasBassSerreDimLE_of_finset_noetherian_cover {d : WithBot ℕ∞}
    (𝒢 : Finset (Set (MaximalSpectrum R))) (hcov : (⋃ t ∈ 𝒢, t) = Set.univ)
    (h𝒢 : ∀ t ∈ 𝒢, NoetherianSpace t ∧ topologicalKrullDim t ≤ d) :
    HasBassSerreDimLE R d := by
  classical
  have hdec : ∀ t : {t : Set (MaximalSpectrum R) // t ∈ 𝒢},
      ∃ 𝒞 : Finset (Set t.1), (⋃ c ∈ 𝒞, c) = Set.univ ∧ ∀ c ∈ 𝒞, IsIrreducible c := by
    rintro ⟨t, ht⟩
    have := (h𝒢 t ht).1
    obtain ⟨S, hSfin, _, hSirr, hSunion⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible (α := t) isClosed_univ
    refine ⟨hSfin.toFinset, ?_, fun c hc ↦ hSirr c (hSfin.mem_toFinset.mp hc)⟩
    ext x
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃₀ S := hSunion ▸ Set.mem_univ x
    obtain ⟨c, hcS, hxc⟩ := Set.mem_sUnion.mp hx
    exact ⟨c, hcS, hxc⟩
  choose 𝒞 h𝒞cov h𝒞irr using hdec
  refine ⟨𝒢.attach.biUnion fun t ↦ (𝒞 t).image fun c ↦ Subtype.val '' c, ?_, ?_⟩
  · ext m
    simp only [Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
      Set.mem_univ, iff_true]
    have hm : m ∈ ⋃ t ∈ 𝒢, t := hcov.symm ▸ Set.mem_univ m
    rw [Set.mem_iUnion₂] at hm
    obtain ⟨t, ht, hmt⟩ := hm
    have hmt' : (⟨m, hmt⟩ : t) ∈ ⋃ c ∈ 𝒞 ⟨t, ht⟩, c := (h𝒞cov ⟨t, ht⟩).symm ▸ Set.mem_univ _
    rw [Set.mem_iUnion₂] at hmt'
    obtain ⟨c, hc, hmc⟩ := hmt'
    exact ⟨Subtype.val '' c, ⟨⟨t, ht⟩, c, hc, rfl⟩, ⟨m, hmt⟩, hmc, rfl⟩
  · intro u hu
    rw [Finset.mem_biUnion] at hu
    obtain ⟨⟨t, ht⟩, _, hu⟩ := hu
    rw [Finset.mem_image] at hu
    obtain ⟨c, hc, rfl⟩ := hu
    have hsub : Subtype.val '' c ⊆ t := Subtype.coe_image_subset t c
    have := (h𝒢 t ht).1
    refine ⟨(h𝒞irr ⟨t, ht⟩ c hc).image Subtype.val continuous_subtype_val.continuousOn,
      NoetherianSpace.of_subset hsub,
      ((Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le).trans
        (h𝒢 t ht).2⟩

/-- Whenever `MaximalSpectrum R` is a Noetherian space, `Ring.bassSerreDim R` is bounded above by
`topologicalKrullDim (MaximalSpectrum R)`. -/
theorem bassSerreDim_le_topologicalKrullDim_maximalSpectrum
    [NoetherianSpace (MaximalSpectrum R)] :
    bassSerreDim R ≤ topologicalKrullDim (MaximalSpectrum R) := by
  refine bassSerreDim_le_of_hasBassSerreDimLE ?_
  refine hasBassSerreDimLE_of_finset_noetherian_cover {Set.univ} (by simp) fun t ht ↦ ?_
  rw [Finset.mem_singleton] at ht
  subst ht
  exact ⟨noetherian_univ_iff.mpr inferInstance,
    (Homeomorph.Set.univ (MaximalSpectrum R)).isHomeomorph.topologicalKrullDim_eq.le⟩

/-- For any Noetherian commutative ring `R`, `Ring.bassSerreDim R ≤ ringKrullDim R`. -/
theorem bassSerreDim_le_ringKrullDim [IsNoetherianRing R] :
    bassSerreDim R ≤ ringKrullDim R := by
  have := MaximalSpectrum.noetherianSpace_of_isNoetherianRing (R := R)
  exact bassSerreDim_le_topologicalKrullDim_maximalSpectrum.trans
    MaximalSpectrum.topologicalKrullDim_le_ringKrullDim

end BassSerreDim

section BassSerreFunctoriality

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Surjective homomorphisms of commutative rings preserve `Ring.HasBassSerreDimLE`. -/
theorem hasBassSerreDimLE_of_surjective {f : R →+* S} (hf : Function.Surjective f)
    {d : WithBot ℕ∞} (hd : HasBassSerreDimLE R d) : HasBassSerreDimLE S d := by
  classical
  have : f.IsMaximalContracting := .of_surjective hf
  have hι : IsClosedEmbedding (MaximalSpectrum.comap f) :=
    MaximalSpectrum.isClosedEmbedding_comap_of_surjective hf
  obtain ⟨ℱ, hcov, hℱ⟩ := hd
  refine hasBassSerreDimLE_of_finset_noetherian_cover
    (ℱ.image fun s ↦ MaximalSpectrum.comap f ⁻¹' s) ?_ ?_
  · ext m
    simp only [Set.mem_iUnion, Finset.mem_image, Set.mem_univ, iff_true]
    have hm : MaximalSpectrum.comap f m ∈ ⋃ s ∈ ℱ, s := hcov.symm ▸ Set.mem_univ _
    rw [Set.mem_iUnion₂] at hm
    obtain ⟨s, hs, hms⟩ := hm
    exact ⟨MaximalSpectrum.comap f ⁻¹' s, ⟨s, hs, rfl⟩, hms⟩
  · intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    have hres : IsInducing (fun x : ↥(MaximalSpectrum.comap f ⁻¹' s) ↦
        (⟨MaximalSpectrum.comap f x.1, x.2⟩ : s)) := by
      refine IsInducing.of_comp ?_ continuous_subtype_val ?_
      · exact ((MaximalSpectrum.comap f).continuous.comp continuous_subtype_val).subtype_mk _
      · change IsInducing (MaximalSpectrum.comap f ∘ Subtype.val)
        exact hι.isInducing.comp IsInducing.subtypeVal
    have := (hℱ s hs).2.1
    exact ⟨hres.noetherianSpace, hres.topologicalKrullDim_le.trans (hℱ s hs).2.2⟩

/-- Ring isomorphisms preserve and reflect `Ring.HasBassSerreDimLE`. -/
theorem hasBassSerreDimLE_congr (e : R ≃+* S) {d : WithBot ℕ∞} :
    HasBassSerreDimLE R d ↔ HasBassSerreDimLE S d :=
  ⟨hasBassSerreDimLE_of_surjective (f := e.toRingHom) e.surjective,
    hasBassSerreDimLE_of_surjective (f := e.symm.toRingHom) e.symm.surjective⟩

/-- Surjective homomorphisms of commutative rings cannot increase Bass–Serre dimension. -/
theorem bassSerreDim_le_of_surjective {f : R →+* S} (hf : Function.Surjective f) :
    bassSerreDim S ≤ bassSerreDim R :=
  sInf_le_sInf fun _ ↦ hasBassSerreDimLE_of_surjective hf

/-- Ring isomorphisms preserve Bass–Serre dimension. -/
theorem bassSerreDim_congr (e : R ≃+* S) : bassSerreDim R = bassSerreDim S :=
  le_antisymm (bassSerreDim_le_of_surjective (f := e.symm.toRingHom) e.symm.surjective)
    (bassSerreDim_le_of_surjective (f := e.toRingHom) e.surjective)

end BassSerreFunctoriality

/-- Passing to a quotient ring cannot increase Bass–Serre dimension. -/
theorem bassSerreDim_quotient_le {R : Type*} [CommRing R] (I : Ideal R) :
    bassSerreDim (R ⧸ I) ≤ bassSerreDim R :=
  bassSerreDim_le_of_surjective Ideal.Quotient.mk_surjective

/-- Every field has Bass–Serre dimension `0`. -/
@[simp] theorem bassSerreDim_field {K : Type*} [Field K] : bassSerreDim K = 0 :=
  le_antisymm (bassSerreDim_le_ringKrullDim.trans (ringKrullDim_eq_zero_of_field K).le)
    (zero_le_bassSerreDim_iff.mpr inferInstance)

/-! ### 3. Bak's Bass–Serre Dimension Induction Lemma -/

section BassSerreInduction

variable {R : Type*} [CommRing R]

/-- **Bak's Bass–Serre dimension induction lemma**: if `Ring.bassSerreDim R ≤ δ` for `δ : ℕ`, then
there exists a finite collection `P : Finset (MaximalSpectrum R)` of maximal ideals such that for
every `s : R` avoiding every ideal in `P`, the quotient `R ⧸ Ideal.span {s}` has strictly smaller
Bass–Serre dimension `< δ`, and when `δ = 0` the element `s` is automatically a unit. -/
theorem exists_finset_maximalIdeal_bassSerreDim_quotient_lt {δ : ℕ}
    (hδ : bassSerreDim R ≤ (δ : WithBot ℕ∞)) :
    ∃ P : Finset (MaximalSpectrum R),
      ∀ s : R, (∀ m ∈ P, s ∉ m.asIdeal) →
        bassSerreDim (R ⧸ Ideal.span {s}) < (δ : WithBot ℕ∞) ∧ (δ = 0 → IsUnit s) := by
  classical
  obtain ⟨ℱ, hcov, hℱ⟩ := hasBassSerreDimLE_of_bassSerreDim_le_nat hδ
  let choosePt : {s : Set (MaximalSpectrum R) // s ∈ ℱ} → MaximalSpectrum R :=
    fun X ↦ (hℱ X.1 X.2).1.nonempty.some
  have hchoosePt_mem : ∀ X : {s : Set (MaximalSpectrum R) // s ∈ ℱ}, choosePt X ∈ X.1 :=
    fun X ↦ (hℱ X.1 X.2).1.nonempty.some_mem
  refine ⟨ℱ.attach.image choosePt, fun s hs ↦ ?_⟩
  let Z : Set (MaximalSpectrum R) := MaximalSpectrum.zeroLocus (Ideal.span {s} : Set R)
  have hZclosed : IsClosed Z := MaximalSpectrum.isClosed_zeroLocus _
  have hdim_lt : ∀ X ∈ ℱ,
      topologicalKrullDim ↥((Subtype.val : X → MaximalSpectrum R) ⁻¹' Z) < (δ : WithBot ℕ∞) := by
    intro X hX
    have hXirr : IsIrreducible X := (hℱ X hX).1
    have hXdim : topologicalKrullDim X ≤ (δ : WithBot ℕ∞) := (hℱ X hX).2.2
    have : IrreducibleSpace X := Subtype.irreducibleSpace hXirr
    have hne_univ : (Subtype.val : X → MaximalSpectrum R) ⁻¹' Z ≠ Set.univ := by
      intro huniv
      have hmemP : choosePt ⟨X, hX⟩ ∈ ℱ.attach.image choosePt :=
        Finset.mem_image.mpr ⟨⟨X, hX⟩, Finset.mem_attach _ _, rfl⟩
      have hs_notMem : s ∉ (choosePt ⟨X, hX⟩).asIdeal := hs _ hmemP
      have hmemZ : choosePt ⟨X, hX⟩ ∈ Z := by
        have hpt : (⟨choosePt ⟨X, hX⟩, hchoosePt_mem ⟨X, hX⟩⟩ : X) ∈
            (Subtype.val : X → MaximalSpectrum R) ⁻¹' Z := huniv.symm ▸ Set.mem_univ _
        exact hpt
      exact hs_notMem (hmemZ (Ideal.subset_span (Set.mem_singleton s)))
    have hne_top : topologicalKrullDim X ≠ ⊤ :=
      ne_of_lt (hXdim.trans_lt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top δ)))
    exact ((hZclosed.preimage continuous_subtype_val).topologicalKrullDim_lt hne_univ hne_top
      |>.trans_le hXdim)
  cases δ with
  | zero =>
    have hZempty : Z = ∅ := by
      ext m
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hmZ
      have hm : m ∈ ⋃ X ∈ ℱ, X := hcov.symm ▸ Set.mem_univ m
      rw [Set.mem_iUnion₂] at hm
      obtain ⟨X, hX, hmX⟩ := hm
      have hempty : IsEmpty ↥((Subtype.val : X → MaximalSpectrum R) ⁻¹' Z) :=
        isEmpty_of_topologicalKrullDim_lt_zero (by simpa using hdim_lt X hX)
      exact hempty.false ⟨⟨m, hmX⟩, hmZ⟩
    have hspan_top : Ideal.span {s} = ⊤ := MaximalSpectrum.zeroLocus_eq_empty_iff.mp hZempty
    have hsub : Subsingleton (R ⧸ Ideal.span {s}) :=
      Ideal.Quotient.subsingleton_iff.mpr hspan_top
    refine ⟨?_, fun _ ↦ Ideal.span_singleton_eq_top.mp hspan_top⟩
    rw [bassSerreDim_eq_bot_iff.mpr hsub]
    exact WithBot.bot_lt_coe _
  | succ k =>
    refine ⟨?_, fun h ↦ (Nat.succ_ne_zero k h).elim⟩
    let ι := MaximalSpectrum.comap (Ideal.Quotient.mk (Ideal.span {s}))
    have hι : IsClosedEmbedding ι :=
      MaximalSpectrum.isClosedEmbedding_comap_of_surjective Ideal.Quotient.mk_surjective
    have hrange : Set.range ι = Z := by
      simpa only [Ideal.mk_ker] using
        MaximalSpectrum.range_comap_of_surjective
          (Ideal.Quotient.mk_surjective (I := Ideal.span {s}))
    have hle_k : bassSerreDim (R ⧸ Ideal.span {s}) ≤ (k : WithBot ℕ∞) := by
      refine bassSerreDim_le_of_hasBassSerreDimLE ?_
      refine hasBassSerreDimLE_of_finset_noetherian_cover (ℱ.image fun X ↦ ι ⁻¹' X) ?_ ?_
      · ext q
        simp only [Set.mem_iUnion, Finset.mem_image, Set.mem_univ, iff_true]
        have hq : ι q ∈ ⋃ X ∈ ℱ, X := hcov.symm ▸ Set.mem_univ _
        rw [Set.mem_iUnion₂] at hq
        obtain ⟨X, hX, hqX⟩ := hq
        exact ⟨ι ⁻¹' X, ⟨X, hX, rfl⟩, hqX⟩
      · intro T hT
        rw [Finset.mem_image] at hT
        obtain ⟨X, hX, rfl⟩ := hT
        let W : Set X := (Subtype.val : X → MaximalSpectrum R) ⁻¹' Z
        let g : ↥(ι ⁻¹' X) → ↥W := fun q ↦
          ⟨⟨ι q.1, q.2⟩, show ι q.1 ∈ Z from hrange ▸ Set.mem_range_self q.1⟩
        have hg : IsInducing g := by
          have hcomp : IsInducing ((Subtype.val : X → MaximalSpectrum R) ∘
              (Subtype.val : ↥W → X) ∘ g) := by
            change IsInducing (ι ∘ Subtype.val)
            exact hι.isInducing.comp IsInducing.subtypeVal
          have hg1 : IsInducing ((Subtype.val : ↥W → X) ∘ g) :=
            IsInducing.of_comp ((ι.continuous.comp continuous_subtype_val).subtype_mk _)
              continuous_subtype_val hcomp
          exact IsInducing.of_comp
            (((ι.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _)
            continuous_subtype_val hg1
        have := (hℱ X hX).2.1
        have : NoetherianSpace ↥W := NoetherianSpace.set W
        exact ⟨hg.noetherianSpace,
          hg.topologicalKrullDim_le.trans (withBot_enat_le_nat_of_lt_succ (hdim_lt X hX))⟩
    exact hle_k.trans_lt (by exact_mod_cast Nat.lt_succ_self k)

/-- Zero-dimensional step of Bak's induction lemma: if `Ring.bassSerreDim R ≤ 0`, then finitely
many maximal ideals witness invertibility—any element avoiding all of them is a unit. -/
theorem exists_finset_maximalIdeal_isUnit_of_bassSerreDim_le_zero
    (h0 : bassSerreDim R ≤ 0) :
    ∃ P : Finset (MaximalSpectrum R),
      ∀ s : R, (∀ m ∈ P, s ∉ m.asIdeal) → IsUnit s := by
  obtain ⟨P, hP⟩ := exists_finset_maximalIdeal_bassSerreDim_quotient_lt (δ := 0) (by simpa using h0)
  exact ⟨P, fun s hs ↦ (hP s hs).2 rfl⟩

/-- Successor step-down corollary of Bak's induction lemma: if `Ring.bassSerreDim R ≤ δ + 1`, then
finitely many maximal ideals witness dimension drop—for any `s` avoiding all of them,
`Ring.bassSerreDim (R ⧸ Ideal.span {s}) ≤ δ`. -/
theorem exists_finset_maximalIdeal_bassSerreDim_quotient_le_of_succ {δ : ℕ}
    (hδ : bassSerreDim R ≤ ((δ + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ P : Finset (MaximalSpectrum R),
      ∀ s : R, (∀ m ∈ P, s ∉ m.asIdeal) →
        bassSerreDim (R ⧸ Ideal.span {s}) ≤ (δ : WithBot ℕ∞) := by
  obtain ⟨P, hP⟩ := exists_finset_maximalIdeal_bassSerreDim_quotient_lt hδ
  exact ⟨P, fun s hs ↦ withBot_enat_le_nat_of_lt_succ (hP s hs).1⟩

end BassSerreInduction

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete zero-dimensional witness: `Ring.bassSerreDim ℚ = 0`. -/
theorem bassSerreDim_rat : bassSerreDim ℚ = 0 :=
  bassSerreDim_field

/-- Concrete one-dimensional witness: `Ring.bassSerreDim ℤ = 1`. -/
theorem bassSerreDim_int : bassSerreDim ℤ = 1 := by
  refine le_antisymm ?_ ?_
  · exact bassSerreDim_le_ringKrullDim.trans
      (IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField).le
  · by_contra hlt
    have h0 : bassSerreDim ℤ ≤ 0 := by
      have hlt' : bassSerreDim ℤ < ((0 + 1 : ℕ) : WithBot ℕ∞) := by simpa using not_le.mp hlt
      simpa using withBot_enat_le_nat_of_lt_succ hlt'
    obtain ⟨P, hP⟩ := exists_finset_maximalIdeal_isUnit_of_bassSerreDim_le_zero h0
    have hex : ∀ m : MaximalSpectrum ℤ, ∃ x : ℤ, x ≠ 0 ∧ x ∈ m.asIdeal := fun m ↦ by
      by_contra hnone
      push Not at hnone
      have hbot : m.asIdeal = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
        by_contra hx0
        exact hnone x hx0 hx
      exact Int.not_isField (Ring.isField_iff_maximal_bot.mpr (hbot ▸ m.isMaximal))
    choose x hx0 hxm using hex
    let n : ℕ := ∏ m ∈ P, (x m).natAbs
    have hn_pos : 0 < n :=
      Finset.prod_pos fun m _ ↦ Int.natAbs_pos.mpr (hx0 m)
    let s : ℤ := 2 * (n : ℤ) + 1
    have hs_notMem : ∀ m ∈ P, s ∉ m.asIdeal := by
      intro m hm hs_mem
      have hxm_abs : ((x m).natAbs : ℤ) ∈ m.asIdeal := by
        rcases Int.natAbs_eq (x m) with hpos | hneg
        · exact hpos ▸ hxm m
        · have : ((x m).natAbs : ℤ) = -(x m) := by omega
          exact this ▸ m.asIdeal.neg_mem (hxm m)
      have hdvd : ((x m).natAbs : ℤ) ∣ (n : ℤ) :=
        Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem (fun k ↦ (x k).natAbs) hm)
      obtain ⟨q, hq⟩ := hdvd
      have hn_mem : (n : ℤ) ∈ m.asIdeal := hq ▸ m.asIdeal.mul_mem_right q hxm_abs
      have h1 : (1 : ℤ) ∈ m.asIdeal := by
        have hsub : s - 2 * (n : ℤ) = 1 := by omega
        exact hsub ▸ m.asIdeal.sub_mem hs_mem (m.asIdeal.mul_mem_left 2 hn_mem)
      exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hunit : IsUnit s := hP s hs_notMem
    rw [Int.isUnit_iff] at hunit
    omega

/-- Strict separation of nontrivial Bass–Serre dimensions:
`Ring.bassSerreDim ℚ < Ring.bassSerreDim ℤ`. -/
theorem bassSerreDim_rat_lt_int : bassSerreDim ℚ < bassSerreDim ℤ := by
  rw [bassSerreDim_rat, bassSerreDim_int]
  exact zero_lt_one

end Witnesses

end Ring

namespace MaximalSpectrum

/-- Concrete one-dimensional maximal-spectrum witness:
`topologicalKrullDim (MaximalSpectrum ℤ) = 1`. -/
theorem topologicalKrullDim_int :
    topologicalKrullDim (MaximalSpectrum ℤ) = 1 := by
  rw [topologicalKrullDim_eq_ringKrullDim_of_isJacobsonRing]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField

end MaximalSpectrum

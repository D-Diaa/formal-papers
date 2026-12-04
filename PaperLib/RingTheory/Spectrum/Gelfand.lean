module

public import PaperLib.RingTheory.Ideal.ZZeroIdeal

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.KrullDimension.Zero

/-!
# Maximal-Ideal Retraction for Gelfand Rings (De Marco--Orsatti Theorem 1.2)

This module formalizes the canonical maximal-ideal retraction on the prime spectrum of any
commutative Gelfand ring (`Ring.IsGelfandRing R`) and proves De Marco--Orsatti Theorem 1.2:

1. **Unique maximal over-ideal (`PrimeSpectrum.uniqueMaximal`)**:
   - Every prime ideal `p : PrimeSpectrum R` of a Gelfand ring `R` lies in a unique maximal
     ideal `p.uniqueMaximal : MaximalSpectrum R`, satisfying
     `p.asIdeal ≤ p.uniqueMaximal.asIdeal` (`asIdeal_le_uniqueMaximal`), uniqueness
     `eq_uniqueMaximal_of_le`, and section splitting `uniqueMaximal_toPrimeSpectrum`.
2. **De Marco--Orsatti Theorem 1.2 (`PrimeSpectrum.continuous_uniqueMaximal`,
   `PrimeSpectrum.retractionMaximal`)**:
   - The map `uniqueMaximal : PrimeSpectrum R → MaximalSpectrum R` is continuous for the Zariski
     topologies (proved via compactness of maximal zero loci and zero-product separation of
     distinct maximal ideals), yielding the bundled continuous retraction
     `PrimeSpectrum.retractionMaximal R : C(PrimeSpectrum R, MaximalSpectrum R)` onto
     `MaximalSpectrum R` via `MaximalSpectrum.toPrimeSpectrum`, which is surjective and a
     quotient map (`isQuotientMap_retractionMaximal`), and natural with respect to
     maximal-contracting ring homomorphisms (`comap_retractionMaximal_of_isMaximalContracting`).
3. **Domain-authentic positive and separation witnesses**:
   - On `ℝ`, `retractionMaximal ℝ` maps every prime ideal to `⊥`.
   - On the four-element Boolean ring `AsBoolRing (Bool × Bool)`, `retractionMaximal` separates
     the two distinct maximal ideals / fibers corresponding to the coordinate projections.
   - On the one-dimensional local domain `Localization.AtPrime (Ideal.span {(2 : ℤ)})`, `⊥` and
     `IsLocalRing.closedPoint` are distinct prime ideals both retracting to the unique closed
     maximal point, witnessing strict non-injectivity of `retractionMaximal`.
   - On `ℤ`, no map `r : PrimeSpectrum ℤ → MaximalSpectrum ℤ` uniquely selecting the maximal
     over-ideal of every prime (`∀ p m, p.asIdeal ≤ m.asIdeal → r p = m`) exists, because `(2)`
     and `(3)` are distinct maximal ideals containing `⊥`.

## Main declarations

* `PrimeSpectrum.uniqueMaximal`, `PrimeSpectrum.uniqueMaximal_def`,
  `PrimeSpectrum.asIdeal_le_uniqueMaximal`, `PrimeSpectrum.eq_uniqueMaximal_of_le`,
  `PrimeSpectrum.uniqueMaximal_toPrimeSpectrum`.
* `PrimeSpectrum.continuous_uniqueMaximal`, `PrimeSpectrum.retractionMaximal`,
  `PrimeSpectrum.retractionMaximal_def`, `PrimeSpectrum.retractionMaximal_apply`,
  `PrimeSpectrum.retractionMaximal_toPrimeSpectrum`,
  `PrimeSpectrum.retractionMaximal_comp_toPrimeSpectrum`,
  `PrimeSpectrum.surjective_retractionMaximal`,
  `PrimeSpectrum.isQuotientMap_retractionMaximal`,
  `PrimeSpectrum.mem_asIdeal_retractionMaximal_of_le`,
  `PrimeSpectrum.comap_retractionMaximal_of_isMaximalContracting`.
* `PrimeSpectrum.retractionMaximal_real_asIdeal`,
  `BooleanRing.boolProdFstRingHom`, `BooleanRing.boolProdSndRingHom`,
  `BooleanRing.ker_boolProdFstRingHom_isPrime`, `BooleanRing.ker_boolProdSndRingHom_isPrime`,
  `BooleanRing.retractionMaximal_boolProd_ne`,
  `Int.not_isMaximal_bot_localization_span_two_gelfand`,
  `Int.retractionMaximal_localization_span_two_bot_eq_closedPoint`,
  `Int.not_exists_uniqueMaximal_int`.
-/

@[expose] public section

open Topology

/-! ### 1. Unique Maximal Over-Ideal in a Gelfand Ring -/

namespace PrimeSpectrum

section UniqueMaximal

variable {R : Type*} [CommRing R] [Ring.IsGelfandRing R]

/-- The unique maximal ideal of a Gelfand ring `R` containing a given prime ideal
`p : PrimeSpectrum R`. -/
noncomputable def uniqueMaximal (p : PrimeSpectrum R) : MaximalSpectrum R :=
  let h := Ring.IsGelfandRing.existsUnique_maximal_of_isPrime p.isPrime
  ⟨h.choose, h.choose_spec.1.1⟩

/-- Definitional unfolding of `PrimeSpectrum.uniqueMaximal`. -/
theorem uniqueMaximal_def (p : PrimeSpectrum R) :
    p.uniqueMaximal =
      let h := Ring.IsGelfandRing.existsUnique_maximal_of_isPrime p.isPrime
      ⟨h.choose, h.choose_spec.1.1⟩ := rfl

/-- Every prime ideal `p : PrimeSpectrum R` in a Gelfand ring is contained in `p.uniqueMaximal`. -/
@[simp, grind ←] theorem asIdeal_le_uniqueMaximal (p : PrimeSpectrum R) :
    p.asIdeal ≤ (p.uniqueMaximal).asIdeal :=
  (Ring.IsGelfandRing.existsUnique_maximal_of_isPrime p.isPrime).choose_spec.1.2

/-- Any maximal ideal `m` containing a prime ideal `p` in a Gelfand ring equals
`p.uniqueMaximal`. -/
theorem eq_uniqueMaximal_of_le {p : PrimeSpectrum R} {m : MaximalSpectrum R}
    (hpm : p.asIdeal ≤ m.asIdeal) : m = p.uniqueMaximal :=
  MaximalSpectrum.ext <|
    Ring.IsGelfandRing.unique_maximal_of_isPrime p.isPrime m.isMaximal
      p.uniqueMaximal.isMaximal hpm p.asIdeal_le_uniqueMaximal

/-- Applying `uniqueMaximal` to `m.toPrimeSpectrum` recovers `m`. -/
@[simp, grind =] theorem uniqueMaximal_toPrimeSpectrum (m : MaximalSpectrum R) :
    m.toPrimeSpectrum.uniqueMaximal = m :=
  (eq_uniqueMaximal_of_le (le_refl m.asIdeal)).symm

end UniqueMaximal

/-! ### 2. De Marco--Orsatti Theorem 1.2: Continuous Retraction `Spec(R) → Max(R)` -/

section Retraction

variable {R : Type*} [CommRing R] [Ring.IsGelfandRing R]

/-- **De Marco--Orsatti Theorem 1.2**: for any commutative Gelfand ring `R`, the map
`PrimeSpectrum.uniqueMaximal : PrimeSpectrum R → MaximalSpectrum R` sending each prime ideal to its
unique maximal over-ideal is continuous for the Zariski topologies. -/
theorem continuous_uniqueMaximal : Continuous (uniqueMaximal (R := R)) := by
  classical
  refine continuous_iff_isClosed.mpr fun T hT ↦ ?_
  obtain ⟨I, rfl⟩ := MaximalSpectrum.isClosed_iff_zeroLocus_ideal.mp hT
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  set M₀ : MaximalSpectrum R := p.uniqueMaximal
  have hM₀ : M₀ ∉ MaximalSpectrum.zeroLocus (I : Set R) := hp
  have hsep : ∀ N : MaximalSpectrum R, N ∈ MaximalSpectrum.zeroLocus (I : Set R) →
      ∃ a b : R, a ∉ M₀.asIdeal ∧ b ∉ N.asIdeal ∧ a * b = 0 := fun N hN ↦
    Ring.IsGelfandRing.exists_mul_eq_zero_of_ne_maximal M₀.isMaximal N.isMaximal
      fun hEq ↦ hM₀ (MaximalSpectrum.ext hEq ▸ hN)
  choose a b ha hb hab using fun N : MaximalSpectrum.zeroLocus (I : Set R) ↦ hsep N.1 N.2
  have hcomp : IsCompact (MaximalSpectrum.zeroLocus (I : Set R)) :=
    (MaximalSpectrum.isClosed_zeroLocus (I : Set R)).isCompact
  have hcover : MaximalSpectrum.zeroLocus (I : Set R) ⊆
      ⋃ N : MaximalSpectrum.zeroLocus (I : Set R),
        (MaximalSpectrum.basicOpen (b N) : Set (MaximalSpectrum R)) :=
    fun N hN ↦ Set.mem_iUnion.mpr ⟨⟨N, hN⟩, hb ⟨N, hN⟩⟩
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover
    (fun N : MaximalSpectrum.zeroLocus (I : Set R) ↦
      (MaximalSpectrum.basicOpen (b N) : Set (MaximalSpectrum R)))
    (fun N ↦ (MaximalSpectrum.basicOpen (b N)).isOpen) hcover
  let prodA : R := ∏ N ∈ s, a N
  refine ⟨(basicOpen prodA : Set (PrimeSpectrum R)), ?_, isOpen_basicOpen, ?_⟩
  · intro q hq hqT
    have hqM : q.uniqueMaximal ∈ MaximalSpectrum.zeroLocus (I : Set R) := hqT
    have hmem : q.uniqueMaximal ∈ ⋃ N ∈ s,
        (MaximalSpectrum.basicOpen (b N) : Set (MaximalSpectrum R)) := hs hqM
    obtain ⟨N, hNs, hqN⟩ := Set.mem_iUnion₂.mp hmem
    have hprod_mul_b : prodA * b N = 0 := by
      change (∏ x ∈ s, a x) * b N = 0
      rw [← Finset.mul_prod_erase s a hNs, mul_assoc, mul_left_comm, hab N, mul_zero]
    have hmem_q : prodA * b N ∈ q.asIdeal := hprod_mul_b ▸ q.asIdeal.zero_mem
    have hb_q : b N ∈ q.asIdeal :=
      (q.isPrime.mem_or_mem hmem_q).resolve_left hq
    exact hqN (q.asIdeal_le_uniqueMaximal hb_q)
  · intro hprod_p
    have hprod_M₀ : prodA ∈ M₀.asIdeal := p.asIdeal_le_uniqueMaximal hprod_p
    obtain ⟨N, _, haN⟩ := (M₀.isMaximal.isPrime.prod_mem_iff).mp hprod_M₀
    exact ha N haN

variable (R) in
/-- **Maximal-ideal retraction of a Gelfand ring**: the canonical continuous map
`PrimeSpectrum R → MaximalSpectrum R` sending each prime ideal to the unique maximal ideal
containing it. -/
noncomputable def retractionMaximal : C(PrimeSpectrum R, MaximalSpectrum R) where
  toFun := uniqueMaximal
  continuous_toFun := continuous_uniqueMaximal

/-- Definitional unfolding of `PrimeSpectrum.retractionMaximal`. -/
theorem retractionMaximal_def :
    (retractionMaximal R : PrimeSpectrum R → MaximalSpectrum R) = uniqueMaximal := rfl

/-- Evaluating `PrimeSpectrum.retractionMaximal R` at `p` yields `p.uniqueMaximal`. -/
@[simp, grind =] theorem retractionMaximal_apply (p : PrimeSpectrum R) :
    retractionMaximal R p = p.uniqueMaximal := rfl

/-- `retractionMaximal R` restricts to the identity on `MaximalSpectrum R` via
`MaximalSpectrum.toPrimeSpectrum`. -/
@[grind =] theorem retractionMaximal_toPrimeSpectrum (m : MaximalSpectrum R) :
    retractionMaximal R m.toPrimeSpectrum = m :=
  uniqueMaximal_toPrimeSpectrum m

/-- Composition identity `retractionMaximal R ∘ MaximalSpectrum.toPrimeSpectrum = id`. -/
theorem retractionMaximal_comp_toPrimeSpectrum :
    (retractionMaximal R).comp ⟨MaximalSpectrum.toPrimeSpectrum,
      MaximalSpectrum.toPrimeSpectrum_continuous⟩ = ContinuousMap.id (MaximalSpectrum R) :=
  ContinuousMap.ext retractionMaximal_toPrimeSpectrum

/-- `PrimeSpectrum.retractionMaximal R` is surjective onto `MaximalSpectrum R`. -/
theorem surjective_retractionMaximal :
    Function.Surjective (retractionMaximal R) :=
  fun m ↦ ⟨m.toPrimeSpectrum, retractionMaximal_toPrimeSpectrum m⟩

/-- `PrimeSpectrum.retractionMaximal R` is a topological quotient map from `PrimeSpectrum R`
onto `MaximalSpectrum R` (as a continuous retraction onto the subspace `MaximalSpectrum R`). -/
theorem isQuotientMap_retractionMaximal :
    Topology.IsQuotientMap (retractionMaximal R) :=
  Topology.IsQuotientMap.of_inverse
    MaximalSpectrum.toPrimeSpectrum_continuous
    (retractionMaximal R).continuous
    retractionMaximal_toPrimeSpectrum

/-- Every element of a prime ideal `p` belongs to `(retractionMaximal R p).asIdeal`. -/
theorem mem_asIdeal_retractionMaximal_of_le {p : PrimeSpectrum R} {r : R}
    (hr : r ∈ p.asIdeal) : r ∈ (retractionMaximal R p).asIdeal :=
  p.asIdeal_le_uniqueMaximal hr

/-- **Functoriality of `retractionMaximal` along maximal-contracting homomorphisms**: if
`f : R →+* S` is maximal-contracting between commutative Gelfand rings, then
`MaximalSpectrum.comap f` intertwines `retractionMaximal S` and `retractionMaximal R`. -/
theorem comap_retractionMaximal_of_isMaximalContracting {S : Type*} [CommRing S]
    [Ring.IsGelfandRing S] (f : R →+* S) [f.IsMaximalContracting] (q : PrimeSpectrum S) :
    MaximalSpectrum.comap f (retractionMaximal S q) =
      retractionMaximal R (PrimeSpectrum.comap f q) := by
  refine eq_uniqueMaximal_of_le (p := PrimeSpectrum.comap f q) ?_
  rw [MaximalSpectrum.comap_asIdeal, comap_asIdeal]
  exact Ideal.comap_mono q.asIdeal_le_uniqueMaximal

end Retraction

end PrimeSpectrum

/-! ### 3. Domain-Authentic Positive and Separation Witnesses -/

section Witnesses

/-- Positive witness on `ℝ`: the retraction `PrimeSpectrum.retractionMaximal ℝ` sends every prime
ideal of `ℝ` to `(⊥ : Ideal ℝ)`. -/
theorem PrimeSpectrum.retractionMaximal_real_asIdeal (p : PrimeSpectrum ℝ) :
    (PrimeSpectrum.retractionMaximal ℝ p).asIdeal = ⊥ :=
  (Ideal.eq_bot_or_top _).resolve_right (PrimeSpectrum.retractionMaximal ℝ p).isMaximal.ne_top

namespace BooleanRing

/-- First coordinate projection `AsBoolRing (Bool × Bool) →+* AsBoolRing Bool`. -/
def boolProdFstRingHom : AsBoolRing (Bool × Bool) →+* AsBoolRing Bool :=
  ({ toFun := fun x ↦ x.1
     map_sup' := fun _ _ ↦ rfl
     map_inf' := fun _ _ ↦ rfl
     map_top' := rfl
     map_bot' := rfl } : BoundedLatticeHom (Bool × Bool) Bool).asBoolRing

/-- Second coordinate projection `AsBoolRing (Bool × Bool) →+* AsBoolRing Bool`. -/
def boolProdSndRingHom : AsBoolRing (Bool × Bool) →+* AsBoolRing Bool :=
  ({ toFun := fun x ↦ x.2
     map_sup' := fun _ _ ↦ rfl
     map_inf' := fun _ _ ↦ rfl
     map_top' := rfl
     map_bot' := rfl } : BoundedLatticeHom (Bool × Bool) Bool).asBoolRing

private lemma ker_boolProd_isPrime {π : AsBoolRing (Bool × Bool) →+* AsBoolRing Bool}
    (h1 : π 1 = 1) (hmul : ∀ a b, ofBoolRing (π (a * b)) = (ofBoolRing (π a) && ofBoolRing (π b)))
    : (RingHom.ker π).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have hmem : (1 : AsBoolRing (Bool × Bool)) ∈ RingHom.ker π := htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker, h1] at hmem
    exact Bool.false_ne_true (congrArg ofBoolRing hmem).symm
  · rw [RingHom.mem_ker] at hab ⊢
    cases ha : ofBoolRing (π a)
    · exact Or.inl (toBoolRing_inj.mp ha)
    · cases hb : ofBoolRing (π b)
      · exact Or.inr (toBoolRing_inj.mp hb)
      · have htrue : ofBoolRing (π (a * b)) = true := by rw [hmul, ha, hb]; rfl
        have hfalse : ofBoolRing (π (a * b)) = false := congrArg ofBoolRing hab
        exact False.elim (Bool.false_ne_true (hfalse.symm.trans htrue))

/-- The kernel of `boolProdFstRingHom` is prime in `AsBoolRing (Bool × Bool)`. -/
theorem ker_boolProdFstRingHom_isPrime : (RingHom.ker boolProdFstRingHom).IsPrime :=
  ker_boolProd_isPrime rfl fun _ _ ↦ rfl

/-- The kernel of `boolProdSndRingHom` is prime in `AsBoolRing (Bool × Bool)`. -/
theorem ker_boolProdSndRingHom_isPrime : (RingHom.ker boolProdSndRingHom).IsPrime :=
  ker_boolProd_isPrime rfl fun _ _ ↦ rfl

/-- Positive witness on `AsBoolRing (Bool × Bool)`: the kernels of the two coordinate projections
are distinct prime ideals whose images under `PrimeSpectrum.retractionMaximal` are distinct maximal
ideals (separating the fibers of the retraction). -/
theorem retractionMaximal_boolProd_ne :
    let _ : Ring.IsGelfandRing (AsBoolRing (Bool × Bool)) :=
      Ring.IsGelfandRing.of_krullDimLE_zero (AsBoolRing (Bool × Bool))
    let p₁ : PrimeSpectrum (AsBoolRing (Bool × Bool)) :=
      ⟨RingHom.ker boolProdFstRingHom, ker_boolProdFstRingHom_isPrime⟩
    let p₂ : PrimeSpectrum (AsBoolRing (Bool × Bool)) :=
      ⟨RingHom.ker boolProdSndRingHom, ker_boolProdSndRingHom_isPrime⟩
    p₁ ≠ p₂ ∧
      PrimeSpectrum.retractionMaximal (AsBoolRing (Bool × Bool)) p₁ ≠
        PrimeSpectrum.retractionMaximal (AsBoolRing (Bool × Bool)) p₂ := by
  let _ : Ring.IsGelfandRing (AsBoolRing (Bool × Bool)) :=
    Ring.IsGelfandRing.of_krullDimLE_zero (AsBoolRing (Bool × Bool))
  have h1 : RingHom.ker boolProdFstRingHom ≠ RingHom.ker boolProdSndRingHom := by
    intro h
    have hmem : toBoolRing (false, true) ∈ RingHom.ker boolProdFstRingHom := by
      rw [RingHom.mem_ker]
      rfl
    rw [h, RingHom.mem_ker] at hmem
    exact Bool.false_ne_true (congrArg ofBoolRing hmem).symm
  have h1max : (RingHom.ker boolProdFstRingHom).IsMaximal :=
    ker_boolProdFstRingHom_isPrime.isMaximal'
  have h2max : (RingHom.ker boolProdSndRingHom).IsMaximal :=
    ker_boolProdSndRingHom_isPrime.isMaximal'
  refine ⟨fun h ↦ h1 (congrArg PrimeSpectrum.asIdeal h), fun h ↦ h1 ?_⟩
  have hm1 : (⟨RingHom.ker boolProdFstRingHom, h1max⟩ :
      MaximalSpectrum (AsBoolRing (Bool × Bool))).toPrimeSpectrum =
      ⟨RingHom.ker boolProdFstRingHom, h1max.isPrime⟩ := rfl
  have hm2 : (⟨RingHom.ker boolProdSndRingHom, h2max⟩ :
      MaximalSpectrum (AsBoolRing (Bool × Bool))).toPrimeSpectrum =
      ⟨RingHom.ker boolProdSndRingHom, h2max.isPrime⟩ := rfl
  have hret := h
  rw [← hm1, ← hm2, PrimeSpectrum.retractionMaximal_toPrimeSpectrum,
    PrimeSpectrum.retractionMaximal_toPrimeSpectrum] at hret
  exact congrArg MaximalSpectrum.asIdeal hret

end BooleanRing

namespace Int

/-- The principal ideal `(2)` is maximal in `ℤ`. -/
scoped instance instIsMaximalSpanTwoGelfand : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible

/-- In the 1-dimensional local domain `Localization.AtPrime (Ideal.span {(2 : ℤ)})`, the zero
ideal `⊥` is prime and strictly contained in `IsLocalRing.maximalIdeal _`, hence not maximal. -/
theorem not_isMaximal_bot_localization_span_two_gelfand :
    ¬ (⊥ : Ideal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))).IsMaximal := by
  let S := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  intro hmax
  have hbot : IsLocalRing.maximalIdeal S = ⊥ := (IsLocalRing.eq_maximalIdeal hmax).symm
  have h2mem : algebraMap ℤ S 2 ∈ IsLocalRing.maximalIdeal S :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S (Ideal.span {(2 : ℤ)}) 2).mpr
      (Ideal.mem_span_singleton_self 2)
  rw [hbot, Ideal.mem_bot] at h2mem
  have h20 : (2 : ℤ) = 0 :=
    (injective_iff_map_eq_zero' (algebraMap ℤ S)).mp
      (FaithfulSMul.algebraMap_injective ℤ S) 2 |>.mp h2mem
  omega

/-- Positive 1-dimensional non-semisimple Gelfand local-domain witness: in
`S := Localization.AtPrime (Ideal.span {(2 : ℤ)})`, the distinct primes `⊥` and
`IsLocalRing.closedPoint S` both retract under `PrimeSpectrum.retractionMaximal S` to the unique
closed point `⟨IsLocalRing.maximalIdeal S, ...⟩`, witnessing strict non-injectivity of
`retractionMaximal S`. -/
theorem retractionMaximal_localization_span_two_bot_eq_closedPoint :
    let S := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    let _ : Ring.IsGelfandRing S := Ring.IsGelfandRing.of_isLocalRing S
    let m : MaximalSpectrum S :=
      ⟨IsLocalRing.maximalIdeal S, IsLocalRing.maximalIdeal.isMaximal S⟩
    (⊥ : PrimeSpectrum S) ≠ IsLocalRing.closedPoint S ∧
      PrimeSpectrum.retractionMaximal S ⊥ = m ∧
      PrimeSpectrum.retractionMaximal S (IsLocalRing.closedPoint S) = m := by
  let S := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  let _ : Ring.IsGelfandRing S := Ring.IsGelfandRing.of_isLocalRing S
  let m : MaximalSpectrum S :=
    ⟨IsLocalRing.maximalIdeal S, IsLocalRing.maximalIdeal.isMaximal S⟩
  refine ⟨fun h ↦ not_isMaximal_bot_localization_span_two_gelfand ?_, ?_, ?_⟩
  · have hbot : (⊥ : Ideal S) = IsLocalRing.maximalIdeal S := congrArg PrimeSpectrum.asIdeal h
    exact hbot ▸ IsLocalRing.maximalIdeal.isMaximal S
  · exact (PrimeSpectrum.eq_uniqueMaximal_of_le (p := (⊥ : PrimeSpectrum S))
      (m := m) bot_le).symm
  · exact (PrimeSpectrum.eq_uniqueMaximal_of_le (p := IsLocalRing.closedPoint S)
      (m := m) le_rfl).symm

/-- Negative separation witness on `ℤ`: no map `r : PrimeSpectrum ℤ → MaximalSpectrum ℤ`
uniquely selecting the maximal over-ideal of every prime (`∀ p m, p.asIdeal ≤ m.asIdeal → r p = m`)
exists, because `(2)` and `(3)` are distinct maximal ideals containing `⊥`. -/
theorem not_exists_uniqueMaximal_int :
    ¬ ∃ r : PrimeSpectrum ℤ → MaximalSpectrum ℤ,
      ∀ (p : PrimeSpectrum ℤ) (m : MaximalSpectrum ℤ), p.asIdeal ≤ m.asIdeal → r p = m := by
  rintro ⟨r, hr⟩
  have h2 : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (by decide : Irreducible (2 : ℤ))
  have h3 : (Ideal.span {(3 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (by decide : Irreducible (3 : ℤ))
  have heq : (⟨Ideal.span {(2 : ℤ)}, h2⟩ : MaximalSpectrum ℤ) = ⟨Ideal.span {(3 : ℤ)}, h3⟩ :=
    (hr ⊥ ⟨Ideal.span {(2 : ℤ)}, h2⟩ bot_le).symm.trans
      (hr ⊥ ⟨Ideal.span {(3 : ℤ)}, h3⟩ bot_le)
  have hid : Ideal.span {(2 : ℤ)} = Ideal.span {(3 : ℤ)} := congrArg MaximalSpectrum.asIdeal heq
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
    (hid ▸ Ideal.subset_span (Set.mem_singleton (2 : ℤ)) : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)})
  omega

end Int

end Witnesses

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.Data.Nat.Prime.Basic

import PaperLib.FieldTheory.IsAlgClosed.AxGrothendieck
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.Logic.Function.Iterate
import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.FreeCommRing
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Nullstellensatz

/-!
# Model-Theoretic Lefschetz Transfer, Finite-Field Periodicity, and Ax–Grothendieck Bijection

This module unifies first-order model-theoretic Lefschetz transfer for algebraically closed
fields, Steinitz–Ax ultraproduct transfer, finite-field pigeonhole periodicity in positive
characteristic, the Ax–Grothendieck theorem for affine spaces and closed affine varieties, and
sharp separating witnesses under standard Lean axioms.

1. **Model-theoretic Lefschetz transfer and polynomial-system bridge**:
   `PaperLib.ModelTheory.RobinsonBethEMAxGroth.acfLefschetz_charZeroFinitePrime_transfer`
   establishes the
   seven-way equivalence for any `FirstOrder.Language.ring.Sentence` across `Theory.ACF 0`,
   realization in `ℂ`, universal realization over characteristic-zero algebraically closed fields,
   cofinite-prime and infinite-prime `Theory.ACF p` entailment, and realization in
   `AlgebraicClosure (ZMod p)`, with extracted pairwise equivalences plus existential and
   universal transfer corollaries (`acfLefschetz_exists_transfer`,
   `acfLefschetz_forall_prime_transfer`). `polySystemExistSentence` and
   `realize_polySystemExistSentence` encode finite integer polynomial systems `(P = 0, Q ≠ 0)` as
   ring sentences, bridging syntactic `Theory.ACF` Lefschetz transfer with ultraproduct transfer
   (`steinitzAx_ultraproduct_sentence_iff`, `steinitzAx_ultraproduct_field_iso_complex`),
   `polySystem_acfLefschetz_ultraproduct_tfae`, Rabinowitsch Nullstellensatz consistency, and
   nonemptiness of locally closed affine varieties (`locallyClosedVariety_nonempty_lefschetz_tfae`).
2. **Finite-field pigeonhole and positive-characteristic periodicity**:
   `finiteField_injOn_bijOn_and_periodic` shows every injective polynomial self-map of an
   invariant subset `V` over a finite field is bijective onto `V` with a uniform positive period
   `k > 0`. `algClosureZMod_injOn_eventually_periodic` lifts this to `AlgebraicClosure (ZMod p)`
   via a finite subfield `E`, yielding `algClosureZMod_injOn_bijOn` and
   `algClosureZMod_injOn_periodic`.
3. **Ax–Grothendieck bijection theorem and sharpness contrasts**:
   `axGrothendieck_zeroLocus_bijOn`, `axGrothendieck_injectivePolyMap_surjective`,
   `axGrothendieck_injectivePolyMap_bijective`, `axGrothendieck_fin_bijective`,
   `complex_axGrothendieck_bijective`, and the `AlgHom` endomorphism formulation
   (`axGrothendieck_algHom_pointMap_bijective`,
   `axGrothendieck_algEnd_injective_of_pointMap_injective`,
   `axGrothendieck_algEnd_zeroLocus_bijOn`) establish injectivity-implies-bijectivity for affine
   spaces and closed affine varieties over every algebraically closed field, separated by four
   sharpness witnesses.
-/

public section

namespace PaperLib.ModelTheory.RobinsonBethEMAxGroth

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field Filter
open scoped Cardinal Polynomial

/-! ### Part 1: Model-Theoretic Lefschetz Transfer and Polynomial-System Bridge -/

section ModelTheoreticLefschetz

private lemma isAlgClosed_of_ringEquiv {k k' : Type*} [Field k] [Field k']
    (e : k ≃+* k') [IsAlgClosed k] : IsAlgClosed k' := by
  refine IsAlgClosed.of_exists_root _ fun p hpm hp ↦ ?_
  have hpe : (p.map e.symm.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact ne_of_gt (Polynomial.degree_pos_of_irreducible hp)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map e.symm.toRingHom) hpe
  refine ⟨e x, ?_⟩
  rw [Polynomial.IsRoot.def] at hx
  apply e.symm.injective
  rw [map_zero, ← hx]
  clear hpm hx hpe hp
  induction p using Polynomial.induction_on <;> simp_all

private lemma image_primes_not_models_subset_Iio (σ : Language.ring.Sentence) (N : ℕ)
    (hN : ∀ (p : ℕ) [Fact p.Prime], N ≤ p → Theory.ACF p ⊨ᵇ σ) :
    { p : Nat.Primes | ¬ Theory.ACF p ⊨ᵇ σ } ⊆ Subtype.val ⁻¹' Set.Iio N := by
  intro p hp
  by_contra hlt
  exact hp (hN (p : ℕ) (Nat.le_of_not_lt (Set.mem_preimage.not.mp hlt)))

universe u in
/-- **Seven-way Lefschetz transfer principle**: for any sentence `σ` in the language of rings,
`Theory.ACF 0 ⊨ᵇ σ`, realization in `ℂ`, universal realization across all characteristic-zero
algebraically closed fields, eventual prime entailment in `Theory.ACF p`, cofinite-prime
entailment in `Theory.ACF p`, infinite-prime entailment in `Theory.ACF p`, and eventual prime
realization in `AlgebraicClosure (ZMod p)` are equivalent. -/
theorem acfLefschetz_charZeroFinitePrime_transfer (σ : Language.ring.Sentence) :
    List.TFAE
      [Theory.ACF 0 ⊨ᵇ σ,
        @Language.Sentence.Realize _ ℂ (FirstOrder.Ring.compatibleRingOfRing ℂ).toStructure σ,
        ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
          [FirstOrder.Ring.CompatibleRing K], K ⊨ σ,
        ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → Theory.ACF p ⊨ᵇ σ,
        Set.Finite { p : Nat.Primes | ¬ Theory.ACF p ⊨ᵇ σ },
        Set.Infinite { p : Nat.Primes | Theory.ACF p ⊨ᵇ σ },
        ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
          @Language.Sentence.Realize _ (AlgebraicClosure (ZMod p))
            (FirstOrder.Ring.compatibleRingOfRing _).toStructure σ] := by
  tfae_have 1 ↔ 2 := by
    let _ := FirstOrder.Ring.compatibleRingOfRing ℂ
    exact (realize_sentence_iff_models_ACF (K := ℂ) (p := 0) σ).symm
  tfae_have 1 → 3 := fun h1 K _ _ _ _ ↦
    (realize_sentence_iff_models_ACF (K := K) (p := 0) σ).mpr h1
  tfae_have 3 → 2 := fun h3 ↦ by
    let _ := FirstOrder.Ring.compatibleRingOfRing (ULift.{u} ℂ)
    let _ : CharZero (ULift.{u} ℂ) := RingHom.charZero (ULift.ringEquiv.{0, u}).toRingHom
    let _ : IsAlgClosed (ULift.{u} ℂ) :=
      isAlgClosed_of_ringEquiv (ULift.ringEquiv.{0, u} (R := ℂ)).symm
    let _ := FirstOrder.Ring.compatibleRingOfRing ℂ
    exact (realize_sentence_iff_of_charZero (K := ULift.{u} ℂ) (L := ℂ) σ).mp (h3 (ULift.{u} ℂ))
  tfae_have 1 ↔ 5 := ACF_zero_realize_iff_finite_ACF_prime_not_realize
  tfae_have 1 ↔ 6 := ACF_zero_realize_iff_infinite_ACF_prime_realize
  tfae_have 4 → 5 := fun ⟨N, hN⟩ ↦
    ((Set.finite_lt_nat N).preimage Subtype.val_injective.injOn).subset
      (image_primes_not_models_subset_Iio σ N hN)
  tfae_have 5 → 4 := fun hfin ↦ by
    classical
    refine ⟨hfin.toFinset.sup (fun p : Nat.Primes ↦ (p : ℕ)) + 1, fun p hp hle ↦ ?_⟩
    by_contra hnot
    have hle' : p ≤ hfin.toFinset.sup (fun q : Nat.Primes ↦ (q : ℕ)) :=
      Finset.le_sup (f := fun q : Nat.Primes ↦ (q : ℕ))
        (hfin.mem_toFinset.mpr hnot : (⟨p, hp.out⟩ : Nat.Primes) ∈ hfin.toFinset)
    omega
  tfae_have 4 ↔ 7 :=
    exists_congr fun _ ↦ forall₂_congr fun p _ ↦ imp_congr_right fun _ ↦
      (realize_sentence_algebraicClosure_zmod_iff p σ).symm
  tfae_finish

/-- `Theory.ACF 0` models `σ` if and only if `ℂ` realizes `σ`. -/
theorem acfLefschetz_acfZero_iff_complex (σ : Language.ring.Sentence) :
    Theory.ACF 0 ⊨ᵇ σ ↔
      @Language.Sentence.Realize _ ℂ (FirstOrder.Ring.compatibleRingOfRing ℂ).toStructure σ :=
  (acfLefschetz_charZeroFinitePrime_transfer.{0} σ).out 1 2

universe u in
/-- `ℂ` realizes `σ` if and only if every characteristic-zero algebraically closed field
(in universe `u`) realizes `σ`. -/
theorem acfLefschetz_complex_iff_forall_charZero (σ : Language.ring.Sentence) :
    @Language.Sentence.Realize _ ℂ (FirstOrder.Ring.compatibleRingOfRing ℂ).toStructure σ ↔
      ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
        [FirstOrder.Ring.CompatibleRing K], K ⊨ σ :=
  (acfLefschetz_charZeroFinitePrime_transfer.{u} σ).out 2 3

/-- `ℂ` realizes `σ` iff `Theory.ACF p` models `σ` for all sufficiently large primes `p`. -/
theorem acfLefschetz_complex_iff_eventually_acfPrime (σ : Language.ring.Sentence) :
    @Language.Sentence.Realize _ ℂ (FirstOrder.Ring.compatibleRingOfRing ℂ).toStructure σ ↔
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → Theory.ACF p ⊨ᵇ σ :=
  (acfLefschetz_charZeroFinitePrime_transfer.{0} σ).out 2 4

/-- `ℂ` realizes `σ` iff `AlgebraicClosure (ZMod p)` realizes `σ` for sufficiently large `p`. -/
theorem acfLefschetz_complex_iff_eventually_algClosureZMod (σ : Language.ring.Sentence) :
    @Language.Sentence.Realize _ ℂ (FirstOrder.Ring.compatibleRingOfRing ℂ).toStructure σ ↔
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
        @Language.Sentence.Realize _ (AlgebraicClosure (ZMod p))
          (FirstOrder.Ring.compatibleRingOfRing _).toStructure σ :=
  (acfLefschetz_charZeroFinitePrime_transfer.{0} σ).out 2 7

/-- `ℂ` realizes `σ` iff `Theory.ACF p` fails to model `σ` for only finitely many primes `p`. -/
theorem acfLefschetz_complex_iff_finite_not_acfPrime (σ : Language.ring.Sentence) :
    @Language.Sentence.Realize _ ℂ (FirstOrder.Ring.compatibleRingOfRing ℂ).toStructure σ ↔
      Set.Finite { p : Nat.Primes | ¬ Theory.ACF p ⊨ᵇ σ } :=
  (acfLefschetz_charZeroFinitePrime_transfer.{0} σ).out 2 5

/-- `ℂ` realizes `σ` iff `Theory.ACF p` models `σ` for infinitely many primes `p`. -/
theorem acfLefschetz_complex_iff_infinite_acfPrime (σ : Language.ring.Sentence) :
    @Language.Sentence.Realize _ ℂ (FirstOrder.Ring.compatibleRingOfRing ℂ).toStructure σ ↔
      Set.Infinite { p : Nat.Primes | Theory.ACF p ⊨ᵇ σ } :=
  (acfLefschetz_charZeroFinitePrime_transfer.{0} σ).out 2 6

/-- Eventual prime entailment of `σ` in `Theory.ACF p` equals infinite-prime entailment. -/
theorem acfLefschetz_eventually_prime_iff_infinite_prime (σ : Language.ring.Sentence) :
    (∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → Theory.ACF p ⊨ᵇ σ) ↔
      Set.Infinite { p : Nat.Primes | Theory.ACF p ⊨ᵇ σ } :=
  (acfLefschetz_charZeroFinitePrime_transfer.{0} σ).out 4 6

universe u in
/-- **Existential Lefschetz transfer**: a ring sentence `σ` holds in some algebraically closed
field of characteristic zero if and only if it holds in `AlgebraicClosure (ZMod p)` for
arbitrarily large primes `p`. -/
theorem acfLefschetz_exists_transfer (σ : Language.ring.Sentence) :
    (∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
        (_ : FirstOrder.Ring.CompatibleRing K), K ⊨ σ) ↔
      ∀ N : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime), N ≤ p ∧
        @Language.Sentence.Realize _ (AlgebraicClosure (ZMod p))
          (FirstOrder.Ring.compatibleRingOfRing _).toStructure σ := by
  constructor
  · rintro ⟨K, _, _, _, _, hK⟩ N
    have hinf : Set.Infinite { p : Nat.Primes | Theory.ACF p ⊨ᵇ σ } :=
      ((acfLefschetz_charZeroFinitePrime_transfer.{0} σ).out 1 6).mp
        ((realize_sentence_iff_models_ACF (K := K) (p := 0) σ).mp hK)
    have hnot_bdd : ¬ ∃ N₀ : ℕ, ∀ p ∈ { p : Nat.Primes | Theory.ACF p ⊨ᵇ σ }, (p : ℕ) < N₀ := by
      rintro ⟨N₀, hN₀⟩
      exact hinf (((Set.finite_lt_nat N₀).preimage Subtype.val_injective.injOn).subset
        fun p hp ↦ hN₀ p hp)
    push Not at hnot_bdd
    obtain ⟨p, hp_mem, hp_ge⟩ := hnot_bdd N
    exact ⟨(p : ℕ), ⟨p.2⟩, hp_ge,
      (realize_sentence_algebraicClosure_zmod_iff (p : ℕ) σ).mpr hp_mem⟩
  · intro harb
    have hinf : Set.Infinite { p : Nat.Primes | Theory.ACF p ⊨ᵇ σ } := by
      intro hfin
      obtain ⟨p, hp_fact, hle, hreal⟩ :=
        harb (hfin.toFinset.sup (fun p : Nat.Primes ↦ (p : ℕ)) + 1)
      have hle' : p ≤ hfin.toFinset.sup (fun q : Nat.Primes ↦ (q : ℕ)) :=
        Finset.le_sup (f := fun q : Nat.Primes ↦ (q : ℕ))
          (b := (⟨p, hp_fact.out⟩ : Nat.Primes))
          (hfin.mem_toFinset.mpr ((realize_sentence_algebraicClosure_zmod_iff p σ).mp hreal))
      omega
    have hall := (acfLefschetz_complex_iff_forall_charZero.{u} σ).mp
      ((acfLefschetz_complex_iff_infinite_acfPrime σ).mpr hinf)
    let _ := compatibleRingOfRing (ULift.{u} ℂ)
    let _ : CharZero (ULift.{u} ℂ) := RingHom.charZero (ULift.ringEquiv.{0, u}).toRingHom
    let _ : IsAlgClosed (ULift.{u} ℂ) :=
      isAlgClosed_of_ringEquiv (ULift.ringEquiv.{0, u} (R := ℂ)).symm
    exact ⟨ULift.{u} ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
      hall (ULift.{u} ℂ)⟩

universe u in
/-- A ring sentence `σ` holds in some characteristic-zero algebraically closed field if and only
if `Theory.ACF 0 ⊨ᵇ σ`. -/
theorem acfLefschetz_exists_charZero_iff_acfZero (σ : Language.ring.Sentence) :
    (∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
        (_ : FirstOrder.Ring.CompatibleRing K), K ⊨ σ) ↔
      Theory.ACF 0 ⊨ᵇ σ := by
  constructor
  · rintro ⟨K, _, _, _, _, hK⟩
    exact (realize_sentence_iff_models_ACF (K := K) (p := 0) σ).mp hK
  · intro h0
    have hall := ((acfLefschetz_charZeroFinitePrime_transfer.{u} σ).out 1 3).mp h0
    let _ := compatibleRingOfRing (ULift.{u} ℂ)
    let _ : CharZero (ULift.{u} ℂ) := RingHom.charZero (ULift.ringEquiv.{0, u}).toRingHom
    let _ : IsAlgClosed (ULift.{u} ℂ) :=
      isAlgClosed_of_ringEquiv (ULift.ringEquiv.{0, u} (R := ℂ)).symm
    exact ⟨ULift.{u} ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
      hall (ULift.{u} ℂ)⟩

universe u in
/-- **Universal Lefschetz transfer across all characteristics**: `AlgebraicClosure (ZMod p)`
realizes `σ` for every prime `p` if and only if every algebraically closed field `K` (of
arbitrary characteristic and arbitrary universe `u`) realizes `σ`. -/
theorem acfLefschetz_forall_prime_transfer (σ : Language.ring.Sentence) :
    (∀ (p : ℕ) [Fact p.Prime],
      @Language.Sentence.Realize _ (AlgebraicClosure (ZMod p))
        (FirstOrder.Ring.compatibleRingOfRing _).toStructure σ) ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [FirstOrder.Ring.CompatibleRing K], K ⊨ σ := by
  constructor
  · intro h K _ _ _
    exact realize_sentence_of_forall_prime (K := K) h
  · intro hall p hp
    let _ := compatibleRingOfRing (AlgebraicClosure (ZMod p))
    let _ := compatibleRingOfRing (ULift.{u} (AlgebraicClosure (ZMod p)))
    let e : ULift.{u} (AlgebraicClosure (ZMod p)) ≃+* AlgebraicClosure (ZMod p) :=
      ULift.ringEquiv.{0, u}
    let _ : CharP (ULift.{u} (AlgebraicClosure (ZMod p))) p := ⟨fun n ↦ by
      have h0 : ((n : ℕ) : ULift.{u} (AlgebraicClosure (ZMod p))) = 0 ↔
          ((n : ℕ) : AlgebraicClosure (ZMod p)) = 0 := by
        rw [← e.map_eq_zero_iff, map_natCast]
      exact h0.trans (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p n)⟩
    let _ : IsAlgClosed (ULift.{u} (AlgebraicClosure (ZMod p))) :=
      isAlgClosed_of_ringEquiv e.symm
    exact (realize_sentence_iff_of_charP p (K := ULift.{u} (AlgebraicClosure (ZMod p)))
      (L := AlgebraicClosure (ZMod p)) σ).mp (hall (ULift.{u} (AlgebraicClosure (ZMod p))))

end ModelTheoreticLefschetz

section PolySystemBridge

/-- Encodes a multivariate integer polynomial `p : MvPolynomial α ℤ` as a first-order term in
the language of rings over variables `α`. -/
@[expose]
noncomputable def intMvPolyTerm {α : Type*} (p : MvPolynomial α ℤ) :
    Language.ring.Term α :=
  FirstOrder.Ring.termOfFreeCommRing
    (MvPolynomial.eval₂ (Int.castRingHom (FreeCommRing α)) FreeCommRing.of p)

/-- Definitional expansion of `intMvPolyTerm`. -/
theorem intMvPolyTerm_def {α : Type*} (p : MvPolynomial α ℤ) :
    intMvPolyTerm p =
      FirstOrder.Ring.termOfFreeCommRing
        (MvPolynomial.eval₂ (Int.castRingHom (FreeCommRing α)) FreeCommRing.of p) :=
  rfl

/-- Realizing `intMvPolyTerm p` in any compatible commutative ring evaluates `p` via
`MvPolynomial.aeval`. -/
@[simp, grind =]
theorem realize_intMvPolyTerm {α R : Type*} [CommRing R] [FirstOrder.Ring.CompatibleRing R]
    (p : MvPolynomial α ℤ) (v : α → R) :
    (intMvPolyTerm p).realize v = MvPolynomial.aeval v p := by
  rw [intMvPolyTerm_def, FirstOrder.Ring.realize_termOfFreeCommRing, MvPolynomial.aeval_def]
  change FreeCommRing.lift v
      (MvPolynomial.eval₂ (Int.castRingHom (FreeCommRing α)) FreeCommRing.of p) =
    MvPolynomial.eval₂ (algebraMap ℤ R) v p
  rw [MvPolynomial.hom_eval₂]
  congr 1 <;> ext _ <;> simp

/-- Encodes the existence of a common solution `x : Fin n → K` satisfying `P j = 0` for all
`j : ι` and `Q k ≠ 0` for all `k : κ` as a first-order sentence in `Language.ring`. -/
@[expose]
noncomputable def polySystemExistSentence {n : ℕ} {ι κ : Type*} [Finite ι] [Finite κ]
    (P : ι → MvPolynomial (Fin n) ℤ) (Q : κ → MvPolynomial (Fin n) ℤ) :
    Language.ring.Sentence :=
  Formula.iExs (Fin n)
    ((Formula.iInf fun j : ι ↦ Term.equal ((intMvPolyTerm (P j)).relabel Sum.inr) 0) ⊓
      (Formula.iInf fun k : κ ↦ (Term.equal ((intMvPolyTerm (Q k)).relabel Sum.inr) 0).not))

/-- Definitional expansion of `polySystemExistSentence`. -/
theorem polySystemExistSentence_def {n : ℕ} {ι κ : Type*} [Finite ι] [Finite κ]
    (P : ι → MvPolynomial (Fin n) ℤ) (Q : κ → MvPolynomial (Fin n) ℤ) :
    polySystemExistSentence P Q =
      Formula.iExs (Fin n)
        ((Formula.iInf fun j : ι ↦ Term.equal ((intMvPolyTerm (P j)).relabel Sum.inr) 0) ⊓
          (Formula.iInf fun k : κ ↦
            (Term.equal ((intMvPolyTerm (Q k)).relabel Sum.inr) 0).not)) :=
  rfl

/-- Exact semantics of `polySystemExistSentence P Q` over any compatible commutative ring `K`. -/
theorem realize_polySystemExistSentence {K : Type*} [CommRing K]
    [FirstOrder.Ring.CompatibleRing K] {n : ℕ} {ι κ : Type*} [Finite ι] [Finite κ]
    (P : ι → MvPolynomial (Fin n) ℤ) (Q : κ → MvPolynomial (Fin n) ℤ) :
    K ⊨ polySystemExistSentence P Q ↔
      ∃ x : Fin n → K,
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0) := by
  rw [polySystemExistSentence_def, Sentence.Realize, Formula.realize_iExs]
  refine exists_congr fun x ↦ ?_
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_not, Formula.realize_equal,
    Term.realize_relabel, FirstOrder.Ring.realize_zero]
  have hcomp : Sum.elim (default : Empty → K) x ∘ Sum.inr = x := funext fun _ ↦ rfl
  simp only [hcomp, realize_intMvPolyTerm]

private lemma ultraproduct_algClosureZMod_models_acfZero (φ : Ultrafilter Nat.Primes)
    (hφ : (φ : Filter Nat.Primes) ≤ cofinite) :
    let K : Nat.Primes → Type := fun p ↦ AlgebraicClosure (ZMod p)
    let _ : ∀ p : Nat.Primes, Language.ring.Structure (K p) :=
      fun p ↦ (compatibleRingOfRing (K p)).toStructure
    (Theory.ACF 0).Model ((φ : Filter Nat.Primes).Product K) := by
  intro K _
  rw [Theory.model_iff]
  intro τ hτ
  rw [Ultraproduct.sentence_realize (M := K) (u := φ) τ]
  rw [Theory.ACF, Theory.fieldOfChar, Set.union_assoc, Set.mem_union] at hτ
  rcases hτ with hfield | hrest
  · refine Eventually.of_forall fun p ↦ ?_
    let _ := compatibleRingOfRing (K p)
    exact (FirstOrder.Field.modelField_of_modelACF p.1 (K p)).realize_of_mem τ hfield
  · simp only [Set.mem_union, ite_true, Set.mem_image, Set.mem_ofPred_eq] at hrest
    rcases hrest with ⟨q, hq, rfl⟩ | ⟨d, hd, rfl⟩
    · have hc : { p : Nat.Primes | (p : ℕ) ≠ q }ᶜ = { p : Nat.Primes | (p : ℕ) = q } := by
        ext p; simp
      have hev : ∀ᶠ p : Nat.Primes in (φ : Filter Nat.Primes), (p : ℕ) ≠ q :=
        hφ (mem_cofinite.mpr (hc ▸ Set.Subsingleton.finite fun p₁ h₁ p₂ h₂ ↦
          Subtype.ext (h₁.trans h₂.symm)))
      refine hev.mono fun p hp ↦ ?_
      let _ := compatibleRingOfRing (K p)
      change Sentence.Realize (K p) (eqZero q).not
      simp only [Sentence.Realize, Formula.realize_not, realize_eqZero]
      exact fun hq0 ↦ hp ((Nat.prime_dvd_prime_iff_eq p.2 hq).mp
        ((CharP.cast_eq_zero_iff (K p) (p : ℕ) q).mp hq0))
    · refine Eventually.of_forall fun p ↦ ?_
      let _ := compatibleRingOfRing (K p)
      exact (inferInstance : (Theory.ACF (p : ℕ)).Model (K p)).realize_of_mem _
        (Set.mem_union_right _ ⟨d, hd, rfl⟩)

/-- **Steinitz–Ax semantic ultraproduct transfer for arbitrary ring sentences**: along any
nonprincipal ultrafilter `φ` on `Nat.Primes`, a sentence `σ` holds in `ℂ` if and only if it
holds in `AlgebraicClosure (ZMod p)` for `φ`-almost all primes `p`. -/
theorem steinitzAx_ultraproduct_sentence_iff (φ : Ultrafilter Nat.Primes)
    (hφ : (φ : Filter Nat.Primes) ≤ cofinite) (σ : Language.ring.Sentence) :
    @Language.Sentence.Realize _ ℂ (FirstOrder.Ring.compatibleRingOfRing ℂ).toStructure σ ↔
      ∀ᶠ p : Nat.Primes in (φ : Filter Nat.Primes),
        @Language.Sentence.Realize _ (AlgebraicClosure (ZMod p))
          (FirstOrder.Ring.compatibleRingOfRing _).toStructure σ := by
  let K : Nat.Primes → Type := fun p ↦ AlgebraicClosure (ZMod p)
  let _ : ∀ p : Nat.Primes, Language.ring.Structure (K p) :=
    fun p ↦ (compatibleRingOfRing (K p)).toStructure
  have _ : (Theory.ACF 0).Model ((φ : Filter Nat.Primes).Product K) :=
    ultraproduct_algClosureZMod_models_acfZero φ hφ
  have hU :=
    (ACF_isComplete (Or.inr rfl)).realize_sentence_iff σ ((φ : Filter Nat.Primes).Product K)
  have hL := Ultraproduct.sentence_realize (M := K) (u := φ) σ
  exact (acfLefschetz_acfZero_iff_complex σ).symm.trans (hU.symm.trans hL)

/-- **Steinitz–Ax ultraproduct isomorphism witness**: for any nonprincipal ultrafilter `φ` on
`Nat.Primes`, the ultraproduct of `AlgebraicClosure (ZMod p)` along `φ` realizes an
algebraically closed field of characteristic zero isomorphic to `ℂ` and satisfies Łoś transfer
for every first-order ring sentence. -/
theorem steinitzAx_ultraproduct_field_iso_complex (φ : Ultrafilter Nat.Primes)
    (hφ : (φ : Filter Nat.Primes) ≤ cofinite) :
    let K : Nat.Primes → Type := fun p ↦ AlgebraicClosure (ZMod p)
    let _ : ∀ p : Nat.Primes, Language.ring.Structure (K p) :=
      fun p ↦ (compatibleRingOfRing (K p)).toStructure
    let U := (φ : Filter Nat.Primes).Product K
    ∃ (hF : Field U),
      let _ := hF
      CharZero U ∧ IsAlgClosed U ∧
      (∃ hC : CompatibleRing U, hC.toStructure = (inferInstance : Language.ring.Structure U)) ∧
      Nonempty (U ≃+* ℂ) ∧ ∀ σ : Language.ring.Sentence,
        U ⊨ σ ↔ ∀ᶠ p : Nat.Primes in (φ : Filter Nat.Primes),
          @Language.Sentence.Realize _ (AlgebraicClosure (ZMod p))
            (FirstOrder.Ring.compatibleRingOfRing _).toStructure σ := by
  let K : Nat.Primes → Type := fun p ↦ AlgebraicClosure (ZMod p)
  let _ : ∀ p : Nat.Primes, Language.ring.Structure (K p) :=
    fun p ↦ (compatibleRingOfRing (K p)).toStructure
  have _ : (Theory.ACF 0).Model ((φ : Filter Nat.Primes).Product K) :=
    ultraproduct_algClosureZMod_models_acfZero φ hφ
  let U := (φ : Filter Nat.Primes).Product K
  let hF : Field U := fieldOfModelACF 0 U
  have _ : Theory.field.Model U := modelField_of_modelACF 0 U
  let hC := compatibleRingOfModelField U
  have hAlg : IsAlgClosed U := isAlgClosed_of_model_ACF 0 U
  have _ : CharP U 0 := charP_of_model_fieldOfChar 0 U
  have hChar : CharZero U := CharP.charP_to_charZero U
  have hU_le : #U ≤ 𝔠 := by
    have hK : ∀ p : Nat.Primes, #(K p) ≤ 𝔠 := fun p ↦ by
      have _ : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
      exact (Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) _).trans
        (max_le ((Cardinal.lt_aleph0_of_finite (ZMod p)).le.trans Cardinal.aleph0_le_continuum)
          Cardinal.aleph0_le_continuum)
    have hpi : #((p : Nat.Primes) → K p) ≤ 𝔠 := by
      rw [Cardinal.mk_pi]
      refine (Cardinal.prod_le_prod _ _ hK).trans ?_
      rw [Cardinal.prod_const, Cardinal.lift_continuum]
      have hp_le : Cardinal.lift #Nat.Primes ≤ ℵ₀ := by
        rw [Cardinal.lift_le_aleph0]; exact Cardinal.mk_le_aleph0
      exact (Cardinal.power_le_power_left Cardinal.continuum_ne_zero hp_le).trans_eq
        Cardinal.continuum_power_aleph0
    exact (Cardinal.mk_le_of_surjective Quot.mk_surjective).trans hpi
  have hU_ge : 𝔠 ≤ #U := by
    classical
    have hι : ∀ p : Nat.Primes, Nonempty ((Fin (p : ℕ) → Bool) ↪ K p) := fun p ↦
      Cardinal.lift_mk_le'.mp <| by
        have h1 : #(Fin (p : ℕ) → Bool) = (2 ^ (p : ℕ) : ℕ) := by
          simp [Cardinal.mk_fintype, Fintype.card_bool]
        rw [h1, Cardinal.lift_natCast, Cardinal.lift_id']
        exact (Cardinal.natCast_lt_aleph0.le).trans (Cardinal.aleph0_le_mk (K p))
    let ι : ∀ p : Nat.Primes, (Fin (p : ℕ) → Bool) ↪ K p := fun p ↦ (hι p).some
    let Φ : (ℕ → Bool) → U := fun b ↦
      ((fun p : Nat.Primes ↦ ι p (fun k : Fin (p : ℕ) ↦ b k) : (p : Nat.Primes) → K p) : U)
    have hΦ_inj : Function.Injective Φ := fun b₁ b₂ hb ↦ funext fun n ↦ by
      have hc : { p : Nat.Primes | n + 1 ≤ (p : ℕ) }ᶜ = { p : Nat.Primes | (p : ℕ) < n + 1 } := by
        ext p; simp
      have hev_ge : ∀ᶠ p : Nat.Primes in (φ : Filter Nat.Primes), n + 1 ≤ (p : ℕ) :=
        hφ (mem_cofinite.mpr (hc ▸ (Set.finite_lt_nat (n + 1)).preimage
          Subtype.val_injective.injOn))
      obtain ⟨p, hp_ge, hp_eq⟩ := (hev_ge.and (Quotient.eq''.mp hb)).exists
      exact congrFun ((ι p).injective hp_eq) ⟨n, hp_ge⟩
    simpa [Cardinal.two_power_aleph0, Cardinal.lift_continuum] using
      Cardinal.lift_mk_le_lift_mk_of_injective hΦ_inj
  have hcard : #U = 𝔠 := le_antisymm hU_le hU_ge
  exact ⟨hF, hChar, hAlg, ⟨hC, rfl⟩,
    IsAlgClosed.ringEquiv_of_equiv_of_charZero (hcard.symm ▸ Cardinal.aleph0_lt_continuum)
      (Cardinal.lift_mk_eq'.mp (by rw [hcard, Cardinal.mk_complex])),
    fun σ ↦ Ultraproduct.sentence_realize (M := K) (u := φ) σ⟩

private lemma aeval_map_int_eq_aeval {K : Type*} [Field K] {σ : Type*}
    (p : MvPolynomial σ ℤ) (x : σ → K) :
    MvPolynomial.aeval x (p.map (algebraMap ℤ K)) = MvPolynomial.aeval x p := by
  rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]

/-- **Rabinowitsch Nullstellensatz consistency criterion**: over any algebraically closed field
`K`, `polySystemExistSentence P Q` holds in `K` if and only if the Rabinowitsch ideal
generated by `P` and `Y_k Q_k - 1` is proper (`≠ ⊤`). -/
theorem realize_polySystemExistSentence_iff_ideal_ne_top {K : Type*} [Field K] [IsAlgClosed K]
    [FirstOrder.Ring.CompatibleRing K] {n : ℕ} {ι κ : Type*} [Finite ι] [Finite κ]
    (P : ι → MvPolynomial (Fin n) ℤ) (Q : κ → MvPolynomial (Fin n) ℤ) :
    K ⊨ polySystemExistSentence P Q ↔
      Ideal.span
          ((Set.range fun j : ι ↦ MvPolynomial.rename Sum.inl ((P j).map (algebraMap ℤ K))) ∪
            (Set.range fun k : κ ↦
              MvPolynomial.X (Sum.inr k) *
                MvPolynomial.rename Sum.inl ((Q k).map (algebraMap ℤ K)) - 1)) ≠ ⊤ := by
  rw [realize_polySystemExistSentence]
  set S : Set (MvPolynomial (Fin n ⊕ κ) K) :=
    (Set.range fun j : ι ↦ MvPolynomial.rename Sum.inl ((P j).map (algebraMap ℤ K))) ∪
      (Set.range fun k : κ ↦
        MvPolynomial.X (Sum.inr k) *
          MvPolynomial.rename Sum.inl ((Q k).map (algebraMap ℤ K)) - 1)
  have hloc : (∃ x : Fin n → K,
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0)) ↔
      (MvPolynomial.zeroLocus K (Ideal.span S)).Nonempty := by
    refine ⟨fun ⟨x, hxP, hxQ⟩ ↦ ⟨Sum.elim x fun k ↦ (MvPolynomial.aeval x (Q k))⁻¹, ?_⟩,
      fun ⟨z, hz⟩ ↦ ⟨z ∘ Sum.inl, fun j ↦ ?_, fun k h0 ↦ ?_⟩⟩
    · rw [MvPolynomial.zeroLocus_span]
      rintro _ (⟨j, rfl⟩ | ⟨k, rfl⟩)
      · rw [MvPolynomial.aeval_rename, Sum.elim_comp_inl, aeval_map_int_eq_aeval, hxP j]
      · rw [map_sub, map_one, map_mul, MvPolynomial.aeval_X, Sum.elim_inr,
          MvPolynomial.aeval_rename, Sum.elim_comp_inl, aeval_map_int_eq_aeval,
          inv_mul_cancel₀ (hxQ k), sub_self]
    · rw [MvPolynomial.zeroLocus_span] at hz
      have hzj := hz _ (Or.inl ⟨j, rfl⟩)
      rwa [MvPolynomial.aeval_rename, aeval_map_int_eq_aeval] at hzj
    · rw [MvPolynomial.zeroLocus_span] at hz
      have hzk := hz _ (Or.inr ⟨k, rfl⟩)
      rw [map_sub, map_one, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
        aeval_map_int_eq_aeval, h0, mul_zero, zero_sub, neg_eq_zero] at hzk
      exact one_ne_zero hzk
  exact hloc.trans (Set.nonempty_iff_ne_empty.trans
    (not_congr (MvPolynomial.zeroLocus_eq_empty_iff (k := K) (K := K) (I := Ideal.span S))))

/-- Syntactic `Theory.ACF 0` entailment of `polySystemExistSentence P Q` is equivalent to
solvability of `(P = 0, Q ≠ 0)` over `ℂ`. -/
theorem acfZero_models_polySystem_iff_complex {n : ℕ} {ι κ : Type*} [Finite ι] [Finite κ]
    (P : ι → MvPolynomial (Fin n) ℤ) (Q : κ → MvPolynomial (Fin n) ℤ) :
    Theory.ACF 0 ⊨ᵇ polySystemExistSentence P Q ↔
      ∃ x : Fin n → ℂ,
        (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0) := by
  let _ := compatibleRingOfRing ℂ
  rw [acfLefschetz_acfZero_iff_complex]
  exact realize_polySystemExistSentence P Q

universe u in
/-- **Syntactic–Ultraproduct Lefschetz bridge for polynomial systems**: unifies syntactic
`Theory.ACF` entailment of `polySystemExistSentence P Q`, semantic solvability over `ℂ` and
characteristic-zero algebraically closed fields, cofinite-prime and infinite-prime solvability
over `AlgebraicClosure (ZMod p)`, and Steinitz–Ax ultrafilter transfer. -/
theorem polySystem_acfLefschetz_ultraproduct_tfae {n : ℕ} {ι κ : Type*} [Finite ι] [Finite κ]
    (P : ι → MvPolynomial (Fin n) ℤ) (Q : κ → MvPolynomial (Fin n) ℤ) :
    List.TFAE
      [Theory.ACF 0 ⊨ᵇ polySystemExistSentence P Q,
        ∃ x : Fin n → ℂ,
          (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0),
        ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K], ∃ x : Fin n → K,
          (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0),
        ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K), ∃ x : Fin n → K,
          (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0),
        ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → Theory.ACF p ⊨ᵇ polySystemExistSentence P Q,
        ∀ᶠ p : Nat.Primes in cofinite, ∃ x : Fin n → AlgebraicClosure (ZMod p),
          (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0),
        ∃ᶠ p : Nat.Primes in cofinite, ∃ x : Fin n → AlgebraicClosure (ZMod p),
          (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0),
        ∀ φ : Ultrafilter Nat.Primes, (φ : Filter Nat.Primes) ≤ cofinite →
          ∀ᶠ p : Nat.Primes in (φ : Filter Nat.Primes), ∃ x : Fin n → AlgebraicClosure (ZMod p),
            (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0)] := by
  have hsyn := acfLefschetz_charZeroFinitePrime_transfer.{u} (polySystemExistSentence P Q)
  tfae_have 1 ↔ 2 := acfZero_models_polySystem_iff_complex P Q
  tfae_have 1 → 3 := fun h1 K _ _ _ ↦ by
    let _ := compatibleRingOfRing K
    have h13 : Theory.ACF 0 ⊨ᵇ polySystemExistSentence P Q →
        ∀ (L : Type u) [Field L] [CharZero L] [IsAlgClosed L] [CompatibleRing L],
          L ⊨ polySystemExistSentence P Q := (hsyn.out 1 3).mp
    exact (realize_polySystemExistSentence (K := K) P Q).mp (h13 h1 K)
  tfae_have 3 → 4 := fun hall ↦ by
    let _ : CharZero (ULift.{u} ℂ) := RingHom.charZero (ULift.ringEquiv.{0, u}).toRingHom
    let _ : IsAlgClosed (ULift.{u} ℂ) :=
      isAlgClosed_of_ringEquiv (ULift.ringEquiv.{0, u} (R := ℂ)).symm
    exact ⟨ULift.{u} ℂ, inferInstance, inferInstance, inferInstance, hall (ULift.{u} ℂ)⟩
  tfae_have 4 → 1 := by
    rintro ⟨K, _, _, _, hK⟩
    let _ := compatibleRingOfRing K
    exact (acfLefschetz_exists_charZero_iff_acfZero.{u} (polySystemExistSentence P Q)).mp
      ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
        (realize_polySystemExistSentence (K := K) P Q).mpr hK⟩
  tfae_have 1 ↔ 5 := hsyn.out 1 4
  tfae_have 1 → 6 := fun h1 ↦ by
    rw [Filter.eventually_cofinite]
    have hfin : Set.Finite { p : Nat.Primes | ¬ Theory.ACF p ⊨ᵇ polySystemExistSentence P Q } :=
      (hsyn.out 1 5).mp h1
    refine hfin.subset fun p hp hmod ↦ hp ?_
    let _ := compatibleRingOfRing (AlgebraicClosure (ZMod p))
    exact (realize_polySystemExistSentence (K := AlgebraicClosure (ZMod p)) P Q).mp
      ((realize_sentence_algebraicClosure_zmod_iff (p : ℕ)
        (polySystemExistSentence P Q)).mpr hmod)
  tfae_have 6 → 7 := fun hev ↦ hev.frequently
  tfae_have 7 → 1 := fun hfreq ↦ by
    rw [Filter.frequently_cofinite_iff_infinite] at hfreq
    refine (hsyn.out 1 6).mpr (hfreq.mono fun p hp ↦ ?_)
    let _ := compatibleRingOfRing (AlgebraicClosure (ZMod p))
    exact (realize_sentence_algebraicClosure_zmod_iff (p : ℕ) (polySystemExistSentence P Q)).mp
      ((realize_polySystemExistSentence (K := AlgebraicClosure (ZMod p)) P Q).mpr hp)
  tfae_have 2 → 8 := fun hC φ hφ ↦ by
    let _ := compatibleRingOfRing ℂ
    refine ((steinitzAx_ultraproduct_sentence_iff φ hφ (polySystemExistSentence P Q)).mp
      ((realize_polySystemExistSentence (K := ℂ) P Q).mpr hC)).mono fun p hp ↦ ?_
    let _ := compatibleRingOfRing (AlgebraicClosure (ZMod p))
    exact (realize_polySystemExistSentence (K := AlgebraicClosure (ZMod p)) P Q).mp hp
  tfae_have 8 → 2 := fun hall ↦ by
    have _ : (cofinite : Filter Nat.Primes).NeBot := cofinite_neBot
    obtain ⟨φ, hφ⟩ := exists_ultrafilter_le (cofinite : Filter Nat.Primes)
    let _ := compatibleRingOfRing ℂ
    refine (realize_polySystemExistSentence (K := ℂ) P Q).mp
      ((steinitzAx_ultraproduct_sentence_iff φ hφ (polySystemExistSentence P Q)).mpr ?_)
    refine (hall φ hφ).mono fun p hp ↦ ?_
    let _ := compatibleRingOfRing (AlgebraicClosure (ZMod p))
    exact (realize_polySystemExistSentence (K := AlgebraicClosure (ZMod p)) P Q).mpr hp
  tfae_finish

private lemma mem_locallyClosedVariety_iff {K : Type*} [Field K] {n : ℕ} {ι κ : Type*}
    (P : ι → MvPolynomial (Fin n) ℤ) (Q : κ → MvPolynomial (Fin n) ℤ) (x : Fin n → K) :
    x ∈ MvPolynomial.zeroLocus K
          (Ideal.span (Set.range fun j ↦ (P j).map (algebraMap ℤ K))) \
        ⋃ k : κ, MvPolynomial.zeroLocus K (Ideal.span {(Q k).map (algebraMap ℤ K)}) ↔
      (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0) := by
  simp only [Set.mem_sdiff, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, Set.mem_iUnion, Set.mem_singleton_iff,
    forall_eq, not_exists, aeval_map_int_eq_aeval]

universe u in
/-- **Constructible / locally closed affine variety transfer**: for finite integer polynomial
families `P` and `Q`, nonemptiness of `V(P) \ ⋃ k V(Q_k)` transfers across `ℂ`, every
characteristic-zero algebraically closed field `K`, cofinite-prime `AlgebraicClosure (ZMod p)`,
infinite-prime `AlgebraicClosure (ZMod p)`, and `Theory.ACF 0 ⊨ᵇ polySystemExistSentence P Q`. -/
theorem locallyClosedVariety_nonempty_lefschetz_tfae {n : ℕ} {ι κ : Type*}
    [Finite ι] [Finite κ] (P : ι → MvPolynomial (Fin n) ℤ) (Q : κ → MvPolynomial (Fin n) ℤ) :
    List.TFAE
      [Theory.ACF 0 ⊨ᵇ polySystemExistSentence P Q,
        (MvPolynomial.zeroLocus ℂ
            (Ideal.span (Set.range fun j ↦ (P j).map (algebraMap ℤ ℂ))) \
          ⋃ k : κ, MvPolynomial.zeroLocus ℂ (Ideal.span {(Q k).map (algebraMap ℤ ℂ)})).Nonempty,
        ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K],
          (MvPolynomial.zeroLocus K
              (Ideal.span (Set.range fun j ↦ (P j).map (algebraMap ℤ K))) \
            ⋃ k : κ, MvPolynomial.zeroLocus K
              (Ideal.span {(Q k).map (algebraMap ℤ K)})).Nonempty,
        ∀ᶠ p : Nat.Primes in cofinite,
          (MvPolynomial.zeroLocus (AlgebraicClosure (ZMod p))
              (Ideal.span (Set.range fun j ↦
                (P j).map (algebraMap ℤ (AlgebraicClosure (ZMod p))))) \
            ⋃ k : κ, MvPolynomial.zeroLocus (AlgebraicClosure (ZMod p))
              (Ideal.span {(Q k).map (algebraMap ℤ (AlgebraicClosure (ZMod p)))})).Nonempty,
        ∃ᶠ p : Nat.Primes in cofinite,
          (MvPolynomial.zeroLocus (AlgebraicClosure (ZMod p))
              (Ideal.span (Set.range fun j ↦
                (P j).map (algebraMap ℤ (AlgebraicClosure (ZMod p))))) \
            ⋃ k : κ, MvPolynomial.zeroLocus (AlgebraicClosure (ZMod p))
              (Ideal.span {(Q k).map (algebraMap ℤ (AlgebraicClosure (ZMod p)))})).Nonempty] := by
  have hbridge := polySystem_acfLefschetz_ultraproduct_tfae.{u} P Q
  tfae_have 1 ↔ 2 := by
    have h12 : Theory.ACF 0 ⊨ᵇ polySystemExistSentence P Q ↔
        ∃ x : Fin n → ℂ,
          (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0) :=
      hbridge.out 1 2
    rw [h12]
    exact exists_congr fun x ↦ (mem_locallyClosedVariety_iff (K := ℂ) P Q x).symm
  tfae_have 1 ↔ 3 := by
    have h13 : Theory.ACF 0 ⊨ᵇ polySystemExistSentence P Q ↔
        ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K], ∃ x : Fin n → K,
          (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0) :=
      hbridge.out 1 3
    rw [h13]
    exact forall₄_congr fun K _ _ _ ↦
      exists_congr fun x ↦ (mem_locallyClosedVariety_iff (K := K) P Q x).symm
  tfae_have 1 ↔ 4 := by
    have h16 : Theory.ACF 0 ⊨ᵇ polySystemExistSentence P Q ↔
        ∀ᶠ p : Nat.Primes in cofinite, ∃ x : Fin n → AlgebraicClosure (ZMod p),
          (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0) :=
      hbridge.out 1 6
    rw [h16]
    exact Filter.eventually_congr (Eventually.of_forall fun p ↦
      exists_congr fun x ↦ (mem_locallyClosedVariety_iff (K :=
        AlgebraicClosure (ZMod p)) P Q x).symm)
  tfae_have 1 ↔ 5 := by
    have h17 : Theory.ACF 0 ⊨ᵇ polySystemExistSentence P Q ↔
        ∃ᶠ p : Nat.Primes in cofinite, ∃ x : Fin n → AlgebraicClosure (ZMod p),
          (∀ j, MvPolynomial.aeval x (P j) = 0) ∧ (∀ k, MvPolynomial.aeval x (Q k) ≠ 0) :=
      hbridge.out 1 7
    rw [h17]
    exact Filter.frequently_congr (Eventually.of_forall fun p ↦
      exists_congr fun x ↦ (mem_locallyClosedVariety_iff (K :=
        AlgebraicClosure (ZMod p)) P Q x).symm)
  tfae_finish

end PolySystemBridge

/-! ### Part 2: Finite-Field Pigeonhole & Positive-Characteristic Periodicity Reduction -/

section FiniteFieldPeriodicity

private lemma subtype_iterate_val {α : Type*} {V : Set α} {φ : α → α}
    (hmaps : Set.MapsTo φ V V) (k : ℕ) (x : V) :
    ((fun v : V ↦ (⟨φ v.1, hmaps v.2⟩ : V))^[k] x).1 = φ^[k] x.1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih ⟨φ x.1, hmaps x.2⟩

/-- **Finite-field pigeonhole and uniform periodicity**: over any finite field `F` and finite
coordinate type `σ`, any polynomial map `x ↦ (fun i ↦ eval x (f i))` mapping a subset `V`
injectively into `V` is bijective on `V` and admits a uniform positive period `k > 0` on `V`. -/
theorem finiteField_injOn_bijOn_and_periodic {F : Type*} [Field F] [Finite F]
    {σ : Type*} [Finite σ] (V : Set (σ → F)) (f : σ → MvPolynomial σ F)
    (hmaps : Set.MapsTo (fun x i ↦ MvPolynomial.eval x (f i)) V V)
    (hinj : Set.InjOn (fun x i ↦ MvPolynomial.eval x (f i)) V) :
    Set.BijOn (fun x i ↦ MvPolynomial.eval x (f i)) V V ∧
      ∃ k : ℕ, 0 < k ∧ ∀ x ∈ V, (fun x i ↦ MvPolynomial.eval x (f i))^[k] x = x := by
  let φ : (σ → F) → (σ → F) := fun x i ↦ MvPolynomial.eval x (f i)
  let φV : V → V := fun v ↦ ⟨φ v.1, hmaps v.2⟩
  have hinjV : Function.Injective φV := fun v₁ v₂ h ↦
    Subtype.ext (hinj v₁.2 v₂.2 (congrArg Subtype.val h))
  have hsurj : Set.SurjOn φ V V := fun y hy ↦ by
    obtain ⟨v, hv⟩ := Finite.surjective_of_injective hinjV ⟨y, hy⟩
    exact ⟨v.1, v.2, congrArg Subtype.val hv⟩
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun r : ℕ ↦ φV^[r])
  let a := min m n
  let b := max m n
  have hab_lt : a < b := by
    rcases lt_or_gt_of_ne hne with h | h <;> simp [a, b, h, le_of_lt h]
  have hab_eq : φV^[a] = φV^[b] := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [a, b, le_of_lt h] using heq
    · simpa [a, b, le_of_lt h] using heq.symm
  let k := b - a
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hab_lt
  have hak_eq : φV^[a + k] = φV^[a] := by rw [Nat.add_sub_cancel' hab_lt.le]; exact hab_eq.symm
  refine ⟨⟨hmaps, hinj, hsurj⟩, k, hk_pos, fun x hx ↦ ?_⟩
  have hfix : φV^[k] ⟨x, hx⟩ = ⟨x, hx⟩ := hinjV.iterate a <| by
    simpa [Function.iterate_add_apply] using congrFun hak_eq ⟨x, hx⟩
  exact (subtype_iterate_val hmaps k ⟨x, hx⟩).symm.trans (congrArg Subtype.val hfix)

private noncomputable def restrictPolySubfield {k K : Type*} [Field k] [Field K] [Algebra k K]
    {σ : Type*} (E : IntermediateField k K) (f : σ → MvPolynomial σ K)
    (hf : ∀ i s, s ∈ (f i).support → (f i).coeff s ∈ E) : σ → MvPolynomial σ E :=
  fun i ↦ ∑ s ∈ (f i).support.attach, MvPolynomial.monomial s.1 ⟨(f i).coeff s.1, hf i s.1 s.2⟩

private lemma eval_restrictPolySubfield {k K : Type*} [Field k] [Field K] [Algebra k K]
    {σ : Type*} [Finite σ] (E : IntermediateField k K) (f : σ → MvPolynomial σ K)
    (hf : ∀ i s, s ∈ (f i).support → (f i).coeff s ∈ E) (z : σ → E) (i : σ) :
    (MvPolynomial.eval z (restrictPolySubfield E f hf i) : K) =
      MvPolynomial.eval (fun j ↦ (z j : K)) (f i) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have hsub : MvPolynomial.eval z (restrictPolySubfield E f hf i) =
      ∑ s ∈ (f i).support.attach,
        MvPolynomial.eval z (MvPolynomial.monomial s.1 ⟨(f i).coeff s.1, hf i s.1 s.2⟩) := by
    delta restrictPolySubfield; rw [map_sum]
  change E.val (MvPolynomial.eval z (restrictPolySubfield E f hf i)) = _
  rw [hsub, map_sum, MvPolynomial.eval_eq', ← Finset.sum_attach (f i).support]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp

private lemma iterate_eval_lift {k K : Type*} [Field k] [Field K] [Algebra k K]
    {σ : Type*} (E : IntermediateField k K)
    (f : σ → MvPolynomial σ K) (fE : σ → MvPolynomial σ E)
    (heq : ∀ (z : σ → E) (i : σ),
      (MvPolynomial.eval z (fE i) : K) = MvPolynomial.eval (fun j ↦ (z j : K)) (f i))
    (m : ℕ) (z : σ → E) :
    (fun i ↦ (((fun u i ↦ MvPolynomial.eval u (fE i))^[m] z i : E) : K)) =
      (fun u i ↦ MvPolynomial.eval u (f i))^[m] (fun j ↦ (z j : K)) := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : (fun j ↦ ((MvPolynomial.eval z (fE j) : E) : K)) =
        fun i ↦ MvPolynomial.eval (fun j ↦ (z j : K)) (f i) := funext fun i ↦ heq z i
    rw [← hstep]
    exact ih (fun i ↦ MvPolynomial.eval z (fE i))

/-- **Positive-characteristic periodicity reduction over `AlgebraicClosure (ZMod p)`**:
if `f : σ → MvPolynomial σ (AlgebraicClosure (ZMod p))` maps a subset `V` injectively into `V`,
then every `x ∈ V` lies in a finite intermediate field `E` over `ZMod p` where `f` restricts to a
bijection on `V ∩ { z | ∀ i, z i ∈ E }`, and in particular `x` is periodic under `f`. -/
theorem algClosureZMod_injOn_eventually_periodic (p : ℕ) [Fact p.Prime]
    {σ : Type*} [Finite σ]
    (V : Set (σ → AlgebraicClosure (ZMod p)))
    (f : σ → MvPolynomial σ (AlgebraicClosure (ZMod p)))
    (hmaps : Set.MapsTo (fun x i ↦ MvPolynomial.eval x (f i)) V V)
    (hinj : Set.InjOn (fun x i ↦ MvPolynomial.eval x (f i)) V)
    {x : σ → AlgebraicClosure (ZMod p)} (hx : x ∈ V) :
    ∃ E : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p)),
      Finite E ∧ (∀ i, x i ∈ E) ∧
        Set.BijOn (fun z i ↦ MvPolynomial.eval z (f i))
          (V ∩ { z | ∀ i, z i ∈ E }) (V ∩ { z | ∀ i, z i ∈ E }) ∧
        ∃ k : ℕ, 0 < k ∧ (fun z i ↦ MvPolynomial.eval z (f i))^[k] x = x := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let K := AlgebraicClosure (ZMod p)
  let S : Finset K :=
    (Finset.univ.biUnion fun i ↦ (f i).support.image (f i).coeff) ∪ Finset.univ.image x
  let E : IntermediateField (ZMod p) K := IntermediateField.adjoin (ZMod p) (S : Set K)
  have hS_sub : ∀ z ∈ S, z ∈ E := fun _ hz ↦ IntermediateField.subset_adjoin _ _ hz
  have hf_mem : ∀ i s, s ∈ (f i).support → (f i).coeff s ∈ E := fun i s hs ↦
    hS_sub _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hs⟩))
  have hx_mem : ∀ i, x i ∈ E := fun i ↦
    hS_sub _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hfd : FiniteDimensional (ZMod p) E :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦
      (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have hfinE : Finite E := Module.finite_of_finite (ZMod p)
  let fE : σ → MvPolynomial σ E := restrictPolySubfield E f hf_mem
  have heval_eq := eval_restrictPolySubfield E f hf_mem
  let VE : Set (σ → E) := { z : σ → E | (fun i ↦ (z i : K)) ∈ V }
  have hmapsE : Set.MapsTo (fun z i ↦ MvPolynomial.eval z (fE i)) VE VE := fun z hz ↦ by
    change (fun i ↦ (MvPolynomial.eval z (fE i) : K)) ∈ V
    have hfun : (fun i ↦ (MvPolynomial.eval z (fE i) : K)) =
        fun i ↦ MvPolynomial.eval (fun j ↦ (z j : K)) (f i) := funext fun i ↦ heval_eq z i
    rw [hfun]
    exact hmaps hz
  have hinjE : Set.InjOn (fun z i ↦ MvPolynomial.eval z (fE i)) VE := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
    have hK : (fun i ↦ MvPolynomial.eval (fun j ↦ (z₁ j : K)) (f i)) =
        (fun i ↦ MvPolynomial.eval (fun j ↦ (z₂ j : K)) (f i)) := by
      funext i
      rw [← heval_eq z₁ i, ← heval_eq z₂ i]
      exact congrArg Subtype.val (congrFun hEq i)
    ext i
    exact congrFun (hinj hz₁ hz₂ hK) i
  obtain ⟨hbijE, k, hk_pos, hperE⟩ :=
    finiteField_injOn_bijOn_and_periodic VE fE hmapsE hinjE
  refine ⟨E, hfinE, hx_mem, ⟨?_, fun _ h₁ _ h₂ h ↦ hinj h₁.1 h₂.1 h, ?_⟩, k, hk_pos, ?_⟩
  · rintro z ⟨hzV, hzE⟩
    refine ⟨hmaps hzV, fun i ↦ ?_⟩
    change MvPolynomial.eval (fun j ↦ ((⟨z j, hzE j⟩ : E) : K)) (f i) ∈ E
    rw [← heval_eq (fun j ↦ ⟨z j, hzE j⟩) i]
    exact (MvPolynomial.eval (fun j ↦ (⟨z j, hzE j⟩ : E)) (fE i)).2
  · rintro y ⟨hyV, hyE⟩
    obtain ⟨zE, hzE_mem, hzE_eq⟩ := hbijE.surjOn (show (fun i ↦ ⟨y i, hyE i⟩) ∈ VE from hyV)
    refine ⟨fun i ↦ (zE i : K), ⟨hzE_mem, fun i ↦ (zE i).2⟩, funext fun i ↦ ?_⟩
    change MvPolynomial.eval (fun j ↦ (zE j : K)) (f i) = y i
    rw [← heval_eq zE i]
    exact congrArg Subtype.val (congrFun hzE_eq i)
  · let xE : σ → E := fun i ↦ ⟨x i, hx_mem i⟩
    have hlift := iterate_eval_lift E f fE heval_eq k xE
    simpa [hlift, xE] using congrArg (fun u : σ → E ↦ fun i ↦ (u i : K)) (hperE xE hx)

/-- **Bijectivity on invariant subsets over `AlgebraicClosure (ZMod p)`**: for any finite index
type `σ`, every injective polynomial self-map of an invariant subset `V` of
`σ → AlgebraicClosure (ZMod p)` is bijective on `V`. -/
theorem algClosureZMod_injOn_bijOn (p : ℕ) [Fact p.Prime] {σ : Type*} [Finite σ]
    (V : Set (σ → AlgebraicClosure (ZMod p)))
    (f : σ → MvPolynomial σ (AlgebraicClosure (ZMod p)))
    (hmaps : Set.MapsTo (fun x i ↦ MvPolynomial.eval x (f i)) V V)
    (hinj : Set.InjOn (fun x i ↦ MvPolynomial.eval x (f i)) V) :
    Set.BijOn (fun x i ↦ MvPolynomial.eval x (f i)) V V :=
  ⟨hmaps, hinj, fun x hx ↦ by
    obtain ⟨_, _, hxE, hbijE, _⟩ := algClosureZMod_injOn_eventually_periodic p V f hmaps hinj hx
    obtain ⟨z, hz, hzx⟩ := hbijE.surjOn ⟨hx, hxE⟩
    exact ⟨z, hz.1, hzx⟩⟩

/-- **Pointwise periodicity over `AlgebraicClosure (ZMod p)`**: every point `x ∈ V` of an
injective polynomial self-map on `V` is a periodic point of positive period. -/
theorem algClosureZMod_injOn_periodic (p : ℕ) [Fact p.Prime] {σ : Type*} [Finite σ]
    (V : Set (σ → AlgebraicClosure (ZMod p)))
    (f : σ → MvPolynomial σ (AlgebraicClosure (ZMod p)))
    (hmaps : Set.MapsTo (fun x i ↦ MvPolynomial.eval x (f i)) V V)
    (hinj : Set.InjOn (fun x i ↦ MvPolynomial.eval x (f i)) V) :
    ∀ x ∈ V, ∃ k : ℕ, 0 < k ∧
      Function.IsPeriodicPt (fun z i ↦ MvPolynomial.eval z (f i)) k x := fun x hx ↦ by
  obtain ⟨_, _, _, _, k, hk_pos, hper⟩ :=
    algClosureZMod_injOn_eventually_periodic p V f hmaps hinj hx
  exact ⟨k, hk_pos, hper⟩

end FiniteFieldPeriodicity

/-! ### Part 3: Ax–Grothendieck Theorem and Sharpness Contrasts -/

section AxGrothendieckMain

/-- **Ax–Grothendieck theorem on `Fin n` zero-sets**: derived directly from positive-char
periodicity (`algClosureZMod_injOn_bijOn`) and universal Lefschetz transfer
(`acfLefschetz_forall_prime_transfer`) via `FirstOrder.Field.axGrothendieckVarietySentence`. -/
theorem axGrothendieck_fin_setOf_bijOn {K : Type*} [Field K] [IsAlgClosed K] {n m : ℕ}
    (g : Fin m → MvPolynomial (Fin n) K) (f : Fin n → MvPolynomial (Fin n) K)
    (hmaps : Set.MapsTo (fun x i ↦ MvPolynomial.eval x (f i))
      { x | ∀ j, MvPolynomial.eval x (g j) = 0 }
      { x | ∀ j, MvPolynomial.eval x (g j) = 0 })
    (hinj : Set.InjOn (fun x i ↦ MvPolynomial.eval x (f i))
      { x | ∀ j, MvPolynomial.eval x (g j) = 0 }) :
    Set.BijOn (fun x i ↦ MvPolynomial.eval x (f i))
      { x | ∀ j, MvPolynomial.eval x (g j) = 0 }
      { x | ∀ j, MvPolynomial.eval x (g j) = 0 } := by
  let _ := compatibleRingOfRing K
  let D : ℕ := Finset.univ.sup fun j ↦ (g j).totalDegree
  let d : ℕ := Finset.univ.sup fun i ↦ (f i).totalDegree
  let ψ := FirstOrder.Field.axGrothendieckVarietySentence n m d D
  have hprimes : ∀ (p : ℕ) [Fact p.Prime],
      @Language.Sentence.Realize _ (AlgebraicClosure (ZMod p))
        (compatibleRingOfRing _).toStructure ψ := fun p _ ↦ by
    let _ := compatibleRingOfRing (AlgebraicClosure (ZMod p))
    rw [FirstOrder.Field.realize_axGrothendieckVarietySentence]
    intro gp fp _ _ hmp hinjp
    exact (algClosureZMod_injOn_bijOn p _ fp hmp hinjp).surjOn
  have hrealK := (acfLefschetz_forall_prime_transfer ψ).mp hprimes K
  exact ⟨hmaps, hinj,
    (FirstOrder.Field.realize_axGrothendieckVarietySentence (K := K) n m d D).mp hrealK g f
      (fun j ↦ Finset.le_sup (f := fun j ↦ (g j).totalDegree) (Finset.mem_univ j))
      (fun i ↦ Finset.le_sup (f := fun i ↦ (f i).totalDegree) (Finset.mem_univ i)) hmaps hinj⟩

/-- **Ax–Grothendieck bijection theorem for closed affine varieties**: over any algebraically
closed field `K` and finite coordinate type `σ`, any injective polynomial self-map of
`MvPolynomial.zeroLocus K I` is bijective on `MvPolynomial.zeroLocus K I`. -/
theorem axGrothendieck_zeroLocus_bijOn {σ : Type*} [Finite σ] {K : Type*} [Field K]
    [IsAlgClosed K] (I : Ideal (MvPolynomial σ K)) (f : σ → MvPolynomial σ K)
    (hmaps : Set.MapsTo (fun x i ↦ MvPolynomial.eval x (f i))
      (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I))
    (hinj : Set.InjOn (fun x i ↦ MvPolynomial.eval x (f i)) (MvPolynomial.zeroLocus K I)) :
    Set.BijOn (fun x i ↦ MvPolynomial.eval x (f i))
      (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let I' : Ideal (MvPolynomial (Fin n) K) := Ideal.map (MvPolynomial.rename e) I
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I'
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let g : Fin S.card → MvPolynomial (Fin n) K := fun j ↦ (eS j).1
  have hrange : Set.range g = (S : Set (MvPolynomial (Fin n) K)) := by
    ext p
    simp only [Set.mem_range, Finset.mem_coe, g]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eS j).2, fun hp ↦ ⟨eS.symm ⟨p, hp⟩, by simp⟩⟩
  have hmem_iff : ∀ y : Fin n → K,
      (∀ j, MvPolynomial.eval y (g j) = 0) ↔ (y ∘ e) ∈ MvPolynomial.zeroLocus K I := by
    intro y
    have h1 : (∀ j, MvPolynomial.eval y (g j) = 0) ↔ y ∈ MvPolynomial.zeroLocus K I' := by
      rw [← hS, ← hrange, MvPolynomial.zeroLocus_span]; simp [Set.mem_range]
    rw [h1]
    refine ⟨fun hy p hp ↦ by
        simpa [MvPolynomial.eval_rename] using hy _ (Ideal.mem_map_of_mem _ hp),
      fun hy q hq ↦ ?_⟩
    rw [Ideal.mem_map_iff_of_surjective _ (MvPolynomial.rename_surjective e e.surjective)] at hq
    rcases hq with ⟨p, hp, rfl⟩
    simpa [MvPolynomial.eval_rename] using hy p hp
  let f' : Fin n → MvPolynomial (Fin n) K := fun i ↦ MvPolynomial.rename e (f (e.symm i))
  have hf'_comp : ∀ y : Fin n → K,
      (fun i ↦ MvPolynomial.eval y (f' i)) ∘ e = fun s ↦ MvPolynomial.eval (y ∘ e) (f s) :=
    fun y ↦ funext fun s ↦ by simp [f', MvPolynomial.eval_rename]
  have hbij' := axGrothendieck_fin_setOf_bijOn g f'
    (fun y hy ↦ by rw [Set.mem_ofPred_eq, hmem_iff, hf'_comp]; exact hmaps ((hmem_iff y).mp hy))
    (fun y₁ hy₁ y₂ hy₂ hEq ↦ funext fun i ↦ by
      have hye := hinj ((hmem_iff y₁).mp hy₁) ((hmem_iff y₂).mp hy₂) (by
        dsimp only; rw [← hf'_comp, ← hf'_comp]; exact congrArg (· ∘ e) hEq)
      simpa using congrFun hye (e.symm i))
  refine ⟨hmaps, hinj, fun y hy ↦ ?_⟩
  obtain ⟨x', hx', hfx'⟩ := hbij'.surjOn (show y ∘ e.symm ∈ _ from by
    rw [Set.mem_ofPred_eq, hmem_iff]; simpa [Function.comp_assoc] using hy)
  refine ⟨x' ∘ e, (hmem_iff x').mp hx', ?_⟩
  dsimp only at hfx' ⊢; rw [← hf'_comp, hfx']; funext s; simp

/-- **Ax–Grothendieck theorem (surjective form)**: over any algebraically closed field `K` and
finite type `σ`, every injective polynomial map `(σ → K) → (σ → K)` is surjective. -/
theorem axGrothendieck_injectivePolyMap_surjective {σ : Type*} [Finite σ]
    {K : Type*} [Field K] [IsAlgClosed K] (f : σ → MvPolynomial σ K)
    (hinj : Function.Injective (fun x i ↦ MvPolynomial.eval x (f i))) :
    Function.Surjective (fun x i ↦ MvPolynomial.eval x (f i)) := fun y ↦ by
  have hbij := axGrothendieck_zeroLocus_bijOn (⊥ : Ideal (MvPolynomial σ K)) f
    (by simp [Set.MapsTo]) hinj.injOn
  obtain ⟨x, -, hfx⟩ := hbij.surjOn (by simp : y ∈ MvPolynomial.zeroLocus K (⊥ : Ideal _))
  exact ⟨x, hfx⟩

/-- **Ax–Grothendieck theorem (bijective form)**: over any algebraically closed field `K` and
finite type `σ`, every injective polynomial map `(σ → K) → (σ → K)` is bijective. -/
theorem axGrothendieck_injectivePolyMap_bijective {σ : Type*} [Finite σ]
    {K : Type*} [Field K] [IsAlgClosed K] (f : σ → MvPolynomial σ K)
    (hinj : Function.Injective (fun x i ↦ MvPolynomial.eval x (f i))) :
    Function.Bijective (fun x i ↦ MvPolynomial.eval x (f i)) :=
  ⟨hinj, axGrothendieck_injectivePolyMap_surjective f hinj⟩

/-- **Ax–Grothendieck bijection theorem on `Fin n → K`**. -/
theorem axGrothendieck_fin_bijective {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (f : Fin n → MvPolynomial (Fin n) K)
    (hinj : Function.Injective (fun x i ↦ MvPolynomial.eval x (f i))) :
    Function.Bijective (fun x i ↦ MvPolynomial.eval x (f i)) :=
  axGrothendieck_injectivePolyMap_bijective f hinj

/-- **Complex specialization of Ax–Grothendieck**: every injective polynomial map
`(σ → ℂ) → (σ → ℂ)` for finite `σ` is bijective. -/
theorem complex_axGrothendieck_bijective {σ : Type*} [Finite σ]
    (f : σ → MvPolynomial σ ℂ)
    (hinj : Function.Injective (fun x i ↦ MvPolynomial.eval x (f i))) :
    Function.Bijective (fun x i ↦ MvPolynomial.eval x (f i)) :=
  axGrothendieck_injectivePolyMap_bijective f hinj

/-- **Complex specialization of Ax–Grothendieck for closed affine varieties**: every injective
polynomial self-map of `MvPolynomial.zeroLocus ℂ I` is bijective on `MvPolynomial.zeroLocus ℂ I`.
-/
theorem complex_axGrothendieck_zeroLocus_bijOn {σ : Type*} [Finite σ]
    (I : Ideal (MvPolynomial σ ℂ)) (f : σ → MvPolynomial σ ℂ)
    (hmaps : Set.MapsTo (fun x i ↦ MvPolynomial.eval x (f i))
      (MvPolynomial.zeroLocus ℂ I) (MvPolynomial.zeroLocus ℂ I))
    (hinj : Set.InjOn (fun x i ↦ MvPolynomial.eval x (f i)) (MvPolynomial.zeroLocus ℂ I)) :
    Set.BijOn (fun x i ↦ MvPolynomial.eval x (f i))
      (MvPolynomial.zeroLocus ℂ I) (MvPolynomial.zeroLocus ℂ I) :=
  axGrothendieck_zeroLocus_bijOn I f hmaps hinj

/-- **Algebra endomorphism formulation of Ax–Grothendieck**: for any `K`-algebra endomorphism
`Φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K` with `σ` finite and `K` algebraically closed, if
precomposition `ψ ↦ ψ.comp Φ` on `K`-algebra points `MvPolynomial σ K →ₐ[K] K` is injective,
then it is bijective (and the induced coordinate map `x ↦ (i ↦ eval x (Φ (X i)))` is bijective).
-/
theorem axGrothendieck_algHom_pointMap_bijective {σ : Type*} [Finite σ]
    {K : Type*} [Field K] [IsAlgClosed K]
    (Φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (hinj : Function.Injective (fun ψ : MvPolynomial σ K →ₐ[K] K ↦ ψ.comp Φ)) :
    Function.Bijective (fun ψ : MvPolynomial σ K →ₐ[K] K ↦ ψ.comp Φ) ∧
      Function.Bijective
        (fun (x : σ → K) (i : σ) ↦ MvPolynomial.eval x (Φ (MvPolynomial.X i))) := by
  let f : σ → MvPolynomial σ K := fun i ↦ Φ (MvPolynomial.X i)
  have hcomp_apply : ∀ (x : σ → K) (i : σ),
      ((MvPolynomial.aeval x).comp Φ) (MvPolynomial.X i) = MvPolynomial.eval x (f i) :=
    fun x i ↦ by simp [f, MvPolynomial.aeval_eq_eval]
  have hinj_coord : Function.Injective (fun x i ↦ MvPolynomial.eval x (f i)) :=
    fun x y hxy ↦ by
      have hae : MvPolynomial.aeval (R := K) x = MvPolynomial.aeval y :=
        hinj (MvPolynomial.algHom_ext fun i ↦ by
          dsimp only; rw [hcomp_apply x i, hcomp_apply y i]; exact congrFun hxy i)
      ext i
      simpa [MvPolynomial.aeval_X] using
        congrArg (fun ψ : MvPolynomial σ K →ₐ[K] K ↦ ψ (MvPolynomial.X i)) hae
  have hbij_coord := axGrothendieck_injectivePolyMap_bijective f hinj_coord
  refine ⟨⟨hinj, fun ψ ↦ ?_⟩, hbij_coord⟩
  obtain ⟨x, hx⟩ := hbij_coord.2 (fun i ↦ ψ (MvPolynomial.X i))
  refine ⟨MvPolynomial.aeval x, MvPolynomial.algHom_ext fun i ↦ ?_⟩
  rw [hcomp_apply x i]
  exact congrFun hx i

/-- **Nullstellensatz injectivity for endomorphisms with injective point map**: if
`Φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K` induces an injective map on `K`-algebra points
over an algebraically closed field `K` (`σ` finite), then `Φ` itself is injective. -/
theorem axGrothendieck_algEnd_injective_of_pointMap_injective {σ : Type*} [Finite σ]
    {K : Type*} [Field K] [IsAlgClosed K]
    (Φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (hinj : Function.Injective (fun ψ : MvPolynomial σ K →ₐ[K] K ↦ ψ.comp Φ)) :
    Function.Injective Φ := by
  have hsurj := (axGrothendieck_algHom_pointMap_bijective Φ hinj).1.2
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hvan : p ∈
      MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K (⊥ : Ideal (MvPolynomial σ K))) := by
    intro y _
    obtain ⟨ψ, hψ⟩ := hsurj (MvPolynomial.aeval y)
    have hp0 := congrArg (fun χ : MvPolynomial σ K →ₐ[K] K ↦ χ p) hψ
    rw [AlgHom.comp_apply, hp, map_zero] at hp0
    exact hp0.symm
  have hbot :
      MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K (⊥ : Ideal (MvPolynomial σ K))) =
        ⊥ := by
    have _ : (⊥ : Ideal (MvPolynomial σ K)).IsPrime :=
      ⟨by simp, fun hab ↦ by simpa [Ideal.mem_bot] using mul_eq_zero.mp hab⟩
    exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) (k := K) ⊥
  rw [hbot, Ideal.mem_bot] at hvan
  exact hvan

/-- **Algebra endomorphism Ax–Grothendieck theorem on invariant closed varieties**: if `Φ` maps
an ideal `I : Ideal (MvPolynomial σ K)` into itself and the induced coordinate map is injective on
`zeroLocus K I`, then it is bijective on `zeroLocus K I`. -/
theorem axGrothendieck_algEnd_zeroLocus_bijOn {σ : Type*} [Finite σ]
    {K : Type*} [Field K] [IsAlgClosed K]
    (I : Ideal (MvPolynomial σ K)) (Φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (hI : ∀ p ∈ I, Φ p ∈ I)
    (hinj : Set.InjOn (fun (x : σ → K) (i : σ) ↦ MvPolynomial.eval x (Φ (MvPolynomial.X i)))
      (MvPolynomial.zeroLocus K I)) :
    Set.BijOn (fun (x : σ → K) (i : σ) ↦ MvPolynomial.eval x (Φ (MvPolynomial.X i)))
      (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I) := by
  have hmaps : Set.MapsTo (fun (x : σ → K) (i : σ) ↦ MvPolynomial.eval x (Φ (MvPolynomial.X i)))
      (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I) := fun x hx p hp ↦ by
    have hcomp : MvPolynomial.aeval (fun i ↦ MvPolynomial.eval x (Φ (MvPolynomial.X i))) =
        (MvPolynomial.aeval x).comp Φ :=
      MvPolynomial.algHom_ext fun i ↦ by simp [MvPolynomial.aeval_eq_eval]
    rw [hcomp, AlgHom.comp_apply]
    exact hx (Φ p) (hI p hp)
  exact axGrothendieck_zeroLocus_bijOn I (fun i ↦ Φ (MvPolynomial.X i)) hmaps hinj

end AxGrothendieckMain

section SharpnessWitnesses

private theorem rat_cube_ne_two (q : ℚ) : q ^ 3 ≠ 2 := by
  intro hq
  have hmul : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    have hq' := (div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q)
    rw [hq', mul_pow, hq]
  have hint : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast hmul
  have hnat : q.num.natAbs ^ 3 = 2 * q.den ^ 3 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hint
  rcases Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨q.den ^ 3, hnat⟩ with ⟨k, hk⟩
  have h2b_eq : q.den ^ 3 = 2 * (2 * k ^ 3) := by
    have h8 : 2 * (4 * k ^ 3) = 2 * q.den ^ 3 := by
      calc 2 * (4 * k ^ 3) = (2 * k) ^ 3 := by ring
        _ = q.num.natAbs ^ 3 := by rw [← hk]
        _ = 2 * q.den ^ 3 := hnat
    have _h4 : 4 * k ^ 3 = q.den ^ 3 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h8
    linarith
  have h2b : 2 ∣ q.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨2 * k ^ 3, h2b_eq⟩
  exact Nat.prime_two.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd ⟨k, hk⟩ h2b)

/-- **Witness 1 (Characteristic-0 non-ACF failure)**: `x ↦ x ^ 3` on `Fin 1 → ℚ` is injective
yet not surjective, showing algebraic closure cannot be dropped in characteristic zero. -/
theorem rat_cube_injective_not_surjective :
    let f : Fin 1 → MvPolynomial (Fin 1) ℚ := fun _ ↦ MvPolynomial.X 0 ^ 3
    Function.Injective (fun x i ↦ MvPolynomial.eval x (f i)) ∧
      ¬ Function.Surjective (fun x i ↦ MvPolynomial.eval x (f i)) := by
  intro f
  refine ⟨fun x y hxy ↦ ?_, fun hsurj ↦ ?_⟩
  · have h0 : x 0 ^ 3 = y 0 ^ 3 := by simpa [f] using congrFun hxy 0
    funext i; rw [Fin.eq_zero i]
    exact (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective h0
  · obtain ⟨x, hx⟩ := hsurj (fun _ ↦ (2 : ℚ))
    exact rat_cube_ne_two (x 0) (by simpa [f] using congrFun hx 0)

/-- **Witness 2 (Positive-characteristic non-ACF failure)**: for any prime `p` and field `k`
of characteristic `p`, Frobenius `x ↦ x ^ p` on `Fin 1 → RatFunc k` is injective yet not
surjective. -/
theorem ratFunc_frobenius_injective_not_surjective (p : ℕ) [Fact p.Prime]
    (k : Type*) [Field k] [CharP k p] :
    let f : Fin 1 → MvPolynomial (Fin 1) (RatFunc k) := fun _ ↦ MvPolynomial.X 0 ^ p
    Function.Injective (fun x i ↦ MvPolynomial.eval x (f i)) ∧
      ¬ Function.Surjective (fun x i ↦ MvPolynomial.eval x (f i)) := by
  intro f
  have hchar : CharP (RatFunc k) p :=
    charP_of_injective_algebraMap (RingHom.injective (algebraMap k (RatFunc k))) p
  refine ⟨fun x y hxy ↦ ?_, fun hsurj ↦ ?_⟩
  · have h0 : x 0 ^ p = y 0 ^ p := by simpa [f] using congrFun hxy 0
    funext i; rw [Fin.eq_zero i]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by rw [sub_pow_char, h0, sub_self]))
  · obtain ⟨x, hx⟩ := hsurj (fun _ ↦ (RatFunc.X : RatFunc k))
    have h0 : x 0 ^ p = (RatFunc.X : RatFunc k) := by simpa [f] using congrFun hx 0
    have hx0 : x 0 ≠ 0 := fun hzero ↦ by
      rw [hzero, zero_pow (Fact.out : p.Prime).ne_zero] at h0; exact RatFunc.X_ne_zero h0.symm
    have hdeg : (p : ℤ) * (x 0).intDegree = 1 := by
      classical
      have hval := congrArg (RatFunc.inftyValuation k) h0
      rwa [map_pow, RatFunc.inftyValuation.X, RatFunc.inftyValuation_apply,
        RatFunc.inftyValuation_of_ne_zero k hx0, ← WithZero.exp_nsmul, WithZero.exp_inj,
        nsmul_eq_mul] at hval
    exact (Fact.out : p.Prime).not_dvd_one (Int.ofNat_dvd.mp ⟨(x 0).intDegree, hdeg.symm⟩)

/-- Specialization of `ratFunc_frobenius_injective_not_surjective` to `RatFunc (ZMod p)`. -/
theorem ratFunc_zmod_frobenius_injective_not_surjective (p : ℕ) [Fact p.Prime] :
    let f : Fin 1 → MvPolynomial (Fin 1) (RatFunc (ZMod p)) := fun _ ↦ MvPolynomial.X 0 ^ p
    Function.Injective (fun x i ↦ MvPolynomial.eval x (f i)) ∧
      ¬ Function.Surjective (fun x i ↦ MvPolynomial.eval x (f i)) :=
  ratFunc_frobenius_injective_not_surjective p (ZMod p)

/-- **Witness 3 (Surjective-not-injective contrast)**: `x ↦ x ^ 2` on `Fin 1 → ℂ` is surjective
yet not injective, showing the converse of Ax–Grothendieck fails. -/
theorem complex_square_surjective_not_injective :
    let f : Fin 1 → MvPolynomial (Fin 1) ℂ := fun _ ↦ MvPolynomial.X 0 ^ 2
    Function.Surjective (fun x i ↦ MvPolynomial.eval x (f i)) ∧
      ¬ Function.Injective (fun x i ↦ MvPolynomial.eval x (f i)) := by
  intro f
  refine ⟨fun y ↦ ?_, fun hinj ↦ ?_⟩
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y 0) (n := 2) (by decide)
    exact ⟨fun _ ↦ z, funext fun i ↦ by rw [Fin.eq_zero i]; simpa [f] using hz⟩
  · have hEq : (fun x i ↦ MvPolynomial.eval x (f i)) (fun _ ↦ (1 : ℂ)) =
        (fun x i ↦ MvPolynomial.eval x (f i)) (fun _ ↦ (-1 : ℂ)) := funext fun _ ↦ by simp [f]
    have h1 : (1 : ℂ) = (-1 : ℂ) := congrFun (hinj hEq) 0
    norm_num at h1

private lemma complex_add_one_iterate (z : ℂ) (k : ℕ) : (· + (1 : ℂ))^[k] z = z + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring

private lemma fin_complex_add_one_iterate (x : Fin 1 → ℂ) (k : ℕ) :
    ((fun y (_ : Fin 1) ↦ y 0 + 1)^[k] x) 0 = x 0 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((fun y (_ : Fin 1) ↦ y 0 + 1)^[k] x) 0 + 1 = x 0 + ↑(k + 1)
    rw [ih]; push_cast; ring

/-- **Witness 4a (Characteristic-0 bijective map with no periodic points)**: `x ↦ x + 1` on
`Fin 1 → ℂ` (and on `ℂ`) is bijective with no periodic points of any positive period. -/
theorem complex_translation_bijective_no_periodicPts :
    let f : Fin 1 → MvPolynomial (Fin 1) ℂ := fun _ ↦ MvPolynomial.X 0 + 1
    Function.Bijective (fun x i ↦ MvPolynomial.eval x (f i)) ∧
      (∀ (x : Fin 1 → ℂ) (k : ℕ), 0 < k →
        (fun x i ↦ MvPolynomial.eval x (f i))^[k] x ≠ x) ∧
      (∀ (z : ℂ) (k : ℕ), 0 < k → (· + (1 : ℂ))^[k] z ≠ z) := by
  intro f
  have hfun : (fun x i ↦ MvPolynomial.eval x (f i)) = fun (x : Fin 1 → ℂ) (_ : Fin 1) ↦ x 0 + 1 :=
    funext fun _ ↦ funext fun _ ↦ by simp [f]
  refine ⟨⟨fun x y hxy ↦ funext fun i ↦ by
      rw [Fin.eq_zero i]
      exact add_right_cancel (b := (1 : ℂ)) (by simpa [f] using congrFun hxy 0),
    fun y ↦ ⟨fun _ ↦ y 0 - 1, funext fun i ↦ by rw [Fin.eq_zero i]; simp [f]⟩⟩,
    fun x k hk hper ↦ ?_, fun z k hk hper ↦ ?_⟩
  · rw [hfun] at hper
    have h0 := congrFun hper 0; rw [fin_complex_add_one_iterate] at h0
    exact (Nat.cast_ne_zero.mpr hk.ne') (by linear_combination h0 : (k : ℂ) = 0)
  · rw [complex_add_one_iterate] at hper
    exact (Nat.cast_ne_zero.mpr hk.ne') (by linear_combination hper : (k : ℂ) = 0)

private lemma eval_poly_aeval_X {K : Type*} [Field K] (r : MvPolynomial (Fin 1) K) (w : K) :
    Polynomial.eval w (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : K[X])) r) =
      MvPolynomial.eval (fun _ : Fin 1 ↦ w) r := by
  have hcomp :
      (Polynomial.aeval w : K[X] →ₐ[K] K).comp
          (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : K[X]))) =
        MvPolynomial.aeval (fun _ : Fin 1 ↦ w) :=
    MvPolynomial.algHom_ext fun _ ↦ by simp
  have hres := congrArg (fun χ : MvPolynomial (Fin 1) K →ₐ[K] K ↦ χ r) hcomp
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, MvPolynomial.aeval_eq_eval] using
    hres

private lemma not_comp_X_pow_char_eq_X {K : Type*} [Field K] [Infinite K] (p : ℕ) [CharP K p]
    (q : K[X]) (hq : ∀ z : K, q.eval (z ^ p) = z) : False := by
  have hpoly : q.comp (Polynomial.X ^ p) = (Polynomial.X : K[X]) :=
    Polynomial.funext fun z ↦ by simpa [Polynomial.eval_comp] using hq z
  have hderiv := congrArg Polynomial.derivative hpoly
  have hxp : Polynomial.derivative (Polynomial.X ^ p : K[X]) = 0 := by
    rw [Polynomial.derivative_X_pow]; simp [CharP.cast_eq_zero]
  rw [Polynomial.derivative_comp, hxp, zero_mul, Polynomial.derivative_X] at hderiv
  exact zero_ne_one hderiv

/-- **Witness 4b (Characteristic-`p` bijective map with no polynomial inverse)**: over
`AlgebraicClosure (ZMod p)`, Frobenius `x ↦ x ^ p` is bijective yet admits neither a polynomial
left inverse, nor a polynomial right inverse, nor an `AlgHom` inverse. -/
theorem algClosureZMod_frobenius_bijective_no_polyInverse (p : ℕ) [Fact p.Prime] :
    let K := AlgebraicClosure (ZMod p)
    let f : Fin 1 → MvPolynomial (Fin 1) K := fun _ ↦ MvPolynomial.X 0 ^ p
    let φ : (Fin 1 → K) → (Fin 1 → K) := fun x i ↦ MvPolynomial.eval x (f i)
    Function.Bijective φ ∧
      (¬ ∃ g : Fin 1 → MvPolynomial (Fin 1) K,
        ∀ x : Fin 1 → K, (fun i ↦ MvPolynomial.eval (φ x) (g i)) = x) ∧
      (¬ ∃ g : Fin 1 → MvPolynomial (Fin 1) K,
        ∀ x : Fin 1 → K, φ (fun i ↦ MvPolynomial.eval x (g i)) = x) ∧
      (¬ ∃ ψ : MvPolynomial (Fin 1) K →ₐ[K] MvPolynomial (Fin 1) K,
        ψ.comp (MvPolynomial.aeval f) = AlgHom.id K (MvPolynomial (Fin 1) K)) := by
  intro K f φ
  have hinj : Function.Injective φ := fun x y hxy ↦ by
    have h0 : x 0 ^ p = y 0 ^ p := by simpa [φ, f] using congrFun hxy 0
    funext i; rw [Fin.eq_zero i]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by rw [sub_pow_char, h0, sub_self]))
  have hno_left : ¬ ∃ g : Fin 1 → MvPolynomial (Fin 1) K,
      ∀ x : Fin 1 → K, (fun i ↦ MvPolynomial.eval (φ x) (g i)) = x := fun ⟨g, hg⟩ ↦
    not_comp_X_pow_char_eq_X p (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : K[X])) (g 0))
      fun z ↦ by
        have hz := congrFun (hg (fun _ ↦ z)) 0
        have hφz : φ (fun _ ↦ z) = fun _ ↦ z ^ p := funext fun _ ↦ by simp [φ, f]
        rw [hφz] at hz
        simpa [eval_poly_aeval_X] using hz
  have hno_right : ¬ ∃ g : Fin 1 → MvPolynomial (Fin 1) K,
      ∀ x : Fin 1 → K, φ (fun i ↦ MvPolynomial.eval x (g i)) = x := fun ⟨g, hg⟩ ↦ by
    have hpoly : (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : K[X])) (g 0)) ^ p =
        (Polynomial.X : K[X]) := Polynomial.funext fun z ↦ by
      rw [Polynomial.eval_pow, Polynomial.eval_X, eval_poly_aeval_X]
      simpa [φ, f] using congrFun (hg (fun _ ↦ z)) 0
    have hderiv := congrArg Polynomial.derivative hpoly
    rw [Polynomial.derivative_pow, Polynomial.derivative_X] at hderiv
    simp [CharP.cast_eq_zero] at hderiv
  refine ⟨axGrothendieck_injectivePolyMap_bijective f hinj, hno_left, hno_right,
    fun ⟨ψ, hψ⟩ ↦ hno_right ⟨fun _ ↦ ψ (MvPolynomial.X 0), fun x ↦ ?_⟩⟩
  have hpow : (ψ (MvPolynomial.X 0)) ^ p = MvPolynomial.X 0 := by
    have h0 := congrArg (fun χ : MvPolynomial (Fin 1) K →ₐ[K] MvPolynomial (Fin 1) K ↦
      χ (MvPolynomial.X 0)) hψ
    simpa [AlgHom.comp_apply, f, map_pow] using h0
  funext i; rw [Fin.eq_zero i]
  simpa [φ, f, map_pow] using congrArg (MvPolynomial.eval x) hpow

/-- **Uniform-period failure for Frobenius over `AlgebraicClosure (ZMod p)`**: although every
element of `AlgebraicClosure (ZMod p)` is periodic under `z ↦ z ^ p`, there is no uniform
positive period `k > 0` across all of `AlgebraicClosure (ZMod p)`. -/
theorem algClosureZMod_frobenius_no_uniform_period (p : ℕ) [Fact p.Prime] :
    (∀ z : AlgebraicClosure (ZMod p),
      ∃ k : ℕ, 0 < k ∧ (fun w : AlgebraicClosure (ZMod p) ↦ w ^ p)^[k] z = z) ∧
      ¬ ∃ k : ℕ, 0 < k ∧
        ∀ z : AlgebraicClosure (ZMod p), (fun w : AlgebraicClosure (ZMod p) ↦ w ^ p)^[k] z = z := by
  let K := AlgebraicClosure (ZMod p)
  have hiter : ∀ (k : ℕ) (w : K), (fun u : K ↦ u ^ p)^[k] w = w ^ p ^ k := fun k w ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, ← pow_mul, ← pow_succ]
  refine ⟨fun z ↦ ?_, fun ⟨k, hk_pos, hall⟩ ↦ ?_⟩
  · obtain ⟨k, hk_pos, hper⟩ := algClosureZMod_injOn_periodic p (Set.univ : Set (Fin 1 → K))
      (fun _ ↦ MvPolynomial.X 0 ^ p) (by simp [Set.MapsTo]) (fun x _ y _ hxy ↦ by
        have h0 : x 0 ^ p = y 0 ^ p := by simpa using congrFun hxy 0
        funext i; rw [Fin.eq_zero i]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by rw [sub_pow_char, h0, sub_self])))
      (fun _ ↦ z) (Set.mem_univ _)
    dsimp only [Function.IsPeriodicPt, Function.IsFixedPt] at hper
    have hfun : (fun (u : Fin 1 → K) (_ : Fin 1) ↦ MvPolynomial.eval u (MvPolynomial.X 0 ^ p))^[k]
        (fun _ ↦ z) = fun _ ↦ (fun w : K ↦ w ^ p)^[k] z := by
      clear hper hk_pos
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        funext _; simp
    rw [hfun] at hper
    exact ⟨k, hk_pos, congrFun hper 0⟩
  · have hdeg := congrArg Polynomial.natDegree (Polynomial.funext (R := K) fun z ↦ by
      simpa [hiter k z] using hall z : (Polynomial.X ^ (p ^ k) : K[X]) = Polynomial.X)
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
    have hgt : 1 < p ^ k := one_lt_pow₀ (Fact.out : p.Prime).one_lt hk_pos.ne'
    omega

/-- **Combined characteristic-0 vs characteristic-`p` dynamical/inverse contrast**: `x ↦ x + 1`
on `ℂ` is bijective without periodic points, whereas `x ↦ x ^ p` on `AlgebraicClosure (ZMod p)`
is bijective and pointwise periodic yet admits no uniform period and no polynomial inverse. -/
theorem charZeroTranslation_vs_charPFrobenius_contrast (p : ℕ) [Fact p.Prime] :
    (Function.Bijective (· + (1 : ℂ)) ∧
      ∀ (z : ℂ) (k : ℕ), 0 < k → (· + (1 : ℂ))^[k] z ≠ z) ∧
      (Function.Bijective (fun w : AlgebraicClosure (ZMod p) ↦ w ^ p) ∧
        (∀ z : AlgebraicClosure (ZMod p),
          ∃ k : ℕ, 0 < k ∧ (fun w : AlgebraicClosure (ZMod p) ↦ w ^ p)^[k] z = z) ∧
        (¬ ∃ q : (AlgebraicClosure (ZMod p))[X],
          ∀ z : AlgebraicClosure (ZMod p), q.eval (z ^ p) = z)) := by
  refine ⟨⟨⟨fun x y h ↦ add_right_cancel h, fun y ↦ ⟨y - 1, sub_add_cancel y 1⟩⟩,
      complex_translation_bijective_no_periodicPts.2.2⟩,
    ⟨⟨fun x y hxy ↦ ?_, fun z ↦ IsAlgClosed.exists_pow_nat_eq z (Fact.out : p.Prime).pos⟩,
      (algClosureZMod_frobenius_no_uniform_period p).1,
      fun ⟨q, hq⟩ ↦ not_comp_X_pow_char_eq_X p q hq⟩⟩
  dsimp only at hxy
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by rw [sub_pow_char, hxy, sub_self]))

end SharpnessWitnesses

end PaperLib.ModelTheory.RobinsonBethEMAxGroth

end

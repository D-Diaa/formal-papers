module

public import PaperLib.NumberTheory.Chebotarev.Gassmann.Basic
public import PaperLib.NumberTheory.Chebotarev.Gassmann.DedekindZeta
public import PaperLib.NumberTheory.Chebotarev.Gassmann.Equivalence
public import PaperLib.NumberTheory.NumberField.BauerSplitting
public import TauCeti.GroupTheory.AlmostConjugate
public import TauCeti.GroupTheory.Perm.Partition

import TauCeti.GroupTheory.GroupAction.Orbit.CycleType
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Density.SplittingType
import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.Inertia
import TauCeti.RepresentationTheory.OfMulAction.QuotientToInvariants

/-!
# Burnside Power Sums, Local Splitting Equivalence, and Relative Gassmann Invariants

This module develops the group-theoretic and local-splitting foundations of arithmetic equivalence
for extensions of algebraic number fields $E / K$, following F. Gassmann (1926):

- **Burnside power sums and full cycle-type rigidity**: divisor-sum inversion for multisets of
  positive integers, the Burnside power-fixed-point formula for $\pi^m$, and determination of a
  permutation's full cycle type from its power fixed-point counts.
- **Splitting-type multisets and local splitting equivalence**: for $\mathfrak{p} \in
  \mathrm{Spec}^1(\mathcal{O}_K)$, `NumberField.splittingType K E 𝔭` records the multiset of
  relative inertia degrees $f(\mathfrak{P} \mid \mathfrak{p})$ above $\mathfrak{p}$, defining
  `NumberField.IsLocallySplittingEquivalent K E₁ E₂` with equivalence-relation and `AlgEquiv`
  invariance laws and the replicate-$1$ bridge to `NumberField.splittingPrimeSet`.
- **Relative Gassmann theorem and arbitrary-base invariants**: over any base number field $K$,
  almost conjugacy of fixing subgroups in $\mathrm{Gal}(M / K)$ is equivalent to coset full
  cycle-type equality, local splitting equivalence over $K$ at all primes (including ramified
  primes via inertia-orbit descent), and finiteness or Dirichlet density $0$ of the exceptional
  prime set, and preserves relative/absolute degrees, normal closures, relative discriminant
  ideals $\mathfrak{d}_{E_i/K}$, relative root discriminant factors, root discriminants, and
  absolute discriminant magnitudes.

## Main declarations

- `Multiset.eq_iff_forall_sum_divisors_mul_count_eq`, `Equiv.Perm.natCard_fixedBy_pow`,
  `Equiv.Perm.fullCycleType_eq_iff_forall_natCard_fixedBy_pow_eq`: divisor-sum multiset inversion,
  Burnside power-fixed-point formula, and full cycle-type rigidity.
- `NumberField.splittingType`, `NumberField.IsLocallySplittingEquivalent`,
  `NumberField.mem_splittingPrimeSet_iff_splittingType_eq_replicate`: residue-degree multisets,
  local splitting equivalence over $K$, and complete-splitting characterization.
- `NumberField.cosetFullCycleType`, `NumberField.isLocallySplittingEquivalent_of_almostConjugate`,
  `NumberField.gassmann_tfae`: relative Gassmann characterization over arbitrary base fields $K$.
- `NumberField.finrank_eq_of_almostConjugate`, `NumberField.finrank_rat_eq_of_almostConjugate`,
  `NumberField.normalClosure_eq_of_almostConjugate`,
  `NumberField.eq_of_almostConjugate_of_normal`: degree and normal-closure invariants over
  arbitrary base number fields $K$.
-/

public section

open IsDedekindDomain (HeightOneSpectrum)
open IntermediateField MulAction NumberField
open scoped NumberField Pointwise

/-! ### Burnside power-fixed-point formula and full cycle-type rigidity -/

namespace Multiset

/-- **Divisor-sum inversion for multisets of positive integers**: two multisets `μ₁, μ₂` of
natural numbers not containing `0` coincide if and only if their divisor-weighted multiplicity
sums `∑ d ∈ m.divisors, d * μᵢ.count d` agree for every `m ≥ 1`. -/
theorem eq_iff_forall_sum_divisors_mul_count_eq {μ₁ μ₂ : Multiset ℕ}
    (h₁ : 0 ∉ μ₁) (h₂ : 0 ∉ μ₂) :
    μ₁ = μ₂ ↔ ∀ m : ℕ, 1 ≤ m →
      ∑ d ∈ m.divisors, d * μ₁.count d = ∑ d ∈ m.divisors, d * μ₂.count d := by
  refine ⟨fun h _ _ ↦ by rw [h], fun h ↦ Multiset.ext.mpr fun n ↦ ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Multiset.count_eq_zero.mpr h₁, Multiset.count_eq_zero.mpr h₂]
    · have hm := h n hn
      rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons, Finset.sum_cons] at hm
      have hprop : ∑ d ∈ n.properDivisors, d * μ₁.count d =
          ∑ d ∈ n.properDivisors, d * μ₂.count d :=
        Finset.sum_congr rfl fun d hd ↦ by rw [ih d (Nat.mem_properDivisors.mp hd).2]
      rw [hprop, add_right_cancel_iff] at hm
      exact Nat.eq_of_mul_eq_mul_left hn hm

end Multiset

namespace Equiv.Perm

/-- **Burnside power-fixed-point formula**: for any permutation `σ` of a finite type `X` and
integer `m ≥ 1`, the number of fixed points of `σ ^ m` equals the divisor-weighted multiplicity
sum `∑ d ∈ m.divisors, d * σ.fullCycleType.count d` (counting fixed points as `1`-cycles). -/
theorem natCard_fixedBy_pow {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (MulAction.fixedBy X (σ ^ m)) =
      ∑ d ∈ m.divisors, d * σ.fullCycleType.count d := by
  classical
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hfib : (Finset.univ.filter fun x : X ↦ (σ ^ m) x = x).card =
      ∑ ω : orbitRel.Quotient (Subgroup.zpowers σ) X,
        (Finset.univ.filter fun x : X ↦
          (Quotient.mk'' x : orbitRel.Quotient (Subgroup.zpowers σ) X) = ω ∧
            (σ ^ m) x = x).card := by
    rw [← Finset.card_biUnion (fun ω₁ _ ω₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.1.symm.trans (Finset.mem_filter.mp hx₂).2.1))]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, exists_eq_left']
  have horb (ω : orbitRel.Quotient (Subgroup.zpowers σ) X) :
      (Finset.univ.filter fun x : X ↦
        (Quotient.mk'' x : orbitRel.Quotient (Subgroup.zpowers σ) X) = ω ∧ (σ ^ m) x = x).card =
        if Nat.card ω.orbit ∣ m then Nat.card ω.orbit else 0 := by
    induction ω using Quotient.inductionOn' with | h x₀ => ?_
    have hcard_orb : Nat.card (orbitRel.Quotient.orbit (Quotient.mk'' x₀ :
        orbitRel.Quotient (Subgroup.zpowers σ) X)) = Function.minimalPeriod σ x₀ := by
      rw [orbitRel.Quotient.orbit_mk, Nat.card_coe_set_eq, ← Equiv.Perm.ncard_setOf_sameCycle]
      congr 1
      ext y
      simp only [Set.mem_ofPred, ← Equiv.Perm.sameCycle_iff_mem_orbit_zpowers]
    have hper : ∀ x : X,
        (Quotient.mk'' x : orbitRel.Quotient (Subgroup.zpowers σ) X) = Quotient.mk'' x₀ →
          ((σ ^ m) x = x ↔ Nat.card (orbitRel.Quotient.orbit (Quotient.mk'' x₀ :
            orbitRel.Quotient (Subgroup.zpowers σ) X)) ∣ m) := by
      intro x hx
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' hx)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
      have hgx : x = (σ ^ k) x₀ := by
        calc x = g • x₀ := hg.symm
          _ = (σ ^ k) x₀ := by rw [Subgroup.smul_def, ← hk]; rfl
      rw [hgx]
      have hcomm : (σ ^ m) ((σ ^ k) x₀) = (σ ^ k) ((σ ^ m) x₀) := by
        simp only [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
      rw [hcomm, (σ ^ k).injective.eq_iff, hcard_orb, Equiv.Perm.coe_pow]
      exact Function.isPeriodicPt_iff_minimalPeriod_dvd
    by_cases hdvd : Nat.card (orbitRel.Quotient.orbit (Quotient.mk'' x₀ :
        orbitRel.Quotient (Subgroup.zpowers σ) X)) ∣ m
    · rw [ite_eq_left hdvd]
      have hset : (Finset.univ.filter fun x : X ↦
          (Quotient.mk'' x : orbitRel.Quotient (Subgroup.zpowers σ) X) = Quotient.mk'' x₀ ∧
            (σ ^ m) x = x) =
          Finset.univ.filter (· ∈ orbit (Subgroup.zpowers σ) x₀) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq'',
          MulAction.orbitRel_apply]
        exact ⟨fun h ↦ h.1,
          fun hx ↦ ⟨hx, (hper x (Quotient.sound' (MulAction.orbitRel_apply.mpr hx))).mpr hdvd⟩⟩
      rw [hset, orbitRel.Quotient.orbit_mk, Nat.card_eq_fintype_card, Fintype.card_ofFinset]
    · rw [ite_eq_right hdvd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x - ⟨hx, hmx⟩
      exact hdvd ((hper x hx).mp hmx)
  have hfix : Nat.card (MulAction.fixedBy X (σ ^ m)) =
      (Finset.univ.filter fun x : X ↦ (σ ^ m) x = x).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset]
    rfl
  have hsum_div : (∑ ω : orbitRel.Quotient (Subgroup.zpowers σ) X,
      if Nat.card ω.orbit ∣ m then Nat.card ω.orbit else 0) =
      ∑ d ∈ m.divisors, ∑ ω ∈ Finset.univ.filter
        (fun ω : orbitRel.Quotient (Subgroup.zpowers σ) X ↦ Nat.card ω.orbit = d),
          Nat.card ω.orbit := by
    rw [← Finset.sum_biUnion (fun d₁ _ d₂ _ hne ↦ Finset.disjoint_left.mpr fun ω h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
    have hbiU : m.divisors.biUnion (fun d ↦ Finset.univ.filter
        (fun ω : orbitRel.Quotient (Subgroup.zpowers σ) X ↦ Nat.card ω.orbit = d)) =
        Finset.univ.filter (fun ω : orbitRel.Quotient (Subgroup.zpowers σ) X ↦
          Nat.card ω.orbit ∣ m) := by
      ext ω
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.mem_divisors]
      exact ⟨fun ⟨d, hd, hω⟩ ↦ hω ▸ hd.1, fun hd ↦ ⟨_, ⟨hd, hm0⟩, rfl⟩⟩
    rw [hbiU, Finset.sum_filter]
  rw [hfix, hfib, Finset.sum_congr rfl fun ω _ ↦ horb ω, hsum_div,
    Equiv.Perm.fullCycleType_eq_map_card_orbit]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hconst : ∑ ω ∈ Finset.univ.filter (fun ω : orbitRel.Quotient (Subgroup.zpowers σ) X ↦
      Nat.card ω.orbit = d), Nat.card ω.orbit =
      ∑ _ω ∈ Finset.univ.filter (fun ω : orbitRel.Quotient (Subgroup.zpowers σ) X ↦
        Nat.card ω.orbit = d), d :=
    Finset.sum_congr rfl fun ω hω ↦ (Finset.mem_filter.mp hω).2
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm d, Multiset.count_map]
  congr 1
  have hfilt : (Finset.univ.filter fun ω : orbitRel.Quotient (Subgroup.zpowers σ) X ↦
      Nat.card ω.orbit = d) =
      Finset.univ.filter fun ω : orbitRel.Quotient (Subgroup.zpowers σ) X ↦
        d = Nat.card ω.orbit := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
  rw [hfilt, ← Finset.filter_val, Finset.card_val]

end Equiv.Perm

/-! ### Splitting-type multisets, local splitting equivalence, and arithmetic equivalence -/

namespace NumberField

section Defs

/-- The **splitting-type multiset** (or residue-degree multiset) $\mathcal{F}_{E/K}(\mathfrak{p})$
of a height-one prime ideal `𝔭` of `𝓞 K` in a field extension `E / K`: when `𝔭` has finitely
many primes of `𝓞 E` lying over it (in particular whenever `E` and `K` are number fields), this
is the multiset of relative inertia degrees `P.inertiaDeg (𝓞 K)` over `P ∈ 𝔭.asIdeal.primesOver
(𝓞 E)`. -/
noncomputable def splittingType (K E : Type*) [Field K] [Field E] [Algebra K E]
    (𝔭 : HeightOneSpectrum (𝓞 K)) : Multiset ℕ := by
  classical exact
    if h : Finite (𝔭.asIdeal.primesOver (𝓞 E)) then
      (@Finset.univ _ (@Fintype.ofFinite _ h)).val.map (fun P ↦ P.1.inertiaDeg (𝓞 K))
    else 0

/-- Explicit `Finset.univ` formula for `NumberField.splittingType` in a finite extension of number
fields `E / K`. -/
theorem splittingType_def (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (𝔭 : HeightOneSpectrum (𝓞 K)) :
    splittingType K E 𝔭 =
      (Finset.univ : Finset (𝔭.asIdeal.primesOver (𝓞 E))).val.map
        (fun P ↦ P.1.inertiaDeg (𝓞 K)) := by
  have hfin : Finite (𝔭.asIdeal.primesOver (𝓞 E)) := inferInstance
  rw [splittingType, dite_eq_left hfin]

/-- In the trivial extension `K / K`, every height-one prime ideal has splitting type `{1}`. -/
@[simp, grind =]
theorem splittingType_self (K : Type*) [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    splittingType K K 𝔭 = {1} := by
  rw [splittingType_def]
  have : 𝔭.asIdeal.LiesOver 𝔭.asIdeal := ⟨rfl⟩
  let P₀ : 𝔭.asIdeal.primesOver (𝓞 K) := ⟨𝔭.asIdeal, 𝔭.isPrime, ⟨rfl⟩⟩
  have huniv : (Finset.univ : Finset (𝔭.asIdeal.primesOver (𝓞 K))) = {P₀} := by
    ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (by ext x; exact (P.1.mem_of_liesOver 𝔭.asIdeal x).symm)
  have hsum := Ideal.sum_ramification_inertia_eq_finrank 𝔭.asIdeal (𝓞 K)
  rw [huniv, Finset.sum_singleton, Module.finrank_self] at hsum
  refine (congrArg (fun s : Finset (𝔭.asIdeal.primesOver (𝓞 K)) ↦
    s.val.map (fun P ↦ P.1.inertiaDeg (𝓞 K))) huniv).trans ?_
  rw [Finset.singleton_val, Multiset.map_singleton, Nat.eq_one_of_mul_eq_one_left hsum]

/-- `K`-algebra isomorphisms preserve the splitting-type multiset at every prime of `𝓞 K`. -/
theorem splittingType_congr {K E₁ E₂ : Type*} [Field K] [Field E₁] [Field E₂]
    [Algebra K E₁] [Algebra K E₂] (e : E₁ ≃ₐ[K] E₂) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    splittingType K E₁ 𝔭 = splittingType K E₂ 𝔭 := by
  classical
  let φ : 𝓞 E₁ ≃ₐ[𝓞 K] 𝓞 E₂ := RingOfIntegers.mapAlgEquiv e
  let eOver : 𝔭.asIdeal.primesOver (𝓞 E₁) ≃ 𝔭.asIdeal.primesOver (𝓞 E₂) :=
    { toFun := fun P ↦ ⟨Ideal.comap (φ.symm : 𝓞 E₂ →+* 𝓞 E₁) P.1,
        ⟨Ideal.IsPrime.comap _, Ideal.comap_liesOver P.1 𝔭.asIdeal φ.symm⟩⟩
      invFun := fun Q ↦ ⟨Ideal.comap (φ : 𝓞 E₁ →+* 𝓞 E₂) Q.1,
        ⟨Ideal.IsPrime.comap _, Ideal.comap_liesOver Q.1 𝔭.asIdeal φ⟩⟩
      left_inv := fun P ↦ Subtype.ext (by ext x; simp [Ideal.mem_comap])
      right_inv := fun Q ↦ Subtype.ext (by ext x; simp [Ideal.mem_comap]) }
  have hf : ∀ P : 𝔭.asIdeal.primesOver (𝓞 E₁),
      (eOver P).1.inertiaDeg (𝓞 K) = P.1.inertiaDeg (𝓞 K) := by
    intro P
    have : P.1.IsPrime := P.2.1
    have : P.1.LiesOver 𝔭.asIdeal := P.2.2
    have : (eOver P).1.IsPrime := (eOver P).2.1
    have : (eOver P).1.LiesOver 𝔭.asIdeal := (eOver P).2.2
    let _ := Localization.AtPrime.algebraOfLiesOver 𝔭.asIdeal P.1
    let _ := Localization.AtPrime.algebraOfLiesOver 𝔭.asIdeal (eOver P).1
    rw [Ideal.inertiaDeg_eq 𝔭.asIdeal (eOver P).1, Ideal.inertiaDeg_eq 𝔭.asIdeal P.1]
    exact (Ideal.residueFieldAlgEquiv' 𝔭.asIdeal (eOver P).1 P.1
      φ.symm rfl).toLinearEquiv.finrank_eq
  by_cases hfin1 : Finite (𝔭.asIdeal.primesOver (𝓞 E₁))
  · have hfin2 : Finite (𝔭.asIdeal.primesOver (𝓞 E₂)) := Finite.of_equiv _ eOver
    let _ : Fintype (𝔭.asIdeal.primesOver (𝓞 E₁)) := Fintype.ofFinite _
    let _ : Fintype (𝔭.asIdeal.primesOver (𝓞 E₂)) := Fintype.ofFinite _
    rw [splittingType, splittingType, dite_eq_left hfin1, dite_eq_left hfin2]
    calc (Finset.univ.val.map fun P : 𝔭.asIdeal.primesOver (𝓞 E₁) ↦ P.1.inertiaDeg (𝓞 K))
        = Finset.univ.val.map (fun P ↦ (eOver P).1.inertiaDeg (𝓞 K)) :=
          Multiset.map_congr rfl fun P _ ↦ (hf P).symm
      _ = (Finset.univ.val.map eOver).map (fun Q ↦ Q.1.inertiaDeg (𝓞 K)) := by
          rw [Multiset.map_map, Function.comp_def]
      _ = _ := by rw [Multiset.map_univ_val_equiv]
  · have hfin2 : ¬ Finite (𝔭.asIdeal.primesOver (𝓞 E₂)) :=
      fun hf2 ↦ hfin1 (@Finite.of_equiv _ _ hf2 eOver.symm)
    rw [splittingType, splittingType, dite_eq_right hfin1, dite_eq_right hfin2]

/-- A height-one prime ideal `𝔭` of `𝓞 K` splits completely in a finite extension `E / K` of
number fields (`𝔭 ∈ splittingPrimeSet K E`) if and only if its splitting-type multiset consists
of `[E : K]` copies of `1`. -/
theorem mem_splittingPrimeSet_iff_splittingType_eq_replicate
    {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    𝔭 ∈ splittingPrimeSet K E ↔
      splittingType K E 𝔭 = Multiset.replicate (Module.finrank K E) 1 := by
  rw [mem_splittingPrimeSet_iff, splittingType_def]
  have hsum : ∑ P : 𝔭.asIdeal.primesOver (𝓞 E),
      P.1.ramificationIdx (𝓞 K) * P.1.inertiaDeg (𝓞 K) = Module.finrank K E :=
    (Ideal.sum_ramification_inertia_eq_finrank 𝔭.asIdeal (𝓞 E)).trans
      (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E).symm
  have hncard : (𝔭.asIdeal.primesOver (𝓞 E)).ncard =
      Fintype.card (𝔭.asIdeal.primesOver (𝓞 E)) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [hncard, Multiset.eq_replicate, Multiset.card_map, Finset.card_val, Finset.card_univ]
  refine ⟨fun hcard ↦ ⟨hcard, fun f hf ↦ ?_⟩, fun ⟨hcard, _⟩ ↦ hcard⟩
  obtain ⟨P, -, rfl⟩ := Multiset.mem_map.mp hf
  have hge : ∀ Q : 𝔭.asIdeal.primesOver (𝓞 E),
      1 ≤ Q.1.ramificationIdx (𝓞 K) * Q.1.inertiaDeg (𝓞 K) := fun Q ↦
    Nat.mul_pos (Ideal.ramificationIdx_pos (𝓞 K) Q.1) (Ideal.inertiaDeg_pos Q.1 (𝓞 K))
  have hsum1 : ∑ _Q : 𝔭.asIdeal.primesOver (𝓞 E), 1 =
      ∑ Q : 𝔭.asIdeal.primesOver (𝓞 E), Q.1.ramificationIdx (𝓞 K) * Q.1.inertiaDeg (𝓞 K) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard, hsum]
  have heq := (Finset.sum_eq_sum_iff_of_le fun Q _ ↦ hge Q).mp hsum1 P (Finset.mem_univ P)
  exact Nat.eq_one_of_mul_eq_one_left heq.symm

/-- Two extensions `E₁ / K` and `E₂ / K` are **locally splitting equivalent over `K`** if they
have the same splitting-type multiset at every height-one prime ideal `𝔭` of `𝓞 K`. -/
def IsLocallySplittingEquivalent (K E₁ E₂ : Type*) [Field K] [Field E₁] [Field E₂]
    [Algebra K E₁] [Algebra K E₂] : Prop :=
  ∀ 𝔭 : HeightOneSpectrum (𝓞 K), splittingType K E₁ 𝔭 = splittingType K E₂ 𝔭

/-- Defining unfolding of `NumberField.IsLocallySplittingEquivalent`. -/
theorem isLocallySplittingEquivalent_def (K E₁ E₂ : Type*) [Field K] [Field E₁] [Field E₂]
    [Algebra K E₁] [Algebra K E₂] :
    IsLocallySplittingEquivalent K E₁ E₂ =
      (∀ 𝔭 : HeightOneSpectrum (𝓞 K), splittingType K E₁ 𝔭 = splittingType K E₂ 𝔭) :=
  (rfl)

/-- Unfolding equivalence characterizing `NumberField.IsLocallySplittingEquivalent`. -/
@[simp, grind =]
theorem isLocallySplittingEquivalent_iff {K E₁ E₂ : Type*} [Field K] [Field E₁] [Field E₂]
    [Algebra K E₁] [Algebra K E₂] :
    IsLocallySplittingEquivalent K E₁ E₂ ↔
      ∀ 𝔭 : HeightOneSpectrum (𝓞 K), splittingType K E₁ 𝔭 = splittingType K E₂ 𝔭 :=
  (Iff.rfl)

/-- Local splitting equivalence over `K` is reflexive. -/
theorem IsLocallySplittingEquivalent.refl (K E : Type*) [Field K] [Field E] [Algebra K E] :
    IsLocallySplittingEquivalent K E E :=
  fun _ ↦ rfl

/-- Local splitting equivalence over `K` is symmetric. -/
@[symm]
theorem IsLocallySplittingEquivalent.symm {K E₁ E₂ : Type*} [Field K] [Field E₁] [Field E₂]
    [Algebra K E₁] [Algebra K E₂] (h : IsLocallySplittingEquivalent K E₁ E₂) :
    IsLocallySplittingEquivalent K E₂ E₁ :=
  fun 𝔭 ↦ (h 𝔭).symm

/-- Local splitting equivalence over `K` is transitive. -/
@[trans]
theorem IsLocallySplittingEquivalent.trans {K E₁ E₂ E₃ : Type*} [Field K]
    [Field E₁] [Field E₂] [Field E₃] [Algebra K E₁] [Algebra K E₂] [Algebra K E₃]
    (h₁₂ : IsLocallySplittingEquivalent K E₁ E₂) (h₂₃ : IsLocallySplittingEquivalent K E₂ E₃) :
    IsLocallySplittingEquivalent K E₁ E₃ :=
  fun 𝔭 ↦ (h₁₂ 𝔭).trans (h₂₃ 𝔭)

/-- Any `K`-algebra isomorphism induces local splitting equivalence over `K`. -/
theorem isLocallySplittingEquivalent_of_algEquiv {K E₁ E₂ : Type*} [Field K] [Field E₁] [Field E₂]
    [Algebra K E₁] [Algebra K E₂] (e : E₁ ≃ₐ[K] E₂) :
    IsLocallySplittingEquivalent K E₁ E₂ :=
  splittingType_congr e

end Defs

/-! ### Relative Gassmann characterization over arbitrary base number fields -/

section RelativeGassmann

private def orbitRelQuotientQuotientEquiv {D X : Type*} [Group D] [MulAction D X]
    (I : Subgroup D) [I.Normal] :
    orbitRel.Quotient (D ⧸ I) (orbitRel.Quotient I X) ≃ orbitRel.Quotient D X where
  toFun := Quotient.lift (Quotient.lift (fun x ↦ (Quotient.mk'' x : orbitRel.Quotient D X))
    fun a b hab ↦ Quotient.sound' (MulAction.orbitRel_apply.mpr
      (let ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hab; ⟨g.1, hg⟩))) fun ω₁ ω₂ hω ↦ by
    induction ω₁ using Quotient.inductionOn' with | h x₁ => ?_
    induction ω₂ using Quotient.inductionOn' with | h x₂ => ?_
    obtain ⟨q, hq⟩ := MulAction.orbitRel_apply.mp hω
    induction q using QuotientGroup.induction_on with | H d => ?_
    obtain ⟨i, hi⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' hq)
    have hi' : i.1 • x₁ = d • x₂ := hi
    exact Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨i.1⁻¹ * d, by
      change (i.1⁻¹ * d) • x₂ = x₁
      rw [mul_smul, ← hi', inv_smul_smul]⟩)
  invFun := Quotient.lift (fun x ↦ Quotient.mk'' (Quotient.mk'' x : orbitRel.Quotient I X))
    fun a b hab ↦ by
      obtain ⟨d, rfl⟩ := MulAction.orbitRel_apply.mp hab
      exact Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨(d : D ⧸ I), rfl⟩)
  left_inv q := by
    induction q using Quotient.inductionOn' with | h ω => ?_
    induction ω using Quotient.inductionOn' with | h x => rfl
  right_inv q := by
    induction q using Quotient.inductionOn' with | h x => rfl

private lemma orbitRelQuotientQuotientEquiv_mk {D X : Type*} [Group D] [MulAction D X]
    (I : Subgroup D) [I.Normal] (x : X) :
    orbitRelQuotientQuotientEquiv I (Quotient.mk'' (Quotient.mk'' x)) = Quotient.mk'' x :=
  (rfl)

private lemma card_orbit_quotientGroup_orbitRelQuotient {G : Type*} [Group G] [Finite G]
    (D H : Subgroup G) (I : Subgroup D) [hIN : I.Normal] (x : G ⧸ H) :
    Nat.card (orbitRel.Quotient.orbit (Quotient.mk'' (Quotient.mk'' x :
        orbitRel.Quotient I (G ⧸ H)) : orbitRel.Quotient (D ⧸ I) (orbitRel.Quotient I (G ⧸ H)))) *
      Nat.card (orbit I x) = Nat.card (orbit D x) := by
  classical
  let _ := Fintype.ofFinite G
  induction x using QuotientGroup.induction_on with | H τ => ?_
  let x₀ : G ⧸ H := τ
  let ω₀ : orbitRel.Quotient I (G ⧸ H) := Quotient.mk'' x₀
  let _ := Fintype.ofFinite (orbit (D ⧸ I) ω₀)
  let toOrbQ : orbit D x₀ → orbit (D ⧸ I) ω₀ := fun y ↦
    ⟨Quotient.mk'' y.1, by
      obtain ⟨d, hd⟩ := MulAction.mem_orbit_iff.mp y.2
      exact MulAction.mem_orbit_iff.mpr ⟨(d : D ⧸ I), by rw [← hd]; rfl⟩⟩
  have hfib : ∀ α : orbit (D ⧸ I) ω₀, Nat.card {y : orbit D x₀ // toOrbQ y = α} =
      Nat.card (orbit I x₀) := by
    rintro ⟨ω, hω⟩
    obtain ⟨q, rfl⟩ := MulAction.mem_orbit_iff.mp hω
    induction q using QuotientGroup.induction_on with | H d => ?_
    refine Nat.card_congr
      { toFun := fun y ↦ ⟨d⁻¹ • y.1.1, by
          obtain ⟨i, hi⟩ := MulAction.orbitRel_apply.mp
            (Quotient.exact' (congrArg Subtype.val y.2))
          have hi' : (i : D) • (d • x₀) = y.1.1 := hi
          exact MulAction.mem_orbit_iff.mpr ⟨⟨d⁻¹ * (i : D) * d, by
            simpa [mul_assoc] using hIN.conj_mem (i : D) i.2 d⁻¹⟩, by
            change (d⁻¹ * (i : D) * d) • x₀ = d⁻¹ • y.1.1
            rw [mul_smul, mul_smul, hi']⟩⟩
        invFun := fun z ↦ ⟨⟨d • z.1, by
          obtain ⟨i, hi⟩ := MulAction.orbitRel_apply.mp z.2
          have hi' : (i : D) • x₀ = z.1 := hi
          exact MulAction.mem_orbit_iff.mpr
            ⟨d * (i : D), by rw [← hi', mul_smul]⟩⟩,
          Subtype.ext <| Quotient.sound' <| by
            obtain ⟨i, hi⟩ := MulAction.mem_orbit_iff.mp z.2
            have hi' : (i : D) • x₀ = z.1 := hi
            refine MulAction.orbitRel_apply.mpr
              ⟨⟨d * (i : D) * d⁻¹, hIN.conj_mem (i : D) i.2 d⟩, ?_⟩
            change (d * (i : D) * d⁻¹) • (d • x₀) = d • z.1
            rw [← hi', mul_smul, mul_smul, inv_smul_smul]⟩
        left_inv := fun y ↦ Subtype.ext (Subtype.ext (smul_inv_smul d y.1.1))
        right_inv := fun z ↦ Subtype.ext (inv_smul_smul d z.1) }
  rw [orbitRel.Quotient.orbit_mk, ← Nat.card_congr (Equiv.sigmaFiberEquiv toOrbQ),
    Nat.card_sigma, Finset.sum_congr rfl fun α _ ↦ hfib α, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]

section CosetCycleType

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

/-- The full cycle-length multiset of left translation by `g ∈ Gal(M / K)` on the coset space
`Gal(M / K) ⧸ E.fixingSubgroup` (including fixed cosets as `1`-cycles). -/
noncomputable def cosetFullCycleType (E : IntermediateField K M) (g : M ≃ₐ[K] M) : Multiset ℕ := by
  classical exact (toPerm g : Equiv.Perm ((M ≃ₐ[K] M) ⧸ E.fixingSubgroup)).fullCycleType

/-- Defining unfolding of `NumberField.cosetFullCycleType`. -/
theorem cosetFullCycleType_def (E : IntermediateField K M) (g : M ≃ₐ[K] M) :
    cosetFullCycleType E g = by
      classical exact (toPerm g : Equiv.Perm ((M ≃ₐ[K] M) ⧸ E.fixingSubgroup)).fullCycleType :=
  (rfl)

end CosetCycleType

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra K M] [IsGalois K M]

private lemma fullCycleType_frobenius_orbitRelQuotient_eq_splittingType
    (𝔭 : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal]
    (E : IntermediateField K M)
    [Fintype (orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
      ((M ≃ₐ[K] M) ⧸ E.fixingSubgroup))]
    [DecidableEq (orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
      ((M ≃ₐ[K] M) ⧸ E.fixingSubgroup))]
    {σ : M ≃ₐ[K] M} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    (toPerm (QuotientGroup.mk' (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
      (⟨σ, hσ.mem_stabilizer⟩ : stabilizer (M ≃ₐ[K] M) Q)) :
        Equiv.Perm (orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
          ((M ≃ₐ[K] M) ⧸ E.fixingSubgroup))).fullCycleType =
      splittingType K E 𝔭 := by
  classical
  have hQmax : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q 𝔭.asIdeal
  let I : Subgroup (stabilizer (M ≃ₐ[K] M) Q) := Q.inertia (stabilizer (M ≃ₐ[K] M) Q)
  let σD : stabilizer (M ≃ₐ[K] M) Q := ⟨σ, hσ.mem_stabilizer⟩
  let qσ : stabilizer (M ≃ₐ[K] M) Q ⧸ I := QuotientGroup.mk' I σD
  have hzpow : Subgroup.zpowers qσ = ⊤ := by
    apply Subgroup.comap_injective (QuotientGroup.mk'_surjective I)
    rw [← MonoidHom.map_zpowers (QuotientGroup.mk' I) σD, Subgroup.comap_top,
      Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    exact Ideal.zpowers_sup_inertia_eq_top_of_isArithFrobAt Q hσ
  have horb_eq : ∀ ω : orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
      ((M ≃ₐ[K] M) ⧸ E.fixingSubgroup),
      orbit (Subgroup.zpowers qσ) ω =
        orbit (stabilizer (M ≃ₐ[K] M) Q ⧸ Q.inertia (stabilizer (M ≃ₐ[K] M) Q)) ω := by
    intro ω
    rw [hzpow]
    ext ω'
    simp only [MulAction.mem_orbit_iff, Subgroup.smul_def]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g.1, hg⟩, fun ⟨g, hg⟩ ↦ ⟨⟨g, Subgroup.mem_top g⟩, hg⟩⟩
  change (toPerm qσ : _).fullCycleType = _
  rw [MulAction.fullCycleType_toPerm_eq_map_card_orbit,
    TauCeti.map_card_orbit_eq_of_orbit_eq horb_eq]
  have hE : splittingType K E 𝔭 = splittingType K ↥(fixedField E.fixingSubgroup) 𝔭 :=
    congrArg (fun F : IntermediateField K M ↦ splittingType K F 𝔭)
      (IsGalois.fixedField_fixingSubgroup E).symm
  rw [hE, splittingType_def]
  let e1 := orbitRelQuotientQuotientEquiv (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
    (X := (M ≃ₐ[K] M) ⧸ E.fixingSubgroup)
  let e2 := Ideal.orbitQuotientEquivPrimesOver 𝔭.asIdeal Q E.fixingSubgroup
    (𝓞 ↥(fixedField E.fixingSubgroup))
  let e := e1.trans e2
  have hcard : ∀ α : orbitRel.Quotient
      (stabilizer (M ≃ₐ[K] M) Q ⧸ Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
      (orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
        ((M ≃ₐ[K] M) ⧸ E.fixingSubgroup)),
      Nat.card α.orbit = (e α).1.inertiaDeg (𝓞 K) := by
    intro α
    induction α using Quotient.inductionOn' with | h ω => ?_
    induction ω using Quotient.inductionOn' with | h x => ?_
    have hex : e (Quotient.mk'' (Quotient.mk'' x)) =
        Ideal.primesOverOfCoset 𝔭.asIdeal Q E.fixingSubgroup
          (𝓞 ↥(fixedField E.fixingSubgroup)) x := by
      change e2 (e1 (Quotient.mk'' (Quotient.mk'' x))) = _
      rw [orbitRelQuotientQuotientEquiv_mk, Ideal.orbitQuotientEquivPrimesOver_mk]
    rw [hex]
    have hmul := card_orbit_quotientGroup_orbitRelQuotient (stabilizer (M ≃ₐ[K] M) Q)
      E.fixingSubgroup (Q.inertia (stabilizer (M ≃ₐ[K] M) Q)) x
    have hD := Ideal.card_orbit_stabilizer_coset 𝔭.asIdeal Q E.fixingSubgroup
      (𝓞 ↥(fixedField E.fixingSubgroup)) x
    induction x using QuotientGroup.induction_on with | H τ => ?_
    have horbI : orbit (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
        ((τ : M ≃ₐ[K] M) : (M ≃ₐ[K] M) ⧸ E.fixingSubgroup) =
        orbit (Q.inertia (M ≃ₐ[K] M)) ((τ : M ≃ₐ[K] M) : (M ≃ₐ[K] M) ⧸ E.fixingSubgroup) := by
      ext y
      simp only [MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i.1.1, Ideal.coe_mem_inertia.mpr i.2⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        have hmemD : i.1 ∈ stabilizer (M ≃ₐ[K] M) Q := Q.inertia_le_stabilizer i.2
        exact ⟨⟨⟨i.1, hmemD⟩, Ideal.coe_mem_inertia.mp i.2⟩, rfl⟩
    have hI : Nat.card (orbit (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
        ((τ : M ≃ₐ[K] M) : (M ≃ₐ[K] M) ⧸ E.fixingSubgroup)) =
        (Ideal.primesOverOfCoset 𝔭.asIdeal Q E.fixingSubgroup
          (𝓞 ↥(fixedField E.fixingSubgroup))
            (τ : (M ≃ₐ[K] M) ⧸ E.fixingSubgroup)).1.ramificationIdx (𝓞 K) := by
      rw [horbI, Subgroup.card_orbit_quotientGroup_mk, Ideal.coe_primesOverOfCoset_mk,
        Q.ramificationIdx_under_smul_eq_relIndex_inertia E.fixingSubgroup
          (𝓞 ↥(fixedField E.fixingSubgroup)) τ⁻¹]
    rw [hI, hD, mul_comm] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Ideal.ramificationIdx_pos (𝓞 K) _) hmul
  calc (Finset.univ.val.map fun α ↦ Nat.card α.orbit)
      = Finset.univ.val.map (fun α ↦ (e α).1.inertiaDeg (𝓞 K)) :=
        Multiset.map_congr rfl fun α _ ↦ hcard α
    _ = (Finset.univ.val.map e).map (fun P ↦ P.1.inertiaDeg (𝓞 K)) := by
        rw [Multiset.map_map, Function.comp_def]
    _ = _ := by rw [Multiset.map_univ_val_equiv]

omit [IsGalois K M] in
/-- Almost conjugacy of fixing subgroups in `Gal(M / K)` is equivalent to equality of
`cosetFullCycleType` for every `g ∈ Gal(M / K)`. -/
theorem almostConjugate_iff_forall_cosetFullCycleType_eq (E₁ E₂ : IntermediateField K M) :
    E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup ↔
      ∀ g : M ≃ₐ[K] M, cosetFullCycleType E₁ g = cosetFullCycleType E₂ g := by
  classical
  rw [Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq]
  have hpow (E : IntermediateField K M) (g : M ≃ₐ[K] M) (m : ℕ) :
      (toPerm g : Equiv.Perm ((M ≃ₐ[K] M) ⧸ E.fixingSubgroup)) ^ m = toPerm (g ^ m) := by
    rw [← toPermHom_apply, ← map_pow, toPermHom_apply]
  have hfix (E : IntermediateField K M) (g : M ≃ₐ[K] M) :
      fixedBy ((M ≃ₐ[K] M) ⧸ E.fixingSubgroup)
        (toPerm g : Equiv.Perm ((M ≃ₐ[K] M) ⧸ E.fixingSubgroup)) =
        fixedBy ((M ≃ₐ[K] M) ⧸ E.fixingSubgroup) g := by
    ext x
    simp [mem_fixedBy]
  constructor
  · intro h g
    rw [cosetFullCycleType_def, cosetFullCycleType_def]
    exact (_root_.Equiv.Perm.fullCycleType_eq_iff_forall_natCard_fixedBy_pow_eq _ _).mpr
      fun m _ ↦ by rw [hpow, hpow, hfix, hfix]; exact h (g ^ m)
  · intro h g
    have hg := h g
    rw [cosetFullCycleType_def, cosetFullCycleType_def] at hg
    have hg1 := (_root_.Equiv.Perm.fullCycleType_eq_iff_forall_natCard_fixedBy_pow_eq _ _).mp
      hg 1 zero_lt_one
    simpa only [pow_one, hfix] using hg1

omit [IsGalois K M] in
/-- Explicit `Equiv.Perm.fullCycleType` spelling of
`NumberField.almostConjugate_iff_forall_cosetFullCycleType_eq`. -/
theorem almostConjugate_iff_forall_fullCycleType_eq (E₁ E₂ : IntermediateField K M) :
    E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup ↔
      ∀ g : M ≃ₐ[K] M, by
        classical exact
          (toPerm g : Equiv.Perm ((M ≃ₐ[K] M) ⧸ E₁.fixingSubgroup)).fullCycleType =
            (toPerm g : Equiv.Perm ((M ≃ₐ[K] M) ⧸ E₂.fixingSubgroup)).fullCycleType :=
  almostConjugate_iff_forall_cosetFullCycleType_eq E₁ E₂

/-- **Gassmann's ramified local splitting theorem**: if `E₁` and `E₂` have almost-conjugate
fixing subgroups in `Gal(M / K)`, then `E₁` and `E₂` are locally splitting equivalent over `K`
at *every* height-one prime ideal `𝔭` of `𝓞 K` (including ramified primes). -/
theorem isLocallySplittingEquivalent_of_almostConjugate {E₁ E₂ : IntermediateField K M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    IsLocallySplittingEquivalent K E₁ E₂ := by
  classical
  intro 𝔭
  obtain ⟨⟨Q, hQprime, hQover⟩⟩ := (inferInstance : Nonempty (𝔭.asIdeal.primesOver (𝓞 M)))
  have : Q.IsPrime := hQprime
  have : Q.LiesOver 𝔭.asIdeal := hQover
  have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q hQne
  let _ : Fintype (orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
      ((M ≃ₐ[K] M) ⧸ E₁.fixingSubgroup)) := Fintype.ofFinite _
  let _ : Fintype (orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
      ((M ≃ₐ[K] M) ⧸ E₂.fixingSubgroup)) := Fintype.ofFinite _
  rw [← fullCycleType_frobenius_orbitRelQuotient_eq_splittingType 𝔭 Q E₁ hσ,
    ← fullCycleType_frobenius_orbitRelQuotient_eq_splittingType 𝔭 Q E₂ hσ]
  refine (_root_.Equiv.Perm.fullCycleType_eq_iff_forall_natCard_fixedBy_pow_eq _ _).mpr fun m _ ↦ ?_
  have hfixD : ∀ d : stabilizer (M ≃ₐ[K] M) Q,
      Nat.card (fixedBy ((M ≃ₐ[K] M) ⧸ E₁.fixingSubgroup) d) =
        Nat.card (fixedBy ((M ≃ₐ[K] M) ⧸ E₂.fixingSubgroup) d) :=
    fun d ↦ Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq.mp h d.1
  let qσ := QuotientGroup.mk' (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
    (⟨σ, hσ.mem_stabilizer⟩ : stabilizer (M ≃ₐ[K] M) Q)
  have hpow1 : (toPerm qσ : Equiv.Perm (orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
      ((M ≃ₐ[K] M) ⧸ E₁.fixingSubgroup))) ^ m = toPerm (qσ ^ m) := by
    rw [← toPermHom_apply, ← map_pow, toPermHom_apply]
  have hpow2 : (toPerm qσ : Equiv.Perm (orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
      ((M ≃ₐ[K] M) ⧸ E₂.fixingSubgroup))) ^ m = toPerm (qσ ^ m) := by
    rw [← toPermHom_apply, ← map_pow, toPermHom_apply]
  have hfix1 : fixedBy (orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
      ((M ≃ₐ[K] M) ⧸ E₁.fixingSubgroup))
      (toPerm (qσ ^ m) : Equiv.Perm (orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
        ((M ≃ₐ[K] M) ⧸ E₁.fixingSubgroup))) =
      fixedBy (orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
        ((M ≃ₐ[K] M) ⧸ E₁.fixingSubgroup)) (qσ ^ m) := by
    ext ω; simp [mem_fixedBy]
  have hfix2 : fixedBy (orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
      ((M ≃ₐ[K] M) ⧸ E₂.fixingSubgroup))
      (toPerm (qσ ^ m) : Equiv.Perm (orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
        ((M ≃ₐ[K] M) ⧸ E₂.fixingSubgroup))) =
      fixedBy (orbitRel.Quotient (Q.inertia (stabilizer (M ≃ₐ[K] M) Q))
        ((M ≃ₐ[K] M) ⧸ E₂.fixingSubgroup)) (qσ ^ m) := by
    ext ω; simp [mem_fixedBy]
  change Nat.card (fixedBy _ ((toPerm qσ : Equiv.Perm _) ^ m)) =
    Nat.card (fixedBy _ ((toPerm qσ : Equiv.Perm _) ^ m))
  rw [hpow1, hpow2, hfix1, hfix2]
  exact TauCeti.natCard_fixedBy_orbitRelQuotient_eq hfixD
    (Q.inertia (stabilizer (M ≃ₐ[K] M) Q)) (qσ ^ m)

private lemma cosetFullCycleType_eq_of_hasDirichletDensity_zero
    {E₁ E₂ : IntermediateField K M}
    (h : NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭} 0)
    (g : M ≃ₐ[K] M) :
    cosetFullCycleType E₁ g = cosetFullCycleType E₂ g := by
  classical
  let C := ConjClasses.mk g
  have hC := Chebotarev.hasDirichletDensity_frobeniusPrimeSet K M C
  have hpos : (0 : ℝ) < (Nat.card C.carrier : ℝ) / (Nat.card (M ≃ₐ[K] M) : ℝ) := by
    have h1 : 0 < Nat.card C.carrier := by
      have : Nonempty C.carrier := ⟨⟨g, ConjClasses.mem_carrier_mk⟩⟩
      exact Nat.card_pos
    have h2 : 0 < Nat.card (M ≃ₐ[K] M) := Nat.card_pos
    positivity
  have hnot_sub : ¬ Chebotarev.frobeniusPrimeSet K M C ⊆
      {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭} :=
    fun hsub ↦ hpos.ne' (hC.unique (h.zero_of_subset hsub))
  obtain ⟨𝔭, h𝔭C, h𝔭Z⟩ := Set.not_subset.mp hnot_sub
  rw [Set.mem_ofPred, not_not] at h𝔭Z
  have hm1 := Chebotarev.map_inertiaDeg_eq_fullCycleType_of_mem_frobeniusPrimeSet K M E₁ h𝔭C
  have hm2 := Chebotarev.map_inertiaDeg_eq_fullCycleType_of_mem_frobeniusPrimeSet K M E₂ h𝔭C
  rw [← splittingType_def K E₁ 𝔭] at hm1
  rw [← splittingType_def K E₂ 𝔭] at hm2
  rw [cosetFullCycleType_def, cosetFullCycleType_def]
  exact hm1.symm.trans (h𝔭Z.trans hm2)

/-- **Relative Gassmann theorem** (`List.TFAE` form): for intermediate fields `E₁, E₂` of a finite
Galois extension `M / K` of number fields, the following conditions are equivalent:
1. `E₁.fixingSubgroup` and `E₂.fixingSubgroup` are almost conjugate in `Gal(M / K)`;
2. every `g ∈ Gal(M / K)` acts with the same full cycle type on `Gal(M / K) ⧸ Gal(M / E₁)` and on
   `Gal(M / K) ⧸ Gal(M / E₂)`;
3. `E₁` and `E₂` are locally splitting equivalent over `K` at all height-one primes (including
   ramified primes);
4. the exceptional set `{𝔭 | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭}` is finite;
5. the exceptional set `{𝔭 | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭}` has Dirichlet density
   `0`. -/
theorem gassmann_tfae (E₁ E₂ : IntermediateField K M) :
    [E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup,
      ∀ g : M ≃ₐ[K] M, cosetFullCycleType E₁ g = cosetFullCycleType E₂ g,
      IsLocallySplittingEquivalent K E₁ E₂,
      {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭}.Finite,
      NumberField.Set.HasDirichletDensity
        {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭} 0].TFAE := by
  tfae_have 1 ↔ 2 := almostConjugate_iff_forall_cosetFullCycleType_eq E₁ E₂
  tfae_have 1 → 3 := isLocallySplittingEquivalent_of_almostConjugate
  tfae_have 3 → 4 := fun h ↦ by
    have hempty :
        {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun 𝔭 hne ↦ hne (h 𝔭)
    rw [hempty]
    exact Set.finite_empty
  tfae_have 4 → 5 := NumberField.Set.hasDirichletDensity_of_finite
  tfae_have 5 → 2 := cosetFullCycleType_eq_of_hasDirichletDensity_zero
  tfae_finish

/-- Two intermediate fields of `M / K` have almost-conjugate fixing subgroups if and only if they
are locally splitting equivalent over `K`. -/
theorem almostConjugate_iff_isLocallySplittingEquivalent (E₁ E₂ : IntermediateField K M) :
    E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup ↔
      IsLocallySplittingEquivalent K E₁ E₂ :=
  (gassmann_tfae E₁ E₂).out 1 3

/-- Two intermediate fields of `M / K` have almost-conjugate fixing subgroups if and only if the
set of primes of `𝓞 K` at which their splitting types differ is finite (in which case it is
empty). -/
theorem almostConjugate_iff_splittingType_ne_finite (E₁ E₂ : IntermediateField K M) :
    E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup ↔
      {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭}.Finite :=
  (gassmann_tfae E₁ E₂).out 1 4

/-- Two intermediate fields of `M / K` have almost-conjugate fixing subgroups if and only if the
set of primes of `𝓞 K` at which their splitting types differ has Dirichlet density `0`. -/
theorem almostConjugate_iff_hasDirichletDensity_splittingType_ne_zero
    (E₁ E₂ : IntermediateField K M) :
    E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup ↔
      NumberField.Set.HasDirichletDensity
        {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 ≠ splittingType K E₂ 𝔭} 0 :=
  (gassmann_tfae E₁ E₂).out 1 5

end RelativeGassmann


/-! ### Degree and normal-closure invariants of almost-conjugate subfields -/

section ArbitraryBase

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra K M] [IsGalois K M]

/-- Intermediate fields with almost-conjugate fixing subgroups in `Gal(M / K)` have equal relative
degrees `[E₁ : K] = [E₂ : K]`. -/
theorem finrank_eq_of_almostConjugate {E₁ E₂ : IntermediateField K M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    Module.finrank K E₁ = Module.finrank K E₂ := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.finrank_eq_fixingSubgroup_index, h.index_eq]

/-- Intermediate fields with almost-conjugate fixing subgroups in `Gal(M / K)` have equal absolute
degrees `[E₁ : ℚ] = [E₂ : ℚ]`. -/
theorem finrank_rat_eq_of_almostConjugate {E₁ E₂ : IntermediateField K M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    Module.finrank ℚ E₁ = Module.finrank ℚ E₂ := by
  rw [← Module.finrank_mul_finrank ℚ K E₁, ← Module.finrank_mul_finrank ℚ K E₂,
    finrank_eq_of_almostConjugate h]

/-- Intermediate fields with almost-conjugate fixing subgroups in `Gal(M / K)` have identical
normal closures in `M`. -/
theorem normalClosure_eq_of_almostConjugate {E₁ E₂ : IntermediateField K M}
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    normalClosure K E₁ M = normalClosure K E₂ M := by
  have hloc := isLocallySplittingEquivalent_of_almostConjugate h
  have hspl : splittingPrimeSet K E₁ = splittingPrimeSet K E₂ := by
    ext 𝔭
    rw [mem_splittingPrimeSet_iff_splittingType_eq_replicate,
      mem_splittingPrimeSet_iff_splittingType_eq_replicate, hloc 𝔭,
      finrank_eq_of_almostConjugate h]
  rw [bauer_eq_iff_eq, splittingPrimeSet_normalClosure, splittingPrimeSet_normalClosure, hspl]

/-- If `E₁ / K` is normal and `E₁, E₂` have almost-conjugate fixing subgroups in `Gal(M / K)`,
then `E₁ = E₂`. -/
theorem eq_of_almostConjugate_of_normal {E₁ E₂ : IntermediateField K M} [Normal K E₁]
    (h : E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup) :
    E₁ = E₂ := by
  have hnc := normalClosure_eq_of_almostConjugate h
  rw [IntermediateField.normalClosure_of_normal] at hnc
  have hle : E₂ ≤ E₁ := hnc.symm ▸ IntermediateField.le_normalClosure E₂
  exact (eq_of_le_of_finrank_eq hle (finrank_eq_of_almostConjugate h).symm).symm

end ArbitraryBase

end NumberField

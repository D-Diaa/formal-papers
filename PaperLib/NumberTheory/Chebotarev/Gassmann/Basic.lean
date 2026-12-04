module

public import TauCeti.GroupTheory.AlmostConjugate
public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.SplittingType

import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Gassmann Triples, Splitting Types, and Arithmetic Equivalence Foundations

This module develops the group-theoretic and arithmetic foundations of Gassmann equivalence
(`Subgroup.AlmostConjugate`) and arithmetic equivalence of number fields
(`NumberField.Chebotarev.AreArithmeticallyEquivalent`), including divisor-weighted multiset
uniqueness, permutation full-cycle-type recovery from power fixed-point counts, normal-core
invariance and normal rigidity of almost-conjugate subgroups, prime splitting-type multisets, and
basic invariance properties of arithmetic equivalence.

## Main declarations

* `Multiset.eq_of_zero_notMem_of_forall_sum_divisors_mul_count_eq`: finite multisets of positive
  natural numbers are uniquely determined by their divisor-weighted multiplicity sums.
* `Equiv.Perm.natCard_fixedBy_pow_eq_sum_divisors_fullCycleType`,
  `Equiv.Perm.fullCycleType_eq_iff_forall_natCard_fixedBy_pow_eq`: fixed-point counts of positive
  powers of a permutation expand as divisor sums of full cycle-type multiplicities and uniquely
  determine the full cycle type.
* `Subgroup.AlmostConjugate.normalCore_eq`,
  `Subgroup.AlmostConjugate.setOf_exists_conj_mem_eq`,
  `Subgroup.almostConjugate_iff_eq_of_normal`: almost-conjugate subgroups of a finite group have
  identical normal cores and conjugate unions, and a normal subgroup is almost conjugate only to
  itself.
* `NumberField.Chebotarev.splittingType`, `NumberField.Chebotarev.AreArithmeticallyEquivalent`:
  prime splitting-type multisets and arithmetic equivalence of number-field extensions, together
  with positivity, unramified sum, equivalence-relation, $K$-algebra isomorphism, degree, and
  splitting-type density invariance APIs.
-/

public section

open scoped NumberField
open IsDedekindDomain (HeightOneSpectrum)

/-! ### Divisor-weighted multiset uniqueness and full cycle-type recovery -/

namespace Multiset

/-- Finite multisets of positive natural numbers ($0 \notin \mu_i$) are uniquely determined by
their divisor-weighted multiplicity sums $\sum_{d \mid m} d \cdot \mathrm{mult}_{\mu_i}(d)$ over
all positive integers $m \ge 1$. -/
theorem eq_of_zero_notMem_of_forall_sum_divisors_mul_count_eq {μ₁ μ₂ : Multiset ℕ}
    (h₁ : 0 ∉ μ₁) (h₂ : 0 ∉ μ₂)
    (hsum : ∀ m : ℕ, 0 < m →
      ∑ d ∈ m.divisors, d * μ₁.count d = ∑ d ∈ m.divisors, d * μ₂.count d) :
    μ₁ = μ₂ := by
  rw [Multiset.ext]
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Multiset.count_eq_zero.mpr h₁, Multiset.count_eq_zero.mpr h₂]
    · have hmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩
      have heq := hsum m hm
      rw [← Finset.add_sum_erase _ _ hmem,
        ← Finset.add_sum_erase (a := m) m.divisors (fun d ↦ d * μ₂.count d) hmem] at heq
      have herase : ∑ d ∈ m.divisors.erase m, d * μ₁.count d =
          ∑ d ∈ m.divisors.erase m, d * μ₂.count d := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        obtain ⟨hd_ne, hd_div⟩ := Finset.mem_erase.mp hd
        have hd_lt : d < m :=
          lt_of_le_of_ne (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd_div)) hd_ne
        rw [ih d hd_lt]
      rw [herase] at heq
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel heq)

end Multiset

namespace Equiv.Perm

section FixedPointsCycleType

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- For a permutation $\alpha$ of a finite type $X$ and any integer $m \ge 1$, the number of points
fixed by $\alpha^m$ equals the divisor-weighted multiplicity sum
$\sum_{d \mid m} d \cdot \mathrm{mult}_{\mu(\alpha)}(d)$ of the full cycle type $\mu(\alpha)$. -/
theorem natCard_fixedBy_pow_eq_sum_divisors_fullCycleType (α : Equiv.Perm X) {m : ℕ}
    (hm : 0 < m) :
    Nat.card (MulAction.fixedBy X (α ^ m)) =
      ∑ d ∈ m.divisors, d * α.fullCycleType.count d := by
  classical
  let Q := MulAction.orbitRel.Quotient (Subgroup.zpowers α) X
  let π : X → Q := Quotient.mk _
  have hcard_orb (x : X) : Nat.card (π x).orbit = Function.minimalPeriod α x := by
    rw [MulAction.orbitRel.Quotient.orbit_mk, Nat.card_coe_set_eq, ← ncard_setOf_sameCycle]
    congr 1
    ext y
    exact (sameCycle_iff_mem_orbit_zpowers α).symm
  have hfix (x : X) : (α ^ m) x = x ↔ Nat.card (π x).orbit ∈ m.divisors := by
    rw [hcard_orb, Nat.mem_divisors, and_iff_left hm.ne',
      ← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, Function.IsFixedPt,
      ← Equiv.Perm.coe_pow]
  have hcount : Nat.card (MulAction.fixedBy X (α ^ m)) =
      (Finset.univ.filter fun x : X ↦ Nat.card (π x).orbit ∈ m.divisors).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    simpa only [MulAction.mem_fixedBy, Equiv.Perm.smul_def] using hfix x
  rw [hcount, Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ.filter
      fun ω : Q ↦ Nat.card ω.orbit ∈ m.divisors) (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx)]
  have hfib : ∑ ω ∈ Finset.univ.filter (fun ω : Q ↦ Nat.card ω.orbit ∈ m.divisors),
        ∑ x ∈ (Finset.univ.filter fun x : X ↦ Nat.card (π x).orbit ∈ m.divisors) with π x = ω, 1 =
      ∑ ω ∈ Finset.univ.filter (fun ω : Q ↦ Nat.card ω.orbit ∈ m.divisors), Nat.card ω.orbit := by
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hω' : Nat.card ω.orbit ∈ m.divisors := (Finset.mem_filter.mp hω).2
    rw [Finset.filter_filter, Finset.sum_const, smul_eq_mul, mul_one,
      ← MulAction.orbitRel.Quotient.card_filter_quotient_mk ω]
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    have hπx : π x = ω := h
    rw [hπx]
    exact hω'
  rw [hfib, ← Finset.sum_fiberwise_of_maps_to (g := fun ω : Q ↦ Nat.card ω.orbit)
    (fun ω hω ↦ (Finset.mem_filter.mp hω).2), fullCycleType_eq_map_card_orbit]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.filter_filter, Multiset.count_map]
  have hfilt : (Finset.univ.filter fun ω : Q ↦ Nat.card ω.orbit ∈ m.divisors ∧
      Nat.card ω.orbit = d) = Finset.univ.filter (fun ω : Q ↦ d = Nat.card ω.orbit) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ hd, h.symm⟩⟩
  rw [hfilt, Finset.sum_congr rfl fun ω hω ↦ (Finset.mem_filter.mp hω).2.symm,
    Finset.sum_const, smul_eq_mul, mul_comm, ← Finset.filter_val, ← Finset.card_val]

/-- Two permutations on finite types have equal full cycle types if and only if all of their
positive powers have equal numbers of fixed points. -/
theorem fullCycleType_eq_iff_forall_natCard_fixedBy_pow_eq
    (α : Equiv.Perm X) (β : Equiv.Perm Y) :
    α.fullCycleType = β.fullCycleType ↔
      ∀ m : ℕ, 0 < m →
        Nat.card (MulAction.fixedBy X (α ^ m)) = Nat.card (MulAction.fixedBy Y (β ^ m)) := by
  refine ⟨fun h m hm ↦ ?_, fun h ↦ ?_⟩
  · rw [natCard_fixedBy_pow_eq_sum_divisors_fullCycleType α hm,
      natCard_fixedBy_pow_eq_sum_divisors_fullCycleType β hm, h]
  · refine Multiset.eq_of_zero_notMem_of_forall_sum_divisors_mul_count_eq
      (fun h0 ↦ (pos_of_mem_fullCycleType h0).ne' rfl)
      (fun h0 ↦ (pos_of_mem_fullCycleType h0).ne' rfl) fun m hm ↦ ?_
    rw [← natCard_fixedBy_pow_eq_sum_divisors_fullCycleType α hm,
      ← natCard_fixedBy_pow_eq_sum_divisors_fullCycleType β hm]
    exact h m hm

end FixedPointsCycleType

end Equiv.Perm

/-! ### Normal-core invariance and normal rigidity of almost-conjugate subgroups -/

namespace Subgroup

section FiniteAlmostConjugate

variable {G : Type*} [Group G] [Finite G] {H₁ H₂ : Subgroup G}

/-- Almost-conjugate subgroups of a finite group have the same normal core
$\mathrm{core}_G(H_1) = \mathrm{core}_G(H_2)$. -/
theorem AlmostConjugate.normalCore_eq (h : H₁.AlmostConjugate H₂) :
    H₁.normalCore = H₂.normalCore := by
  have hmem_core (H : Subgroup G) (x : G) :
      x ∈ H.normalCore ↔
        Nat.card {y : G // y ∈ (ConjClasses.mk x).carrier ∧ y ∈ H} =
          Nat.card (ConjClasses.mk x).carrier := by
    have hsub : x ∈ H.normalCore ↔ (ConjClasses.mk x).carrier ⊆ (H : Set G) := by
      change (∀ g : G, g * x * g⁻¹ ∈ H) ↔ _
      constructor
      · intro hx y hy
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hy
        obtain ⟨g, rfl⟩ := isConj_iff.mp hy.symm
        exact hx g
      · intro hx g
        apply hx
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
        exact isConj_iff.mpr ⟨g⁻¹, by group⟩
    rw [hsub, Nat.card_coe_set_eq]
    have heq : {y : G | y ∈ (ConjClasses.mk x).carrier ∧ y ∈ H} =
        (ConjClasses.mk x).carrier ∩ (H : Set G) := _root_.rfl
    rw [← Set.coe_ofPred, Nat.card_coe_set_eq, heq]
    refine ⟨fun hle ↦ by rw [Set.inter_eq_self_of_subset_left hle], fun hcard ↦ ?_⟩
    have heq_set := Set.eq_of_subset_of_ncard_le Set.inter_subset_left hcard.symm.le
      (Set.toFinite _)
    exact heq_set ▸ Set.inter_subset_right
  ext x
  rw [hmem_core, hmem_core, almostConjugate_iff.mp h (ConjClasses.mk x)]

/-- Almost-conjugate subgroups of a finite group have the same conjugate union
$U_G(H_1) = U_G(H_2)$. -/
theorem AlmostConjugate.setOf_exists_conj_mem_eq (h : H₁.AlmostConjugate H₂) :
    {x : G | ∃ g : G, g * x * g⁻¹ ∈ H₁} = {x : G | ∃ g : G, g * x * g⁻¹ ∈ H₂} := by
  have hmem_union (H : Subgroup G) (x : G) :
      (∃ g : G, g * x * g⁻¹ ∈ H) ↔
        Nat.card {y : G // y ∈ (ConjClasses.mk x).carrier ∧ y ∈ H} ≠ 0 := by
    constructor
    · rintro ⟨g, hg⟩
      have hmem : g * x * g⁻¹ ∈ (ConjClasses.mk x).carrier := by
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
        exact isConj_iff.mpr ⟨g⁻¹, by group⟩
      have : Nonempty {y : G // y ∈ (ConjClasses.mk x).carrier ∧ y ∈ H} :=
        ⟨⟨g * x * g⁻¹, hmem, hg⟩⟩
      exact Nat.card_pos.ne'
    · intro hne
      have hne_emp : Nonempty {y : G // y ∈ (ConjClasses.mk x).carrier ∧ y ∈ H} :=
        not_isEmpty_iff.mp fun _ ↦ hne Nat.card_of_isEmpty
      obtain ⟨⟨y, hyC, hyH⟩⟩ := hne_emp
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hyC
      obtain ⟨g, rfl⟩ := isConj_iff.mp hyC.symm
      exact ⟨g, hyH⟩
  ext x
  simp only [Set.mem_ofPred_eq, hmem_union, almostConjugate_iff.mp h (ConjClasses.mk x)]

/-- In a finite group, a normal subgroup $H_1$ is almost conjugate to $H_2$ if and only if
$H_1 = H_2$. -/
theorem almostConjugate_iff_eq_of_normal [H₁.Normal] :
    H₁.AlmostConjugate H₂ ↔ H₁ = H₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ AlmostConjugate.refl H₁⟩
  have hle : H₁ ≤ H₂ := by
    calc H₁ = H₁.normalCore := H₁.normalCore_eq_self.symm
      _ = H₂.normalCore := h.normalCore_eq
      _ ≤ H₂ := H₂.normalCore_le
  have hset : (H₁ : Set G) = (H₂ : Set G) := by
    refine Set.eq_of_subset_of_ncard_le hle ?_ (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact h.natCard_eq.symm.le
  exact SetLike.coe_injective hset

end FiniteAlmostConjugate

end Subgroup

/-! ### Splitting types and arithmetic equivalence of number fields -/

namespace NumberField.Chebotarev

section SplittingType

variable (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

/-- The splitting type $\mathrm{st}_{E/K}(\mathfrak{p})$ of a height-one prime ideal
$\mathfrak{p}$ of $\mathcal{O}_K$ in a number-field extension $E / K$: the finite multiset of
relative inertia degrees $f(\mathfrak{P} / \mathfrak{p})$ as $\mathfrak{P}$ ranges over the primes
of $\mathcal{O}_E$ lying above $\mathfrak{p}$, retaining multiplicities and parts equal to $1$. -/
noncomputable def splittingType (𝔭 : HeightOneSpectrum (𝓞 K)) : Multiset ℕ := by
  classical
  exact (Finset.univ : Finset (𝔭.asIdeal.primesOver (𝓞 E))).val.map
    (fun P ↦ P.1.inertiaDeg (𝓞 K))

/-- Explicit `Finset.univ` multiset formula for `splittingType`. -/
theorem splittingType_def (𝔭 : HeightOneSpectrum (𝓞 K))
    [Fintype (𝔭.asIdeal.primesOver (𝓞 E))] :
    splittingType K E 𝔭 =
      (Finset.univ : Finset (𝔭.asIdeal.primesOver (𝓞 E))).val.map
        (fun P ↦ P.1.inertiaDeg (𝓞 K)) := by
  dsimp only [splittingType]
  congr!

variable {K E}

/-- Every part of a prime splitting type $\mathrm{st}_{E/K}(\mathfrak{p})$ is strictly positive. -/
theorem pos_of_mem_splittingType {𝔭 : HeightOneSpectrum (𝓞 K)} {d : ℕ}
    (hd : d ∈ splittingType K E 𝔭) : 0 < d := by
  classical
  rw [splittingType_def] at hd
  obtain ⟨P, -, rfl⟩ := Multiset.mem_map.mp hd
  have : P.1.IsPrime := P.2.1
  have : Module.Finite ℤ (𝓞 E) := Module.IsNoetherian.finite ℤ (𝓞 E)
  have : Module.Finite (𝓞 K) (𝓞 E) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 E)
  exact Ideal.inertiaDeg_pos P.1 (𝓞 K)

/-- Zero never occurs as a part of $\mathrm{st}_{E/K}(\mathfrak{p})$. -/
@[simp]
theorem zero_notMem_splittingType (𝔭 : HeightOneSpectrum (𝓞 K)) :
    0 ∉ splittingType K E 𝔭 :=
  fun h0 ↦ (pos_of_mem_splittingType h0).ne' rfl

/-- At a height-one prime $\mathfrak{p}$ of $\mathcal{O}_K$ unramified in $E$, the parts of the
splitting type $\mathrm{st}_{E/K}(\mathfrak{p})$ sum to the extension degree $[E : K]$. -/
theorem sum_splittingType_of_isUnramified {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hur : 𝔭 ∉ ramifiedPrimes K E) :
    (splittingType K E 𝔭).sum = Module.finrank K E := by
  classical
  have : Module.Finite ℤ (𝓞 E) := Module.IsNoetherian.finite ℤ (𝓞 E)
  have : Module.Finite (𝓞 K) (𝓞 E) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 E)
  have : Module.Flat (𝓞 K) (𝓞 E) := inferInstance
  rw [mem_ramifiedPrimes_iff, not_not] at hur
  rw [splittingType_def, Finset.sum_map_val]
  calc ∑ P : 𝔭.asIdeal.primesOver (𝓞 E), P.1.inertiaDeg (𝓞 K)
      = ∑ P : 𝔭.asIdeal.primesOver (𝓞 E),
          P.1.ramificationIdx (𝓞 K) * P.1.inertiaDeg (𝓞 K) := by
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        have : P.1.IsPrime := P.2.1
        have : P.1.LiesOver 𝔭.asIdeal := P.2.2
        have : Algebra.IsUnramifiedAt (𝓞 K) P.1 := hur P.1
        rw [Ideal.ramificationIdx_eq_one_of_isUnramifiedAt, one_mul]
    _ = Module.finrank (𝓞 K) (𝓞 E) := Ideal.sum_ramification_inertia_eq_finrank 𝔭.asIdeal (𝓞 E)
    _ = Module.finrank K E := (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E).symm

variable (K) in
/-- Over the trivial extension $K / K$, every prime has splitting type $\{1\}$. -/
@[simp, grind =]
theorem splittingType_self (𝔭 : HeightOneSpectrum (𝓞 K)) :
    splittingType K K 𝔭 = {1} := by
  classical
  let P₀ : 𝔭.asIdeal.primesOver (𝓞 K) :=
    ⟨𝔭.asIdeal, 𝔭.isPrime, ⟨by simp [Ideal.under_def]⟩⟩
  let S : Finset (𝔭.asIdeal.primesOver (𝓞 K)) := Finset.univ
  have hS : S = {P₀} := by
    ext P
    simp only [S, Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Subtype.ext
    have hlo := P.2.2.over
    simpa [P₀, Ideal.under_def] using hlo.symm
  rw [splittingType_def]
  change S.val.map (fun P ↦ P.1.inertiaDeg (𝓞 K)) = {1}
  rw [hS, Finset.singleton_val, Multiset.map_singleton]
  have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have : 𝔭.asIdeal.LiesOver 𝔭.asIdeal := P₀.2.2
  change {𝔭.asIdeal.inertiaDeg (𝓞 K)} = {1}
  let _ : Field (𝓞 K ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  rw [Ideal.inertiaDeg_eq_of_isMaximal 𝔭.asIdeal 𝔭.asIdeal]
  exact congrArg (fun n ↦ ({n} : Multiset ℕ)) (@Module.finrank_self (𝓞 K ⧸ 𝔭.asIdeal) _ _)

private lemma primesOver_map_liesOver {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A ≃ₐ[R] B) {p : Ideal R} {P : Ideal A} (hP : P.LiesOver p) :
    (P.map f).LiesOver p := ⟨by
  have h := hP.over
  rw [Ideal.under_def] at h ⊢
  have hcomap : Ideal.comap (algebraMap R B) (P.map f) =
      Ideal.comap (algebraMap R A) (Ideal.comap f (P.map f)) := by
    ext x; simp [Ideal.mem_comap]
  rwa [hcomap, Ideal.comap_map_of_bijective f f.bijective]⟩

private lemma map_symm_map_algEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A ≃ₐ[R] B) (P : Ideal A) :
    Ideal.map f.symm (Ideal.map f P) = P := by
  change Ideal.map (f.symm : B →+* A) (Ideal.map (f : A →+* B) P) = P
  rw [Ideal.map_map, show (f.symm : B →+* A).comp (f : A →+* B) = RingHom.id A by ext; simp,
    Ideal.map_id]

/-- $K$-algebra isomorphisms of extensions preserve prime splitting types at every prime. -/
theorem splittingType_eq_of_algEquiv {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Algebra K E₁]
    [Field E₂] [NumberField E₂] [Algebra K E₂] (e : E₁ ≃ₐ[K] E₂)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    splittingType K E₁ 𝔭 = splittingType K E₂ 𝔭 := by
  classical
  let ψ : 𝓞 E₁ ≃ₐ[𝓞 K] 𝓞 E₂ := NumberField.RingOfIntegers.mapAlgEquiv e
  let φ : 𝔭.asIdeal.primesOver (𝓞 E₁) ≃ 𝔭.asIdeal.primesOver (𝓞 E₂) :=
    { toFun := fun P ↦ ⟨P.1.map ψ, Ideal.map_isPrime_of_equiv ψ, primesOver_map_liesOver ψ P.2.2⟩
      invFun := fun Q ↦
        ⟨Q.1.map ψ.symm, Ideal.map_isPrime_of_equiv ψ.symm, primesOver_map_liesOver ψ.symm Q.2.2⟩
      left_inv := fun P ↦ Subtype.ext (map_symm_map_algEquiv ψ P.1)
      right_inv := fun Q ↦ Subtype.ext (map_symm_map_algEquiv ψ.symm Q.1) }
  have hdeg (P : 𝔭.asIdeal.primesOver (𝓞 E₁)) :
      (φ P).1.inertiaDeg (𝓞 K) = P.1.inertiaDeg (𝓞 K) := by
    let _ : Algebra (𝓞 E₁) (𝓞 E₂) := ψ.toRingHom.toAlgebra
    have : IsScalarTower (𝓞 K) (𝓞 E₁) (𝓞 E₂) := .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
    have hbij : Function.Bijective (algebraMap (𝓞 E₁) (𝓞 E₂)) := ψ.bijective
    have : P.1.IsPrime := P.2.1
    have hQ : (P.1.map ψ).IsPrime := (φ P).2.1
    have : (P.1.map ψ).LiesOver P.1 := ⟨(Ideal.comap_map_of_bijective ψ ψ.bijective).symm⟩
    have : (P.1.map ψ).LiesOver 𝔭.asIdeal := (φ P).2.2
    have : (P.1.map ψ).IsMaximal :=
      hQ.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot (P.1.map ψ))
    have : (P.1.map ψ).LiesOver (P.1.map ψ) := ⟨by simp [Ideal.under_def]⟩
    let _ : Field (𝓞 E₂ ⧸ P.1.map ψ) := Ideal.Quotient.field _
    have hself : (P.1.map ψ).inertiaDeg (𝓞 E₂) = 1 :=
      (Ideal.inertiaDeg_eq_of_isMaximal (P.1.map ψ) (P.1.map ψ)).trans
        (@Module.finrank_self (𝓞 E₂ ⧸ P.1.map ψ) _ _)
    change (P.1.map ψ).inertiaDeg (𝓞 K) = P.1.inertiaDeg (𝓞 K)
    rw [Ideal.inertiaDeg_tower (R := 𝓞 K) (S := 𝓞 E₁) P.1 (P.1.map ψ),
      ← Ideal.inertiaDeg_eq_of_bijective hbij (P.1.map ψ), hself, mul_one]
  rw [splittingType_def, splittingType_def, ← Multiset.map_univ_val_equiv φ, Multiset.map_map]
  exact Multiset.map_congr rfl fun P _ ↦ (hdeg P).symm

end SplittingType

section ArithmeticEquivalence

/-- Two number fields $E_1 / K$ and $E_2 / K$ are **arithmetically equivalent over $K$** when they
have identical prime splitting types $\mathrm{st}_{E_1/K}(\mathfrak{p}) =
\mathrm{st}_{E_2/K}(\mathfrak{p})$ at every height-one prime ideal $\mathfrak{p}$ of
$\mathcal{O}_K$. -/
def AreArithmeticallyEquivalent (K E₁ E₂ : Type*) [Field K] [NumberField K]
    [Field E₁] [NumberField E₁] [Algebra K E₁]
    [Field E₂] [NumberField E₂] [Algebra K E₂] : Prop :=
  ∀ 𝔭 : HeightOneSpectrum (𝓞 K), splittingType K E₁ 𝔭 = splittingType K E₂ 𝔭

/-- Unfolding characterization of `AreArithmeticallyEquivalent K E₁ E₂` via prime splitting
types. -/
@[grind =]
theorem areArithmeticallyEquivalent_iff (K E₁ E₂ : Type*) [Field K] [NumberField K]
    [Field E₁] [NumberField E₁] [Algebra K E₁]
    [Field E₂] [NumberField E₂] [Algebra K E₂] :
    AreArithmeticallyEquivalent K E₁ E₂ ↔
      ∀ 𝔭 : HeightOneSpectrum (𝓞 K), splittingType K E₁ 𝔭 = splittingType K E₂ 𝔭 :=
  Iff.rfl

namespace AreArithmeticallyEquivalent

variable {K E₁ E₂ E₃ : Type*} [Field K] [NumberField K]
  [Field E₁] [NumberField E₁] [Algebra K E₁]
  [Field E₂] [NumberField E₂] [Algebra K E₂]
  [Field E₃] [NumberField E₃] [Algebra K E₃]

variable (K E₁) in
/-- Arithmetic equivalence over $K$ is reflexive. -/
theorem refl : AreArithmeticallyEquivalent K E₁ E₁ :=
  fun _ ↦ rfl

/-- Arithmetic equivalence over $K$ is symmetric. -/
@[symm]
theorem symm (h : AreArithmeticallyEquivalent K E₁ E₂) :
    AreArithmeticallyEquivalent K E₂ E₁ :=
  fun 𝔭 ↦ (h 𝔭).symm

/-- Arithmetic equivalence over $K$ is transitive. -/
@[trans]
theorem trans (h₁₂ : AreArithmeticallyEquivalent K E₁ E₂)
    (h₂₃ : AreArithmeticallyEquivalent K E₂ E₃) :
    AreArithmeticallyEquivalent K E₁ E₃ :=
  fun 𝔭 ↦ (h₁₂ 𝔭).trans (h₂₃ 𝔭)

/-- $K$-isomorphic number-field extensions are arithmetically equivalent over $K$. -/
theorem of_algEquiv (e : E₁ ≃ₐ[K] E₂) : AreArithmeticallyEquivalent K E₁ E₂ :=
  fun 𝔭 ↦ splittingType_eq_of_algEquiv e 𝔭

/-- Arithmetically equivalent number-field extensions over $K$ have the same extension degree
$[E_1 : K] = [E_2 : K]$. -/
theorem finrank_eq (h : AreArithmeticallyEquivalent K E₁ E₂) :
    Module.finrank K E₁ = Module.finrank K E₂ := by
  classical
  have hinf : (Set.univ : Set (HeightOneSpectrum (𝓞 K))).Infinite :=
    NumberField.Set.hasNaturalDensity_univ.infinite one_ne_zero
  have hfin : ((ramifiedPrimes K E₁ ∪ ramifiedPrimes K E₂ :
      Finset (HeightOneSpectrum (𝓞 K))) : Set (HeightOneSpectrum (𝓞 K))).Finite :=
    Finset.finite_toSet _
  obtain ⟨𝔭, -, h𝔭⟩ := (hinf.sdiff hfin).nonempty
  rw [Finset.coe_union, Set.mem_union, not_or, Finset.mem_coe, Finset.mem_coe] at h𝔭
  rw [← sum_splittingType_of_isUnramified h𝔭.1, ← sum_splittingType_of_isUnramified h𝔭.2, h 𝔭]

/-- Arithmetic equivalence implies equality of splitting-type prime sets for every multiset
$\mu$. -/
theorem setOf_splittingType_eq (h : AreArithmeticallyEquivalent K E₁ E₂) (μ : Multiset ℕ) :
    {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 = μ} =
      {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₂ 𝔭 = μ} := by
  ext 𝔭
  simp only [Set.mem_ofPred_eq, h 𝔭]

/-- Arithmetic equivalence preserves the Dirichlet density of every splitting-type prime set. -/
theorem hasDirichletDensity_splittingType_iff (h : AreArithmeticallyEquivalent K E₁ E₂)
    (μ : Multiset ℕ) (δ : ℝ) :
    NumberField.Set.HasDirichletDensity
        {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 = μ} δ ↔
      NumberField.Set.HasDirichletDensity
        {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₂ 𝔭 = μ} δ := by
  rw [h.setOf_splittingType_eq μ]

/-- Arithmetic equivalence preserves the natural density of every splitting-type prime set. -/
theorem hasNaturalDensity_splittingType_iff (h : AreArithmeticallyEquivalent K E₁ E₂)
    (μ : Multiset ℕ) (δ : ℝ) :
    NumberField.Set.HasNaturalDensity
        {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₁ 𝔭 = μ} δ ↔
      NumberField.Set.HasNaturalDensity
        {𝔭 : HeightOneSpectrum (𝓞 K) | splittingType K E₂ 𝔭 = μ} δ := by
  rw [h.setOf_splittingType_eq μ]

end AreArithmeticallyEquivalent

end ArithmeticEquivalence

end NumberField.Chebotarev

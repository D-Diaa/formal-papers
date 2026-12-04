module

public import Mathlib.Order.Closure
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.FractionalIdeal.Extended
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.RingTheory.Ideal.Operations
import TauCeti.RingTheory.FractionalIdeal.Basic

/-!
# Rings of Krull Type, Thin Defining Families, and $c$-Ideals

Let $R$ be an integral domain with fraction field $K$. Following Griffin (1968), a
**defining family** for $R$ in $K$ is a nonempty family $(\Re_\omega)_{\omega \in \Omega}$ of
distinct valuation subrings of $K$ containing $R$ such that:
1. $R = \bigcap_{\omega \in \Omega} \Re_\omega$ inside $K$;
2. each $\omega \in \Omega$ is essential for $R$, meaning $\Re_\omega$ is the localization of $R$
   at its center $\wp(\omega) = R \cap \mathfrak{m}_{\Re_\omega}$;
3. the family has finite character: every nonzero $r \in R$ lies in $\wp(\omega)$ for only
   finitely many $\omega \in \Omega$.

An integral domain possessing a defining family is a **ring of Krull type** (`Ring.IsKrullType`),
an **independent ring of Krull type** (`Ring.IsIndependentKrullType`) when the valuation rings in
a defining family are pairwise independent (their centers share no nonzero prime ideal of $R$), and
a **Krull domain** (`Ring.IsKrullDomain`) when the valuations are moreover rank-one discrete.

## Main declarations

- `Ring.DefiningFamily`, `Ring.DefiningFamily.center`,
  `Ring.DefiningFamily.IsIndependent`, `Ring.DefiningFamily.IsThin`,
  `Ring.DefiningFamily.IsDiscreteRankOne`: defining families of essential valuation subrings and
  their independence, thinness, and rank-one discrete conditions.
- `Ring.IsKrullType`, `Ring.IsIndependentKrullType`, `Ring.IsKrullDomain`,
  `Ring.isKrullType_iff`, `Ring.isIndependentKrullType_iff`, `Ring.isKrullDomain_iff`:
  rings of Krull type, independent rings of Krull type, and Krull domains, together with
  fraction-field-independent characterizations.
- `Ring.DefiningFamily.thin`, `Ring.DefiningFamily.thin_isThin`,
  `Ring.DefiningFamily.thin_isIndependent_of_isIndependent`: existence of the thin defining
  family $\Omega^t$ of minimal valuation overrings.
- `Ring.DefiningFamily.cClosure`, `Ideal.IsCIdeal`, `FractionalIdeal.cClosure`,
  `FractionalIdeal.IsCIdeal`: the $c$-closure operator on integral and fractional ideals and its
  lattice and colon calculus.
- `Ring.DefiningFamily.IsThin.exists_mem_notMem_center`,
  `Ring.DefiningFamily.IsIndependent.exists_valuation_eq`: Griffin's approximation theorems on
  finite subsets of a thin independent defining family.
-/

public section

open scoped nonZeroDivisors Pointwise

universe u v w

namespace Ring

section DefiningFamily

/-- The submonoid of elements of `R` that become units in an intermediate `R`-subalgebra `S ⊆ K`. -/
def unitSubmonoid {R : Type u} [CommRing R] {K : Type v} [Field K] [Algebra R K]
    (S : Subalgebra R K) : Submonoid R where
  carrier := {r : R | IsUnit (algebraMap R S r)}
  one_mem' := by simp
  mul_mem' ha hb := by
    rw [Set.mem_ofPred_eq, map_mul]
    exact ha.mul hb

@[simp]
theorem mem_unitSubmonoid_iff {R : Type u} [CommRing R] {K : Type v} [Field K] [Algebra R K]
    (S : Subalgebra R K) (r : R) :
    r ∈ unitSubmonoid S ↔ IsUnit (algebraMap R S r) :=
  Iff.rfl

variable (R : Type u) [CommRing R] [IsDomain R]
  (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]

/-- A **defining family** of essential valuation overrings for an integral domain `R` in a
fraction field `K` (Griffin 1968): a nonempty family of distinct valuation `R`-subalgebras
`subring ω` of `K` whose intersection is `R`, each localized at the complement of its nonunits
in `R`, with finite character on nonzero elements of `R`. -/
structure DefiningFamily where
  /-- The index type of valuations in the family. -/
  Index : Type w
  /-- The defining family has at least one valuation (e.g. the trivial valuation when `R = K`). -/
  nonempty : Nonempty Index
  /-- The valuation overring $\Re_\omega \subseteq K$ attached to $\omega$. -/
  subring : Index → Subalgebra R K
  /-- Each $\Re_\omega$ is a valuation ring. -/
  valuationRing : ∀ ω : Index, ValuationRing (subring ω)
  /-- Each $\Re_\omega$ is a local ring. -/
  isLocalRing : ∀ ω : Index, IsLocalRing (subring ω)
  /-- Distinct indices correspond to distinct valuation rings. -/
  injective : Function.Injective subring
  /-- Intersection axiom: $R = \bigcap_{\omega \in \Omega} \Re_\omega$ inside $K$. -/
  mem_range_iff_forall_mem : ∀ x : K, (∀ ω : Index, x ∈ subring ω) ↔ x ∈ (algebraMap R K).range
  /-- Essentiality: each $\Re_\omega$ is the localization of $R$ at units in $\Re_\omega$. -/
  isLocalization_units : ∀ ω : Index, IsLocalization (unitSubmonoid (subring ω)) (subring ω)
  /-- Finite character: every nonzero element of $R$ is a nonunit in finitely many $\Re_\omega$. -/
  finite_nonunits : ∀ r : R, r ≠ 0 →
    Set.Finite {ω : Index | ¬ IsUnit (algebraMap R (subring ω) r)}

end DefiningFamily

namespace DefiningFamily

variable {R : Type u} [CommRing R] [IsDomain R]
  {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The center $\wp(\omega) = R \cap \mathfrak{m}_{\Re_\omega}$ of a valuation $\omega$ in a
defining family for `R`, consisting of elements of `R` that are nonunits in $\Re_\omega$. -/
def center (ℱ : DefiningFamily.{u, v, w} R K) (ω : ℱ.Index) : Ideal R where
  carrier := {r : R | ¬ IsUnit (algebraMap R (ℱ.subring ω) r)}
  add_mem' {a b} ha hb := by
    have := ℱ.isLocalRing ω
    rw [Set.mem_ofPred_eq, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal] at ha hb ⊢
    rw [map_add]
    exact (IsLocalRing.maximalIdeal (ℱ.subring ω)).add_mem ha hb
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul]
    exact fun hu => hx (isUnit_of_mul_isUnit_right hu)

omit [IsDomain R] [IsFractionRing R K] in
/-- Membership in the center $\wp(\omega)$ means `algebraMap R (ℱ.subring ω) r` is not a unit. -/
@[simp, grind =]
theorem mem_center_iff (ℱ : DefiningFamily.{u, v, w} R K) (ω : ℱ.Index) (r : R) :
    r ∈ ℱ.center ω ↔ ¬ IsUnit (algebraMap R (ℱ.subring ω) r) :=
  Iff.rfl

omit [IsDomain R] [IsFractionRing R K] in
/-- Characterization of `Ring.DefiningFamily.center` as the contraction of the maximal ideal of
$\Re_\omega$. -/
theorem center_eq_comap_maximalIdeal (ℱ : DefiningFamily.{u, v, w} R K) (ω : ℱ.Index) :
    have := ℱ.isLocalRing ω
    ℱ.center ω =
      Ideal.comap (algebraMap R (ℱ.subring ω)) (IsLocalRing.maximalIdeal (ℱ.subring ω)) := by
  have := ℱ.isLocalRing ω
  ext r
  simp [IsLocalRing.mem_maximalIdeal]

omit [IsDomain R] [IsFractionRing R K] in
/-- The center $\wp(\omega)$ of any member of a defining family is a prime ideal of `R`. -/
theorem isPrime_center (ℱ : DefiningFamily.{u, v, w} R K) (ω : ℱ.Index) :
    (ℱ.center ω).IsPrime := by
  rw [ℱ.center_eq_comap_maximalIdeal ω]
  have := ℱ.isLocalRing ω
  exact Ideal.IsPrime.comap _

omit [IsDomain R] [IsFractionRing R K] in
/-- Essentiality restated as localization at `(ℱ.center ω).primeCompl`. -/
theorem isLocalization_center (ℱ : DefiningFamily.{u, v, w} R K) (ω : ℱ.Index) :
    IsLocalization (@Ideal.primeCompl R _ (ℱ.center ω) (ℱ.isPrime_center ω)) (ℱ.subring ω) := by
  have hP := ℱ.isPrime_center ω
  have hEq : unitSubmonoid (ℱ.subring ω) = @Ideal.primeCompl R _ (ℱ.center ω) hP := by
    ext r
    simp only [mem_unitSubmonoid_iff, Ideal.mem_primeCompl_iff, mem_center_iff, not_not]
  rw [← hEq]
  exact ℱ.isLocalization_units ω

omit [IsDomain R] [IsFractionRing R K] in
/-- Every nonzero element `r : R` lies in `ℱ.center ω` for only finitely many `ω`. -/
theorem finite_setOf_mem_center (ℱ : DefiningFamily.{u, v, w} R K) {r : R} (hr : r ≠ 0) :
    Set.Finite {ω : ℱ.Index | r ∈ ℱ.center ω} :=
  ℱ.finite_nonunits r hr

omit [IsDomain R] [IsFractionRing R K] in
/-- Any nonzero ideal `I` of `R` is contained in `ℱ.center ω` for only finitely many `ω`. -/
theorem finite_setOf_le_center (ℱ : DefiningFamily.{u, v, w} R K) {I : Ideal R} (hI : I ≠ ⊥) :
    Set.Finite {ω : ℱ.Index | I ≤ ℱ.center ω} := by
  obtain ⟨r, hrI, hr0⟩ := (Submodule.ne_bot_iff _).mp hI
  exact (ℱ.finite_setOf_mem_center hr0).subset fun _ hω => hω hrI

/-- Each valuation ring $\Re_\omega$ in a defining family has fraction field `K`. -/
theorem isFractionRing_subring (ℱ : DefiningFamily.{u, v, w} R K) (ω : ℱ.Index) :
    IsFractionRing (ℱ.subring ω) K where
  map_units u := by
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    apply mem_nonZeroDivisors_iff_ne_zero.mp u.2
    ext
    simp [Subalgebra.algebraMap_eq] at h0
  surj x := by
    obtain ⟨⟨a, b⟩, hEq⟩ := IsLocalization.surj R⁰ x
    refine ⟨(⟨algebraMap R (ℱ.subring ω) a, (ℱ.subring ω).algebraMap_mem a⟩,
      ⟨⟨algebraMap R (ℱ.subring ω) b, (ℱ.subring ω).algebraMap_mem b⟩, ?_⟩), ?_⟩
    · rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      apply mem_nonZeroDivisors_iff_ne_zero.mp b.2
      have hb0 : algebraMap R K b = 0 := congrArg Subtype.val h0
      exact IsFractionRing.injective R K (by simp at hb0)
    · simpa [Subalgebra.algebraMap_eq] using hEq
  exists_of_eq {x y} hEq := by
    refine ⟨1, ?_⟩
    ext
    simpa [Subalgebra.algebraMap_eq] using hEq

omit [IsDomain R] [IsFractionRing R K] in
/-- Inclusion of valuation subrings $\Re_\omega \le \Re_\upsilon$ is equivalent to reverse
inclusion of their centers $\wp(\upsilon) \le \wp(\omega)$. -/
theorem subring_le_iff_center_le (ℱ : DefiningFamily.{u, v, w} R K) (ω υ : ℱ.Index) :
    ℱ.subring ω ≤ ℱ.subring υ ↔ ℱ.center υ ≤ ℱ.center ω := by
  have hPω := ℱ.isPrime_center ω
  have hPυ := ℱ.isPrime_center υ
  have hlocω := ℱ.isLocalization_center ω
  have hlocυ := ℱ.isLocalization_center υ
  constructor
  · intro hsub r hrυ
    by_contra hrω
    obtain ⟨u, hu⟩ :=
      @IsLocalization.map_units _ _ (ℱ.center ω).primeCompl (ℱ.subring ω) _ _ hlocω ⟨r, hrω⟩
    have hmem : (u⁻¹ : (ℱ.subring ω)ˣ).1.1 ∈ ℱ.subring υ := hsub (u⁻¹ : (ℱ.subring ω)ˣ).1.2
    have hmul : algebraMap R (ℱ.subring υ) r * ⟨(u⁻¹ : (ℱ.subring ω)ˣ).1.1, hmem⟩ = 1 := by
      ext
      have h1 : (algebraMap R (ℱ.subring ω) r).1 * (u⁻¹ : (ℱ.subring ω)ˣ).1.1 = 1 := by
        rw [← hu]
        exact congrArg Subtype.val u.mul_inv
      simpa [Subalgebra.algebraMap_eq] using h1
    exact hrυ (IsUnit.of_mul_eq_one _ hmul)
  · intro hle x hx
    obtain ⟨⟨a, s⟩, hEq⟩ :=
      @IsLocalization.mk'_surjective _ _ (ℱ.center ω).primeCompl (ℱ.subring ω) _ _ hlocω ⟨x, hx⟩
    dsimp at hEq
    have hs : (s : R) ∉ ℱ.center υ := fun hsυ => s.2 (hle hsυ)
    obtain ⟨u, hu⟩ :=
      @IsLocalization.map_units _ _ (ℱ.center υ).primeCompl (ℱ.subring υ) _ _ hlocυ ⟨(s : R), hs⟩
    have hmul : algebraMap R (ℱ.subring ω) s * ⟨x, hx⟩ = algebraMap R (ℱ.subring ω) a := by
      have := @IsLocalization.mk'_spec' _ _ (ℱ.center ω).primeCompl (ℱ.subring ω) _ _ hlocω a s
      rwa [hEq] at this
    have hxEq : x = (algebraMap R K a) * (u⁻¹ : (ℱ.subring υ)ˣ).1.1 := by
      have h1 : (algebraMap R K s) * x = algebraMap R K a := by
        simpa [Subalgebra.algebraMap_eq] using congrArg Subtype.val hmul
      have h2 : (algebraMap R K s) * (u⁻¹ : (ℱ.subring υ)ˣ).1.1 = 1 := by
        have h2' : (algebraMap R (ℱ.subring υ) s).1 * (u⁻¹ : (ℱ.subring υ)ˣ).1.1 = 1 := by
          rw [← hu]
          exact congrArg Subtype.val u.mul_inv
        simpa [Subalgebra.algebraMap_eq] using h2'
      calc
        x = 1 * x := (one_mul x).symm
        _ = ((algebraMap R K s) * (u⁻¹ : (ℱ.subring υ)ˣ).1.1) * x := by rw [h2]
        _ = (u⁻¹ : (ℱ.subring υ)ˣ).1.1 * (algebraMap R K s * x) := by ring
        _ = algebraMap R K a * (u⁻¹ : (ℱ.subring υ)ˣ).1.1 := by rw [h1, mul_comm]
    rw [hxEq]
    exact (ℱ.subring υ).mul_mem ((ℱ.subring υ).algebraMap_mem a) (u⁻¹ : (ℱ.subring υ)ˣ).1.2

omit [IsDomain R] [IsFractionRing R K] in
/-- Distinct valuations in a defining family have distinct centers in `R`. -/
theorem center_injective (ℱ : DefiningFamily.{u, v, w} R K) : Function.Injective ℱ.center := by
  intro ω υ hEq
  apply ℱ.injective
  apply le_antisymm
  · exact (ℱ.subring_le_iff_center_le ω υ).mpr (le_of_eq hEq.symm)
  · exact (ℱ.subring_le_iff_center_le υ ω).mpr (le_of_eq hEq)

/-- A defining family is **independent** if the centers of distinct members share no nonzero
prime ideal of `R`. -/
def IsIndependent (ℱ : DefiningFamily.{u, v, w} R K) : Prop :=
  ∀ ⦃ω υ : ℱ.Index⦄, ω ≠ υ →
    ∀ P : Ideal R, P.IsPrime → P ≤ ℱ.center ω → P ≤ ℱ.center υ → P = ⊥

omit [IsDomain R] [IsFractionRing R K] in
/-- Unfolding of `Ring.DefiningFamily.IsIndependent`. -/
theorem isIndependent_def (ℱ : DefiningFamily.{u, v, w} R K) :
    ℱ.IsIndependent ↔
      ∀ ⦃ω υ : ℱ.Index⦄, ω ≠ υ →
        ∀ P : Ideal R, P.IsPrime → P ≤ ℱ.center ω → P ≤ ℱ.center υ → P = ⊥ :=
  Iff.rfl

/-- A defining family is **thin** if there are no strict inclusions $\Re_\omega \le \Re_\upsilon$
between distinct members of the family (Griffin 1968). -/
def IsThin (ℱ : DefiningFamily.{u, v, w} R K) : Prop :=
  ∀ ⦃ω υ : ℱ.Index⦄, ω ≠ υ → ¬ (ℱ.subring ω ≤ ℱ.subring υ)

omit [IsDomain R] [IsFractionRing R K] in
/-- Unfolding of `Ring.DefiningFamily.IsThin`. -/
theorem isThin_def (ℱ : DefiningFamily.{u, v, w} R K) :
    ℱ.IsThin ↔ ∀ ⦃ω υ : ℱ.Index⦄, ω ≠ υ → ¬ (ℱ.subring ω ≤ ℱ.subring υ) :=
  Iff.rfl

omit [IsDomain R] [IsFractionRing R K] in
/-- Thinness restated in terms of centers: no center $\wp(\upsilon)$ is contained in another
center $\wp(\omega)$ for $\omega \ne \upsilon$. -/
theorem isThin_iff_center (ℱ : DefiningFamily.{u, v, w} R K) :
    ℱ.IsThin ↔ ∀ ⦃ω υ : ℱ.Index⦄, ω ≠ υ → ¬ (ℱ.center υ ≤ ℱ.center ω) := by
  simp only [IsThin, subring_le_iff_center_le]

/-- A defining family consists of **rank-one discrete** valuations if every valuation ring
$\Re_\omega$ is a discrete valuation ring. -/
def IsDiscreteRankOne (ℱ : DefiningFamily.{u, v, w} R K) : Prop :=
  ∀ ω : ℱ.Index, IsDiscreteValuationRing (ℱ.subring ω)

omit [IsDomain R] [IsFractionRing R K] in
/-- Unfolding of `Ring.DefiningFamily.IsDiscreteRankOne`. -/
theorem isDiscreteRankOne_def (ℱ : DefiningFamily.{u, v, w} R K) :
    ℱ.IsDiscreteRankOne ↔ ∀ ω : ℱ.Index, IsDiscreteValuationRing (ℱ.subring ω) :=
  Iff.rfl

/-! ### Transport along fraction-field equivalences -/

/-- Transport a defining family along an `R`-algebra equivalence `e : K ≃ₐ[R] L` of fraction
fields. -/
def mapAlgEquiv (ℱ : DefiningFamily.{u, v, w} R K) {L : Type*} [Field L] [Algebra R L]
    (e : K ≃ₐ[R] L) : DefiningFamily.{u, _, w} R L where
  Index := ℱ.Index
  nonempty := ℱ.nonempty
  subring ω := (ℱ.subring ω).map e.toAlgHom
  valuationRing ω := by
    have := ℱ.valuationRing ω
    let φ : ℱ.subring ω ≃+* (ℱ.subring ω).map e.toAlgHom :=
      (e.subalgebraMap (ℱ.subring ω)).toRingEquiv
    exact
      { toPreValuationRing :=
          { cond' := fun a b => by
              obtain ⟨c, hc⟩ := ValuationRing.cond (φ.symm a) (φ.symm b)
              refine ⟨φ c, ?_⟩
              rcases hc with h | h
              · left
                simpa using congrArg φ h
              · right
                simpa using congrArg φ h } }
  isLocalRing ω := by
    have := ℱ.isLocalRing ω
    exact (e.subalgebraMap (ℱ.subring ω)).toRingEquiv.isLocalRing
  injective ω υ hEq := by
    apply ℱ.injective
    ext x
    have hmem : e x ∈ (ℱ.subring ω).map e.toAlgHom ↔ e x ∈ (ℱ.subring υ).map e.toAlgHom := by
      change e x ∈ (fun κ => (ℱ.subring κ).map e.toAlgHom) ω ↔
        e x ∈ (fun κ => (ℱ.subring κ).map e.toAlgHom) υ
      rw [hEq]
    simpa [Subalgebra.mem_map] using hmem
  mem_range_iff_forall_mem y := by
    constructor
    · intro hy
      obtain ⟨r, hr⟩ := (ℱ.mem_range_iff_forall_mem (e.symm y)).mp fun ω => by
        obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.mp (hy ω)
        rwa [e.symm_apply_eq.mpr hxy.symm]
      refine ⟨r, ?_⟩
      have : e (algebraMap R K r) = y := by rw [hr, e.apply_symm_apply]
      simpa using this
    · rintro ⟨r, rfl⟩ ω
      exact Subalgebra.mem_map.mpr ⟨algebraMap R K r, (ℱ.subring ω).algebraMap_mem r, by simp⟩
  isLocalization_units ω := by
    have hloc := ℱ.isLocalization_units ω
    let φ : ℱ.subring ω ≃ₐ[R] (ℱ.subring ω).map e.toAlgHom := e.subalgebraMap (ℱ.subring ω)
    have hsub : unitSubmonoid ((ℱ.subring ω).map e.toAlgHom) = unitSubmonoid (ℱ.subring ω) := by
      ext r
      have hmap : algebraMap R ((ℱ.subring ω).map e.toAlgHom) r =
          φ (algebraMap R (ℱ.subring ω) r) := by
        ext; simp [φ]
      simp only [mem_unitSubmonoid_iff, hmap]
      exact ⟨fun hu => by simpa using hu.map φ.symm.toRingEquiv,
        fun hu => by simpa using hu.map φ.toRingEquiv⟩
    rw [hsub]
    let _ := hloc
    exact IsLocalization.isLocalization_of_algEquiv (unitSubmonoid (ℱ.subring ω)) φ
  finite_nonunits r hr := by
    refine (ℱ.finite_nonunits r hr).subset fun ω hω => ?_
    let φ : ℱ.subring ω ≃ₐ[R] (ℱ.subring ω).map e.toAlgHom := e.subalgebraMap (ℱ.subring ω)
    have hmap : algebraMap R ((ℱ.subring ω).map e.toAlgHom) r =
        φ (algebraMap R (ℱ.subring ω) r) := by
      ext; simp [φ]
    rw [Set.mem_ofPred_eq, hmap] at hω
    exact fun hu => hω (by simpa using hu.map φ.toRingEquiv)

end DefiningFamily

/-! ### Ring-level classes: Krull type, independent Krull type, Krull domain -/

section RingPredicates

variable (R : Type u) [CommRing R] [IsDomain R]

/-- An integral domain `R` is a **ring of Krull type** (Griffin 1968) if it possesses a defining
family of essential valuation overrings in its fraction field. -/
def IsKrullType : Prop :=
  Nonempty (DefiningFamily.{u, u, u} R (FractionRing R))

/-- Unfolding of `Ring.IsKrullType`. -/
theorem isKrullType_def :
    IsKrullType R ↔ Nonempty (DefiningFamily.{u, u, u} R (FractionRing R)) :=
  Iff.rfl

/-- An integral domain `R` is an **independent ring of Krull type** if it possesses a defining
family whose valuation rings are pairwise independent. -/
def IsIndependentKrullType : Prop :=
  ∃ ℱ : DefiningFamily.{u, u, u} R (FractionRing R), ℱ.IsIndependent

/-- Unfolding of `Ring.IsIndependentKrullType`. -/
theorem isIndependentKrullType_def :
    IsIndependentKrullType R ↔
      ∃ ℱ : DefiningFamily.{u, u, u} R (FractionRing R), ℱ.IsIndependent :=
  Iff.rfl

/-- Every independent ring of Krull type is a ring of Krull type. -/
theorem IsIndependentKrullType.isKrullType
    (h : IsIndependentKrullType R) : IsKrullType R :=
  let ⟨ℱ, _⟩ := h
  ⟨ℱ⟩

/-- An integral domain `R` is a **Krull domain** (in Griffin's defining-family formulation) if it
possesses an independent defining family of rank-one discrete valuation rings. -/
def IsKrullDomain : Prop :=
  ∃ ℱ : DefiningFamily.{u, u, u} R (FractionRing R),
    ℱ.IsIndependent ∧ ℱ.IsDiscreteRankOne

/-- Unfolding of `Ring.IsKrullDomain`. -/
theorem isKrullDomain_def :
    IsKrullDomain R ↔
      ∃ ℱ : DefiningFamily.{u, u, u} R (FractionRing R),
        ℱ.IsIndependent ∧ ℱ.IsDiscreteRankOne :=
  Iff.rfl

/-- Every Krull domain is an independent ring of Krull type. -/
theorem IsKrullDomain.isIndependentKrullType
    (h : IsKrullDomain R) : IsIndependentKrullType R :=
  let ⟨ℱ, hInd, _⟩ := h
  ⟨ℱ, hInd⟩

omit [IsDomain R] in
private theorem mapAlgEquiv_isIndependent
    {K L : Type*} [Field K] [Algebra R K] [Field L] [Algebra R L]
    (ℱ : DefiningFamily.{u, _, u} R K) (e : K ≃ₐ[R] L) (hInd : ℱ.IsIndependent) :
    (ℱ.mapAlgEquiv e).IsIndependent := by
  intro ω υ hne P hP hω hυ
  apply hInd hne P hP
  · intro r hr
    have hr' := hω hr
    let φ := e.subalgebraMap (ℱ.subring ω)
    change ¬ IsUnit (algebraMap R ((ℱ.subring ω).map e.toAlgHom) r) at hr'
    have hmap : algebraMap R ((ℱ.subring ω).map e.toAlgHom) r =
        φ (algebraMap R (ℱ.subring ω) r) := by
      ext; simp [φ]
    rw [hmap] at hr'
    exact fun hu => hr' (by simpa using hu.map φ.toRingEquiv)
  · intro r hr
    have hr' := hυ hr
    let φ := e.subalgebraMap (ℱ.subring υ)
    change ¬ IsUnit (algebraMap R ((ℱ.subring υ).map e.toAlgHom) r) at hr'
    have hmap : algebraMap R ((ℱ.subring υ).map e.toAlgHom) r =
        φ (algebraMap R (ℱ.subring υ) r) := by
      ext; simp [φ]
    rw [hmap] at hr'
    exact fun hu => hr' (by simpa using hu.map φ.toRingEquiv)

omit [IsDomain R] in
private theorem mapAlgEquiv_isDiscreteRankOne
    {K L : Type*} [Field K] [Algebra R K] [Field L] [Algebra R L]
    (ℱ : DefiningFamily.{u, _, u} R K) (e : K ≃ₐ[R] L) (hD : ℱ.IsDiscreteRankOne) :
    (ℱ.mapAlgEquiv e).IsDiscreteRankOne := by
  intro ω
  have := hD ω
  have h1 : IsDiscreteValuationRing ((ℱ.subring ω).map e.toAlgHom) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (e.subalgebraMap (ℱ.subring ω)).toRingEquiv
  exact h1

/-- Being a ring of Krull type can be witnessed inside any fraction field `K` of `R`. -/
theorem isKrullType_iff
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] :
    IsKrullType R ↔ Nonempty (DefiningFamily.{u, v, u} R K) := by
  let e : FractionRing R ≃ₐ[R] K := IsLocalization.algEquiv R⁰ (FractionRing R) K
  exact ⟨fun ⟨ℱ⟩ => ⟨ℱ.mapAlgEquiv e⟩, fun ⟨ℱ⟩ => ⟨ℱ.mapAlgEquiv e.symm⟩⟩

/-- Being an independent ring of Krull type can be witnessed inside any fraction field `K`. -/
theorem isIndependentKrullType_iff
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] :
    IsIndependentKrullType R ↔
      ∃ ℱ : DefiningFamily.{u, v, u} R K, ℱ.IsIndependent := by
  let e : FractionRing R ≃ₐ[R] K := IsLocalization.algEquiv R⁰ (FractionRing R) K
  exact ⟨fun ⟨ℱ, h⟩ => ⟨ℱ.mapAlgEquiv e, mapAlgEquiv_isIndependent R ℱ e h⟩,
    fun ⟨ℱ, h⟩ => ⟨ℱ.mapAlgEquiv e.symm, mapAlgEquiv_isIndependent R ℱ e.symm h⟩⟩

/-- Being a Krull domain can be witnessed inside any fraction field `K`. -/
theorem isKrullDomain_iff
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] :
    IsKrullDomain R ↔
      ∃ ℱ : DefiningFamily.{u, v, u} R K, ℱ.IsIndependent ∧ ℱ.IsDiscreteRankOne := by
  let e : FractionRing R ≃ₐ[R] K := IsLocalization.algEquiv R⁰ (FractionRing R) K
  exact ⟨fun ⟨ℱ, hI, hD⟩ =>
      ⟨ℱ.mapAlgEquiv e, mapAlgEquiv_isIndependent R ℱ e hI, mapAlgEquiv_isDiscreteRankOne R ℱ e hD⟩,
    fun ⟨ℱ, hI, hD⟩ =>
      ⟨ℱ.mapAlgEquiv e.symm, mapAlgEquiv_isIndependent R ℱ e.symm hI,
        mapAlgEquiv_isDiscreteRankOne R ℱ e.symm hD⟩⟩

end RingPredicates

/-! ### Existence of the thin defining family $\Omega^t$ -/

namespace DefiningFamily

variable {R : Type u} [CommRing R] [IsDomain R]
  {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The subset of minimal valuation overrings (equivalently maximal centers) in a defining
family `ℱ`. -/
def thinIndex (ℱ : DefiningFamily.{u, v, w} R K) : Set ℱ.Index :=
  {ω : ℱ.Index | ∀ υ : ℱ.Index, ℱ.subring υ ≤ ℱ.subring ω → υ = ω}

omit [IsDomain R] [IsFractionRing R K] in
/-- Unfolding of `Ring.DefiningFamily.thinIndex`. -/
theorem mem_thinIndex_iff (ℱ : DefiningFamily.{u, v, w} R K) (ω : ℱ.Index) :
    ω ∈ ℱ.thinIndex ↔ ∀ υ : ℱ.Index, ℱ.subring υ ≤ ℱ.subring ω → υ = ω :=
  Iff.rfl

omit [IsDomain R] [IsFractionRing R K] in
private theorem exists_mem_thinIndex_le_of_center_ne_bot (ℱ : DefiningFamily.{u, v, w} R K)
    {ω : ℱ.Index} (hbot : ℱ.center ω ≠ ⊥) :
    ∃ υ ∈ ℱ.thinIndex, ℱ.subring υ ≤ ℱ.subring ω := by
  obtain ⟨r, hrω, hr0⟩ := (Submodule.ne_bot_iff _).mp hbot
  let S : Set ℱ.Index := {υ : ℱ.Index | ℱ.subring υ ≤ ℱ.subring ω}
  have hSfin : S.Finite := by
    refine (ℱ.finite_setOf_mem_center hr0).subset fun υ hυ => ?_
    exact ((ℱ.subring_le_iff_center_le υ ω).mp hυ) hrω
  have hSne : S.Nonempty := ⟨ω, (le_rfl : ℱ.subring ω ≤ ℱ.subring ω)⟩
  obtain ⟨υ, hυS, hmin⟩ := hSfin.exists_minimalFor ℱ.subring S hSne
  refine ⟨υ, fun κ hκ => ?_, hυS⟩
  have hκS : κ ∈ S := le_trans (α := Subalgebra R K) hκ hυS
  exact ℱ.injective (le_antisymm hκ (hmin hκS hκ))

omit [IsDomain R] [IsFractionRing R K] in
/-- Every member $\Re_\omega$ of a defining family contains a minimal member $\Re_\upsilon$
($\upsilon \in \Omega^t$). -/
theorem exists_mem_thinIndex_le (ℱ : DefiningFamily.{u, v, w} R K) (ω : ℱ.Index) :
    ∃ υ ∈ ℱ.thinIndex, ℱ.subring υ ≤ ℱ.subring ω := by
  by_cases hbot : ℱ.center ω = ⊥
  · by_cases hex : ∃ υ₀ : ℱ.Index, ℱ.center υ₀ ≠ ⊥
    · obtain ⟨υ₀, hυ₀⟩ := hex
      obtain ⟨υ, hυ, hle⟩ := ℱ.exists_mem_thinIndex_le_of_center_ne_bot hυ₀
      have hleω : ℱ.subring υ₀ ≤ ℱ.subring ω :=
        (ℱ.subring_le_iff_center_le υ₀ ω).mpr (hbot ▸ bot_le)
      exact ⟨υ, hυ, le_trans (α := Subalgebra R K) hle hleω⟩
    · push Not at hex
      refine ⟨ω, fun υ _ => ?_, le_rfl⟩
      have hEq : ℱ.center υ = ℱ.center ω := (hex υ).trans hbot.symm
      exact ℱ.center_injective hEq
  · exact ℱ.exists_mem_thinIndex_le_of_center_ne_bot hbot

/-- The **thin defining family** $\Omega^t$ extracted from a defining family `ℱ` by restricting
to the minimal valuation overrings (Griffin 1968). -/
def thin (ℱ : DefiningFamily.{u, v, w} R K) : DefiningFamily.{u, v, w} R K where
  Index := ℱ.thinIndex
  nonempty := by
    obtain ⟨ω⟩ := ℱ.nonempty
    obtain ⟨υ, hυ, _⟩ := ℱ.exists_mem_thinIndex_le ω
    exact ⟨⟨υ, hυ⟩⟩
  subring ω := ℱ.subring ω.1
  valuationRing ω := ℱ.valuationRing ω.1
  isLocalRing ω := ℱ.isLocalRing ω.1
  injective ω υ hEq := Subtype.ext (ℱ.injective hEq)
  mem_range_iff_forall_mem x := by
    refine ⟨fun hx => (ℱ.mem_range_iff_forall_mem x).mp fun ω => ?_,
      fun hx ω => (ℱ.mem_range_iff_forall_mem x).mpr hx ω.1⟩
    obtain ⟨υ, hυ, hle⟩ := ℱ.exists_mem_thinIndex_le ω
    exact hle (hx ⟨υ, hυ⟩)
  isLocalization_units ω := ℱ.isLocalization_units ω.1
  finite_nonunits r hr :=
    (ℱ.finite_nonunits r hr).preimage Subtype.val_injective.injOn

omit [IsDomain R] [IsFractionRing R K] in
/-- The thin defining family `ℱ.thin` is thin. -/
theorem thin_isThin (ℱ : DefiningFamily.{u, v, w} R K) : ℱ.thin.IsThin := by
  intro ω υ hne hle
  exact hne (Subtype.ext (υ.2 ω.1 hle))

omit [IsDomain R] [IsFractionRing R K] in
/-- Passing to the thin defining family preserves independence. -/
theorem thin_isIndependent_of_isIndependent (ℱ : DefiningFamily.{u, v, w} R K)
    (hInd : ℱ.IsIndependent) : ℱ.thin.IsIndependent := by
  intro ω υ hne P hP hω hυ
  exact hInd (fun h => hne (Subtype.ext h)) P hP hω hυ

omit [IsDomain R] [IsFractionRing R K] in
/-- Passing to the thin defining family preserves the rank-one discrete condition. -/
theorem thin_isDiscreteRankOne_of_isDiscreteRankOne (ℱ : DefiningFamily.{u, v, w} R K)
    (hD : ℱ.IsDiscreteRankOne) : ℱ.thin.IsDiscreteRankOne :=
  fun ω => hD ω.1

/-! ### The $c$-closure operator on integral and fractional ideals -/

private def cClosureOp (ℱ : DefiningFamily.{u, v, w} R K) (I : Ideal R) : Ideal R :=
  ⨅ ω : ℱ.Index, Ideal.comap (algebraMap R (ℱ.subring ω))
    (Ideal.map (algebraMap R (ℱ.subring ω)) I)

omit [IsDomain R] [IsFractionRing R K] in
private theorem cClosureOp_mono (ℱ : DefiningFamily.{u, v, w} R K) :
    Monotone (cClosureOp ℱ) :=
  fun _ _ hIJ => iInf_mono fun _ => Ideal.comap_mono (Ideal.map_mono hIJ)

omit [IsDomain R] [IsFractionRing R K] in
private theorem le_cClosureOp (ℱ : DefiningFamily.{u, v, w} R K) (I : Ideal R) :
    I ≤ cClosureOp ℱ I := by
  refine le_iInf fun ω => ?_
  exact Ideal.le_comap_map

omit [IsDomain R] [IsFractionRing R K] in
private theorem cClosureOp_idem (ℱ : DefiningFamily.{u, v, w} R K) (I : Ideal R) :
    cClosureOp ℱ (cClosureOp ℱ I) ≤ cClosureOp ℱ I := by
  refine le_iInf fun ω => ?_
  have h1 : cClosureOp ℱ I ≤
      Ideal.comap (algebraMap R (ℱ.subring ω)) (Ideal.map (algebraMap R (ℱ.subring ω)) I) :=
    iInf_le _ ω
  have h2 : Ideal.map (algebraMap R (ℱ.subring ω)) (cClosureOp ℱ I) ≤
      Ideal.map (algebraMap R (ℱ.subring ω)) I :=
    (Ideal.map_mono h1).trans Ideal.map_comap_le
  exact (iInf_le _ ω).trans (Ideal.comap_mono h2)

/-- The **$c$-closure operator** $I \mapsto I_c = \bigcap_{\omega \in \Omega} (I \Re_\omega \cap R)$
on `Ideal R` determined by a defining family `ℱ`. -/
def cClosure (ℱ : DefiningFamily.{u, v, w} R K) : ClosureOperator (Ideal R) :=
  ClosureOperator.mk' (cClosureOp ℱ) (cClosureOp_mono ℱ) (le_cClosureOp ℱ) (cClosureOp_idem ℱ)

omit [IsDomain R] [IsFractionRing R K] in
/-- Membership characterization of `Ring.DefiningFamily.cClosure`. -/
theorem mem_cClosure_iff (ℱ : DefiningFamily.{u, v, w} R K) (I : Ideal R) (r : R) :
    r ∈ ℱ.cClosure I ↔
      ∀ ω : ℱ.Index,
        algebraMap R (ℱ.subring ω) r ∈ Ideal.map (algebraMap R (ℱ.subring ω)) I := by
  change r ∈ cClosureOp ℱ I ↔ _
  simp [cClosureOp]

omit [IsDomain R] [IsFractionRing R K] in
/-- The $c$-closure operator of `ℱ.thin` coincides with that of `ℱ`. -/
theorem cClosure_thin_eq (ℱ : DefiningFamily.{u, v, w} R K) :
    ℱ.thin.cClosure = ℱ.cClosure := by
  ext I r
  rw [ℱ.thin.mem_cClosure_iff, ℱ.mem_cClosure_iff]
  refine ⟨fun h ω => ?_, fun h ω => h ω.1⟩
  obtain ⟨υ, hυ, hle⟩ := ℱ.exists_mem_thinIndex_le ω
  let ι : ℱ.subring υ →+* ℱ.subring ω := Subalgebra.inclusion hle
  have hcomp : algebraMap R (ℱ.subring ω) = ι.comp (algebraMap R (ℱ.subring υ)) := by
    ext a; rfl
  rw [hcomp, ← Ideal.map_map]
  exact Ideal.mem_map_of_mem ι (h ⟨υ, hυ⟩)

omit [IsDomain R] [IsFractionRing R K] in
/-- $I_c = R$ if and only if $I$ is not contained in $\wp(\omega)$ for any $\omega \in \Omega$. -/
theorem cClosure_eq_top_iff (ℱ : DefiningFamily.{u, v, w} R K) (I : Ideal R) :
    ℱ.cClosure I = ⊤ ↔ ∀ ω : ℱ.Index, ¬ (I ≤ ℱ.center ω) := by
  rw [Ideal.eq_top_iff_one, ℱ.mem_cClosure_iff]
  constructor
  · intro h ω hle
    have := ℱ.isLocalRing ω
    have hmap : Ideal.map (algebraMap R (ℱ.subring ω)) I ≤
        IsLocalRing.maximalIdeal (ℱ.subring ω) := by
      rw [ℱ.center_eq_comap_maximalIdeal ω] at hle
      exact le_trans (Ideal.map_mono hle) Ideal.map_comap_le
    have h1 : (1 : ℱ.subring ω) ∈ IsLocalRing.maximalIdeal (ℱ.subring ω) := by
      apply hmap
      simpa only [map_one] using h ω
    exact Ideal.IsMaximal.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  · intro h ω
    by_cases hsub : I ≤ ℱ.center ω
    · exact absurd hsub (h ω)
    · obtain ⟨a, haI, haω⟩ := IsConcreteLE.not_le_iff_exists.mp hsub
      have hunit : IsUnit (algebraMap R (ℱ.subring ω) a) := not_not.mp haω
      rw [map_one, ← Ideal.eq_top_iff_one]
      exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ haI) hunit

/-- The $c$-closure of `(0)` is `(0)`. -/
@[simp, grind =]
theorem cClosure_bot (ℱ : DefiningFamily.{u, v, w} R K) : ℱ.cClosure ⊥ = ⊥ := by
  ext r
  rw [ℱ.mem_cClosure_iff]
  simp only [Ideal.map_bot, Submodule.mem_bot]
  obtain ⟨ω⟩ := ℱ.nonempty
  refine ⟨fun h => ?_, fun hr ω' => by rw [hr, map_zero]⟩
  have hr0 := h ω
  have hrK : algebraMap R K r = 0 := congrArg Subtype.val hr0
  exact IsFractionRing.injective R K (by simpa using hrK)

omit [IsDomain R] [IsFractionRing R K] in
/-- The $c$-closure of `⊤` is `⊤`. -/
@[grind =]
theorem cClosure_top (ℱ : DefiningFamily.{u, v, w} R K) : ℱ.cClosure ⊤ = ⊤ :=
  ℱ.cClosure.closure_top

/-- An ideal $I \subseteq R$ is a **$c$-ideal** (relative to `ℱ`) if $I_c = I$. -/
def _root_.Ideal.IsCIdeal (ℱ : DefiningFamily.{u, v, w} R K) (I : Ideal R) : Prop :=
  ℱ.cClosure I = I

omit [IsDomain R] [IsFractionRing R K] in
/-- Unfolding of `Ideal.IsCIdeal`. -/
theorem _root_.Ideal.isCIdeal_def (ℱ : DefiningFamily.{u, v, w} R K) (I : Ideal R) :
    Ideal.IsCIdeal ℱ I ↔ ℱ.cClosure I = I :=
  Iff.rfl

omit [IsDomain R] [IsFractionRing R K] in
/-- Every center $\wp(\omega)$ is a $c$-ideal. -/
theorem isCIdeal_center (ℱ : DefiningFamily.{u, v, w} R K) (ω : ℱ.Index) :
    Ideal.IsCIdeal ℱ (ℱ.center ω) := by
  have := ℱ.isLocalRing ω
  apply le_antisymm _ (ℱ.cClosure.le_closure _)
  intro r hr
  rw [ℱ.mem_cClosure_iff] at hr
  have h1 := hr ω
  have h2 : Ideal.map (algebraMap R (ℱ.subring ω)) (ℱ.center ω) ≤
      IsLocalRing.maximalIdeal (ℱ.subring ω) := by
    rw [ℱ.center_eq_comap_maximalIdeal ω]
    exact Ideal.map_comap_le
  rw [ℱ.center_eq_comap_maximalIdeal ω]
  exact Ideal.mem_comap.mpr (h2 h1)

omit [IsFractionRing R K] in
/-- $c$-closure distributes over binary intersection: $(I \cap J)_c = I_c \cap J_c$. -/
theorem cClosure_inf (ℱ : DefiningFamily.{u, v, w} R K) (I J : Ideal R) :
    ℱ.cClosure (I ⊓ J) = ℱ.cClosure I ⊓ ℱ.cClosure J := by
  apply le_antisymm
  · exact le_inf (ℱ.cClosure.monotone inf_le_left) (ℱ.cClosure.monotone inf_le_right)
  · intro r ⟨hrI, hrJ⟩
    have hrI' : r ∈ ℱ.cClosure I := hrI
    have hrJ' : r ∈ ℱ.cClosure J := hrJ
    rw [ℱ.mem_cClosure_iff] at hrI' hrJ' ⊢
    intro ω
    have hP := ℱ.isPrime_center ω
    have hloc : IsLocalization (ℱ.center ω).primeCompl (ℱ.subring ω) :=
      ℱ.isLocalization_center ω
    let S := ℱ.subring ω
    have hmemI : ∃ a ∈ I, ∃ s : (ℱ.center ω).primeCompl,
        algebraMap R S r * algebraMap R S s = algebraMap R S a := by
      obtain ⟨⟨⟨a, haI⟩, s⟩, hEq⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (ℱ.center ω).primeCompl S).mp (hrI' ω)
      exact ⟨a, haI, s, hEq⟩
    have hmemJ : ∃ b ∈ J, ∃ t : (ℱ.center ω).primeCompl,
        algebraMap R S r * algebraMap R S t = algebraMap R S b := by
      obtain ⟨⟨⟨b, hbJ⟩, t⟩, hEq⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (ℱ.center ω).primeCompl S).mp (hrJ' ω)
      exact ⟨b, hbJ, t, hEq⟩
    obtain ⟨a, haI, s, hsEq⟩ := hmemI
    obtain ⟨b, hbJ, t, htEq⟩ := hmemJ
    have hab : (t : R) * a = (s : R) * b := by
      apply @IsLocalization.injective _ _ (ℱ.center ω).primeCompl S _ _ hloc
        (ℱ.center ω).primeCompl_le_nonZeroDivisors
      simp only [map_mul]
      calc
        algebraMap R S t * algebraMap R S a =
            algebraMap R S t * (algebraMap R S r * algebraMap R S s) := by rw [hsEq]
        _ = algebraMap R S s * (algebraMap R S r * algebraMap R S t) := by ring
        _ = algebraMap R S s * algebraMap R S b := by rw [htEq]
    have hmemIJ : (t : R) * a ∈ I ⊓ J :=
      Ideal.mem_inf.mpr ⟨I.mul_mem_left t haI, hab ▸ J.mul_mem_left s hbJ⟩
    have hst : (s : R) * t ∈ (ℱ.center ω).primeCompl :=
      (ℱ.center ω).primeCompl.mul_mem s.2 t.2
    rw [IsLocalization.mem_map_algebraMap_iff (ℱ.center ω).primeCompl S]
    refine ⟨(⟨(t : R) * a, hmemIJ⟩, ⟨(s : R) * t, hst⟩), ?_⟩
    simp only [map_mul]
    calc
      algebraMap R S r * (algebraMap R S s * algebraMap R S t) =
          (algebraMap R S r * algebraMap R S s) * algebraMap R S t := by ring
      _ = algebraMap R S a * algebraMap R S t := by rw [hsEq]
      _ = algebraMap R S t * algebraMap R S a := by ring

omit [IsDomain R] [IsFractionRing R K] in
/-- $(I : J)_c \le (I_c : J_c)$ for all ideals $I, J \subseteq R$. -/
theorem cClosure_colon_le (ℱ : DefiningFamily.{u, v, w} R K) (I J : Ideal R) :
    ℱ.cClosure (I.colon (J : Set R)) ≤ (ℱ.cClosure I).colon (ℱ.cClosure J : Set R) := by
  intro a ha
  rw [Submodule.mem_colon]
  intro b hb
  have ha' : a ∈ ℱ.cClosure (I.colon (J : Set R)) := ha
  have hb' : b ∈ ℱ.cClosure J := hb
  rw [smul_eq_mul]
  rw [ℱ.mem_cClosure_iff] at ha' hb' ⊢
  intro ω
  rw [map_mul]
  have hmul : algebraMap R (ℱ.subring ω) a * algebraMap R (ℱ.subring ω) b ∈
      Ideal.map (algebraMap R (ℱ.subring ω)) (I.colon (J : Set R)) *
        Ideal.map (algebraMap R (ℱ.subring ω)) J :=
    Ideal.mul_mem_mul (ha' ω) (hb' ω)
  rw [← Ideal.map_mul] at hmul
  refine Ideal.map_mono (fun x hx => ?_) hmul
  exact Submodule.mul_induction_on hx
    (fun u hu v hv => by
      have huv : u * v ∈ I := by simpa [smul_eq_mul] using Submodule.mem_colon.mp hu v hv
      exact huv)
    (fun _ _ hxI hyI => I.add_mem hxI hyI)

omit [IsDomain R] [IsFractionRing R K] in
/-- If $I$ is a $c$-ideal, then $(I : J)$ is a $c$-ideal for every ideal $J \subseteq R$. -/
theorem _root_.Ideal.IsCIdeal.colon {ℱ : DefiningFamily.{u, v, w} R K} {I : Ideal R}
    (hI : Ideal.IsCIdeal ℱ I) (J : Ideal R) : Ideal.IsCIdeal ℱ (I.colon (J : Set R)) := by
  apply le_antisymm _ (ℱ.cClosure.le_closure _)
  refine (ℱ.cClosure_colon_le I J).trans ?_
  rw [hI]
  intro a ha
  rw [Submodule.mem_colon] at ha ⊢
  exact fun b hb => ha b (ℱ.cClosure.le_closure J hb)

omit [IsFractionRing R K] in
/-- If $I_c$ is finitely generated, then $(I : I_c)_c = R$. -/
theorem cClosure_colon_self_eq_top_of_fg (ℱ : DefiningFamily.{u, v, w} R K) {I : Ideal R}
    (hfg : (ℱ.cClosure I).FG) :
    ℱ.cClosure (I.colon (ℱ.cClosure I : Set R)) = ⊤ := by
  rw [ℱ.cClosure_eq_top_iff]
  intro ω hle
  obtain ⟨s, hs⟩ := hfg
  have hP := ℱ.isPrime_center ω
  have hloc : IsLocalization (ℱ.center ω).primeCompl (ℱ.subring ω) :=
    ℱ.isLocalization_center ω
  let S := ℱ.subring ω
  have hex : ∀ b ∈ s, ∃ t : R, t ∉ ℱ.center ω ∧ t * b ∈ I := by
    intro b hb
    have hbIc : b ∈ ℱ.cClosure I := hs ▸ Ideal.subset_span hb
    have hmap := (ℱ.mem_cClosure_iff I b).mp hbIc ω
    obtain ⟨⟨⟨a, haI⟩, t⟩, hEq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (ℱ.center ω).primeCompl S).mp hmap
    refine ⟨t, t.2, ?_⟩
    have h2 : (t : R) * b = a := by
      apply @IsLocalization.injective _ _ (ℱ.center ω).primeCompl S _ _ hloc
        (ℱ.center ω).primeCompl_le_nonZeroDivisors
      rw [map_mul, mul_comm]
      exact hEq
    rwa [h2]
  choose t htP htI using hex
  let T : R := ∏ b ∈ s.attach, t b.1 b.2
  have hTP : T ∉ ℱ.center ω := by
    rw [hP.prod_mem_iff]
    rintro ⟨⟨b, hb⟩, -, hmem⟩
    exact htP b hb hmem
  have hTcolon : T ∈ I.colon (ℱ.cClosure I : Set R) := by
    rw [Submodule.mem_colon, ← hs]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem b hb =>
      rw [smul_eq_mul]
      obtain ⟨c, hc⟩ : t b hb ∣ T :=
        Finset.dvd_prod_of_mem _ (Finset.mem_attach s ⟨b, hb⟩)
      rw [hc, mul_right_comm]
      exact Ideal.mul_mem_right c _ (htI b hb)
    | zero => rw [smul_zero]; exact I.zero_mem
    | add _ _ _ _ h1 h2 => rw [smul_add]; exact I.add_mem h1 h2
    | smul c y _ hy =>
      rw [smul_eq_mul, smul_eq_mul, mul_left_comm]
      exact I.mul_mem_left c hy
  exact hTP (hle hTcolon)

/-- Every principal ideal `(a)` of `R` is a $c$-ideal. -/
theorem cClosure_span_singleton (ℱ : DefiningFamily.{u, v, w} R K) (a : R) :
    ℱ.cClosure (Ideal.span {a}) = Ideal.span {a} := by
  by_cases ha : a = 0
  · subst ha
    rw [Ideal.span_singleton_zero]
    exact ℱ.cClosure_bot
  · apply le_antisymm _ (ℱ.cClosure.le_closure _)
    intro r hr
    rw [ℱ.mem_cClosure_iff] at hr
    rw [Ideal.mem_span_singleton]
    have haK : algebraMap R K a ≠ 0 := by
      intro h0
      exact ha ((IsFractionRing.injective R K) (by simpa using h0))
    let u : K := algebraMap R K r / algebraMap R K a
    have huMem : ∀ ω : ℱ.Index, u ∈ ℱ.subring ω := by
      intro ω
      have hω := hr ω
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hω
      obtain ⟨c, hc⟩ := hω
      have hcK : algebraMap R K r = algebraMap R K a * c.1 := by
        simpa [Subalgebra.algebraMap_eq] using congrArg Subtype.val hc
      have huEq : u = c.1 := by
        simp only [u, hcK]
        exact mul_div_cancel_left₀ _ haK
      rw [huEq]
      exact c.2
    obtain ⟨c, hc⟩ := (ℱ.mem_range_iff_forall_mem u).mp huMem
    refine ⟨c, (IsFractionRing.injective R K) ?_⟩
    rw [map_mul, hc]
    simp only [u]
    exact (mul_div_cancel₀ (algebraMap R K r) haK).symm

/-! ### Griffin's approximation theorem on independent thin defining families -/

omit [IsDomain R] [IsFractionRing R K] in
/-- Weak prime-avoidance approximation on a finite subset `S` of a thin defining family:
for $\omega_0 \in S$, there exists $u \in R \setminus \wp(\omega_0)$ belonging to $\wp(\omega)$
for all $\omega \in S \setminus \{\omega_0\}$. -/
theorem IsThin.exists_mem_notMem_center {ℱ : DefiningFamily.{u, v, w} R K}
    (hThin : ℱ.IsThin) (S : Finset ℱ.Index) {ω₀ : ℱ.Index} (_hω₀ : ω₀ ∈ S) :
    ∃ u : R, u ∉ ℱ.center ω₀ ∧ ∀ ω ∈ S, ω ≠ ω₀ → u ∈ ℱ.center ω := by
  classical
  have hP := ℱ.isPrime_center ω₀
  have hex : ∀ ω ∈ S.erase ω₀, ∃ u : R, u ∈ ℱ.center ω ∧ u ∉ ℱ.center ω₀ := by
    intro ω hω
    have hne : ω₀ ≠ ω := (Finset.ne_of_mem_erase hω).symm
    have hnotle := (ℱ.isThin_iff_center.mp hThin) hne
    obtain ⟨u, huω, huω₀⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    exact ⟨u, huω, huω₀⟩
  choose u huω huω₀ using hex
  refine ⟨∏ ω ∈ (S.erase ω₀).attach, u ω.1 ω.2, ?_, ?_⟩
  · rw [hP.prod_mem_iff]
    rintro ⟨⟨ω, hω⟩, -, hmem⟩
    exact huω₀ ω hω hmem
  · intro ω hω hne
    have hmem : ω ∈ S.erase ω₀ := Finset.mem_erase.mpr ⟨hne, hω⟩
    obtain ⟨c, hc⟩ : u ω hmem ∣ ∏ κ ∈ (S.erase ω₀).attach, u κ.1 κ.2 :=
      Finset.dvd_prod_of_mem _ (Finset.mem_attach _ ⟨ω, hmem⟩)
    rw [hc]
    exact (ℱ.center ω).mul_mem_right c (huω ω hmem)

/-- **Griffin's approximation theorem** for thin independent defining families: given a finite
set $S \subseteq \Omega$ and nonzero elements $(a_\omega)_{\omega \in S}$ in $R$, there exists
$t \in R$ generating the same ideal as $a_\omega$ in $\Re_\omega$ for every $\omega \in S$. -/
theorem IsIndependent.exists_valuation_eq {ℱ : DefiningFamily.{u, v, w} R K}
    (hInd : ℱ.IsIndependent) (hThin : ℱ.IsThin)
    (S : Finset ℱ.Index) (a : ℱ.Index → R) (ha : ∀ ω ∈ S, a ω ≠ 0) :
    ∃ t : R, ∀ ω ∈ S,
      Ideal.map (algebraMap R (ℱ.subring ω)) (Ideal.span {t}) =
        Ideal.map (algebraMap R (ℱ.subring ω)) (Ideal.span {a ω}) := by
  classical
  have hRadPrime : ∀ (υ : ℱ.Index) (J : Ideal (ℱ.subring υ)), J ≠ ⊤ → J.radical.IsPrime := by
    intro υ J hJtop
    have := ℱ.valuationRing υ
    refine ⟨fun htop => hJtop (Ideal.radical_eq_top.mp htop), fun {x y} hxy => ?_⟩
    rcases ValuationRing.cond x y with ⟨c, rfl | rfl⟩
    · obtain ⟨n, hn⟩ := hxy
      refine Or.inr ⟨2 * (n + 1), ?_⟩
      have hpow : (x * (x * c)) ^ (n + 1) ∈ J := by
        rw [pow_succ]
        exact J.mul_mem_right _ hn
      have hdvd : (x * (x * c)) ^ (n + 1) ∣ (x * c) ^ (2 * (n + 1)) := by
        refine ⟨c ^ (n + 1), ?_⟩
        ring
      exact J.mem_of_dvd hdvd hpow
    · obtain ⟨n, hn⟩ := hxy
      refine Or.inl ⟨2 * (n + 1), ?_⟩
      have hpow : (y * c * y) ^ (n + 1) ∈ J := by
        rw [pow_succ]
        exact J.mul_mem_right _ hn
      have hdvd : (y * c * y) ^ (n + 1) ∣ (y * c) ^ (2 * (n + 1)) := by
        refine ⟨c ^ (n + 1), ?_⟩
        ring
      exact J.mem_of_dvd hdvd hpow
  have hPair : ∀ (ω υ : ℱ.Index), ω ∈ S → υ ∈ S → ω ≠ υ →
      ∃ x : R, x ∉ ℱ.center ω ∧
        have := ℱ.isLocalRing υ
        algebraMap R (ℱ.subring υ) x ∈
          Ideal.span {algebraMap R (ℱ.subring υ) (a υ)} *
            IsLocalRing.maximalIdeal (ℱ.subring υ) := by
    intro ω υ _ hυS hne
    have := ℱ.isLocalRing υ
    have hlocυ := ℱ.isLocalization_center υ
    let V := ℱ.subring υ
    let J : Ideal V :=
      Ideal.span {algebraMap R V (a υ)} * IsLocalRing.maximalIdeal V
    have hJneTop : J ≠ ⊤ := by
      intro htop
      have hle : J ≤ IsLocalRing.maximalIdeal V := Ideal.mul_le_right
      exact (inferInstance : (IsLocalRing.maximalIdeal V).IsPrime).ne_top
        (top_le_iff.mp (htop ▸ hle))
    have hQprime : J.radical.IsPrime := hRadPrime υ J hJneTop
    let P : Ideal R := Ideal.comap (algebraMap R V) J.radical
    have hPprime : P.IsPrime := hQprime.comap _
    have hPleυ : P ≤ ℱ.center υ := by
      rw [ℱ.center_eq_comap_maximalIdeal υ]
      intro r hr
      obtain ⟨n, hn⟩ := (hr : algebraMap R V r ∈ J.radical)
      have hmemMax : (algebraMap R V r) ^ n ∈ IsLocalRing.maximalIdeal V :=
        (Ideal.mul_le_right : J ≤ IsLocalRing.maximalIdeal V) hn
      exact (inferInstance : (IsLocalRing.maximalIdeal V).IsPrime).mem_of_pow_mem n hmemMax
    have hPneBot : P ≠ ⊥ := by
      intro hbot
      by_cases hmBot : IsLocalRing.maximalIdeal V = ⊥
      · have hcenterBot : ℱ.center υ = ⊥ := by
          rw [ℱ.center_eq_comap_maximalIdeal υ, hmBot]
          ext r
          simp only [Ideal.mem_comap, Submodule.mem_bot]
          exact ⟨fun h0 => IsFractionRing.injective R K (by simpa using congrArg Subtype.val h0),
            fun hr => by rw [hr, map_zero]⟩
        exact (ℱ.isThin_iff_center.mp hThin) hne (hcenterBot ▸ bot_le)
      · have hPυ := ℱ.isPrime_center υ
        obtain ⟨m, hmMax, hm0⟩ := (Submodule.ne_bot_iff _).mp hmBot
        obtain ⟨⟨b, s⟩, hEq⟩ :=
          @IsLocalization.mk'_surjective _ _ (ℱ.center υ).primeCompl V _ _ hlocυ m
        dsimp at hEq
        have hb0 : (b : R) ≠ 0 := by
          intro hb0
          apply hm0
          rw [← hEq, hb0]
          exact @IsLocalization.mk'_zero _ _ (ℱ.center υ).primeCompl V _ _ hlocυ s
        have habMem : a υ * b ∈ P := by
          change algebraMap R V (a υ * b) ∈ J.radical
          refine Ideal.le_radical ?_
          rw [map_mul]
          have hbEq : algebraMap R V b = m * algebraMap R V s := by
            have := @IsLocalization.mk'_spec' _ _ (ℱ.center υ).primeCompl V _ _ hlocυ b s
            rw [hEq, mul_comm] at this
            exact this.symm
          rw [hbEq, ← mul_assoc]
          exact Ideal.mul_mem_right _ J
            (Ideal.mul_mem_mul (Ideal.subset_span rfl) hmMax)
        have hab0 : a υ * b = 0 := by
          rw [hbot, Submodule.mem_bot] at habMem
          exact habMem
        exact mul_ne_zero (ha υ hυS) hb0 hab0
    have hnotleω : ¬ (P ≤ ℱ.center ω) := fun hleω =>
      hPneBot (hInd hne P hPprime hleω hPleυ)
    obtain ⟨c, hcP, hcω⟩ := IsConcreteLE.not_le_iff_exists.mp hnotleω
    obtain ⟨n, hn⟩ := (hcP : algebraMap R V c ∈ J.radical)
    refine ⟨c ^ n, fun hpow => hcω ((ℱ.isPrime_center ω).mem_of_pow_mem n hpow), ?_⟩
    rw [map_pow]
    exact hn
  choose x hxω hxυ using hPair
  let y : ℱ.Index → R := fun ω =>
    if hω : ω ∈ S then
      ∏ υ ∈ (S.erase ω).attach, x ω υ.1 hω (Finset.mem_of_mem_erase υ.2)
        (Finset.ne_of_mem_erase υ.2).symm
    else 1
  refine ⟨∑ ω ∈ S, a ω * y ω, fun ω₀ hω₀ => ?_⟩
  have hPω₀ := ℱ.isPrime_center ω₀
  have := ℱ.isLocalRing ω₀
  let V₀ := ℱ.subring ω₀
  have hyω₀Unit : IsUnit (algebraMap R V₀ (y ω₀)) := by
    have hyNot : y ω₀ ∉ ℱ.center ω₀ := by
      have hyEq : y ω₀ = ∏ υ ∈ (S.erase ω₀).attach, x ω₀ υ.1 hω₀ (Finset.mem_of_mem_erase υ.2)
          (Finset.ne_of_mem_erase υ.2).symm := by
        simp only [y, hω₀, ↓reduceDIte]
      rw [hyEq, hPω₀.prod_mem_iff]
      rintro ⟨⟨υ, hυ⟩, -, hmem⟩
      exact hxω ω₀ υ hω₀ (Finset.mem_of_mem_erase hυ) (Finset.ne_of_mem_erase hυ).symm hmem
    exact not_not.mp hyNot
  have hyOther : ∀ ω ∈ S, ω ≠ ω₀ →
      algebraMap R V₀ (y ω) ∈
        Ideal.span {algebraMap R V₀ (a ω₀)} * IsLocalRing.maximalIdeal V₀ := by
    intro ω hω hne
    have hyEq : y ω = ∏ υ ∈ (S.erase ω).attach, x ω υ.1 hω (Finset.mem_of_mem_erase υ.2)
        (Finset.ne_of_mem_erase υ.2).symm := by
      simp only [y, hω, ↓reduceDIte]
    rw [hyEq]
    have hmemErase : ω₀ ∈ S.erase ω := Finset.mem_erase.mpr ⟨hne.symm, hω₀⟩
    obtain ⟨c, hc⟩ : x ω ω₀ hω hω₀ hne ∣
        ∏ υ ∈ (S.erase ω).attach, x ω υ.1 hω (Finset.mem_of_mem_erase υ.2)
          (Finset.ne_of_mem_erase υ.2).symm :=
      Finset.dvd_prod_of_mem _ (Finset.mem_attach _ ⟨ω₀, hmemErase⟩)
    rw [hc, map_mul]
    exact Ideal.mul_mem_right _ _ (hxυ ω ω₀ hω hω₀ hne)
  have hFactor : ∀ z ∈ Ideal.span {algebraMap R V₀ (a ω₀)} * IsLocalRing.maximalIdeal V₀,
      ∃ m ∈ IsLocalRing.maximalIdeal V₀, z = algebraMap R V₀ (a ω₀) * m := by
    intro z hz
    exact Submodule.mul_induction_on hz
      (fun r hr n hn => by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr
        exact ⟨q * n, (IsLocalRing.maximalIdeal V₀).mul_mem_left q hn, by ring⟩)
      (fun _ _ hu hv => by
        obtain ⟨m₁, hm₁, rfl⟩ := hu
        obtain ⟨m₂, hm₂, rfl⟩ := hv
        exact ⟨m₁ + m₂, (IsLocalRing.maximalIdeal V₀).add_mem hm₁ hm₂, by ring⟩)
  have hterm : ∀ ω ∈ S.erase ω₀, ∃ m ∈ IsLocalRing.maximalIdeal V₀,
      algebraMap R V₀ (a ω * y ω) = algebraMap R V₀ (a ω₀) * m := by
    intro ω hω
    obtain ⟨m, hm, hEq⟩ :=
      hFactor _ (hyOther ω (Finset.mem_of_mem_erase hω) (Finset.ne_of_mem_erase hω))
    refine ⟨algebraMap R V₀ (a ω) * m, (IsLocalRing.maximalIdeal V₀).mul_mem_left _ hm, ?_⟩
    rw [map_mul, hEq]
    ring
  choose m hmMax hmEq using hterm
  let M : V₀ := ∑ ω ∈ (S.erase ω₀).attach, m ω.1 ω.2
  have hMMax : M ∈ IsLocalRing.maximalIdeal V₀ :=
    (IsLocalRing.maximalIdeal V₀).sum_mem fun ⟨ω, hω⟩ _ => hmMax ω hω
  have hsumEq : algebraMap R V₀ (∑ ω ∈ S, a ω * y ω) =
      algebraMap R V₀ (a ω₀) * (algebraMap R V₀ (y ω₀) + M) := by
    rw [← Finset.add_sum_erase S (fun ω => a ω * y ω) hω₀, map_add, map_mul]
    have hrest : algebraMap R V₀ (∑ ω ∈ S.erase ω₀, a ω * y ω) =
        algebraMap R V₀ (a ω₀) * M := by
      rw [map_sum, ← Finset.sum_attach (S.erase ω₀)]
      simp only [M, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ⟨ω, hω⟩ _ => hmEq ω hω
    rw [hrest]
    ring
  have hUnitSum : IsUnit (algebraMap R V₀ (y ω₀) + M) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have hyMem : algebraMap R V₀ (y ω₀) ∈ IsLocalRing.maximalIdeal V₀ := by
      simpa using (IsLocalRing.maximalIdeal V₀).sub_mem hmem hMMax
    exact IsLocalRing.notMem_maximalIdeal.mpr hyω₀Unit hyMem
  obtain ⟨u, hu⟩ := hUnitSum
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, hsumEq, ← hu]
  exact Ideal.span_singleton_mul_right_unit u.isUnit _

end DefiningFamily

end Ring

section FractionalIdeal

variable {R : Type u} [CommRing R] [IsDomain R]
  {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The **$c$-closure** $I_c = \bigcap_{\omega \in \Omega} I \Re_\omega$ of a fractional ideal
`I : FractionalIdeal R⁰ K` relative to a defining family `ℱ`. -/
noncomputable def FractionalIdeal.cClosure (ℱ : Ring.DefiningFamily.{u, v, w} R K)
    (I : FractionalIdeal R⁰ K) : FractionalIdeal R⁰ K where
  val := ⨅ ω : ℱ.Index,
    Submodule.restrictScalars R (Submodule.span (ℱ.subring ω) (I : Set K))
  property := by
    obtain ⟨d, hd0, hdI⟩ := I.2
    refine ⟨d, hd0, fun x hx => ?_⟩
    rw [Submodule.mem_iInf] at hx
    have hmem : ∀ ω : ℱ.Index, d • x ∈ ℱ.subring ω := by
      intro ω
      refine Submodule.span_induction (fun y hy => ?_) ?_ ?_ ?_ (hx ω)
      · obtain ⟨r, hr⟩ := hdI y hy
        rw [← hr]
        exact (ℱ.subring ω).algebraMap_mem r
      · rw [smul_zero]; exact (ℱ.subring ω).zero_mem
      · intro u v _ _ hu hv
        rw [smul_add]; exact (ℱ.subring ω).add_mem hu hv
      · intro c u _ hu
        have hcomm : d • (c • u) = c.1 * (d • u) := by
          simp only [Algebra.smul_def]
          exact mul_left_comm (algebraMap R K d) c.1 u
        rw [hcomm]
        exact (ℱ.subring ω).mul_mem c.2 hu
    obtain ⟨r, hr⟩ := (ℱ.mem_range_iff_forall_mem (d • x)).mp hmem
    exact ⟨r, hr⟩

omit [IsDomain R] [IsFractionRing R K] in
/-- Membership characterization of `FractionalIdeal.cClosure`. -/
@[simp, grind =]
theorem FractionalIdeal.mem_cClosure_iff
    (ℱ : Ring.DefiningFamily.{u, v, w} R K)
    (I : FractionalIdeal R⁰ K) (x : K) :
    x ∈ FractionalIdeal.cClosure ℱ I ↔
      ∀ ω : ℱ.Index, x ∈ Submodule.span (ℱ.subring ω) (I : Set K) := by
  change x ∈ ⨅ ω : ℱ.Index,
    Submodule.restrictScalars R (Submodule.span (ℱ.subring ω) (I : Set K)) ↔ _
  simp [Submodule.mem_iInf]

/-- A fractional ideal `I` is a **$c$-ideal** (relative to `ℱ`) if
`FractionalIdeal.cClosure ℱ I = I`. -/
def FractionalIdeal.IsCIdeal
    (ℱ : Ring.DefiningFamily.{u, v, w} R K)
    (I : FractionalIdeal R⁰ K) : Prop :=
  FractionalIdeal.cClosure ℱ I = I

omit [IsDomain R] [IsFractionRing R K] in
/-- Unfolding of `FractionalIdeal.IsCIdeal`. -/
theorem FractionalIdeal.isCIdeal_def
    (ℱ : Ring.DefiningFamily.{u, v, w} R K)
    (I : FractionalIdeal R⁰ K) :
    FractionalIdeal.IsCIdeal ℱ I ↔ FractionalIdeal.cClosure ℱ I = I :=
  Iff.rfl

omit [IsDomain R] in
private theorem mem_spanSingleton_mul_iff (x : K) (I : FractionalIdeal R⁰ K) (z : K) :
    z ∈ FractionalIdeal.spanSingleton R⁰ x * I ↔ ∃ y ∈ I, x * y = z := by
  have hcoe : ((FractionalIdeal.spanSingleton R⁰ x * I : FractionalIdeal R⁰ K) : Submodule R K) =
      (FractionalIdeal.spanSingleton R⁰ x : Submodule R K) * (I : Submodule R K) :=
    FractionalIdeal.coeToSubmodule_mul _ _
  change z ∈ ((FractionalIdeal.spanSingleton R⁰ x * I : FractionalIdeal R⁰ K) : Submodule R K) ↔ _
  rw [hcoe]
  constructor
  · intro hz
    exact Submodule.mul_induction_on hz
      (fun r hr y hy => by
        obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_spanSingleton R⁰).mp hr
        refine ⟨a • y, I.1.smul_mem a hy, ?_⟩
        simp only [Algebra.smul_def]
        ring)
      (fun _ _ hu hv => by
        obtain ⟨y₁, hy₁, rfl⟩ := hu
        obtain ⟨y₂, hy₂, rfl⟩ := hv
        exact ⟨y₁ + y₂, I.1.add_mem hy₁ hy₂, by ring⟩)
  · rintro ⟨y, hy, rfl⟩
    exact Submodule.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ x) hy

omit [IsDomain R] in
/-- Principal scaling commutes with `FractionalIdeal.cClosure`: $((x) I)_c = (x) I_c$. -/
theorem FractionalIdeal.cClosure_spanSingleton_mul (ℱ : Ring.DefiningFamily.{u, v, w} R K)
    (x : K) (I : FractionalIdeal R⁰ K) :
    FractionalIdeal.cClosure ℱ (FractionalIdeal.spanSingleton R⁰ x * I) =
      FractionalIdeal.spanSingleton R⁰ x * FractionalIdeal.cClosure ℱ I := by
  by_cases hx : x = 0
  · subst hx
    ext z
    simp only [map_zero, zero_mul, FractionalIdeal.mem_cClosure_iff,
      FractionalIdeal.mem_zero_iff]
    obtain ⟨ω⟩ := ℱ.nonempty
    have hspan : ∀ ω' : ℱ.Index,
        Submodule.span (ℱ.subring ω') ((0 : FractionalIdeal R⁰ K) : Set K) = ⊥ := fun ω' =>
      Submodule.span_eq_bot.mpr fun y hy => (FractionalIdeal.mem_zero_iff R⁰).mp hy
    exact ⟨fun h => by simpa [hspan ω] using h ω, fun hz ω' => by simp [hz, hspan ω']⟩
  · ext z
    simp only [FractionalIdeal.mem_cClosure_iff, mem_spanSingleton_mul_iff]
    constructor
    · intro hz
      refine ⟨x⁻¹ * z, fun ω => ?_, mul_inv_cancel_left₀ hx z⟩
      have hω := hz ω
      have hsub : Submodule.span (ℱ.subring ω) ((FractionalIdeal.spanSingleton R⁰ x * I :
          FractionalIdeal R⁰ K) : Set K) ≤
          Submodule.map (LinearMap.mulLeft (ℱ.subring ω) x)
            (Submodule.span (ℱ.subring ω) (I : Set K)) := by
        refine Submodule.span_le.mpr fun y hy => ?_
        obtain ⟨u, huI, rfl⟩ := (mem_spanSingleton_mul_iff x I y).mp hy
        exact ⟨u, Submodule.subset_span huI, rfl⟩
      obtain ⟨u, huSpan, rfl⟩ := hsub hω
      simpa [LinearMap.mulLeft_apply, inv_mul_cancel_left₀ hx] using huSpan
    · rintro ⟨u, hu, rfl⟩ ω
      refine Submodule.span_induction (fun y hy => ?_) ?_ ?_ ?_ (hu ω)
      · exact Submodule.subset_span
          ((mem_spanSingleton_mul_iff x I (x * y)).mpr ⟨y, hy, rfl⟩)
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        rw [mul_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        have hcomm : x * (c • a) = c • (x * a) := by
          change x * (c.1 * a) = c.1 * (x * a)
          ring
        rw [hcomm]
        exact Submodule.smul_mem _ c ha

end FractionalIdeal

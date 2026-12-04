module

public import PaperLib.RingTheory.MvPolynomial.PolymatroidalLocalization
public import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
public import PaperLib.RingTheory.Depth.Grade

import PaperLib.RingTheory.Ideal.PrimaryDecomposition
import Mathlib.Data.Finset.Max

/-!
# Stability Indices and Localization of Monomial Associated Primes

Over a commutative ring `R` and variable index `V`, this module introduces the associated-prime
stability index `MvPolynomial.assStabilityIndex`, depth stability index
`MvPolynomial.depthStabilityIndex`, stable associated primes `MvPolynomial.stableAssociatedPrimes`,
and stable depth `MvPolynomial.stableDepth` for ideals of `MvPolynomial V R`, together with their
basic order-theoretic API and relationships under associated-prime stabilization and depth
antitonicity.

Over a field `k` and finite variable set `V`, it characterizes vanishing depth
`idealOfVars V k ∈ J.associatedPrimes ↔ depth_𝔪(k[X_V] ⧸ J) = 0`, proves the elementary monomial
colon bijection linking `coordVarIdeal k T ∈ J.associatedPrimes` to membership of the
homogeneous maximal ideal in the associated primes of the monomial localization
`monomialLocalization J T`, decomposes non-maximal associated primes via single-variable
localizations, proves stability-index monotonicity under monomial localization, and establishes the
localization supremum formula for `assStabilityIndex J` when the homogeneous maximal ideal never
appears among the associated primes of powers of `J`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MvPolynomial.assStabilityIndex`, `MvPolynomial.assStabilityIndex_def`,
  `MvPolynomial.depthStabilityIndex`, `MvPolynomial.depthStabilityIndex_def`,
  `MvPolynomial.stableAssociatedPrimes`, `MvPolynomial.stableAssociatedPrimes_def`,
  `MvPolynomial.mem_stableAssociatedPrimes_iff`, `MvPolynomial.stableDepth`,
  `MvPolynomial.stableDepth_def`: stability indices, stable associated primes, and stable depth.
* `MvPolynomial.one_le_assStabilityIndex_of_exists`,
  `MvPolynomial.associatedPrimes_pow_eq_of_assStabilityIndex_le`,
  `MvPolynomial.stableAssociatedPrimes_eq_associatedPrimes_pow`,
  `MvPolynomial.assStabilityIndex_le_of_forall`, `MvPolynomial.assStabilityIndex_eq_one_iff`,
  `MvPolynomial.mem_stableAssociatedPrimes_iff_of_mono`,
  `MvPolynomial.one_le_depthStabilityIndex_of_exists`,
  `MvPolynomial.depth_pow_eq_stableDepth_of_le`, `MvPolynomial.depthStabilityIndex_le_of_forall`,
  `MvPolynomial.depthStabilityIndex_eq_one_iff`,
  `MvPolynomial.depthStabilityIndex_le_assStabilityIndex_of_idealOfVars_mem`,
  `MvPolynomial.depthStabilityIndex_eq_sInf_idealOfVars_mem`: stability API and comparisons.
* `MvPolynomial.IsMonomialIdeal.idealOfVars_mem_associatedPrimes_iff_depth_eq_zero`,
  `MvPolynomial.IsMonomialIdeal.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization`,
  `MvPolynomial.IsMonomialIdeal.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization_subset`,
  `MvPolynomial.IsMonomialIdeal.mem_associatedPrimes_ne_idealOfVars_iff`, and
`MvPolynomial.IsMonomialIdeal.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization_of_subset`
  (plus `exists_assStability_monomialLocalization`, `assStabilityIndex_monomialLocalization_le`,
  `assStabilityIndex_eq_sup_monomialLocalization`, and
  `exists_assStabilityIndex_eq_monomialLocalization` in `MvPolynomial.IsMonomialIdeal`): depth-zero
  equivalence, monomial localization bijection, and stability-index reduction.
* `MvPolynomial.monomialStability_witness_finTwo_rat`: concrete `Fin 2` witness over `ℚ`.
-/

public section

universe v u

namespace MvPolynomial

/-! ### 1. Stability Definitions and Basic API -/

section StabilityDefs

/-- The **associated-prime stability index** of `I : Ideal (MvPolynomial V R)`: the least
`t₀ ≥ 1` such that `(I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes` for all `t ≥ t₀`, or
`0` if no such `t₀` exists. -/
noncomputable def assStabilityIndex {V : Type*} {R : Type*} [CommRing R]
    (I : Ideal (MvPolynomial V R)) : ℕ :=
  sInf {t₀ : ℕ | 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes}

/-- Definitional unfolding of `MvPolynomial.assStabilityIndex`. -/
lemma assStabilityIndex_def {V : Type*} {R : Type*} [CommRing R]
    (I : Ideal (MvPolynomial V R)) :
    assStabilityIndex I =
      sInf {t₀ : ℕ | 1 ≤ t₀ ∧
        ∀ t : ℕ, t₀ ≤ t → (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes} :=
  (rfl)

/-- The **depth stability index** of `I : Ideal (MvPolynomial V R)`: the least `t₀ ≥ 1` such
that the `idealOfVars V R`-grade of `MvPolynomial V R ⧸ I ^ t` equals that of
`MvPolynomial V R ⧸ I ^ t₀` for all `t ≥ t₀`, or `0` if no such `t₀` exists. -/
noncomputable def depthStabilityIndex {V : Type v} {R : Type u} [CommRing R]
    (I : Ideal (MvPolynomial V R)) : ℕ :=
  sInf {t₀ : ℕ | 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
    (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t)) =
      (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t₀))}

/-- Definitional unfolding of `MvPolynomial.depthStabilityIndex`. -/
lemma depthStabilityIndex_def {V : Type v} {R : Type u} [CommRing R]
    (I : Ideal (MvPolynomial V R)) :
    depthStabilityIndex I =
      sInf {t₀ : ℕ | 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
        (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t)) =
          (idealOfVars V R).depth
            (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t₀))} :=
  (rfl)

/-- The set of **stably associated primes** of `I : Ideal (MvPolynomial V R)`: prime ideals
lying in `(I ^ t).associatedPrimes` for all sufficiently large `t`. -/
def stableAssociatedPrimes {V : Type*} {R : Type*} [CommRing R]
    (I : Ideal (MvPolynomial V R)) : Set (Ideal (MvPolynomial V R)) :=
  {P : Ideal (MvPolynomial V R) |
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → P ∈ (I ^ t).associatedPrimes}

/-- Definitional unfolding of `MvPolynomial.stableAssociatedPrimes`. -/
lemma stableAssociatedPrimes_def {V : Type*} {R : Type*} [CommRing R]
    (I : Ideal (MvPolynomial V R)) :
    stableAssociatedPrimes I =
      {P : Ideal (MvPolynomial V R) |
        ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → P ∈ (I ^ t).associatedPrimes} :=
  (rfl)

/-- Membership characterization for `MvPolynomial.stableAssociatedPrimes`. -/
@[simp, grind =]
theorem mem_stableAssociatedPrimes_iff {V : Type*} {R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial V R)} {P : Ideal (MvPolynomial V R)} :
    P ∈ stableAssociatedPrimes I ↔
      ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → P ∈ (I ^ t).associatedPrimes :=
  Iff.rfl

/-- The **stable depth** of `I : Ideal (MvPolynomial V R)`: the `idealOfVars V R`-grade of
`MvPolynomial V R ⧸ I ^ depthStabilityIndex I`. -/
noncomputable def stableDepth {V : Type v} {R : Type u} [CommRing R]
    (I : Ideal (MvPolynomial V R)) : ℕ∞ :=
  (idealOfVars V R).depth
    (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ depthStabilityIndex I))

/-- Definitional unfolding of `MvPolynomial.stableDepth`. -/
lemma stableDepth_def {V : Type v} {R : Type u} [CommRing R]
    (I : Ideal (MvPolynomial V R)) :
    stableDepth I =
      (idealOfVars V R).depth
        (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ depthStabilityIndex I)) :=
  (rfl)

end StabilityDefs

section StabilityAPI

/-- When associated primes of powers of `I` eventually stabilize, `1 ≤ assStabilityIndex I`. -/
theorem one_le_assStabilityIndex_of_exists {V : Type*} {R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial V R)}
    (h : ∃ t₀ : ℕ, 1 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t → (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes) :
    1 ≤ assStabilityIndex I := by
  rw [assStabilityIndex_def]
  have hne : {t₀ : ℕ | 1 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t → (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes}.Nonempty := h
  exact (Nat.sInf_mem hne).1

/-- For all `t ≥ assStabilityIndex I`, `(I ^ t).associatedPrimes` equals
`(I ^ assStabilityIndex I).associatedPrimes` whenever associated primes stabilize. -/
theorem associatedPrimes_pow_eq_of_assStabilityIndex_le {V : Type*} {R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial V R)}
    (hstab : ∃ t₀ : ℕ, 1 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t → (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes)
    {t : ℕ} (ht : assStabilityIndex I ≤ t) :
    (I ^ t).associatedPrimes = (I ^ assStabilityIndex I).associatedPrimes := by
  rw [assStabilityIndex_def] at ht ⊢
  have hne : {t₀ : ℕ | 1 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t → (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes}.Nonempty := hstab
  exact (Nat.sInf_mem hne).2 t ht

/-- Whenever associated primes of powers of `I` stabilize, `stableAssociatedPrimes I` coincides
with `(I ^ assStabilityIndex I).associatedPrimes`. -/
theorem stableAssociatedPrimes_eq_associatedPrimes_pow {V : Type*} {R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial V R)}
    (hstab : ∃ t₀ : ℕ, 1 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t → (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes) :
    stableAssociatedPrimes I = (I ^ assStabilityIndex I).associatedPrimes := by
  ext P
  rw [mem_stableAssociatedPrimes_iff]
  refine ⟨fun ⟨t₀, _, ht₀⟩ ↦ ?_, fun hP ↦ ⟨assStabilityIndex I,
    one_le_assStabilityIndex_of_exists hstab, fun t ht ↦
      (associatedPrimes_pow_eq_of_assStabilityIndex_le hstab ht).symm ▸ hP⟩⟩
  have ht : assStabilityIndex I ≤ max t₀ (assStabilityIndex I) := le_max_right _ _
  have hmem : P ∈ (I ^ max t₀ (assStabilityIndex I)).associatedPrimes :=
    ht₀ _ (le_max_left _ _)
  rwa [associatedPrimes_pow_eq_of_assStabilityIndex_le hstab ht] at hmem

/-- Upper bound on `assStabilityIndex I` from stabilization starting at `t₀ ≥ 1`. -/
theorem assStabilityIndex_le_of_forall {V : Type*} {R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial V R)} {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (h : ∀ t : ℕ, t₀ ≤ t → (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes) :
    assStabilityIndex I ≤ t₀ := by
  rw [assStabilityIndex_def]
  exact Nat.sInf_le ⟨ht₀, h⟩

/-- Characterization of `assStabilityIndex I = 1` under eventual stabilization. -/
theorem assStabilityIndex_eq_one_iff {V : Type*} {R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial V R)}
    (hstab : ∃ t₀ : ℕ, 1 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t → (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes) :
    assStabilityIndex I = 1 ↔
      ∀ t : ℕ, 1 ≤ t → (I ^ t).associatedPrimes = I.associatedPrimes := by
  refine ⟨fun h1 t ht ↦ ?_, fun h ↦ le_antisymm ?_ (one_le_assStabilityIndex_of_exists hstab)⟩
  · have hpow := associatedPrimes_pow_eq_of_assStabilityIndex_le hstab (h1 ▸ ht)
    rwa [h1, pow_one] at hpow
  · exact assStabilityIndex_le_of_forall le_rfl fun t ht ↦ by simpa only [pow_one] using h t ht

/-- Under persistence `Ass(I ^ t) ⊆ Ass(I ^ (t + 1))` for `t ≥ 1`, a prime is stably
associated to `I` if and only if it is associated to some positive power `I ^ t`. -/
theorem mem_stableAssociatedPrimes_iff_of_mono {V : Type*} {R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial V R)}
    (hmono : ∀ t : ℕ, 1 ≤ t → (I ^ t).associatedPrimes ⊆ (I ^ (t + 1)).associatedPrimes)
    {P : Ideal (MvPolynomial V R)} :
    P ∈ stableAssociatedPrimes I ↔ ∃ t : ℕ, 1 ≤ t ∧ P ∈ (I ^ t).associatedPrimes := by
  rw [mem_stableAssociatedPrimes_iff]
  refine ⟨fun ⟨t₀, ht₀, h⟩ ↦ ⟨t₀, ht₀, h t₀ le_rfl⟩, fun ⟨t₀, ht₀, hP⟩ ↦ ⟨t₀, ht₀, fun t ht ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [← add_assoc]
    exact hmono (t₀ + k) (by omega) (ih (by omega))

/-- When the `idealOfVars`-grade of `MvPolynomial V R ⧸ I ^ t` eventually stabilizes,
`1 ≤ depthStabilityIndex I`. -/
theorem one_le_depthStabilityIndex_of_exists {V : Type v} {R : Type u} [CommRing R]
    {I : Ideal (MvPolynomial V R)}
    (h : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t)) =
        (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t₀))) :
    1 ≤ depthStabilityIndex I := by
  rw [depthStabilityIndex_def]
  have hne : {t₀ : ℕ | 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t)) =
        (idealOfVars V R).depth
          (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t₀))}.Nonempty := h
  exact (Nat.sInf_mem hne).1

/-- For all `t ≥ depthStabilityIndex I`, the `idealOfVars`-grade of `MvPolynomial V R ⧸ I ^ t`
equals `stableDepth I` whenever depth eventually stabilizes. -/
theorem depth_pow_eq_stableDepth_of_le {V : Type v} {R : Type u} [CommRing R]
    {I : Ideal (MvPolynomial V R)}
    (hstab : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t)) =
        (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t₀)))
    {t : ℕ} (ht : depthStabilityIndex I ≤ t) :
    (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t)) =
      stableDepth I := by
  rw [stableDepth_def]
  rw [depthStabilityIndex_def] at ht ⊢
  have hne : {t₀ : ℕ | 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t)) =
        (idealOfVars V R).depth
          (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t₀))}.Nonempty := hstab
  exact (Nat.sInf_mem hne).2 t ht

/-- Upper bound on `depthStabilityIndex I` from depth stabilization starting at `t₀ ≥ 1`. -/
theorem depthStabilityIndex_le_of_forall {V : Type v} {R : Type u} [CommRing R]
    {I : Ideal (MvPolynomial V R)} {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (h : ∀ t : ℕ, t₀ ≤ t →
      (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t)) =
        (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t₀))) :
    depthStabilityIndex I ≤ t₀ := by
  rw [depthStabilityIndex_def]
  exact Nat.sInf_le ⟨ht₀, h⟩

/-- Characterization of `depthStabilityIndex I = 1` under eventual depth stabilization. -/
theorem depthStabilityIndex_eq_one_iff {V : Type v} {R : Type u} [CommRing R]
    {I : Ideal (MvPolynomial V R)}
    (hstab : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t)) =
        (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t₀))) :
    depthStabilityIndex I = 1 ↔ ∀ t : ℕ, 1 ≤ t →
      (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I ^ t)) =
        (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ I)) := by
  refine ⟨fun h1 t ht ↦ ?_, fun h ↦ le_antisymm ?_ (one_le_depthStabilityIndex_of_exists hstab)⟩
  · have hd := depth_pow_eq_stableDepth_of_le hstab (h1 ▸ ht)
    rwa [stableDepth_def, h1, pow_one] at hd
  · exact depthStabilityIndex_le_of_forall le_rfl fun t ht ↦ by
      rw [pow_one]
      exact h t ht

private lemma depth_eq_zero_of_idealOfVars_mem_associatedPrimes
    {V : Type v} {R : Type u} [CommRing R] [IsNoetherianRing R] [Finite V]
    {J : Ideal (MvPolynomial V R)} (hm : idealOfVars V R ∈ J.associatedPrimes) :
    (idealOfVars V R).depth (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ J)) = 0 := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient] at hm
  exact (Ideal.depth_eq_zero_iff_exists_associatedPrimes (idealOfVars V R)
    (ModuleCat.of (MvPolynomial V R) (MvPolynomial V R ⧸ J))).mpr ⟨idealOfVars V R, hm, le_rfl⟩

/-- When `idealOfVars V R` is a stably associated prime of `I` and associated primes of powers of
`I` stabilize, `depthStabilityIndex I ≤ assStabilityIndex I`. -/
theorem depthStabilityIndex_le_assStabilityIndex_of_idealOfVars_mem
    {V : Type v} {R : Type u} [CommRing R] [IsNoetherianRing R] [Finite V]
    {I : Ideal (MvPolynomial V R)}
    (hstab : ∃ t₀ : ℕ, 1 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t → (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes)
    (hm : idealOfVars V R ∈ stableAssociatedPrimes I) :
    depthStabilityIndex I ≤ assStabilityIndex I := by
  have hm_idx : idealOfVars V R ∈ (I ^ assStabilityIndex I).associatedPrimes := by
    rwa [← stableAssociatedPrimes_eq_associatedPrimes_pow hstab]
  refine depthStabilityIndex_le_of_forall (one_le_assStabilityIndex_of_exists hstab) fun t ht ↦ ?_
  have hmt : idealOfVars V R ∈ (I ^ t).associatedPrimes := by
    rwa [associatedPrimes_pow_eq_of_assStabilityIndex_le hstab ht]
  rw [depth_eq_zero_of_idealOfVars_mem_associatedPrimes hmt,
    depth_eq_zero_of_idealOfVars_mem_associatedPrimes hm_idx]

end StabilityAPI

/-! ### 2. Depth-Zero Criterion and Monomial Localization Bijection -/

section DepthZeroAndLocalization

/-- Over a field `k` and finite variable set `V`, for any monomial ideal `J`, the homogeneous
maximal ideal `idealOfVars V k` is an associated prime of `J` if and only if the
`idealOfVars V k`-grade of `MvPolynomial V k ⧸ J` equals `0`. -/
theorem IsMonomialIdeal.idealOfVars_mem_associatedPrimes_iff_depth_eq_zero
    {V : Type v} {k : Type u} [Field k] [Finite V] {J : Ideal (MvPolynomial V k)}
    (hJ : IsMonomialIdeal J) :
    idealOfVars V k ∈ J.associatedPrimes ↔
      (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ J)) = 0 := by
  refine ⟨depth_eq_zero_of_idealOfVars_mem_associatedPrimes, fun hd ↦ ?_⟩
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  obtain ⟨p, hp, hle⟩ := (Ideal.depth_eq_zero_iff_exists_associatedPrimes (idealOfVars V k)
    (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ J))).mp hd
  have hp_eq : p = coordVarIdeal k {v : V | X v ∈ p} :=
    hJ.eq_coordVarIdeal_of_isAssociatedPrime hp
  have huniv : {v : V | X v ∈ p} = Set.univ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hle (Ideal.subset_span ⟨v, rfl⟩)
  rw [huniv, coordVarIdeal_univ] at hp_eq
  exact hp_eq ▸ hp

/-- When `J` is a monomial ideal with antitone power depth and `idealOfVars V k` stably associated
to `J`, `depthStabilityIndex J` is the least `t ≥ 1` at which `idealOfVars V k` is an associated
prime of `J ^ t`. -/
theorem depthStabilityIndex_eq_sInf_idealOfVars_mem
    {V : Type v} {k : Type u} [Field k] [Finite V] {J : Ideal (MvPolynomial V k)}
    (hJ : IsMonomialIdeal J)
    (hanti : Antitone fun t : ℕ ↦
      (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ J ^ t)))
    (hm : idealOfVars V k ∈ stableAssociatedPrimes J) :
    depthStabilityIndex J =
      sInf {t : ℕ | 1 ≤ t ∧ idealOfVars V k ∈ (J ^ t).associatedPrimes} := by
  let S : Set ℕ := {t : ℕ | 1 ≤ t ∧ idealOfVars V k ∈ (J ^ t).associatedPrimes}
  have hmem_iff (t : ℕ) :
      idealOfVars V k ∈ (J ^ t).associatedPrimes ↔
        (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ J ^ t)) = 0 :=
    (hJ.pow t).idealOfVars_mem_associatedPrimes_iff_depth_eq_zero
  obtain ⟨t₀, ht₀, hm₀⟩ := mem_stableAssociatedPrimes_iff.mp hm
  have hSne : S.Nonempty := ⟨t₀, ht₀, hm₀ t₀ le_rfl⟩
  obtain ⟨ht_one, ht_ass⟩ := Nat.sInf_mem hSne
  have ht_d0 :
      (idealOfVars V k).depth
        (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ J ^ sInf S)) = 0 :=
    (hmem_iff (sInf S)).mp ht_ass
  have hstab_at : ∀ t : ℕ, sInf S ≤ t →
      (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ J ^ t)) =
        (idealOfVars V k).depth
          (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ J ^ sInf S)) := by
    intro t ht
    rw [ht_d0]
    exact le_antisymm (ht_d0 ▸ hanti ht) bot_le
  have hstab : ∃ t₁ : ℕ, 1 ≤ t₁ ∧ ∀ t : ℕ, t₁ ≤ t →
      (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ J ^ t)) =
        (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ J ^ t₁)) :=
    ⟨sInf S, ht_one, hstab_at⟩
  refine le_antisymm (depthStabilityIndex_le_of_forall ht_one hstab_at) ?_
  refine Nat.sInf_le ⟨one_le_depthStabilityIndex_of_exists hstab, ?_⟩
  rw [hmem_iff, depth_pow_eq_stableDepth_of_le hstab le_rfl,
    ← depth_pow_eq_stableDepth_of_le hstab (le_max_right (sInf S) _)]
  exact hstab_at (max (sInf S) (depthStabilityIndex J)) (le_max_left _ _) |>.trans ht_d0

private lemma filter_subtypeDomain_le_add {V : Type*} (T : Set V) [DecidablePred (· ∈ T)]
    (α δ : V →₀ ℕ) (hsub : δ.subtypeDomain (· ∈ T) ≤ α.subtypeDomain (· ∈ T)) :
    δ ≤ α + δ.filter (· ∉ T) := by
  classical
  intro v
  rw [Finsupp.add_apply, Finsupp.filter_apply]
  by_cases hv : v ∈ T
  · simp only [hv, not_true_eq_false, ↓reduceIte, add_zero]
    exact hsub ⟨v, hv⟩
  · simp only [hv, not_false_eq_true, ↓reduceIte]
    omega

/-- **Elementary monomial localization bijection.** Over `[Field k] [Finite V]`, for any
monomial ideal `J` and variable subset `T : Set V`, `coordVarIdeal k T` is an associated prime of
`J` if and only if `idealOfVars (↥T) k` is an associated prime of `monomialLocalization J T`. -/
theorem IsMonomialIdeal.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization
    {V : Type v} {k : Type u} [Field k] [Finite V] {J : Ideal (MvPolynomial V k)}
    (hJ : IsMonomialIdeal J) (T : Set V) :
    coordVarIdeal k T ∈ J.associatedPrimes ↔
      idealOfVars (↥T) k ∈ (monomialLocalization J T).associatedPrimes := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hJT : IsMonomialIdeal (monomialLocalization J T) :=
    isMonomialIdeal_monomialLocalization hJ T
  rw [hJ.mem_associatedPrimes_iff_exists_monomial_colon, ← coordVarIdeal_univ k (ι := ↥T),
    hJT.mem_associatedPrimes_iff_exists_monomial_colon]
  constructor
  · rintro ⟨α, hα⟩
    let β : ↥T →₀ ℕ := α.subtypeDomain (· ∈ T)
    refine ⟨β, le_antisymm ?_ ?_⟩
    · have hcol_mon : IsMonomialIdeal
          ((monomialLocalization J T).colon ({monomial β (1 : k)} : Set (MvPolynomial ↥T k))) :=
        hJT.isMonomialIdeal_colon_singleton_monomial β
      intro f hf
      rw [mem_coordVarIdeal_iff]
      intro γ hγ
      have hγ_col : monomial γ (1 : k) ∈
          (monomialLocalization J T).colon ({monomial β (1 : k)} : Set (MvPolynomial ↥T k)) :=
        hcol_mon.mem_iff.mp hf γ hγ
      rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul] at hγ_col
      by_cases hγ0 : γ = 0
      · subst hγ0
        rw [zero_add] at hγ_col
        obtain ⟨δ, hδ_min, hδ_le⟩ := (monomial_mem_monomialLocalization_iff hJ T β).mp hγ_col
        have hle := filter_subtypeDomain_le_add T α δ hδ_le
        have hmemJ : monomial (α + δ.filter (· ∉ T)) (1 : k) ∈ J :=
          monomial_one_mem_of_le hle hδ_min.prop
        have hcolJ : monomial (δ.filter (· ∉ T)) (1 : k) ∈ coordVarIdeal k T := by
          rw [← hα, Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial,
            one_mul, add_comm]
          exact hmemJ
        rw [mem_coordVarIdeal_iff, support_monomial, ite_eq_right one_ne_zero] at hcolJ
        obtain ⟨v, hvT, hv0⟩ := hcolJ _ (Finset.mem_singleton_self _)
        simp only [Finsupp.filter_apply, hvT, not_true_eq_false, ↓reduceIte] at hv0
        exact False.elim (hv0 rfl)
      · obtain ⟨u, hu⟩ := Finsupp.ne_iff.mp hγ0
        exact ⟨u, Set.mem_univ u, hu⟩
    · rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨u, -, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
        one_mul]
      have huT : X u.1 ∈ J.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) := by
        rw [hα, coordVarIdeal_def]
        exact Ideal.subset_span ⟨u.1, u.2, rfl⟩
      rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul] at huT
      have hloc : monomialLocMap k T (monomial (Finsupp.single u.1 1 + α) (1 : k)) ∈
          monomialLocalization J T := by
        rw [monomialLocalization_def]
        exact Ideal.mem_map_of_mem (monomialLocMap k T).toRingHom huT
      rw [monomialLocMap_monomial] at hloc
      have hsub_eq : (Finsupp.single u.1 1 + α).subtypeDomain (· ∈ T) = β + Finsupp.single u 1 := by
        ext w
        rw [Finsupp.subtypeDomain_apply, Finsupp.add_apply, Finsupp.add_apply]
        by_cases hwu : w = u
        · subst hwu; simp [β, add_comm]
        · have hne : w.1 ≠ u.1 := fun h ↦ hwu (Subtype.ext h)
          simp [β, hwu, hne]
      rwa [hsub_eq, add_comm] at hloc
  · rintro ⟨β, hβ⟩
    let α : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v : V ↦
      if hv : v ∈ T then β ⟨v, hv⟩ else iDegree J v
    have hα_sub : α.subtypeDomain (· ∈ T) = β := by
      ext u
      simp [α, u.2]
    refine ⟨α, le_antisymm ?_ ?_⟩
    · have hcol_mon : IsMonomialIdeal (J.colon ({monomial α (1 : k)} : Set (MvPolynomial V k))) :=
        hJ.isMonomialIdeal_colon_singleton_monomial α
      intro f hf
      rw [mem_coordVarIdeal_iff]
      intro γ hγ
      have hγ_col : monomial γ (1 : k) ∈
          J.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) :=
        hcol_mon.mem_iff.mp hf γ hγ
      rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul] at hγ_col
      by_contra hnot
      push Not at hnot
      have hγ_sub : γ.subtypeDomain (· ∈ T) = 0 := by
        ext u
        exact hnot u.1 u.2
      have hloc : monomial ((γ + α).subtypeDomain (· ∈ T)) (1 : k) ∈
          monomialLocalization J T := by
        rw [← monomialLocMap_monomial, monomialLocalization_def]
        exact Ideal.mem_map_of_mem (monomialLocMap k T).toRingHom hγ_col
      have hadd_sub : (γ + α).subtypeDomain (· ∈ T) = β := by
        ext u
        rw [Finsupp.subtypeDomain_apply, Finsupp.add_apply,
          show γ u.1 = (γ.subtypeDomain (· ∈ T)) u from rfl, hγ_sub, Finsupp.zero_apply, zero_add]
        exact congrFun (congrArg DFunLike.coe hα_sub) u
      rw [hadd_sub] at hloc
      have h1_mem : (1 : MvPolynomial ↥T k) ∈ coordVarIdeal k (Set.univ : Set ↥T) := by
        rw [← hβ, Submodule.mem_colon_singleton, smul_eq_mul, one_mul]
        exact hloc
      exact (isPrime_coordVarIdeal k (Set.univ : Set ↥T)).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    · rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨v, hvT, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
        one_mul]
      let vT : ↥T := ⟨v, hvT⟩
      have hv_col : X vT ∈ (monomialLocalization J T).colon
          ({monomial β (1 : k)} : Set (MvPolynomial ↥T k)) := by
        rw [hβ, coordVarIdeal_def]
        exact Ideal.subset_span ⟨vT, Set.mem_univ vT, rfl⟩
      rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul] at hv_col
      obtain ⟨δ, hδ_min, hδ_le⟩ :=
        (monomial_mem_monomialLocalization_iff hJ T (Finsupp.single vT 1 + β)).mp hv_col
      refine monomial_one_mem_of_le (fun w ↦ ?_) hδ_min.prop
      rw [Finsupp.add_apply]
      by_cases hwT : w ∈ T
      · have hw_le := hδ_le ⟨w, hwT⟩
        rw [Finsupp.subtypeDomain_apply, Finsupp.add_apply] at hw_le
        have hsingle : (Finsupp.single vT 1) ⟨w, hwT⟩ = (Finsupp.single v 1) w := by
          by_cases hwv : w = v
          · subst hwv; simp [vT]
          · have hne : (⟨w, hwT⟩ : ↥T) ≠ vT := fun h ↦ hwv (congrArg Subtype.val h)
            simp [hwv, hne]
        have hαw : α w = β ⟨w, hwT⟩ := by simp [α, hwT]
        rwa [hsingle, ← hαw] at hw_le
      · have hdeg := le_iDegree_of_mem_minimalMonomialExponents hδ_min w
        have hαw : α w = iDegree J w := by simp [α, hwT]
        omega

private lemma mem_of_mem_val_image {V : Type*} {T' : Set V} {S : Set ↥T'} {v : V}
    (hv : v ∈ Subtype.val '' S) : ∃ hvT' : v ∈ T', (⟨v, hvT'⟩ : ↥T') ∈ S := by
  obtain ⟨⟨a, haT'⟩, haS, rfl⟩ := hv
  exact ⟨haT', haS⟩

private def subtypeValImageEquiv {V : Type*} {T' : Set V} (S : Set ↥T') :
    ↥S ≃ ↥(Subtype.val '' S) where
  toFun x := ⟨x.1.1, x.1, x.2, rfl⟩
  invFun y := ⟨⟨y.1, (mem_of_mem_val_image y.2).1⟩, (mem_of_mem_val_image y.2).2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

private lemma monomialLocalization_comp_renameEquiv {V k : Type*} [CommSemiring k]
    (J : Ideal (MvPolynomial V k)) {T' : Set V} (S : Set ↥T') :
    (monomialLocalization (monomialLocalization J T') S).map
        (renameEquiv k (subtypeValImageEquiv S)).toRingEquiv.toRingHom =
      monomialLocalization J (Subtype.val '' S) := by
  rw [monomialLocalization_def, monomialLocalization_def, monomialLocalization_def,
    Ideal.map_map, Ideal.map_map]
  congr 1
  apply MvPolynomial.ringHom_ext (fun r ↦ by simp)
  intro v
  dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [AlgEquiv.coe_toRingEquiv, renameEquiv_apply]
  by_cases hvS : v ∈ Subtype.val '' S
  · obtain ⟨hvT', hS⟩ := mem_of_mem_val_image hvS
    rw [monomialLocMap_X_of_mem hvT', monomialLocMap_X_of_mem hS, rename_X,
      monomialLocMap_X_of_mem hvS]
    rfl
  · rw [monomialLocMap_X_of_notMem hvS]
    by_cases hvT' : v ∈ T'
    · have hnotS : (⟨v, hvT'⟩ : ↥T') ∉ S := fun h ↦ hvS ⟨⟨v, hvT'⟩, h, rfl⟩
      rw [monomialLocMap_X_of_mem hvT', monomialLocMap_X_of_notMem hnotS, map_one]
    · rw [monomialLocMap_X_of_notMem hvT', map_one, map_one]

private lemma associatedPrimes_map_ringEquiv {A B : Type*} [CommSemiring A] [CommSemiring B]
    (e : A ≃+* B) {I P : Ideal A} (hP : P ∈ I.associatedPrimes) :
    P.map e.toRingHom ∈ (I.map e.toRingHom).associatedPrimes := by
  rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_def] at hP ⊢
  obtain ⟨hP_prime, x, hx⟩ := hP
  have hmap (K : Ideal A) : K.map e.toRingHom = K.comap e.symm.toRingHom :=
    le_antisymm (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by simpa using ha)
      fun b hb ↦ by simpa using Ideal.mem_map_of_mem e.toRingHom (Ideal.mem_comap.mp hb)
  refine ⟨?_, e x, ?_⟩
  · rw [hmap P]
    exact hP_prime.comap e.symm.toRingHom
  · have hcol : (I.map e.toRingHom).colon {e x} = (I.colon {x}).map e.toRingHom := by
      ext b
      obtain ⟨a, rfl⟩ := e.surjective b
      rw [Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul, hmap I, hmap (I.colon {x}),
        Ideal.mem_comap, Ideal.mem_comap]
      simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply,
        Submodule.mem_colon_singleton, smul_eq_mul]
    rw [hcol, hmap P, hmap (I.colon {x}), ← Ideal.comap_radical, hx]

private lemma associatedPrimes_map_ringEquiv_iff {A B : Type*} [CommSemiring A] [CommSemiring B]
    (e : A ≃+* B) (I P : Ideal A) :
    P.map e.toRingHom ∈ (I.map e.toRingHom).associatedPrimes ↔ P ∈ I.associatedPrimes := by
  refine ⟨fun h ↦ ?_, associatedPrimes_map_ringEquiv e⟩
  have h' := associatedPrimes_map_ringEquiv e.symm h
  simpa only [RingEquiv.toRingHom_eq_coe, Ideal.map_map, RingEquiv.symm_comp, Ideal.map_id] using h'

private lemma map_renameEquiv_idealOfVars {W₁ W₂ k : Type*} [CommSemiring k] (e : W₁ ≃ W₂) :
    (idealOfVars W₁ k).map (renameEquiv k e).toRingEquiv.toRingHom = idealOfVars W₂ k := by
  rw [idealOfVars, Ideal.map_span, idealOfVars]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_range, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv, renameEquiv_apply]
  refine ⟨?_, fun ⟨w, hw⟩ ↦ ⟨X (e.symm w), ⟨e.symm w, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨e v, (rename_X e v).symm⟩
  · rw [rename_X, Equiv.apply_symm_apply, hw]

/-- Iterated localization correspondence for associated coordinate-variable primes: for any subset
`S : Set ↥T'`, `coordVarIdeal k (Subtype.val '' S)` is associated to `J` if and only if
`coordVarIdeal k S` is associated to `monomialLocalization J T'`. -/
theorem IsMonomialIdeal.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization_subset
    {V : Type v} {k : Type u} [Field k] [Finite V] {J : Ideal (MvPolynomial V k)}
    (hJ : IsMonomialIdeal J) {T' : Set V} (S : Set ↥T') :
    coordVarIdeal k (Subtype.val '' S) ∈ J.associatedPrimes ↔
      coordVarIdeal k S ∈ (monomialLocalization J T').associatedPrimes := by
  have h1 := hJ.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization (Subtype.val '' S)
  have hJT' := isMonomialIdeal_monomialLocalization hJ T'
  have h2 := hJT'.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization S
  rw [h1, h2, ← map_renameEquiv_idealOfVars (subtypeValImageEquiv S),
    ← monomialLocalization_comp_renameEquiv J S, associatedPrimes_map_ringEquiv_iff]

/-- Subset form of `coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization_subset`: when
`T ⊆ T'`, `coordVarIdeal k T ∈ J.associatedPrimes` if and only if
`coordVarIdeal k (Subtype.val ⁻¹' T) ∈ (monomialLocalization J T').associatedPrimes`. -/
theorem IsMonomialIdeal.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization_of_subset
    {V : Type v} {k : Type u} [Field k] [Finite V] {J : Ideal (MvPolynomial V k)}
    (hJ : IsMonomialIdeal J) {T T' : Set V} (hTT' : T ⊆ T') :
    coordVarIdeal k T ∈ J.associatedPrimes ↔
      coordVarIdeal k (Subtype.val ⁻¹' T : Set ↥T') ∈
        (monomialLocalization J T').associatedPrimes := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' T : Set ↥T') = T := by
    ext v
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hTT' hv, hv⟩⟩
  simpa only [himg] using
    hJ.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization_subset
      (Subtype.val ⁻¹' T : Set ↥T')

private lemma map_rename_subtypeVal_coordVarIdeal {V k : Type*} [CommSemiring k] {T' : Set V}
    (S : Set ↥T') :
    (coordVarIdeal k S).map
        (MvPolynomial.rename (Subtype.val : ↥T' → V)).toRingHom =
      coordVarIdeal k (Subtype.val '' S) := by
  rw [coordVarIdeal_def, Ideal.map_span, coordVarIdeal_def, Set.image_image]
  congr 1
  ext p
  simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X]
  exact ⟨fun ⟨u, hu, hp⟩ ↦ ⟨u.1, ⟨u, hu, rfl⟩, hp⟩,
    fun ⟨v, ⟨u, hu, heq⟩, hp⟩ ↦ ⟨u, hu, heq ▸ hp⟩⟩

/-- **Localization decomposition of non-maximal associated primes.** Over `[Field k] [Finite V]`,
for a monomial ideal `J`, a prime `P` belongs to `J.associatedPrimes \ {idealOfVars V k}` if and
only if `P` is the extension along `MvPolynomial.rename Subtype.val` of an associated prime of
`monomialLocalization J {u | u ≠ i}` for some variable `i : V`. -/
theorem IsMonomialIdeal.mem_associatedPrimes_ne_idealOfVars_iff
    {V : Type v} {k : Type u} [Field k] [Finite V] {J P : Ideal (MvPolynomial V k)}
    (hJ : IsMonomialIdeal J) :
    (P ∈ J.associatedPrimes ∧ P ≠ idealOfVars V k) ↔
      ∃ i : V, ∃ Q ∈ (monomialLocalization J {u : V | u ≠ i}).associatedPrimes,
        P = Q.map
          (MvPolynomial.rename (Subtype.val : ↥({u : V | u ≠ i} : Set V) → V)).toRingHom := by
  constructor
  · rintro ⟨hP, hne⟩
    have hP_eq : P = coordVarIdeal k {v : V | X v ∈ P} := by
      rw [Ideal.ideal_associatedPrimes_eq_quotient] at hP
      exact hJ.eq_coordVarIdeal_of_isAssociatedPrime hP
    have hex : ∃ i : V, i ∉ ({v : V | X v ∈ P} : Set V) := by
      by_contra hall
      push Not at hall
      apply hne
      rw [hP_eq, show {v : V | X v ∈ P} = Set.univ from Set.eq_univ_of_forall hall,
        coordVarIdeal_univ]
    obtain ⟨i, hi⟩ := hex
    have hsub : {v : V | X v ∈ P} ⊆ {u : V | u ≠ i} := fun v hv hvi ↦ hi (hvi ▸ hv)
    let S : Set ↥({u : V | u ≠ i} : Set V) := Subtype.val ⁻¹' {v : V | X v ∈ P}
    have hQ : coordVarIdeal k S ∈ (monomialLocalization J {u : V | u ≠ i}).associatedPrimes :=
      (hJ.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization_of_subset hsub).mp
        (hP_eq ▸ hP)
    refine ⟨i, coordVarIdeal k S, hQ, ?_⟩
    have himg : Subtype.val '' S = {v : V | X v ∈ P} := by
      ext v
      simp only [S, Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hsub hv, hv⟩⟩
    rw [map_rename_subtypeVal_coordVarIdeal, himg, ← hP_eq]
  · rintro ⟨i, Q, hQ, rfl⟩
    have hJT : IsMonomialIdeal (monomialLocalization J {u : V | u ≠ i}) :=
      isMonomialIdeal_monomialLocalization hJ {u : V | u ≠ i}
    have hQ_eq : Q = coordVarIdeal k {u : ↥({u : V | u ≠ i} : Set V) | X u ∈ Q} := by
      rw [Ideal.ideal_associatedPrimes_eq_quotient] at hQ
      exact hJT.eq_coordVarIdeal_of_isAssociatedPrime hQ
    let S : Set ↥({u : V | u ≠ i} : Set V) := {u | X u ∈ Q}
    have hP_eq :
        Q.map (MvPolynomial.rename (Subtype.val : ↥({u : V | u ≠ i} : Set V) → V)).toRingHom =
          coordVarIdeal k (Subtype.val '' S) := by
      conv_lhs => rw [hQ_eq]
      exact map_rename_subtypeVal_coordVarIdeal S
    refine ⟨?_, ?_⟩
    · rw [hP_eq]
      exact (hJ.coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization_subset S).mpr
        (hQ_eq ▸ hQ)
    · intro heq
      have hXi : X (R := k) i ∈ coordVarIdeal k (Subtype.val '' S) := by
        rw [← hP_eq, heq]
        exact Ideal.subset_span ⟨i, rfl⟩
      rw [mem_coordVarIdeal_iff] at hXi
      have hi_supp : Finsupp.single i 1 ∈ (X (R := k) i).support := by
        classical
        rw [X, support_monomial, ite_eq_right one_ne_zero]
        exact Finset.mem_singleton_self _
      obtain ⟨j, ⟨u, _, hu_eq⟩, hji⟩ := hXi _ hi_supp
      by_cases hji_eq : j = i
      · exact u.2 (hu_eq.trans hji_eq)
      · exact hji (Finsupp.single_eq_of_ne hji_eq)

private lemma associatedPrimes_monomialLocalization_pow_eq
    {V : Type v} {k : Type u} [Field k] [Finite V] {J : Ideal (MvPolynomial V k)}
    (hJ : IsMonomialIdeal J) (T : Set V) {t₁ t₂ : ℕ}
    (heq : (J ^ t₁).associatedPrimes = (J ^ t₂).associatedPrimes) :
    ((monomialLocalization J T) ^ t₁).associatedPrimes =
      ((monomialLocalization J T) ^ t₂).associatedPrimes := by
  have hmem (t : ℕ) (Q : Ideal (MvPolynomial ↥T k)) :
      Q ∈ ((monomialLocalization J T) ^ t).associatedPrimes ↔
        coordVarIdeal k {u : ↥T | X u ∈ Q} ∈ ((monomialLocalization J T) ^ t).associatedPrimes ∧
          Q = coordVarIdeal k {u : ↥T | X u ∈ Q} := by
    refine ⟨fun hQ ↦ ?_, fun ⟨hQ, hQ_eq⟩ ↦ hQ_eq ▸ hQ⟩
    have hmon : IsMonomialIdeal ((monomialLocalization J T) ^ t) :=
      (isMonomialIdeal_monomialLocalization hJ T).pow t
    have hQ_eq : Q = coordVarIdeal k {u : ↥T | X u ∈ Q} := by
      rw [Ideal.ideal_associatedPrimes_eq_quotient] at hQ
      exact hmon.eq_coordVarIdeal_of_isAssociatedPrime hQ
    exact ⟨hQ_eq ▸ hQ, hQ_eq⟩
  ext Q
  rw [hmem t₁ Q, hmem t₂ Q, ← monomialLocalization_pow, ← monomialLocalization_pow,
    ← (hJ.pow t₁).coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization_subset,
    ← (hJ.pow t₂).coordVarIdeal_mem_associatedPrimes_iff_monomialLocalization_subset, heq]

/-- Eventual associated-prime stability of powers of a monomial ideal `J` passes to every
monomial localization `monomialLocalization J T`. -/
theorem IsMonomialIdeal.exists_assStability_monomialLocalization
    {V : Type v} {k : Type u} [Field k] [Finite V] {J : Ideal (MvPolynomial V k)}
    (hJ : IsMonomialIdeal J)
    (hstab : ∃ t₀ : ℕ, 1 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t → (J ^ t).associatedPrimes = (J ^ t₀).associatedPrimes)
    (T : Set V) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ((monomialLocalization J T) ^ t).associatedPrimes =
        ((monomialLocalization J T) ^ t₀).associatedPrimes := by
  refine ⟨assStabilityIndex J, one_le_assStabilityIndex_of_exists hstab, fun t ht ↦ ?_⟩
  exact associatedPrimes_monomialLocalization_pow_eq hJ T
    (associatedPrimes_pow_eq_of_assStabilityIndex_le hstab ht)

/-- **Stability-index monotonicity under monomial localization.** Over `[Field k] [Finite V]`,
for any monomial ideal `J` whose powers have stabilizing associated primes,
`assStabilityIndex (monomialLocalization J T) ≤ assStabilityIndex J`. -/
theorem IsMonomialIdeal.assStabilityIndex_monomialLocalization_le
    {V : Type v} {k : Type u} [Field k] [Finite V] {J : Ideal (MvPolynomial V k)}
    (hJ : IsMonomialIdeal J)
    (hstab : ∃ t₀ : ℕ, 1 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t → (J ^ t).associatedPrimes = (J ^ t₀).associatedPrimes)
    (T : Set V) :
    assStabilityIndex (monomialLocalization J T) ≤ assStabilityIndex J := by
  refine assStabilityIndex_le_of_forall (one_le_assStabilityIndex_of_exists hstab) fun t ht ↦ ?_
  exact associatedPrimes_monomialLocalization_pow_eq hJ T
    (associatedPrimes_pow_eq_of_assStabilityIndex_le hstab ht)

/-- **Localization supremum formula for associated-prime stability.** Over `[Field k] [Fintype V]`
with `[Nonempty V]`, if `J` is a monomial ideal whose powers have stabilizing associated primes and
`idealOfVars V k ∉ (J ^ t).associatedPrimes` for all `t ≥ 1`, then `assStabilityIndex J` equals
the supremum of `assStabilityIndex (monomialLocalization J {u | u ≠ i})` over `i : V`. -/
theorem IsMonomialIdeal.assStabilityIndex_eq_sup_monomialLocalization
    {V : Type v} {k : Type u} [Field k] [Fintype V] [Nonempty V]
    {J : Ideal (MvPolynomial V k)} (hJ : IsMonomialIdeal J)
    (hstab : ∃ t₀ : ℕ, 1 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t → (J ^ t).associatedPrimes = (J ^ t₀).associatedPrimes)
    (hnot : ∀ t : ℕ, 1 ≤ t → idealOfVars V k ∉ (J ^ t).associatedPrimes) :
    assStabilityIndex J =
      Finset.univ.sup fun i : V ↦ assStabilityIndex (monomialLocalization J {u : V | u ≠ i}) := by
  let s : ℕ :=
    Finset.univ.sup fun i : V ↦ assStabilityIndex (monomialLocalization J {u : V | u ≠ i})
  refine le_antisymm ?_ (Finset.sup_le fun i _ ↦
    hJ.assStabilityIndex_monomialLocalization_le hstab {u : V | u ≠ i})
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hi₀_stab := hJ.exists_assStability_monomialLocalization hstab {u : V | u ≠ i₀}
  have hs_pos : 1 ≤ s :=
    (one_le_assStabilityIndex_of_exists hi₀_stab).trans
      (Finset.le_sup (f := fun i : V ↦ assStabilityIndex (monomialLocalization J {u : V | u ≠ i}))
        (Finset.mem_univ i₀))
  refine assStabilityIndex_le_of_forall hs_pos fun t ht ↦ ?_
  ext P
  have hP_iff (m : ℕ) (hm : 1 ≤ m) :
      P ∈ (J ^ m).associatedPrimes ↔
        ∃ i : V, ∃ Q ∈ ((monomialLocalization J {u : V | u ≠ i}) ^ m).associatedPrimes,
          P = Q.map
            (MvPolynomial.rename (Subtype.val : ↥({u : V | u ≠ i} : Set V) → V)).toRingHom := by
    have hnotm := hnot m hm
    have h1 : P ∈ (J ^ m).associatedPrimes ↔
        P ∈ (J ^ m).associatedPrimes ∧ P ≠ idealOfVars V k :=
      ⟨fun h ↦ ⟨h, fun heq ↦ hnotm (heq ▸ h)⟩, fun h ↦ h.1⟩
    rw [h1, (hJ.pow m).mem_associatedPrimes_ne_idealOfVars_iff]
    simp only [monomialLocalization_pow]
  rw [hP_iff t (hs_pos.trans ht), hP_iff s hs_pos]
  refine exists_congr fun i ↦ ?_
  have hi_stab := hJ.exists_assStability_monomialLocalization hstab {u : V | u ≠ i}
  have hi_le_s : assStabilityIndex (monomialLocalization J {u : V | u ≠ i}) ≤ s :=
    Finset.le_sup (f := fun j : V ↦ assStabilityIndex (monomialLocalization J {u : V | u ≠ j}))
      (Finset.mem_univ i)
  rw [associatedPrimes_pow_eq_of_assStabilityIndex_le hi_stab (hi_le_s.trans ht),
    associatedPrimes_pow_eq_of_assStabilityIndex_le hi_stab hi_le_s]

/-- Under the hypotheses of `assStabilityIndex_eq_sup_monomialLocalization`, some single-variable
monomial localization `monomialLocalization J {u | u ≠ i}` attains `assStabilityIndex J`. -/
theorem IsMonomialIdeal.exists_assStabilityIndex_eq_monomialLocalization
    {V : Type v} {k : Type u} [Field k] [Finite V] [Nonempty V]
    {J : Ideal (MvPolynomial V k)} (hJ : IsMonomialIdeal J)
    (hstab : ∃ t₀ : ℕ, 1 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t → (J ^ t).associatedPrimes = (J ^ t₀).associatedPrimes)
    (hnot : ∀ t : ℕ, 1 ≤ t → idealOfVars V k ∉ (J ^ t).associatedPrimes) :
    ∃ i : V,
      assStabilityIndex J = assStabilityIndex (monomialLocalization J {u : V | u ≠ i}) := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [hJ.assStabilityIndex_eq_sup_monomialLocalization hstab hnot]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset V) Finset.univ_nonempty
    fun i : V ↦ assStabilityIndex (monomialLocalization J {u : V | u ≠ i})
  exact ⟨i, hi⟩

end DepthZeroAndLocalization

/-! ### 3. Concrete Non-Vacuity Witness in `MvPolynomial (Fin 2) ℚ` -/

section Witness

/-- Concrete non-vacuity witness in `ℚ[X₀, X₁]`: `J = (X₀ ^ 2, X₁)` is a monomial ideal that is
`(X₀, X₁)`-primary in every positive power, satisfying `assStabilityIndex J = 1`,
`depthStabilityIndex J = 1`, `stableDepth J = 0`, and `stableAssociatedPrimes J = {(X₀, X₁)}`. -/
theorem monomialStability_witness_finTwo_rat :
    let J : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X (0 : Fin 2) ^ 2, X 1}
    IsMonomialIdeal J ∧
      assStabilityIndex J = 1 ∧
      depthStabilityIndex J = 1 ∧
      stableDepth J = 0 ∧
      stableAssociatedPrimes J = {idealOfVars (Fin 2) ℚ} := by
  intro J
  have hJ_span : J = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      {Finsupp.single 0 2, Finsupp.single 1 1}) := by
    simp only [J, Set.image_insert_eq, Set.image_singleton, X_pow_eq_monomial]
    rfl
  have hJ_mon : IsMonomialIdeal J :=
    hJ_span ▸ isMonomialIdeal_span_monomial_image _
  have hm_max : (idealOfVars (Fin 2) ℚ).IsMaximal := by
    let ev : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ := aeval (fun _ ↦ 0)
    have hsurj : Function.Surjective ev.toRingHom := fun q ↦
      ⟨C q, by simp [ev]⟩
    have hker : RingHom.ker ev.toRingHom = idealOfVars (Fin 2) ℚ := by
      refine le_antisymm ?_ ?_
      · have hmod (p : MvPolynomial (Fin 2) ℚ) : p - C (ev p) ∈ idealOfVars (Fin 2) ℚ := by
          refine MvPolynomial.induction_on
            (motive := fun p ↦ p - C (ev p) ∈ idealOfVars (Fin 2) ℚ) p
            (fun _ ↦ by simp [ev])
            (fun f g hf hg ↦ by
              convert add_mem hf hg using 1
              simp only [map_add]
              ring)
            (fun f i _ ↦ by
              simp only [ev, map_mul, aeval_X, mul_zero, map_zero, sub_zero]
              exact Ideal.mul_mem_left _ f (Ideal.subset_span ⟨i, rfl⟩))
        intro p hp
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hp
        have hm := hmod p
        rwa [hp, map_zero, sub_zero] at hm
      · rw [idealOfVars, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        simp [ev, RingHom.mem_ker]
    exact hker ▸ RingHom.ker_isMaximal_of_surjective ev.toRingHom hsurj
  have hJ_rad : J.radical = idealOfVars (Fin 2) ℚ := by
    refine le_antisymm ?_ ?_
    · rw [(isPrime_idealOfVars (Fin 2) ℚ).radical_le_iff, Ideal.span_le]
      rintro _ (rfl | rfl)
      · rw [sq]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
      · exact Ideal.subset_span ⟨1, rfl⟩
    · rw [idealOfVars, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Ideal.mem_radical_iff.mpr ⟨2, Ideal.subset_span (Set.mem_insert _ _)⟩
      · exact Ideal.le_radical
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hass_pow (t : ℕ) (ht : 1 ≤ t) :
      (J ^ t).associatedPrimes = {idealOfVars (Fin 2) ℚ} := by
    have hrad_t : (J ^ t).radical = idealOfVars (Fin 2) ℚ := by
      rw [Ideal.radical_pow _ (by omega), hJ_rad]
    have hprim : (J ^ t).IsPrimary :=
      (Ideal.isPPrimary_of_isMaximal_radical hm_max hrad_t).isPrimary
    rw [Ideal.ideal_associatedPrimes_eq_quotient,
      associatedPrimes.eq_singleton_of_isPrimary hprim, hrad_t]
  have hass_eq (t : ℕ) (ht : 1 ≤ t) : (J ^ t).associatedPrimes = J.associatedPrimes := by
    rw [hass_pow t ht, ← pow_one J, hass_pow 1 le_rfl]
  have hstab_ass : ∃ t₀ : ℕ, 1 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t → (J ^ t).associatedPrimes = (J ^ t₀).associatedPrimes :=
    ⟨1, le_rfl, fun t ht ↦ by rw [hass_eq t ht, pow_one]⟩
  have hass_idx : assStabilityIndex J = 1 :=
    (assStabilityIndex_eq_one_iff hstab_ass).mpr hass_eq
  have hd_zero (t : ℕ) (ht : 1 ≤ t) :
      (idealOfVars (Fin 2) ℚ).depth
        (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ ⧸ J ^ t)) = 0 := by
    refine ((hJ_mon.pow t).idealOfVars_mem_associatedPrimes_iff_depth_eq_zero).mp ?_
    rw [hass_pow t ht]
    exact Set.mem_singleton _
  have hd_eq (t : ℕ) (ht : 1 ≤ t) :
      (idealOfVars (Fin 2) ℚ).depth
          (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ ⧸ J ^ t)) =
        (idealOfVars (Fin 2) ℚ).depth
          (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ ⧸ J)) := by
    rw [hd_zero t ht, ← pow_one J, hd_zero 1 le_rfl]
  have hstab_d : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      (idealOfVars (Fin 2) ℚ).depth
          (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ ⧸ J ^ t)) =
        (idealOfVars (Fin 2) ℚ).depth
          (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ ⧸ J ^ t₀)) :=
    ⟨1, le_rfl, fun t ht ↦ by rw [hd_eq t ht, pow_one]⟩
  have hd_idx : depthStabilityIndex J = 1 :=
    (depthStabilityIndex_eq_one_iff hstab_d).mpr hd_eq
  have hstable_d : stableDepth J = 0 := by
    rw [stableDepth_def, hd_idx]
    exact hd_zero 1 le_rfl
  have hstable_ass : stableAssociatedPrimes J = {idealOfVars (Fin 2) ℚ} := by
    rw [stableAssociatedPrimes_eq_associatedPrimes_pow hstab_ass, hass_idx, pow_one,
      ← pow_one J, hass_pow 1 le_rfl]
  exact ⟨hJ_mon, hass_idx, hd_idx, hstable_d, hstable_ass⟩

end Witness

end MvPolynomial

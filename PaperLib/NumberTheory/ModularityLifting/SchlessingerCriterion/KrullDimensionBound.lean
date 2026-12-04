module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.RingTheory.KrullDimension.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.OfQuotient

/-!
# Krull Dimension of Formal Power Series Quotients and DVR Lower Bounds

Under standard Lean axioms, this module establishes the Krull dimension identities, regularity
transfers, and Krull height lower bounds for formal power series rings and obstructed power series
quotient presentations underlying Mazur's Galois deformation dimension estimate (Mazur 1989,
Section 1.6, Proposition 2, Schlessinger 1968, Theorem 2.11, and Böckle 2013, Proposition 2.2,
Theorem 2.4, and Corollary 2.5):

1. **Multivariate formal power series dimension and regularity**: for a Noetherian local ring `O`
   and `d : ℕ`, `MvPowerSeries (Fin d) O` is a Noetherian local ring of finite Krull dimension
   `ringKrullDim (MvPowerSeries (Fin d) O) = ringKrullDim O + d`, and inherits `IsRegularLocalRing`
   whenever `O` is regular local, specializing to `d` over a field and `d + 1` over a discrete
   valuation ring.
2. **Natural-number Krull dimension and obstructed quotient lower bounds**: for any ideal
   `J ≤ maximalIdeal (MvPowerSeries (Fin d₁) O)` (or explicit family `f : Fin d₂ → MvPowerSeries
   (Fin d₁) O` in the maximal ideal), `MvPowerSeries (Fin d₁) O ⧸ J` is a Noetherian local ring of
   finite Krull dimension satisfying `ringKrullDim O + d₁ ≤ ringKrullDim (S ⧸ J) + d₂` and the
   integer inequality `(krullDimNat O : ℤ) + d₁ - d₂ ≤ krullDimNat (S ⧸ J)`, together with the
   `O`-algebra presentation class `SchlessingerHull.IsObstructedPresentation`.
3. **Mazur's DVR Krull dimension lower bound and sharpness witnesses**: over any discrete valuation
   ring `O` (such as `ℤ_[p]`), `(d₁ + 1 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Ideal.span (Set.range f))
   + d₂` and `(d₁ : ℤ) - d₂ + 1 ≤ krullDimNat (S ⧸ Ideal.span (Set.range f))`. We also provide
   unobstructed `ℤ_[p]` witnesses, the obstructed dual-number sharpness witness `k⟦X₀⟧ / (X₀²)` of
   Krull dimension `0 = 1 - 1 + 0`, a strict-inequality witness `ℤ_[p]⟦X₀⟧ / (X₀², X₀³)` with
   nonzero dependent relations where `krullDimNat = 1 > 0 = 1 - 2 + 1`, and the non-proper ideal
   counterexample `f 0 = 1` showing the maximal-ideal hypothesis cannot be dropped.

## Main declarations

- `SchlessingerHull.isNoetherianRing_mvPowerSeries_fin`,
  `SchlessingerHull.maximalIdeal_mvPowerSeries_eq_comap_constantCoeff`,
  `SchlessingerHull.ringKrullDim_mvPowerSeries_fin`,
  `SchlessingerHull.isRegularLocalRing_mvPowerSeries_fin`,
  `SchlessingerHull.ringKrullDim_mvPowerSeries_field`,
  `SchlessingerHull.ringKrullDim_mvPowerSeries_dvr`.
- `SchlessingerHull.krullDimNat`, `SchlessingerHull.natCast_krullDimNat`,
  `SchlessingerHull.krullDimNat_mvPowerSeries_fin`,
  `SchlessingerHull.isLocalRing_quot_of_le_maximalIdeal`,
  `SchlessingerHull.finiteRingKrullDim_quotient_of_le_maximalIdeal`,
  `SchlessingerHull.ringKrullDim_add_le_quotient_add_spanFinrank`,
  `SchlessingerHull.ringKrullDim_add_le_quotient_add_rel`,
  `SchlessingerHull.krullDimNat_add_sub_le_quotient`.
- `SchlessingerHull.IsObstructedPresentation`,
  `SchlessingerHull.isObstructedPresentation_iff`,
  `SchlessingerHull.IsObstructedPresentation.ringKrullDim_add_le`,
  `SchlessingerHull.IsObstructedPresentation.krullDimNat_add_sub_le`,
  `SchlessingerHull.ringKrullDim_dvr_le_quotient_add_rel`,
  `SchlessingerHull.krullDimNat_dvr_sub_add_one_le_quotient`,
  `SchlessingerHull.IsObstructedPresentation.krullDimNat_dvr_sub_add_one_le`.
- `SchlessingerHull.ringKrullDim_mvPowerSeries_padicInt`,
  `SchlessingerHull.ringKrullDim_field_quotient_X_sq`,
  `SchlessingerHull.sharpness_field_quotient_X_sq`,
  `SchlessingerHull.strict_lt_padicInt_dependent_obstructions`,
  `SchlessingerHull.not_ringKrullDim_add_le_of_unit_rel`.
-/

@[expose] public section

open scoped nonZeroDivisors

namespace SchlessingerHull

/-! ### 1. Multivariate formal power series Krull dimension, regularity, and `krullDimNat` -/

/-- Multivariate formal power series `MvPowerSeries (Fin d) O` over a Noetherian commutative ring
`O` form a Noetherian ring, proved by induction on `d` via `MvPowerSeries.isEmptyEquiv` and
`MvPowerSeries.finSuccEquiv`. -/
theorem isNoetherianRing_mvPowerSeries_fin (O : Type*) [CommRing O] [IsNoetherianRing O]
    (d : ℕ) : IsNoetherianRing (MvPowerSeries (Fin d) O) := by
  induction d with
  | zero =>
    exact isNoetherianRing_of_ringEquiv O
      (MvPowerSeries.isEmptyEquiv (Fin 0) O).toRingEquiv.symm
  | succ d ih =>
    have hprev : IsNoetherianRing (MvPowerSeries (Fin d) O) := ih
    exact isNoetherianRing_of_ringEquiv (PowerSeries (MvPowerSeries (Fin d) O))
      (MvPowerSeries.finSuccEquiv O d).toRingEquiv.symm

/-- Over a local ring `O`, the maximal ideal of `MvPowerSeries σ O` is the preimage of
`IsLocalRing.maximalIdeal O` under `MvPowerSeries.constantCoeff`. -/
theorem maximalIdeal_mvPowerSeries_eq_comap_constantCoeff {σ O : Type*} [CommRing O]
    [IsLocalRing O] :
    IsLocalRing.maximalIdeal (MvPowerSeries σ O) =
      (IsLocalRing.maximalIdeal O).comap MvPowerSeries.constantCoeff := by
  ext f
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_comap,
    MvPowerSeries.isUnit_iff_constantCoeff]

/-- A formal power series belongs to `IsLocalRing.maximalIdeal (MvPowerSeries σ O)` if and only if
its constant coefficient belongs to `IsLocalRing.maximalIdeal O`. -/
theorem mem_maximalIdeal_mvPowerSeries_iff {σ O : Type*} [CommRing O] [IsLocalRing O]
    {f : MvPowerSeries σ O} :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ O) ↔
      MvPowerSeries.constantCoeff f ∈ IsLocalRing.maximalIdeal O := by
  rw [maximalIdeal_mvPowerSeries_eq_comap_constantCoeff, Ideal.mem_comap]

/-- Every coordinate indeterminate `MvPowerSeries.X i` belongs to the maximal ideal of
`MvPowerSeries σ O` over any local ring `O`. -/
theorem X_mem_maximalIdeal_mvPowerSeries {σ O : Type*} [CommRing O] [IsLocalRing O] (i : σ) :
    MvPowerSeries.X i ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ O) := by
  rw [mem_maximalIdeal_mvPowerSeries_iff, MvPowerSeries.constantCoeff_X]
  exact zero_mem _

/-- Over a Noetherian local ring `O`, `MvPowerSeries (Fin d) O` has finite Krull dimension. -/
theorem finiteRingKrullDim_mvPowerSeries_fin (O : Type*) [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] (d : ℕ) : FiniteRingKrullDim (MvPowerSeries (Fin d) O) :=
  inferInstance

/-- **Krull dimension of multivariate formal power series** (`\label{thm:ml-sc-krull-dim-bound}`
(1)): over any Noetherian local ring `O`, adjoining `d` formal power series variables adds `d` to
the Krull dimension. -/
theorem ringKrullDim_mvPowerSeries_fin (O : Type*) [CommRing O] [IsNoetherianRing O]
    (d : ℕ) :
    ringKrullDim (MvPowerSeries (Fin d) O) = ringKrullDim O + d := by
  induction d with
  | zero =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) O).toRingEquiv,
      Nat.cast_zero, add_zero]
  | succ d ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv O d).toRingEquiv,
      PowerSeries.ringKrullDim_of_isNoetherianRing, ih,
      Nat.cast_add, Nat.cast_one, add_assoc]

/-- **Regularity of multivariate formal power series** (`\label{thm:ml-sc-krull-dim-bound}` (1)):
if `O` is a regular local ring, then `MvPowerSeries (Fin d) O` is a regular local ring for every
`d : ℕ`. -/
theorem isRegularLocalRing_mvPowerSeries_fin (O : Type*) [CommRing O]
    [IsRegularLocalRing O] (d : ℕ) : IsRegularLocalRing (MvPowerSeries (Fin d) O) := by
  induction d with
  | zero =>
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) O).symm.toRingEquiv
  | succ d ih =>
    have hprev : IsRegularLocalRing (MvPowerSeries (Fin d) O) := ih
    have hps : IsRegularLocalRing (PowerSeries (MvPowerSeries (Fin d) O)) :=
      TauCeti.PowerSeries.isRegularLocalRing
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv O d).symm.toRingEquiv

/-- Over a field `k`, the formal power series ring `MvPowerSeries (Fin d) k` has Krull dimension
`d`. -/
theorem ringKrullDim_mvPowerSeries_field (k : Type*) [Field k] (d : ℕ) :
    ringKrullDim (MvPowerSeries (Fin d) k) = d := by
  rw [ringKrullDim_mvPowerSeries_fin, ringKrullDim_eq_zero_of_field, zero_add]

/-- Over a discrete valuation ring `O`, the formal power series ring `MvPowerSeries (Fin d) O` has
Krull dimension `d + 1`. -/
theorem ringKrullDim_mvPowerSeries_dvr (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (d : ℕ) :
    ringKrullDim (MvPowerSeries (Fin d) O) = d + 1 := by
  rw [ringKrullDim_mvPowerSeries_fin, IsDiscreteValuationRing.ringKrullDim_eq_one, add_comm]

private lemma exists_natCast_eq_of_ne_bot_of_ne_top {x : WithBot ℕ∞} (hbot : x ≠ ⊥)
    (htop : x ≠ ⊤) : ∃ n : ℕ, (n : WithBot ℕ∞) = x := by
  cases x with
  | bot => exact (hbot rfl).elim
  | coe a =>
    cases a with
    | top => exact (htop rfl).elim
    | coe n => exact ⟨n, rfl⟩

/-- Natural-number Krull dimension of a commutative semiring `R`, equal to the unique `n : ℕ`
satisfying `(n : WithBot ℕ∞) = ringKrullDim R` whenever `R` has finite Krull dimension (in
particular for every Noetherian local ring and every proper quotient thereof). -/
noncomputable def krullDimNat (R : Type*) [CommSemiring R] : ℕ := by
  classical
  exact if h : ∃ n : ℕ, (n : WithBot ℕ∞) = ringKrullDim R then h.choose else 0

private lemma natCast_krullDimNat_of_ne_bot_of_ne_top {R : Type*} [CommSemiring R]
    (hbot : ringKrullDim R ≠ ⊥) (htop : ringKrullDim R ≠ ⊤) :
    (krullDimNat R : WithBot ℕ∞) = ringKrullDim R := by
  classical
  have hex : ∃ n : ℕ, (n : WithBot ℕ∞) = ringKrullDim R :=
    exists_natCast_eq_of_ne_bot_of_ne_top hbot htop
  have hdef : krullDimNat R = hex.choose := by
    simp only [krullDimNat, hex, ↓reduceDIte]
  rw [hdef]
  exact hex.choose_spec

/-- Whenever `R` has finite Krull dimension (`[FiniteRingKrullDim R]`), casting `krullDimNat R` to
`WithBot ℕ∞` recovers `ringKrullDim R` with no junk values. -/
@[scoped simp, grind =]
theorem natCast_krullDimNat (R : Type*) [CommSemiring R] [FiniteRingKrullDim R] :
    (krullDimNat R : WithBot ℕ∞) = ringKrullDim R :=
  natCast_krullDimNat_of_ne_bot_of_ne_top ringKrullDim_ne_bot ringKrullDim_ne_top

/-- Under `[FiniteRingKrullDim R]`, `krullDimNat R = n` if and only if
`ringKrullDim R = (n : WithBot ℕ∞)`. -/
theorem krullDimNat_eq_iff {R : Type*} [CommSemiring R] [FiniteRingKrullDim R] {n : ℕ} :
    krullDimNat R = n ↔ ringKrullDim R = (n : WithBot ℕ∞) := by
  rw [← natCast_krullDimNat R]
  norm_cast

/-- Isomorphic commutative semirings have equal `krullDimNat`. -/
theorem krullDimNat_eq_of_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) : krullDimNat R = krullDimNat S := by
  classical
  have heq : ringKrullDim R = ringKrullDim S := ringKrullDim_eq_of_ringEquiv e
  simp only [krullDimNat, heq]

/-- Every field has natural-number Krull dimension `0`. -/
@[simp]
theorem krullDimNat_field (k : Type*) [Field k] : krullDimNat k = 0 :=
  krullDimNat_eq_iff.mpr (by simp)

/-- Every discrete valuation ring has natural-number Krull dimension `1`. -/
@[simp]
theorem krullDimNat_dvr (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    krullDimNat O = 1 :=
  krullDimNat_eq_iff.mpr (by simp [IsDiscreteValuationRing.ringKrullDim_eq_one])

/-- Over a Noetherian local ring `O`, `krullDimNat (MvPowerSeries (Fin d) O) = krullDimNat O + d`.
-/
@[simp]
theorem krullDimNat_mvPowerSeries_fin (O : Type*) [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] (d : ℕ) :
    krullDimNat (MvPowerSeries (Fin d) O) = krullDimNat O + d := by
  rw [krullDimNat_eq_iff, ringKrullDim_mvPowerSeries_fin, ← natCast_krullDimNat O, Nat.cast_add]

/-- Over a field `k`, `krullDimNat (MvPowerSeries (Fin d) k) = d`. -/
theorem krullDimNat_mvPowerSeries_field (k : Type*) [Field k] (d : ℕ) :
    krullDimNat (MvPowerSeries (Fin d) k) = d := by
  rw [krullDimNat_mvPowerSeries_fin, krullDimNat_field, zero_add]

/-- Over a discrete valuation ring `O`, `krullDimNat (MvPowerSeries (Fin d) O) = d + 1`. -/
theorem krullDimNat_mvPowerSeries_dvr (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (d : ℕ) :
    krullDimNat (MvPowerSeries (Fin d) O) = d + 1 := by
  rw [krullDimNat_mvPowerSeries_fin, krullDimNat_dvr, add_comm]

/-! ### 2. Krull height lower bounds for obstructed formal power series presentations -/

/-- The `spanFinrank` of an ideal spanned by a `Fin d₂`-indexed family in a commutative ring is at
most `d₂`. -/
theorem spanFinrank_span_range_le {S : Type*} [CommRing S] {d₂ : ℕ} (f : Fin d₂ → S) :
    (Ideal.span (Set.range f)).spanFinrank ≤ d₂ := by
  classical
  have hrange : Set.range f = ↑(Finset.univ.image f) := by
    ext x
    simp
  have h1 : (Ideal.span (Set.range f)).spanFinrank ≤ (Set.range f).ncard :=
    Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range f)
  have h2 : (Set.range f).ncard ≤ d₂ := by
    rw [hrange, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  exact h1.trans h2

/-- If every `f j` lies in the maximal ideal of a local ring `S`, then `Ideal.span (Set.range f)`
is contained in `IsLocalRing.maximalIdeal S`. -/
theorem span_range_le_maximalIdeal {S : Type*} [CommRing S] [IsLocalRing S] {d₂ : ℕ}
    {f : Fin d₂ → S} (hf : ∀ j, f j ∈ IsLocalRing.maximalIdeal S) :
    Ideal.span (Set.range f) ≤ IsLocalRing.maximalIdeal S := by
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact hf j

/-- Any quotient of a local ring `S` by an ideal `J ≤ IsLocalRing.maximalIdeal S` is a local ring.
-/
theorem isLocalRing_quot_of_le_maximalIdeal {S : Type*} [CommRing S] [IsLocalRing S]
    {J : Ideal S} (hJ : J ≤ IsLocalRing.maximalIdeal S) :
    IsLocalRing (S ⧸ J) := by
  have hne : J ≠ ⊤ := fun htop ↦
    (IsLocalRing.maximalIdeal.isMaximal S).ne_top (top_unique (htop ▸ hJ))
  have hnt : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective

/-- Any quotient of a Noetherian local ring `S` by an ideal `J ≤ IsLocalRing.maximalIdeal S` has
finite Krull dimension (`FiniteRingKrullDim (S ⧸ J)`). -/
theorem finiteRingKrullDim_quotient_of_le_maximalIdeal {S : Type*} [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S] {J : Ideal S}
    (hJ : J ≤ IsLocalRing.maximalIdeal S) :
    FiniteRingKrullDim (S ⧸ J) := by
  have hloc : IsLocalRing (S ⧸ J) := isLocalRing_quot_of_le_maximalIdeal hJ
  infer_instance

/-- Quotienting `MvPowerSeries (Fin d₁) O` by relations `f : Fin d₂ → MvPowerSeries (Fin d₁) O` in
its maximal ideal produces a local ring. -/
theorem isLocalRing_quotient_span_range {O : Type*} [CommRing O] [IsLocalRing O] {d₁ d₂ : ℕ}
    {f : Fin d₂ → MvPowerSeries (Fin d₁) O}
    (hf : ∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)) :
    IsLocalRing (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) :=
  isLocalRing_quot_of_le_maximalIdeal (span_range_le_maximalIdeal hf)

/-- Quotienting `MvPowerSeries (Fin d₁) O` over a Noetherian local ring `O` by relations in its
maximal ideal produces a ring of finite Krull dimension. -/
theorem finiteRingKrullDim_quotient_span_range {O : Type*} [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] {d₁ d₂ : ℕ} {f : Fin d₂ → MvPowerSeries (Fin d₁) O}
    (hf : ∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)) :
    FiniteRingKrullDim (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) :=
  finiteRingKrullDim_quotient_of_le_maximalIdeal (span_range_le_maximalIdeal hf)

/-- For any ideal `J ≤ IsLocalRing.maximalIdeal S` in a Noetherian local ring `S`, casting
`krullDimNat (S ⧸ J)` to `WithBot ℕ∞` equals `ringKrullDim (S ⧸ J)`. -/
theorem natCast_krullDimNat_quotient_of_le_maximalIdeal {S : Type*} [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S] {J : Ideal S}
    (hJ : J ≤ IsLocalRing.maximalIdeal S) :
    (krullDimNat (S ⧸ J) : WithBot ℕ∞) = ringKrullDim (S ⧸ J) := by
  have hfin : FiniteRingKrullDim (S ⧸ J) := finiteRingKrullDim_quotient_of_le_maximalIdeal hJ
  exact natCast_krullDimNat (S ⧸ J)

/-- For any family `f : Fin d₂ → MvPowerSeries (Fin d₁) O` in the maximal ideal over a Noetherian
local ring `O`, casting `krullDimNat` of the quotient equals its `ringKrullDim`. -/
theorem natCast_krullDimNat_quotient_span_range {O : Type*} [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] {d₁ d₂ : ℕ} {f : Fin d₂ → MvPowerSeries (Fin d₁) O}
    (hf : ∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)) :
    (krullDimNat (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) : WithBot ℕ∞) =
      ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) :=
  natCast_krullDimNat_quotient_of_le_maximalIdeal (span_range_le_maximalIdeal hf)

/-- **Krull height inequality for formal power series quotients (`spanFinrank` form)**: for any
Noetherian local ring `O` and ideal `J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)`,
`ringKrullDim O + d₁ ≤ ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ J) + J.spanFinrank`. -/
theorem ringKrullDim_add_le_quotient_add_spanFinrank {O : Type*} [CommRing O]
    [IsNoetherianRing O] [IsLocalRing O] {d₁ : ℕ}
    {J : Ideal (MvPowerSeries (Fin d₁) O)}
    (hJ : J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)) :
    ringKrullDim O + d₁ ≤ ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ J) + J.spanFinrank := by
  have hjac : J ≤ Ring.jacobson (MvPowerSeries (Fin d₁) O) := by
    rwa [IsLocalRing.ringJacobson_eq_maximalIdeal]
  have hbound := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank J hjac
  rwa [ringKrullDim_mvPowerSeries_fin O d₁] at hbound

/-- **Krull height inequality under a `spanFinrank ≤ d₂` bound**: if
`J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)` satisfies `J.spanFinrank ≤ d₂`, then
`ringKrullDim O + d₁ ≤ ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ J) + d₂`. -/
theorem ringKrullDim_add_le_quotient_add_of_spanFinrank_le {O : Type*} [CommRing O]
    [IsNoetherianRing O] [IsLocalRing O] {d₁ d₂ : ℕ}
    {J : Ideal (MvPowerSeries (Fin d₁) O)}
    (hJ : J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O))
    (hrank : J.spanFinrank ≤ d₂) :
    ringKrullDim O + d₁ ≤ ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ J) + d₂ := by
  refine (ringKrullDim_add_le_quotient_add_spanFinrank hJ).trans ?_
  gcongr

/-- **Krull height inequality for obstructed power series quotients**
(`\label{thm:ml-sc-krull-dim-bound}` (2)): for any Noetherian local ring `O` and any family
`f : Fin d₂ → MvPowerSeries (Fin d₁) O` in `IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)`,
`ringKrullDim O + d₁ ≤ ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) + d₂`. -/
theorem ringKrullDim_add_le_quotient_add_rel {O : Type*} [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] {d₁ d₂ : ℕ} {f : Fin d₂ → MvPowerSeries (Fin d₁) O}
    (hf : ∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)) :
    ringKrullDim O + d₁ ≤
      ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) + d₂ :=
  ringKrullDim_add_le_quotient_add_of_spanFinrank_le (span_range_le_maximalIdeal hf)
    (spanFinrank_span_range_le f)

/-- Natural-number Krull dimension inequality in `ℕ` for any ideal
`J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)` over a Noetherian local ring `O`. -/
theorem krullDimNat_add_le_quotient_add_spanFinrank {O : Type*} [CommRing O]
    [IsNoetherianRing O] [IsLocalRing O] {d₁ : ℕ}
    {J : Ideal (MvPowerSeries (Fin d₁) O)}
    (hJ : J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)) :
    krullDimNat O + d₁ ≤
      krullDimNat (MvPowerSeries (Fin d₁) O ⧸ J) + J.spanFinrank := by
  have hcast := ringKrullDim_add_le_quotient_add_spanFinrank hJ
  rw [← natCast_krullDimNat O, ← natCast_krullDimNat_quotient_of_le_maximalIdeal hJ,
    ← Nat.cast_add, ← Nat.cast_add] at hcast
  exact_mod_cast hcast

/-- Integer Krull dimension lower bound `(krullDimNat O : ℤ) + d₁ - d₂ ≤ krullDimNat (S ⧸ J)` under
`J ≤ IsLocalRing.maximalIdeal S` and `J.spanFinrank ≤ d₂`. -/
theorem krullDimNat_add_sub_le_quotient_of_spanFinrank_le {O : Type*} [CommRing O]
    [IsNoetherianRing O] [IsLocalRing O] {d₁ d₂ : ℕ}
    {J : Ideal (MvPowerSeries (Fin d₁) O)}
    (hJ : J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O))
    (hrank : J.spanFinrank ≤ d₂) :
    (krullDimNat O : ℤ) + (d₁ : ℤ) - (d₂ : ℤ) ≤
      (krullDimNat (MvPowerSeries (Fin d₁) O ⧸ J) : ℤ) := by
  have hnat := (krullDimNat_add_le_quotient_add_spanFinrank hJ).trans (Nat.add_le_add_left hrank _)
  omega

/-- **Integer Krull dimension lower bound for obstructed power series quotients**
(`\label{thm:ml-sc-krull-dim-bound}` (2)): for any Noetherian local ring `O` and family
`f : Fin d₂ → MvPowerSeries (Fin d₁) O` in `IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)`,
`(krullDimNat O : ℤ) + d₁ - d₂ ≤ krullDimNat (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f))`.
-/
theorem krullDimNat_add_sub_le_quotient {O : Type*} [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] {d₁ d₂ : ℕ} {f : Fin d₂ → MvPowerSeries (Fin d₁) O}
    (hf : ∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)) :
    (krullDimNat O : ℤ) + (d₁ : ℤ) - (d₂ : ℤ) ≤
      (krullDimNat (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) : ℤ) :=
  krullDimNat_add_sub_le_quotient_of_spanFinrank_le (span_range_le_maximalIdeal hf)
    (spanFinrank_span_range_le f)

/-- In a Noetherian local ring `S`, an ideal `J` satisfies `J ≤ IsLocalRing.maximalIdeal S` and
`J.spanFinrank ≤ d₂` if and only if `J = Ideal.span (Set.range f)` for some `d₂`-tuple
`f : Fin d₂ → S` of elements of `IsLocalRing.maximalIdeal S`. -/
theorem exists_fin_gen_iff_le_maximalIdeal_and_spanFinrank_le {S : Type*} [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S] {J : Ideal S} {d₂ : ℕ} :
    (∃ f : Fin d₂ → S,
        (∀ j, f j ∈ IsLocalRing.maximalIdeal S) ∧ Ideal.span (Set.range f) = J) ↔
      J ≤ IsLocalRing.maximalIdeal S ∧ J.spanFinrank ≤ d₂ := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨span_range_le_maximalIdeal hf, spanFinrank_span_range_le f⟩
  · rintro ⟨hJ, hrank⟩
    obtain ⟨s, hs_card, hs_span⟩ :=
      Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian J)
    have hcard_le : s.card ≤ d₂ := hs_card.trans_le hrank
    let e : Fin s.card ≃ s := (Finset.equivFin s).symm
    let f : Fin d₂ → S := fun j ↦ if hj : j.1 < s.card then (e ⟨j.1, hj⟩).1 else 0
    refine ⟨f, fun j ↦ ?_, le_antisymm ?_ ?_⟩
    · dsimp only [f]
      split_ifs with hj
      · exact hJ (hs_span ▸ Ideal.subset_span (e ⟨j.1, hj⟩).2)
      · exact zero_mem _
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only [f]
      split_ifs with hj
      · exact hs_span ▸ Ideal.subset_span (e ⟨j.1, hj⟩).2
      · exact zero_mem _
    · rw [← hs_span, Ideal.span_le]
      intro x hx
      let i : Fin s.card := e.symm ⟨x, hx⟩
      let j : Fin d₂ := ⟨i.1, i.2.trans_le hcard_le⟩
      have hfj : f j = x := by
        simp only [f, j, i.2, ↓reduceDIte]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      exact Ideal.subset_span ⟨j, hfj⟩

/-- A commutative `O`-algebra `R` admits an **obstructed formal power series presentation** of
tangent bound `d₁` and obstruction bound `d₂` (`SchlessingerHull.IsObstructedPresentation`) if there
exist `d₂` relations `f : Fin d₂ → MvPowerSeries (Fin d₁) O` in the maximal ideal of
`MvPowerSeries (Fin d₁) O` presenting `R` up to `O`-algebra isomorphism. -/
class IsObstructedPresentation (O : Type*) [CommRing O] [IsLocalRing O] (d₁ d₂ : ℕ)
    (R : Type*) [CommRing R] [Algebra O R] : Prop where
  /-- Existence of `d₂` relations in the maximal ideal of `O⟦X₁, …, X_{d₁}⟧` whose quotient is
  `O`-algebra isomorphic to `R`. -/
  exists_presentation :
    ∃ f : Fin d₂ → MvPowerSeries (Fin d₁) O,
      (∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)) ∧
      Nonempty ((MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) ≃ₐ[O] R)

/-- Unpacked characterization of `SchlessingerHull.IsObstructedPresentation`. -/
@[simp, grind =]
theorem isObstructedPresentation_iff (O : Type*) [CommRing O] [IsLocalRing O] (d₁ d₂ : ℕ)
    (R : Type*) [CommRing R] [Algebra O R] :
    IsObstructedPresentation O d₁ d₂ R ↔
      ∃ f : Fin d₂ → MvPowerSeries (Fin d₁) O,
        (∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)) ∧
        Nonempty ((MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) ≃ₐ[O] R) :=
  ⟨fun h ↦ h.exists_presentation, fun h ↦ ⟨h⟩⟩

namespace IsObstructedPresentation

/-- Canonical producer: any formal power series quotient `MvPowerSeries (Fin d₁) O ⧸ Ideal.span
(Set.range f)` with `f j ∈ maximalIdeal` satisfies `IsObstructedPresentation O d₁ d₂`. -/
theorem quotient_span_range {O : Type*} [CommRing O] [IsLocalRing O] {d₁ d₂ : ℕ}
    {f : Fin d₂ → MvPowerSeries (Fin d₁) O}
    (hf : ∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)) :
    IsObstructedPresentation O d₁ d₂ (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) :=
  ⟨⟨f, hf, ⟨AlgEquiv.refl⟩⟩⟩

private noncomputable def quotientBotAlgEquiv (O A : Type*) [CommRing O] [CommRing A]
    [Algebra O A] : (A ⧸ (⊥ : Ideal A)) ≃ₐ[O] A where
  toFun := Ideal.Quotient.liftₐ ⊥ (AlgHom.id O A) fun _ hx ↦ Ideal.mem_bot.mp hx
  invFun := Ideal.Quotient.mk ⊥
  left_inv q := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rfl
  right_inv _ := rfl
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' _ := rfl

/-- Unobstructed producer (`d₂ = 0`): `MvPowerSeries (Fin d₁) O` admits an unobstructed
presentation with `d₁` generators and `0` relations. -/
scoped instance mvPowerSeries (O : Type*) [CommRing O] [IsLocalRing O] (d₁ : ℕ) :
    IsObstructedPresentation O d₁ 0 (MvPowerSeries (Fin d₁) O) where
  exists_presentation := by
    refine ⟨Fin.elim0, fun j ↦ Fin.elim0 j, ?_⟩
    have hbot : Ideal.span (Set.range (Fin.elim0 : Fin 0 → MvPowerSeries (Fin d₁) O)) = ⊥ := by
      rw [Set.range_eq_empty, Ideal.span_empty]
    exact ⟨(Ideal.quotientEquivAlgOfEq O hbot).trans
      (quotientBotAlgEquiv O (MvPowerSeries (Fin d₁) O))⟩

/-- Rigid base-ring producer (`d₁ = 0, d₂ = 0`): any local ring `O` admits an unobstructed
presentation over itself with `0` generators and `0` relations. -/
scoped instance self (O : Type*) [CommRing O] [IsLocalRing O] :
    IsObstructedPresentation O 0 0 O where
  exists_presentation := by
    obtain ⟨f, hf, ⟨e₀⟩⟩ := (mvPowerSeries O 0).exists_presentation
    exact ⟨f, hf, ⟨e₀.trans (MvPowerSeries.isEmptyEquiv (Fin 0) O)⟩⟩

/-- Obstructed dual-number quotient producer (`d₁ = 1, d₂ = 1`): `O⟦X₀⟧ / (X₀²)` satisfies
`IsObstructedPresentation O 1 1`. -/
scoped instance quotient_X_sq (O : Type*) [CommRing O] [IsLocalRing O] :
    IsObstructedPresentation O 1 1
      (MvPowerSeries (Fin 1) O ⧸
        Ideal.span {(MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2}) where
  exists_presentation := by
    refine ⟨fun _ ↦ (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2, fun _ ↦ ?_, ?_⟩
    · exact Ideal.pow_le_self (by omega)
        (Ideal.pow_mem_pow (X_mem_maximalIdeal_mvPowerSeries 0) 2)
    · have hrange :
          Set.range (fun _ : Fin 1 ↦
            (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2) =
          {(MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ 2} := by
        ext x
        simp
      exact ⟨Ideal.quotientEquivAlgOfEq O (congrArg Ideal.span hrange)⟩

/-- `IsObstructedPresentation` transfers across `O`-algebra isomorphisms. -/
theorem of_algEquiv {O : Type*} [CommRing O] [IsLocalRing O] {d₁ d₂ : ℕ}
    {R R' : Type*} [CommRing R] [Algebra O R] [CommRing R'] [Algebra O R']
    [h : IsObstructedPresentation O d₁ d₂ R] (e : R ≃ₐ[O] R') :
    IsObstructedPresentation O d₁ d₂ R' := by
  obtain ⟨f, hf, ⟨e₀⟩⟩ := h.exists_presentation
  exact ⟨⟨f, hf, ⟨e₀.trans e⟩⟩⟩

/-- Over a Noetherian local ring `O`, any quotient `MvPowerSeries (Fin d₁) O ⧸ J` with
`J ≤ IsLocalRing.maximalIdeal _` and `J.spanFinrank ≤ d₂` satisfies
`IsObstructedPresentation O d₁ d₂`. -/
theorem of_le_maximalIdeal_of_spanFinrank_le {O : Type*} [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] {d₁ d₂ : ℕ} {J : Ideal (MvPowerSeries (Fin d₁) O)}
    (hJ : J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O))
    (hrank : J.spanFinrank ≤ d₂) :
    IsObstructedPresentation O d₁ d₂ (MvPowerSeries (Fin d₁) O ⧸ J) := by
  obtain ⟨f, hf, hspan⟩ :=
    exists_fin_gen_iff_le_maximalIdeal_and_spanFinrank_le.mpr ⟨hJ, hrank⟩
  exact ⟨⟨f, hf, ⟨Ideal.quotientEquivAlgOfEq O hspan⟩⟩⟩

/-- Any `O`-algebra `R` with `IsObstructedPresentation O d₁ d₂ R` over a Noetherian local ring `O`
is Noetherian. -/
theorem isNoetherianRing (O : Type*) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
    (d₁ d₂ : ℕ) (R : Type*) [CommRing R] [Algebra O R]
    [h : IsObstructedPresentation O d₁ d₂ R] :
    IsNoetherianRing R := by
  obtain ⟨f, _, ⟨e⟩⟩ := h.exists_presentation
  exact isNoetherianRing_of_ringEquiv _ e.toRingEquiv

/-- Any `O`-algebra `R` with `IsObstructedPresentation O d₁ d₂ R` over a local ring `O` is a local
ring. -/
theorem isLocalRing (O : Type*) [CommRing O] [IsLocalRing O] (d₁ d₂ : ℕ)
    (R : Type*) [CommRing R] [Algebra O R] [h : IsObstructedPresentation O d₁ d₂ R] :
    IsLocalRing R := by
  obtain ⟨f, hf, ⟨e⟩⟩ := h.exists_presentation
  have hloc : IsLocalRing (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) :=
    isLocalRing_quotient_span_range hf
  exact e.toRingEquiv.isLocalRing

/-- Any `O`-algebra `R` with `IsObstructedPresentation O d₁ d₂ R` over a Noetherian local ring `O`
has finite Krull dimension. -/
theorem finiteRingKrullDim (O : Type*) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
    (d₁ d₂ : ℕ) (R : Type*) [CommRing R] [Algebra O R]
    [h : IsObstructedPresentation O d₁ d₂ R] :
    FiniteRingKrullDim R := by
  have hnoeth : IsNoetherianRing R := isNoetherianRing O d₁ d₂ R
  have hloc : IsLocalRing R := isLocalRing O d₁ d₂ R
  infer_instance

/-- **Krull dimension lower bound for `IsObstructedPresentation` (`WithBot ℕ∞` form)**:
`ringKrullDim O + d₁ ≤ ringKrullDim R + d₂`. -/
theorem ringKrullDim_add_le {O : Type*} [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
    (d₁ d₂ : ℕ) (R : Type*) [CommRing R] [Algebra O R]
    [h : IsObstructedPresentation O d₁ d₂ R] :
    ringKrullDim O + d₁ ≤ ringKrullDim R + d₂ := by
  obtain ⟨f, hf, ⟨e⟩⟩ := h.exists_presentation
  rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
  exact ringKrullDim_add_le_quotient_add_rel hf

/-- **Integer Krull dimension lower bound for `IsObstructedPresentation`**:
`(krullDimNat O : ℤ) + d₁ - d₂ ≤ krullDimNat R`. -/
theorem krullDimNat_add_sub_le {O : Type*} [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
    (d₁ d₂ : ℕ) (R : Type*) [CommRing R] [Algebra O R]
    [h : IsObstructedPresentation O d₁ d₂ R] :
    (krullDimNat O : ℤ) + (d₁ : ℤ) - (d₂ : ℤ) ≤ (krullDimNat R : ℤ) := by
  obtain ⟨f, hf, ⟨e⟩⟩ := h.exists_presentation
  rw [← krullDimNat_eq_of_ringEquiv e.toRingEquiv]
  exact krullDimNat_add_sub_le_quotient hf

end IsObstructedPresentation

/-! ### 3. Mazur's DVR Krull dimension lower bound (`d₁ - d₂ + 1`) -/

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **Mazur's DVR Krull dimension bound (`spanFinrank` form)**: over any discrete valuation ring `O`
and ideal `J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)`,
`(d₁ + 1 : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ J) + J.spanFinrank`. -/
theorem ringKrullDim_dvr_le_quotient_add_spanFinrank {d₁ : ℕ}
    {J : Ideal (MvPowerSeries (Fin d₁) O)}
    (hJ : J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)) :
    (d₁ + 1 : WithBot ℕ∞) ≤
      ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ J) + J.spanFinrank := by
  have h := ringKrullDim_add_le_quotient_add_spanFinrank hJ
  rwa [IsDiscreteValuationRing.ringKrullDim_eq_one O, add_comm (1 : WithBot ℕ∞)] at h

/-- **Mazur's DVR Krull dimension bound in `WithBot ℕ∞`** (`\label{thm:ml-sc-krull-dim-bound}` (3)):
over any discrete valuation ring `O`, for `f : Fin d₂ → MvPowerSeries (Fin d₁) O` in the maximal
ideal, `(d₁ + 1 : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f))
+ d₂`. -/
theorem ringKrullDim_dvr_le_quotient_add_rel {d₁ d₂ : ℕ}
    {f : Fin d₂ → MvPowerSeries (Fin d₁) O}
    (hf : ∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)) :
    (d₁ + 1 : WithBot ℕ∞) ≤
      ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) + d₂ := by
  have h := ringKrullDim_add_le_quotient_add_rel hf
  rwa [IsDiscreteValuationRing.ringKrullDim_eq_one O, add_comm (1 : WithBot ℕ∞)] at h

/-- **Mazur's DVR Krull dimension lower bound (`ℤ` `spanFinrank` form)**: over any discrete
valuation ring `O`, if `J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)` has
`J.spanFinrank ≤ d₂`, then `(d₁ : ℤ) - d₂ + 1 ≤ krullDimNat (MvPowerSeries (Fin d₁) O ⧸ J)`. -/
theorem krullDimNat_dvr_sub_add_one_le_of_spanFinrank_le {d₁ d₂ : ℕ}
    {J : Ideal (MvPowerSeries (Fin d₁) O)}
    (hJ : J ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O))
    (hrank : J.spanFinrank ≤ d₂) :
    (d₁ : ℤ) - (d₂ : ℤ) + 1 ≤ (krullDimNat (MvPowerSeries (Fin d₁) O ⧸ J) : ℤ) := by
  have h := krullDimNat_add_sub_le_quotient_of_spanFinrank_le hJ hrank
  rw [krullDimNat_dvr O] at h
  omega

/-- **Mazur's DVR Krull dimension lower bound (`d₁ - d₂ + 1` in `ℤ`)**
(`\label{thm:ml-sc-krull-dim-bound}` (3)): over any discrete valuation ring `O`, for any family
`f : Fin d₂ → MvPowerSeries (Fin d₁) O` in `IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)`,
`(d₁ : ℤ) - d₂ + 1 ≤ krullDimNat (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f))`. -/
theorem krullDimNat_dvr_sub_add_one_le_quotient {d₁ d₂ : ℕ}
    {f : Fin d₂ → MvPowerSeries (Fin d₁) O}
    (hf : ∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d₁) O)) :
    (d₁ : ℤ) - (d₂ : ℤ) + 1 ≤
      (krullDimNat (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) : ℤ) :=
  krullDimNat_dvr_sub_add_one_le_of_spanFinrank_le (span_range_le_maximalIdeal hf)
    (spanFinrank_span_range_le f)

/-- **Mazur's DVR Krull dimension bound for `IsObstructedPresentation` (`WithBot ℕ∞` form)**:
`(d₁ + 1 : WithBot ℕ∞) ≤ ringKrullDim R + d₂`. -/
theorem IsObstructedPresentation.ringKrullDim_dvr_le (d₁ d₂ : ℕ) (R : Type*) [CommRing R]
    [Algebra O R] [IsObstructedPresentation O d₁ d₂ R] :
    (d₁ + 1 : WithBot ℕ∞) ≤ ringKrullDim R + d₂ := by
  have h := IsObstructedPresentation.ringKrullDim_add_le (O := O) d₁ d₂ R
  rwa [IsDiscreteValuationRing.ringKrullDim_eq_one O, add_comm (1 : WithBot ℕ∞)] at h

/-- **Mazur's DVR Krull dimension lower bound for `IsObstructedPresentation` (`ℤ` form)**:
`(d₁ : ℤ) - d₂ + 1 ≤ krullDimNat R`. -/
theorem IsObstructedPresentation.krullDimNat_dvr_sub_add_one_le (d₁ d₂ : ℕ) (R : Type*)
    [CommRing R] [Algebra O R] [IsObstructedPresentation O d₁ d₂ R] :
    (d₁ : ℤ) - (d₂ : ℤ) + 1 ≤ (krullDimNat R : ℤ) := by
  have h := IsObstructedPresentation.krullDimNat_add_sub_le (O := O) d₁ d₂ R
  rw [krullDimNat_dvr O] at h
  omega

/-- When `d₂ = 0` over a discrete valuation ring `O`, the quotient by `Fin 0` relations has exact
Krull dimension `d₁ + 1` in `WithBot ℕ∞`. -/
theorem ringKrullDim_dvr_quotient_zero_rel {d₁ : ℕ}
    (f : Fin 0 → MvPowerSeries (Fin d₁) O) :
    ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) = d₁ + 1 := by
  have hbot : Ideal.span (Set.range f) = ⊥ := by
    rw [Set.range_eq_empty, Ideal.span_empty]
  have heq := (Ideal.quotientEquivAlgOfEq O hbot).trans
    (IsObstructedPresentation.quotientBotAlgEquiv O (MvPowerSeries (Fin d₁) O))
  rw [ringKrullDim_eq_of_ringEquiv heq.toRingEquiv, ringKrullDim_mvPowerSeries_dvr]

/-- When `d₂ = 0` over a discrete valuation ring `O`, the quotient by `Fin 0` relations has exact
natural-number Krull dimension `d₁ + 1`. -/
theorem krullDimNat_dvr_quotient_zero_rel {d₁ : ℕ}
    (f : Fin 0 → MvPowerSeries (Fin d₁) O) :
    krullDimNat (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) = d₁ + 1 := by
  have hfin : FiniteRingKrullDim (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) :=
    finiteRingKrullDim_quotient_span_range fun j ↦ Fin.elim0 j
  exact krullDimNat_eq_iff.mpr (by simp [ringKrullDim_dvr_quotient_zero_rel])

end DiscreteValuationRing

/-! ### 4. Classical base cases, non-vacuity witnesses, and sharpness counterexamples -/

/-- Unobstructed `p`-adic DVR witness: `MvPowerSeries (Fin d₁) ℤ_[p]` has Krull dimension
`d₁ + 1` in `WithBot ℕ∞`. -/
theorem ringKrullDim_mvPowerSeries_padicInt (p : ℕ) [Fact p.Prime] (d₁ : ℕ) :
    ringKrullDim (MvPowerSeries (Fin d₁) ℤ_[p]) = d₁ + 1 :=
  ringKrullDim_mvPowerSeries_dvr ℤ_[p] d₁

/-- Unobstructed `p`-adic DVR witness: `MvPowerSeries (Fin d₁) ℤ_[p]` has natural-number Krull
dimension `d₁ + 1`. -/
theorem krullDimNat_mvPowerSeries_padicInt (p : ℕ) [Fact p.Prime] (d₁ : ℕ) :
    krullDimNat (MvPowerSeries (Fin d₁) ℤ_[p]) = d₁ + 1 :=
  krullDimNat_mvPowerSeries_dvr ℤ_[p] d₁

/-- Regularity witness over `ℤ_[p]`: `MvPowerSeries (Fin d₁) ℤ_[p]` is a regular local ring for
every prime `p` and `d₁ : ℕ`. -/
theorem isRegularLocalRing_mvPowerSeries_padicInt (p : ℕ) [Fact p.Prime] (d₁ : ℕ) :
    IsRegularLocalRing (MvPowerSeries (Fin d₁) ℤ_[p]) :=
  isRegularLocalRing_mvPowerSeries_fin ℤ_[p] d₁

/-- Over any Noetherian local ring `O` and positive exponent `m ≠ 0`, quotienting `O⟦X₀⟧` by the
non-zero-divisor `X₀ ^ m` preserves the Krull dimension `ringKrullDim O`. -/
theorem ringKrullDim_quotient_X_pow (O : Type*) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
    {m : ℕ} (hm : m ≠ 0) :
    ringKrullDim
        (MvPowerSeries (Fin 1) O ⧸
          Ideal.span {(MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ m}) =
      ringKrullDim O := by
  let x : MvPowerSeries (Fin 1) O := MvPowerSeries.X 0 ^ m
  have hx_reg : x ∈ (MvPowerSeries (Fin 1) O)⁰ :=
    Submonoid.pow_mem (MvPowerSeries (Fin 1) O)⁰ MvPowerSeries.X_mem_nonZeroDivisors m
  have hx_mem : x ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 1) O) :=
    Ideal.pow_le_self hm (Ideal.pow_mem_pow (X_mem_maximalIdeal_mvPowerSeries 0) m)
  have hsucc :
      ringKrullDim (MvPowerSeries (Fin 1) O ⧸ Ideal.span {x}) + 1 =
        ringKrullDim O + 1 := by
    rw [ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      hx_reg hx_mem, ringKrullDim_mvPowerSeries_fin O 1, Nat.cast_one]
  have hle : Ideal.span {x} ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 1) O) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem)
  rw [← natCast_krullDimNat_quotient_of_le_maximalIdeal hle, ← natCast_krullDimNat O] at hsucc ⊢
  have hnat : krullDimNat (MvPowerSeries (Fin 1) O ⧸ Ideal.span {x}) + 1 = krullDimNat O + 1 := by
    exact_mod_cast hsucc
  exact congrArg Nat.cast (Nat.add_right_cancel hnat)

/-- Natural-number Krull dimension form of `ringKrullDim_quotient_X_pow`. -/
theorem krullDimNat_quotient_X_pow (O : Type*) [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
    {m : ℕ} (hm : m ≠ 0) :
    krullDimNat
        (MvPowerSeries (Fin 1) O ⧸
          Ideal.span {(MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ m}) =
      krullDimNat O := by
  have hx_mem :
      (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ m ∈
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin 1) O) :=
    Ideal.pow_le_self hm (Ideal.pow_mem_pow (X_mem_maximalIdeal_mvPowerSeries 0) m)
  have hfin :
      FiniteRingKrullDim
        (MvPowerSeries (Fin 1) O ⧸
          Ideal.span {(MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) O) ^ m}) :=
    finiteRingKrullDim_quotient_of_le_maximalIdeal
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem))
  rw [krullDimNat_eq_iff, ringKrullDim_quotient_X_pow O hm, natCast_krullDimNat O]

/-- **Obstructed sharpness witness (`d₁ = 1, d₂ = 1` over a field `k`)**
(`\label{thm:ml-sc-krull-dim-bound}` (3)): `k⟦X₀⟧ / (X₀²)` has Krull dimension `0`. -/
@[scoped simp]
theorem ringKrullDim_field_quotient_X_sq (k : Type*) [Field k] :
    ringKrullDim
        (MvPowerSeries (Fin 1) k ⧸
          Ideal.span {(MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) k) ^ 2}) = 0 := by
  rw [ringKrullDim_quotient_X_pow k two_ne_zero, ringKrullDim_eq_zero_of_field]

/-- Natural-number Krull dimension of `k⟦X₀⟧ / (X₀²)` over a field `k` is `0`. -/
@[simp]
theorem krullDimNat_field_quotient_X_sq (k : Type*) [Field k] :
    krullDimNat
        (MvPowerSeries (Fin 1) k ⧸
          Ideal.span {(MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) k) ^ 2}) = 0 := by
  rw [krullDimNat_quotient_X_pow k two_ne_zero, krullDimNat_field]

/-- Explicit equality-attaining witness for `krullDimNat_add_sub_le_quotient` at `d₁ = 1, d₂ = 1`
over a field `k`, where `(krullDimNat k : ℤ) + 1 - 1 = 0 = krullDimNat (k⟦X₀⟧ / (X₀²))`. -/
theorem sharpness_field_quotient_X_sq (k : Type*) [Field k] :
    ∃ f : Fin 1 → MvPowerSeries (Fin 1) k,
      (∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 1) k)) ∧
      (krullDimNat (MvPowerSeries (Fin 1) k ⧸ Ideal.span (Set.range f)) : ℤ) =
        (krullDimNat k : ℤ) + (1 : ℤ) - (1 : ℤ) := by
  refine ⟨fun _ ↦ (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) k) ^ 2, fun _ ↦ ?_, ?_⟩
  · exact Ideal.pow_le_self two_ne_zero
      (Ideal.pow_mem_pow (X_mem_maximalIdeal_mvPowerSeries 0) 2)
  · have hrange :
        Set.range (fun _ : Fin 1 ↦
          (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) k) ^ 2) =
        {(MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) k) ^ 2} := by
      ext x
      simp
    rw [hrange, krullDimNat_field_quotient_X_sq, krullDimNat_field]
    rfl

/-- **Strict-inequality witness over `ℤ_[p]` (`d₁ = 1, d₂ = 2`)**: for the nonzero dependent
relations `f 0 = X₀²` and `f 1 = X₀³` in `ℤ_[p]⟦X₀⟧`, the quotient `ℤ_[p]⟦X₀⟧ / (X₀², X₀³)` has
Krull dimension `1`, strictly exceeding Mazur's lower bound `d₁ - d₂ + 1 = 0`. -/
theorem strict_lt_padicInt_dependent_obstructions (p : ℕ) [Fact p.Prime] :
    ∃ f : Fin 2 → MvPowerSeries (Fin 1) ℤ_[p],
      (∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 1) ℤ_[p])) ∧
      (∀ j, f j ≠ 0) ∧
      ((1 : ℤ) - (2 : ℤ) + 1) <
        (krullDimNat (MvPowerSeries (Fin 1) ℤ_[p] ⧸ Ideal.span (Set.range f)) : ℤ) := by
  let X₀ : MvPowerSeries (Fin 1) ℤ_[p] := MvPowerSeries.X 0
  let f : Fin 2 → MvPowerSeries (Fin 1) ℤ_[p] := ![X₀ ^ 2, X₀ ^ 3]
  have hX_reg : X₀ ∈ (MvPowerSeries (Fin 1) ℤ_[p])⁰ := MvPowerSeries.X_mem_nonZeroDivisors
  refine ⟨f, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases j
    · exact Ideal.pow_le_self two_ne_zero
        (Ideal.pow_mem_pow (X_mem_maximalIdeal_mvPowerSeries 0) 2)
    · exact Ideal.pow_le_self (by omega)
        (Ideal.pow_mem_pow (X_mem_maximalIdeal_mvPowerSeries 0) 3)
  · fin_cases j
    · exact nonZeroDivisors.ne_zero (Submonoid.pow_mem _ hX_reg 2)
    · exact nonZeroDivisors.ne_zero (Submonoid.pow_mem _ hX_reg 3)
  · have hspan : Ideal.span (Set.range f) = Ideal.span {X₀ ^ 2} := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        fin_cases j
        · exact Ideal.subset_span rfl
        · change X₀ ^ 3 ∈ Ideal.span {X₀ ^ 2}
          rw [show X₀ ^ 3 = X₀ * X₀ ^ 2 by ring]
          exact Ideal.mul_mem_left _ X₀ (Ideal.mem_span_singleton_self _)
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.subset_span ⟨0, rfl⟩
    rw [hspan, krullDimNat_quotient_X_pow ℤ_[p] two_ne_zero, krullDimNat_dvr]
    omega

/-- **Non-proper ideal sharpness counterexample**: if the maximal-ideal hypothesis
`f j ∈ IsLocalRing.maximalIdeal S` is dropped (taking `f 0 = 1`), the quotient
`S ⧸ Ideal.span (Set.range f)` is trivial (`ringKrullDim = ⊥`), falsifying the Krull height
inequality `ringKrullDim O + d₁ ≤ ringKrullDim (S ⧸ Ideal.span (Set.range f)) + 1`. -/
theorem not_ringKrullDim_add_le_of_unit_rel (O : Type*) [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] (d₁ : ℕ) :
    let f : Fin 1 → MvPowerSeries (Fin d₁) O := fun _ ↦ 1
    Subsingleton (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) ∧
      ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) = ⊥ ∧
      ¬ (ringKrullDim O + d₁ ≤
          ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) + (1 : ℕ)) := by
  intro f
  have htop : Ideal.span (Set.range f) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, rfl⟩) isUnit_one
  have hsub : Subsingleton (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  have hbot : ringKrullDim (MvPowerSeries (Fin d₁) O ⧸ Ideal.span (Set.range f)) = ⊥ :=
    ringKrullDim_eq_bot_of_subsingleton
  refine ⟨hsub, hbot, fun hle ↦ ?_⟩
  rw [hbot, WithBot.bot_add, ← ringKrullDim_mvPowerSeries_fin O d₁] at hle
  exact ringKrullDim_ne_bot (le_bot_iff.mp hle)

end SchlessingerHull

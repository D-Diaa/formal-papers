module

public import PaperLib.RingTheory.Localization.CompleteQuotient
public import Mathlib.RingTheory.IdealFilter.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import PaperLib.RingTheory.Localization.TotalFractions
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Int.Cast.Field
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bases
import Mathlib.Topology.Closure

/-!
# Dense Ideals, Gabriel Filters, Utumi Complete Quotients, and Total Fraction Rings

This module bridges dense ideals (`Ideal.IsDenseIdeal`), Mathlib's ideal-filter and Gabriel-filter
framework (`IdealFilter`, `IdealFilter.IsUniform`, `IdealFilter.IsGabriel`), prime spectra
(`PrimeSpectrum`), classical total rings of fractions (`FractionRing` / `IsFractionRing`), and
Utumi--Lambek complete rings of quotients (`CommRing.CompleteQuotient`) for commutative rings:

1. **Dense ideals and Gabriel-filter closure**:
   - Regular principal ideals (`regularPrincipal_isDenseIdeal_simp`), annihilator characterization
     (`isDenseIdeal_iff_annihilator_bot`), colon stability (`isDenseIdeal_colon`), and axiom T4
     Gabriel saturation (`isDenseIdeal_of_forall_colon_isDenseIdeal`).
   - The canonical filter of dense ideals `denseIdealFilter`, proof that it is a Gabriel filter
     (`isDenseIdeal_gabrielFilter_closure`), idempotence under Gabriel composition
     (`denseIdealFilter_gabrielComposition_self`), and Lambek's maximality theorem showing
     `denseIdealFilter R` is the largest ideal filter for which `R` is torsion-free
     (`idealFilter_le_denseIdealFilter_iff_torsionFree`).
2. **Utumi complete quotient and total ring of fractions bridge**:
   - Canonical injective algebra embedding `totalFractionRingToCompleteQuotient R K` from any
     total ring of fractions `K` (`[IsFractionRing R K]`) into `CommRing.CompleteQuotient R`
     (`totalFractionRing_embedsIn_completeQuotient`), generalizing
     `CommRing.fractionRingToCompleteQuotient`.
   - Over any integral domain `R`, the canonical `R`-algebra isomorphism
     `domainCompleteQuotientEquivFractionRing : CommRing.CompleteQuotient R ≃ₐ[R] FractionRing R`
     and `domainCompleteQuotientEquivIsFractionRing`, witnessing that `CompleteQuotient R` is a
     field (`domain_completeQuotient_isField`).
3. **Zariski density in `PrimeSpectrum R` and reduced Noetherian collapse**:
   - Over a reduced commutative ring `R`, an ideal `I` is dense if and only if
     `(PrimeSpectrum.zeroLocus (I : Set R))ᶜ` is dense in `PrimeSpectrum R`
     (`isDenseIdeal_iff_dense_compl_zeroLocus`), equivalently `interior (zeroLocus I) = ∅`
     (`isDenseIdeal_iff_interior_zeroLocus_eq_empty`).
   - Over a reduced Noetherian ring `R`, an ideal `I` is dense iff it is contained in no minimal
     prime (`isDenseIdeal_iff_forall_minimalPrimes_not_le`), every dense ideal contains a
     non-zero-divisor (`exists_mem_nonZeroDivisors_of_isDenseIdeal`), and
     `FractionRing R ≃ₐ[R] CommRing.CompleteQuotient R`
     (`reducedNoetherianFractionRingEquivCompleteQuotient`), making `CompleteQuotient R` Artinian
     (`reducedNoetherian_completeQuotient_isArtinianRing`).
   - Density of `PrimeSpectrum.comap` for `R ↪ CompleteQuotient R` and `R ↪ FractionRing R`,
     plus non-domain reduced witness `ℤ × ℤ` and a sharp non-reduced witness separating
     `Dense (zeroLocus I)ᶜ` from `Ideal.IsDenseIdeal I`.

All declarations are proved unconditionally under standard Lean axioms.

## Main declarations

- `RingTheory.UtumiStorrerBaerInterop.regularPrincipal_isDenseIdeal_simp`
- `RingTheory.UtumiStorrerBaerInterop.isDenseIdeal_iff_annihilator_bot`
- `RingTheory.UtumiStorrerBaerInterop.isDenseIdeal_colon`
- `RingTheory.UtumiStorrerBaerInterop.isDenseIdeal_of_forall_colon_isDenseIdeal`
- `RingTheory.UtumiStorrerBaerInterop.denseIdealFilter`
- `RingTheory.UtumiStorrerBaerInterop.isDenseIdeal_gabrielFilter_closure`
- `RingTheory.UtumiStorrerBaerInterop.idealFilter_le_denseIdealFilter_iff_torsionFree`
- `RingTheory.UtumiStorrerBaerInterop.totalFractionRingToCompleteQuotient`
- `RingTheory.UtumiStorrerBaerInterop.totalFractionRing_embedsIn_completeQuotient`
- `RingTheory.UtumiStorrerBaerInterop.domainCompleteQuotientEquivFractionRing`
- `RingTheory.UtumiStorrerBaerInterop.domainCompleteQuotientEquivIsFractionRing`
- `RingTheory.UtumiStorrerBaerInterop.isDenseIdeal_iff_dense_compl_zeroLocus`
- `RingTheory.UtumiStorrerBaerInterop.isDenseIdeal_iff_forall_minimalPrimes_not_le`
- `RingTheory.UtumiStorrerBaerInterop.reducedNoetherianFractionRingEquivCompleteQuotient`
- `RingTheory.UtumiStorrerBaerInterop.nonReduced_denseCompl_not_isDenseIdeal_witness`
-/

public section

namespace RingTheory.UtumiStorrerBaerInterop

open scoped nonZeroDivisors

/-! ### 1. Dense Ideals and Gabriel-Filter Closure -/

section DenseIdealGabriel

variable {R : Type*} [CommRing R]

/-- A principal ideal `Ideal.span {s}` is dense if and only if `s ∈ nonZeroDivisors R`. -/
@[grind =]
theorem regularPrincipal_isDenseIdeal_simp {s : R} :
    Ideal.IsDenseIdeal (Ideal.span ({s} : Set R)) ↔ s ∈ nonZeroDivisors R :=
  Ideal.isDenseIdeal_span_singleton_iff

/-- Every non-zero-divisor `s ∈ nonZeroDivisors R` generates a dense principal ideal. -/
theorem nonZeroDivisors_span_singleton_isDenseIdeal {s : R} (hs : s ∈ nonZeroDivisors R) :
    Ideal.IsDenseIdeal (Ideal.span ({s} : Set R)) :=
  regularPrincipal_isDenseIdeal_simp.mpr hs

/-- An ideal `I ≤ R` is dense if and only if its annihilator in `R` is `⊥`. -/
theorem isDenseIdeal_iff_annihilator_bot {I : Ideal R} :
    Ideal.IsDenseIdeal I ↔ Submodule.annihilator (I : Submodule R R) = ⊥ :=
  Ideal.isDenseIdeal_iff_annihilator_eq_bot

/-- Dense ideals of a commutative ring are closed under colon ideals `I.colon {a}` (axiom T3). -/
theorem isDenseIdeal_colon {I : Ideal R} (hI : Ideal.IsDenseIdeal I) (a : R) :
    Ideal.IsDenseIdeal (I.colon ({a} : Set R)) := by
  refine hI.mono fun x hx ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  exact I.mul_mem_right a hx

/-- Gabriel saturation (axiom T4) for dense ideals: if `J` is dense and `I.colon {a}` is dense
for every `a ∈ J`, then `I` itself is dense. -/
theorem isDenseIdeal_of_forall_colon_isDenseIdeal {I J : Ideal R} (hJ : Ideal.IsDenseIdeal J)
    (hcol : ∀ a ∈ J, Ideal.IsDenseIdeal (I.colon ({a} : Set R))) : Ideal.IsDenseIdeal I := by
  intro r hr
  apply hJ r
  intro a haJ
  apply hcol a haJ (r * a)
  intro z hz
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hz
  calc
    (r * a) * z = r * (z * a) := by ring
    _ = 0 := hr (z * a) hz

variable (R) in
/-- The Lambek filter of dense ideals of a commutative ring `R`, packaged as an `IdealFilter R`. -/
@[expose]
def denseIdealFilter : IdealFilter R :=
  (Order.IsPFilter.of_def (P := Ideal R) (F := {I : Ideal R | Ideal.IsDenseIdeal I})
    ⟨⊤, Ideal.isDenseIdeal_top⟩
    (fun _ hI _ hJ ↦ ⟨_ ⊓ _, hI.inf hJ, inf_le_left, inf_le_right⟩)
    (fun hIJ hI a ha ↦ hI a fun x hx ↦ ha x (hIJ hx))).toPFilter

/-- Membership characterization for `denseIdealFilter R`. -/
theorem mem_denseIdealFilter_iff {I : Ideal R} :
    I ∈ denseIdealFilter R ↔ Ideal.IsDenseIdeal I :=
  Iff.rfl

/-- The improper ideal `⊤` belongs to `denseIdealFilter R`. -/
theorem top_mem_denseIdealFilter : (⊤ : Ideal R) ∈ denseIdealFilter R :=
  (mem_denseIdealFilter_iff).mpr Ideal.isDenseIdeal_top

/-- A principal ideal `Ideal.span {s}` belongs to `denseIdealFilter R` iff
`s ∈ nonZeroDivisors R`. -/
@[simp, grind =]
theorem mem_denseIdealFilter_span_singleton {s : R} :
    Ideal.span ({s} : Set R) ∈ denseIdealFilter R ↔ s ∈ nonZeroDivisors R :=
  mem_denseIdealFilter_iff.trans Ideal.isDenseIdeal_span_singleton_iff

/-- `denseIdealFilter R` is a uniform ideal filter (closed under singleton colons). -/
theorem denseIdealFilter_isUniform : (denseIdealFilter R).IsUniform where
  colon_mem hI a :=
    mem_denseIdealFilter_iff.mpr (isDenseIdeal_colon (mem_denseIdealFilter_iff.mp hI) a)

variable (R) in
/-- **Gabriel-filter closure for dense ideals**: `denseIdealFilter R` is a Gabriel filter
(`IdealFilter.IsGabriel`) on the lattice of ideals of `R`. -/
theorem isDenseIdeal_gabrielFilter_closure :
    (denseIdealFilter R).IsGabriel where
  toIsUniform := denseIdealFilter_isUniform
  gabriel_closed _ := fun ⟨_, hJ, hcol⟩ ↦
    mem_denseIdealFilter_iff.mpr
      (isDenseIdeal_of_forall_colon_isDenseIdeal (mem_denseIdealFilter_iff.mp hJ)
        fun a ha ↦ mem_denseIdealFilter_iff.mp (hcol a ha))

variable (R) in
/-- Gabriel composition idempotence:
`denseIdealFilter R • denseIdealFilter R = denseIdealFilter R`. -/
@[simp]
theorem denseIdealFilter_gabrielComposition_self :
    IdealFilter.gabrielComposition (denseIdealFilter R) (denseIdealFilter R) =
      denseIdealFilter R :=
  ((IdealFilter.isGabriel_iff (denseIdealFilter R)).mp
    (isDenseIdeal_gabrielFilter_closure R)).2

/-- `1 : R` is never `denseIdealFilter R`-torsion in a nontrivial ring `R`. -/
theorem not_isTorsionElem_one_denseIdealFilter [Nontrivial R] :
    ¬ (denseIdealFilter R).IsTorsionElem (1 : R) := by
  rintro ⟨L, hL, hL0⟩
  have h10 : (1 : R) = 0 := (mem_denseIdealFilter_iff.mp hL) (1 : R) fun x hx ↦ by
    have hx0 : x = 0 := by simpa [smul_eq_mul] using hL0 x hx
    simp [hx0]
  exact one_ne_zero h10

/-- Every commutative ring `R` is torsion-free for `denseIdealFilter R`. -/
theorem isTorsionFree_denseIdealFilter (m : R)
    (hm : (denseIdealFilter R).IsTorsionElem m) : m = 0 := by
  obtain ⟨L, hL, hL0⟩ := hm
  refine (mem_denseIdealFilter_iff.mp hL) m fun x hx ↦ ?_
  have := hL0 x hx
  rw [smul_eq_mul, mul_comm] at this
  exact this

/-- Lambek's maximality property: any ideal filter `F` for which `R` is `F`-torsion-free is
contained in `denseIdealFilter R`. -/
theorem le_denseIdealFilter_of_isTorsionFree {F : IdealFilter R}
    (htf : ∀ m : R, F.IsTorsionElem m → m = 0) : F ≤ denseIdealFilter R := by
  intro I hI
  rw [mem_denseIdealFilter_iff]
  intro a ha
  refine htf a ⟨I, hI, fun x hx ↦ ?_⟩
  rw [smul_eq_mul, mul_comm]
  exact ha x hx

/-- `F ≤ denseIdealFilter R` if and only if `R` is `F`-torsion-free. -/
theorem idealFilter_le_denseIdealFilter_iff_torsionFree (F : IdealFilter R) :
    F ≤ denseIdealFilter R ↔ ∀ m : R, F.IsTorsionElem m → m = 0 :=
  ⟨fun hle m ⟨L, hL, hL0⟩ ↦ isTorsionFree_denseIdealFilter m ⟨L, hle hL, hL0⟩,
    le_denseIdealFilter_of_isTorsionFree⟩

end DenseIdealGabriel

/-! ### 2. Utumi Complete Quotients and Embeddings of Total Rings of Fractions -/

section TotalFractionAndDomain

variable {R : Type*} [CommRing R]

/-- Equivalence characterization for equality in `CommRing.CompleteQuotient R`. -/
theorem completeQuotient_mk_eq_iff (p q : CommRing.DenseHom R) :
    CommRing.CompleteQuotient.mk p = CommRing.CompleteQuotient.mk q ↔ CommRing.denseHomRel p q :=
  CommRing.CompleteQuotient.mk_eq_mk_iff

/-- Multiplication in `CommRing.CompleteQuotient R` evaluates dense homomorphisms on their
domain: `a • [p] = [p(a)]` for all `a ∈ p.ideal`. -/
theorem completeQuotient_algebraMap_mul_mk {p : CommRing.DenseHom R} {a : R} (ha : a ∈ p.ideal) :
    algebraMap R (CommRing.CompleteQuotient R) a * CommRing.CompleteQuotient.mk p =
      algebraMap R (CommRing.CompleteQuotient R) (p.toLinearMap ⟨a, ha⟩) :=
  CommRing.CompleteQuotient.algebraMap_mul_mk_eq ha

/-- Over a reduced ring `R`, an element `q ∈ CommRing.CompleteQuotient R` annihilated by a dense
ideal vanishes. -/
theorem completeQuotient_eq_zero_of_dense_mul [IsReduced R] {K : Ideal R}
    (hK : Ideal.IsDenseIdeal K) {q : CommRing.CompleteQuotient R}
    (hq : ∀ x ∈ K, algebraMap R (CommRing.CompleteQuotient R) x * q = 0) : q = 0 :=
  CommRing.CompleteQuotient.eq_zero_of_forall_dense_mul_eq_zero hK hq

variable (R) in
/-- Canonical `R`-algebra homomorphism from any total ring of fractions `K`
(`[IsFractionRing R K]`) into `CommRing.CompleteQuotient R`. -/
@[expose]
noncomputable def totalFractionRingToCompleteQuotient (K : Type*) [CommRing K] [Algebra R K]
    [IsFractionRing R K] : K →ₐ[R] CommRing.CompleteQuotient R :=
  (CommRing.fractionRingToCompleteQuotient R).comp
    (IsLocalization.algEquiv R⁰ K (FractionRing R)).toAlgHom

variable (R) in
/-- Definitional unfolding of `totalFractionRingToCompleteQuotient`. -/
theorem totalFractionRingToCompleteQuotient_def (K : Type*) [CommRing K] [Algebra R K]
    [IsFractionRing R K] :
    totalFractionRingToCompleteQuotient R K =
      (CommRing.fractionRingToCompleteQuotient R).comp
        (IsLocalization.algEquiv R⁰ K (FractionRing R)).toAlgHom :=
  rfl

/-- Compatibility of `totalFractionRingToCompleteQuotient R K` with `algebraMap R K`. -/
@[grind =]
theorem totalFractionRingToCompleteQuotient_apply_algebraMap (K : Type*) [CommRing K]
    [Algebra R K] [IsFractionRing R K] (r : R) :
    totalFractionRingToCompleteQuotient R K (algebraMap R K r) =
      algebraMap R (CommRing.CompleteQuotient R) r :=
  AlgHom.commutes (totalFractionRingToCompleteQuotient R K) r

/-- Composition compatibility `(totalFractionRingToCompleteQuotient R K).comp (algebraMap R K)`. -/
theorem totalFractionRingToCompleteQuotient_comp_algebraMap (K : Type*) [CommRing K]
    [Algebra R K] [IsFractionRing R K] :
    (totalFractionRingToCompleteQuotient R K).toRingHom.comp (algebraMap R K) =
      algebraMap R (CommRing.CompleteQuotient R) := by
  ext r
  simp

/-- At `K = FractionRing R`, `totalFractionRingToCompleteQuotient R (FractionRing R)` agrees
with `CommRing.fractionRingToCompleteQuotient R`. -/
theorem totalFractionRingToCompleteQuotient_fractionRing :
    totalFractionRingToCompleteQuotient R (FractionRing R) =
      CommRing.fractionRingToCompleteQuotient R := by
  apply IsLocalization.algHom_ext R⁰
  ext

variable (R) in
/-- **Total ring of fractions embeds into `CompleteQuotient`**: for any commutative ring `R` and
any total ring of fractions `K` (`[IsFractionRing R K]`), the canonical `R`-algebra map
`K →ₐ[R] CommRing.CompleteQuotient R` is injective. -/
theorem totalFractionRing_embedsIn_completeQuotient (K : Type*) [CommRing K] [Algebra R K]
    [IsFractionRing R K] :
    Function.Injective (totalFractionRingToCompleteQuotient R K) :=
  (CommRing.fractionRingToCompleteQuotient_injective R).comp
    (IsLocalization.algEquiv R⁰ K (FractionRing R)).injective

variable (R) in
/-- Injectivity of `CommRing.fractionRingToCompleteQuotient R` as a specialization of
`totalFractionRing_embedsIn_completeQuotient`. -/
theorem fractionRingToCompleteQuotient_injective_bridge :
    Function.Injective (CommRing.fractionRingToCompleteQuotient R) :=
  CommRing.fractionRingToCompleteQuotient_injective R

variable (R) in
/-- For every integral domain `R`, the canonical `R`-algebra isomorphism
`CommRing.CompleteQuotient R ≃ₐ[R] FractionRing R`. -/
@[expose]
noncomputable def domainCompleteQuotientEquivFractionRing [IsDomain R] :
    CommRing.CompleteQuotient R ≃ₐ[R] FractionRing R :=
  (CommRing.fractionRingEquivCompleteQuotient R).symm

variable (R) in
/-- Definitional unfolding of `domainCompleteQuotientEquivFractionRing`. -/
theorem domainCompleteQuotientEquivFractionRing_def [IsDomain R] :
    domainCompleteQuotientEquivFractionRing R =
      (CommRing.fractionRingEquivCompleteQuotient R).symm :=
  rfl

/-- Applying `domainCompleteQuotientEquivFractionRing R` to `algebraMap R _` recovers
`algebraMap R (FractionRing R)`. -/
@[grind =]
theorem domainCompleteQuotientEquivFractionRing_algebraMap [IsDomain R] (r : R) :
    domainCompleteQuotientEquivFractionRing R (algebraMap R (CommRing.CompleteQuotient R) r) =
      algebraMap R (FractionRing R) r :=
  AlgEquiv.commutes (domainCompleteQuotientEquivFractionRing R) r

/-- Applying the inverse of `domainCompleteQuotientEquivFractionRing R` equals
`CommRing.fractionRingToCompleteQuotient R`. -/
@[simp]
theorem domainCompleteQuotientEquivFractionRing_symm_apply [IsDomain R] (x : FractionRing R) :
    (domainCompleteQuotientEquivFractionRing R).symm x =
      CommRing.fractionRingToCompleteQuotient R x :=
  rfl

/-- Applying `domainCompleteQuotientEquivFractionRing R` to `fractionRingToCompleteQuotient R x`
yields `x`. -/
@[simp]
theorem domainCompleteQuotientEquivFractionRing_apply [IsDomain R] (x : FractionRing R) :
    domainCompleteQuotientEquivFractionRing R (CommRing.fractionRingToCompleteQuotient R x) =
      x :=
  (CommRing.fractionRingEquivCompleteQuotient R).symm_apply_apply x

variable (R) in
/-- For any integral domain `R` and any field of fractions `K` (`[IsFractionRing R K]`),
`CommRing.CompleteQuotient R` is canonically `R`-algebra isomorphic to `K`. -/
@[expose]
noncomputable def domainCompleteQuotientEquivIsFractionRing [IsDomain R] (K : Type*)
    [CommRing K] [Algebra R K] [IsFractionRing R K] :
    CommRing.CompleteQuotient R ≃ₐ[R] K :=
  (domainCompleteQuotientEquivFractionRing R).trans
    (IsLocalization.algEquiv R⁰ (FractionRing R) K)

variable (R) in
/-- For every integral domain `R`, `CommRing.CompleteQuotient R` is a field (in the sense of
`IsField`). -/
theorem domain_completeQuotient_isField [IsDomain R] :
    IsField (CommRing.CompleteQuotient R) :=
  (domainCompleteQuotientEquivFractionRing R).toRingEquiv.toMulEquiv.isField
    (Field.toIsField (FractionRing R))

end TotalFractionAndDomain

/-! ### 3. Zariski Density in `PrimeSpectrum` and Reduced Noetherian Collapse -/

section PrimeSpectrumBridge

variable {R : Type*} [CommRing R]

/-- Over a reduced commutative ring `R`, an ideal `I ≤ R` is dense if and only if the complement
of its Zariski closed set `PrimeSpectrum.zeroLocus (I : Set R)` is dense in `PrimeSpectrum R`. -/
theorem isDenseIdeal_iff_dense_compl_zeroLocus [IsReduced R] (I : Ideal R) :
    Ideal.IsDenseIdeal I ↔ Dense (PrimeSpectrum.zeroLocus (I : Set R))ᶜ := by
  constructor
  · intro hI
    rw [PrimeSpectrum.isTopologicalBasis_basic_opens.dense_iff]
    rintro U ⟨f, rfl⟩ ⟨P, hP⟩
    have hf0 : f ≠ 0 := by
      intro hf
      subst hf
      simp only [PrimeSpectrum.basicOpen_zero, TopologicalSpace.Opens.coe_bot,
        Set.mem_empty_iff_false] at hP
    have hnot : ¬ (∀ x ∈ I, f * x = 0) := fun hfx ↦ hf0 (hI f hfx)
    push Not at hnot
    obtain ⟨x, hxI, hfx⟩ := hnot
    have hnil : f * x ∉ nilradical R := by
      rw [nilradical_eq_zero]
      exact hfx
    rw [nilradical_eq_sInf, Ideal.mem_sInf] at hnil
    push Not at hnil
    obtain ⟨Q, hQprime, hQmem⟩ := hnil
    have hQf : f ∉ Q := fun hfQ ↦ hQmem (Q.mul_mem_right x hfQ)
    have hQx : x ∉ Q := fun hxQ ↦ hQmem (Q.mul_mem_left f hxQ)
    refine ⟨⟨Q, hQprime⟩, hQf, fun hQzero ↦ ?_⟩
    exact hQx (hQzero hxI)
  · intro hd a ha
    by_contra ha0
    have ha_nnil : ¬ IsNilpotent a := fun hnil ↦ ha0 (IsReduced.eq_zero a hnil)
    have hne : ((PrimeSpectrum.basicOpen a : TopologicalSpace.Opens (PrimeSpectrum R)) :
        Set (PrimeSpectrum R)).Nonempty := by
      rw [← PrimeSpectrum.basicOpen_eq_bot_iff] at ha_nnil
      exact Set.nonempty_iff_ne_empty.mpr fun hbot ↦ ha_nnil (SetLike.coe_injective hbot)
    obtain ⟨P, hPa, hP_compl⟩ :=
      hd.inter_open_nonempty _ (PrimeSpectrum.basicOpen a).isOpen hne
    have haI : ¬ I ≤ P.asIdeal := hP_compl
    rw [IsConcreteLE.not_le_iff_exists] at haI
    obtain ⟨x, hxI, hxP⟩ := haI
    have hax : a * x ∈ P.asIdeal := by
      rw [ha x hxI]
      exact P.asIdeal.zero_mem
    rcases P.isPrime.mem_or_mem hax with h | h
    · exact hPa h
    · exact hxP h

/-- Over a reduced commutative ring `R`, an ideal `I ≤ R` is dense if and only if
`PrimeSpectrum.zeroLocus (I : Set R)` has empty interior in `PrimeSpectrum R`. -/
theorem isDenseIdeal_iff_interior_zeroLocus_eq_empty [IsReduced R] (I : Ideal R) :
    Ideal.IsDenseIdeal I ↔ interior (PrimeSpectrum.zeroLocus (I : Set R)) = ∅ := by
  rw [isDenseIdeal_iff_dense_compl_zeroLocus, interior_eq_empty_iff_dense_compl]

/-- Over a reduced Noetherian commutative ring `R`, an ideal `I ≤ R` is dense if and only if
`I` is contained in no minimal prime ideal of `R`. -/
theorem isDenseIdeal_iff_forall_minimalPrimes_not_le [IsReduced R] [IsNoetherianRing R]
    (I : Ideal R) :
    Ideal.IsDenseIdeal I ↔ ∀ p ∈ minimalPrimes R, ¬ I ≤ p := by
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  constructor
  · intro hI p hp hIp
    let rest : Finset (Ideal R) := hfin.toFinset.erase p
    have hex : ∃ a : R, a ∉ p ∧ ∀ q ∈ rest, a ∈ q := by
      by_cases hrest : rest = ∅
      · refine ⟨1, fun h1 ↦ hp.1.1.ne_top ((Ideal.eq_top_iff_one p).mpr h1), fun q hq ↦ ?_⟩
        rw [hrest] at hq
        exact absurd hq (Finset.notMem_empty q)
      · have hnot_le : ¬ (⨅ q ∈ rest, q) ≤ p := by
          intro hle
          have hex_q : ∃ q ∈ rest, q ≤ p := by
            by_contra hnone
            push Not at hnone
            have hle_prod : (∏ q ∈ rest, q) ≤ p := by
              refine le_trans ?_ hle
              exact le_iInf₂ fun q hq ↦ Ideal.prod_le_inf.trans (Finset.inf_le hq)
            rw [hp.1.1.prod_le] at hle_prod
            obtain ⟨q, hq_mem, hqp⟩ := hle_prod
            exact hnone q hq_mem hqp
          obtain ⟨q, hq_mem, hqp⟩ := hex_q
          have hpq_le := hp.2 (hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hq_mem)).1 hqp
          exact (Finset.ne_of_mem_erase hq_mem) (le_antisymm hqp hpq_le)
        rw [IsConcreteLE.not_le_iff_exists] at hnot_le
        obtain ⟨a, ha_inf, ha_notp⟩ := hnot_le
        simp only [Ideal.mem_iInf] at ha_inf
        exact ⟨a, ha_notp, ha_inf⟩
    obtain ⟨a, ha_notp, ha_rest⟩ := hex
    have ha0 : a ≠ 0 := fun h0 ↦ ha_notp (h0 ▸ p.zero_mem)
    apply ha0
    apply hI a
    intro x hxI
    have hax : a * x ∈ sInf (minimalPrimes R) := by
      rw [Submodule.mem_sInf]
      intro q hq
      by_cases hqp : q = p
      · rw [hqp]
        exact p.mul_mem_left a (hIp hxI)
      · exact Ideal.mul_mem_right x q
          (ha_rest q (Finset.mem_erase.mpr ⟨hqp, hfin.mem_toFinset.mpr hq⟩))
    rwa [minimalPrimes, Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced,
      Submodule.mem_bot] at hax
  · intro hnot
    have hnot_union : ¬ (I : Set R) ⊆ ⋃ p ∈ minimalPrimes R, (p : Set R) := by
      rw [Ideal.subset_union_prime_finite hfin ⊥ ⊥ fun p hp _ _ ↦ hp.1.1]
      rintro ⟨p, hp, hIp⟩
      exact hnot p hp hIp
    rw [Set.not_subset] at hnot_union
    obtain ⟨s, hsI, hs_notin⟩ := hnot_union
    have hs_min : ∀ p ∈ minimalPrimes R, s ∉ p := fun p hp hsp ↦
      hs_notin (Set.mem_biUnion hp hsp)
    have hs_nzd : s ∈ nonZeroDivisors R :=
      Ideal.mem_nonZeroDivisors_iff_forall_minimalPrimes_notMem.mpr hs_min
    exact (nonZeroDivisors_span_singleton_isDenseIdeal hs_nzd).mono
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hsI))

/-- Over a reduced Noetherian commutative ring `R`, every dense ideal contains a non-zero-divisor
of `R`. -/
theorem exists_mem_nonZeroDivisors_of_isDenseIdeal [IsReduced R] [IsNoetherianRing R]
    {I : Ideal R} (hI : Ideal.IsDenseIdeal I) :
    ∃ s ∈ I, s ∈ nonZeroDivisors R := by
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  have hnot := (isDenseIdeal_iff_forall_minimalPrimes_not_le I).mp hI
  have hnot_union : ¬ (I : Set R) ⊆ ⋃ p ∈ minimalPrimes R, (p : Set R) := by
    rw [Ideal.subset_union_prime_finite hfin ⊥ ⊥ fun p hp _ _ ↦ hp.1.1]
    rintro ⟨p, hp, hIp⟩
    exact hnot p hp hIp
  rw [Set.not_subset] at hnot_union
  obtain ⟨s, hsI, hs_notin⟩ := hnot_union
  exact ⟨s, hsI, Ideal.mem_nonZeroDivisors_iff_forall_minimalPrimes_notMem.mpr
    fun p hp hsp ↦ hs_notin (Set.mem_biUnion hp hsp)⟩

variable (R) in
/-- Over any reduced Noetherian commutative ring `R`, the total ring of fractions `FractionRing R`
coincides with `CommRing.CompleteQuotient R` via the canonical `R`-algebra isomorphism. -/
noncomputable def reducedNoetherianFractionRingEquivCompleteQuotient
    [IsReduced R] [IsNoetherianRing R] :
    FractionRing R ≃ₐ[R] CommRing.CompleteQuotient R := by
  refine AlgEquiv.ofBijective (CommRing.fractionRingToCompleteQuotient R)
    ⟨CommRing.fractionRingToCompleteQuotient_injective R, fun q ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  obtain ⟨s, hsI, hs_nzd⟩ := exists_mem_nonZeroDivisors_of_isDenseIdeal p.isDense
  let a : R := p.toLinearMap ⟨s, hsI⟩
  let x : FractionRing R := IsLocalization.mk' (FractionRing R) a ⟨s, hs_nzd⟩
  refine ⟨x, ?_⟩
  have hx_eq : algebraMap R (FractionRing R) s * x = algebraMap R (FractionRing R) a := by
    rw [mul_comm]
    exact IsLocalization.mk'_spec (FractionRing R) a ⟨s, hs_nzd⟩
  have hfx : algebraMap R (CommRing.CompleteQuotient R) s *
      CommRing.fractionRingToCompleteQuotient R x =
      algebraMap R (CommRing.CompleteQuotient R) a := by
    have h1 := congrArg (CommRing.fractionRingToCompleteQuotient R) hx_eq
    simpa [map_mul, AlgHom.commutes] using h1
  have hqp : algebraMap R (CommRing.CompleteQuotient R) s * CommRing.CompleteQuotient.mk p =
      algebraMap R (CommRing.CompleteQuotient R) a :=
    completeQuotient_algebraMap_mul_mk hsI
  have hu : IsUnit (algebraMap R (CommRing.CompleteQuotient R) s) := by
    simpa [AlgHom.commutes] using
      (IsLocalization.map_units (FractionRing R) ⟨s, hs_nzd⟩).map
        (CommRing.fractionRingToCompleteQuotient R).toRingHom
  exact hu.mul_left_cancel (hfx.trans hqp.symm)

variable (R) in
/-- Over any reduced Noetherian commutative ring `R`, `CommRing.CompleteQuotient R` is an
Artinian ring. -/
theorem reducedNoetherian_completeQuotient_isArtinianRing
    [IsReduced R] [IsNoetherianRing R] :
    IsArtinianRing (CommRing.CompleteQuotient R) := by
  have : IsArtinianRing (FractionRing R) := FractionRing.isArtinianRing_of_isReduced R
  exact (reducedNoetherianFractionRingEquivCompleteQuotient R).surjective.isArtinianRing

variable (R) in
/-- For every commutative ring `R`,
`PrimeSpectrum.comap (algebraMap R (CommRing.CompleteQuotient R))` has dense range in
`PrimeSpectrum R`. -/
theorem denseRange_comap_completeQuotient :
    DenseRange (PrimeSpectrum.comap (algebraMap R (CommRing.CompleteQuotient R))) := by
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, RingHom.ker_eq_comap_bot,
    Ideal.comap_bot_of_injective _ (CommRing.CompleteQuotient.isRationalExt (A := R)).injective]
  exact bot_le

variable (R) in
/-- For every commutative ring `R`, `PrimeSpectrum.comap (algebraMap R (FractionRing R))` has
dense range in `PrimeSpectrum R`. -/
theorem denseRange_comap_fractionRing :
    DenseRange (PrimeSpectrum.comap (algebraMap R (FractionRing R))) := by
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, RingHom.ker_eq_comap_bot,
    Ideal.comap_bot_of_injective _ (IsFractionRing.injective R (FractionRing R))]
  exact bot_le

end PrimeSpectrumBridge

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open Polynomial

/-- Non-domain reduced witness: in `ℤ × ℤ`, `Ideal.span {(2, 2)}` is a proper ideal belonging to
`denseIdealFilter (ℤ × ℤ)`, whereas `Ideal.span {(1, 0)}` does not belong to `denseIdealFilter`. -/
theorem denseIdealFilter_prodInt_proper_witness :
    Ideal.span ({((2, 2) : ℤ × ℤ)} : Set (ℤ × ℤ)) ≠ ⊤ ∧
      Ideal.span ({((2, 2) : ℤ × ℤ)} : Set (ℤ × ℤ)) ∈ denseIdealFilter (ℤ × ℤ) ∧
      Ideal.span ({((1, 0) : ℤ × ℤ)} : Set (ℤ × ℤ)) ∉ denseIdealFilter (ℤ × ℤ) :=
  ⟨Ideal.span_two_two_prod_int_ne_top,
    mem_denseIdealFilter_iff.mpr Ideal.isDenseIdeal_span_two_two_prod_int,
    fun h ↦ Ideal.not_isDenseIdeal_span_one_zero_prod_int (mem_denseIdealFilter_iff.mp h)⟩

/-- Non-domain reduced Noetherian witness: `CommRing.CompleteQuotient (ℤ × ℤ)` is Artinian and
canonically `(ℤ × ℤ)`-isomorphic to `FractionRing (ℤ × ℤ)`. -/
theorem reducedNoetherian_prodInt_completeQuotient_equiv :
    Nonempty (FractionRing (ℤ × ℤ) ≃ₐ[ℤ × ℤ] CommRing.CompleteQuotient (ℤ × ℤ)) ∧
      IsArtinianRing (CommRing.CompleteQuotient (ℤ × ℤ)) :=
  ⟨⟨reducedNoetherianFractionRingEquivCompleteQuotient (ℤ × ℤ)⟩,
    reducedNoetherian_completeQuotient_isArtinianRing (ℤ × ℤ)⟩

/-- Sharpness witness for `[IsReduced R]` in `isDenseIdeal_iff_dense_compl_zeroLocus`: there
exists a nontrivial non-reduced commutative ring `A` and a principal ideal `I ≤ A` such that
`(PrimeSpectrum.zeroLocus (I : Set A))ᶜ` is dense in `PrimeSpectrum A` yet
`¬ Ideal.IsDenseIdeal I`. -/
theorem nonReduced_denseCompl_not_isDenseIdeal_witness :
    ∃ (A : Type) (_ : CommRing A) (_ : Nontrivial A) (I : Ideal A),
      ¬ IsReduced A ∧ Dense (PrimeSpectrum.zeroLocus (I : Set A))ᶜ ∧ ¬ Ideal.IsDenseIdeal I := by
  let B : Subring (ℚ[X] × DualNumber ℚ) :=
    { carrier := {p | p.1.eval 0 = p.2.fst}
      zero_mem' := by change eval 0 (0 : ℚ[X]) = TrivSqZeroExt.fst (0 : DualNumber ℚ); simp
      one_mem' := by change eval 0 (1 : ℚ[X]) = TrivSqZeroExt.fst (1 : DualNumber ℚ); simp
      neg_mem' := fun {p} hp ↦ by
        change eval 0 (-p.1) = TrivSqZeroExt.fst (-p.2)
        rw [eval_neg, TrivSqZeroExt.fst_neg]
        exact congrArg Neg.neg hp
      add_mem' := fun {p q} hp hq ↦ by
        change eval 0 (p.1 + q.1) = TrivSqZeroExt.fst (p.2 + q.2)
        rw [eval_add, TrivSqZeroExt.fst_add, hp, hq]
      mul_mem' := fun {p q} hp hq ↦ by
        change eval 0 (p.1 * q.1) = TrivSqZeroExt.fst (p.2 * q.2)
        rw [eval_mul, TrivSqZeroExt.fst_mul, hp, hq] }
  let x : B := ⟨(X, (0 : DualNumber ℚ)), by
    change eval 0 (X : ℚ[X]) = TrivSqZeroExt.fst (0 : DualNumber ℚ); simp⟩
  let epsB : B := ⟨(0, DualNumber.eps), by
    change eval 0 (0 : ℚ[X]) = TrivSqZeroExt.fst (DualNumber.eps : DualNumber ℚ); simp⟩
  let I : Ideal B := Ideal.span ({x} : Set B)
  have heps_ne : epsB ≠ 0 := by
    intro heps0
    have h0 : ((0, DualNumber.eps) : ℚ[X] × DualNumber ℚ) = 0 := congrArg Subtype.val heps0
    have h1 : (DualNumber.eps : DualNumber ℚ).snd = (0 : ℚ) :=
      congrArg (fun d : DualNumber ℚ ↦ d.snd) (congrArg Prod.snd h0)
    simp only [DualNumber.snd_eps] at h1
    exact one_ne_zero h1
  have hnotRed : ¬ IsReduced B := by
    intro hred
    have heps_sq : epsB ^ 2 = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · change (0 : ℚ[X]) ^ 2 = 0; simp
      · apply TrivSqZeroExt.ext
        · change ((DualNumber.eps : DualNumber ℚ) ^ 2).fst = 0; simp
        · change ((DualNumber.eps : DualNumber ℚ) ^ 2).snd = 0; simp
    exact heps_ne (IsReduced.eq_zero epsB ⟨2, heps_sq⟩)
  refine ⟨B, inferInstance, inferInstance, I, hnotRed, ?_, ?_⟩
  · let P₀ : Ideal B :=
      { carrier := {p : B | p.1.1 = 0}
        add_mem' := fun {a b} ha hb ↦ by change a.1.1 + b.1.1 = 0; rw [ha, hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {a} ha ↦ by change c.1.1 * a.1.1 = 0; rw [ha, mul_zero] }
    have hP₀_prime : P₀.IsPrime := by
      refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
      · have h1 : (1 : B) ∈ P₀ := htop ▸ Submodule.mem_top
        exact one_ne_zero (α := ℚ[X]) h1
      · exact mul_eq_zero.mp hab
    have hx_notin : x ∉ P₀ := fun hx ↦ Polynomial.X_ne_zero hx
    have hP₀_compl : ⟨P₀, hP₀_prime⟩ ∈ (PrimeSpectrum.zeroLocus (I : Set B))ᶜ := by
      intro hmem
      exact hx_notin (hmem (Ideal.mem_span_singleton_self x))
    rw [PrimeSpectrum.isTopologicalBasis_basic_opens.dense_iff]
    rintro U ⟨b, rfl⟩ ⟨Q, hQ⟩
    have hb_notin : b ∉ P₀ := by
      intro hb
      have hb_sq : b ^ 2 = 0 := by
        have hb_fst : b.1.2.fst = 0 := by
          have hb_ev : b.1.1.eval 0 = b.1.2.fst := b.2
          rw [show b.1.1 = 0 from hb, eval_zero] at hb_ev
          exact hb_ev.symm
        rw [sq]
        apply Subtype.ext
        apply Prod.ext
        · change b.1.1 * b.1.1 = 0
          rw [show b.1.1 = 0 from hb, mul_zero]
        · apply TrivSqZeroExt.ext
          · simp [hb_fst]
          · simp [hb_fst]
      have hbQ : b ∈ Q.asIdeal := by
        have hnil : b ∈ nilradical B := ⟨2, hb_sq⟩
        exact nilradical_le_prime Q.asIdeal hnil
      exact hQ hbQ
    exact ⟨⟨P₀, hP₀_prime⟩, hb_notin, hP₀_compl⟩
  · intro hd
    apply heps_ne
    apply hd epsB
    intro y hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
    have hx_eps : epsB * x = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · simp [epsB, x]
      · apply TrivSqZeroExt.ext <;> simp [epsB, x]
    calc
      epsB * (x * r) = (epsB * x) * r := by ring
      _ = 0 := by rw [hx_eps, zero_mul]

end Witnesses

end RingTheory.UtumiStorrerBaerInterop

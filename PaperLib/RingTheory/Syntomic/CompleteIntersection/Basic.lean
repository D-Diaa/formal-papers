module

public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Regular.RegularSequence

import TauCeti.RingTheory.Flat.QuotSMulTop
import TauCeti.RingTheory.KrullDimension.Presentation
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# Relative Global Complete Intersections and Closed-Fibre Regularity

This module introduces relative global complete intersections without assuming flatness over the
base ring and develops iterated closed-fibre regular-sequence and flatness lifting over local
homomorphisms of Noetherian local rings:

1. **Relative global complete intersections (`Algebra.IsRelativeCompleteIntersection`)**: existence
   of a finite presentation `S = R[x₁, …, x_{n+c}] ⧸ (f₁, …, f_c)` whose nontrivial prime fibres
   `p.Fiber S = κ(p) ⊗[R] S` have Krull dimension `n`, together with the one-sided fibre-dimension
   criterion (`ringKrullDim (p.Fiber S) ≤ n`), finite presentation, arbitrary field-fibre
   dimension, invariance under algebra isomorphism, base change, and polynomial algebras.
2. **Iterated closed-fibre regularity and flatness**
   (`Module.Flat.isWeaklyRegular_and_flat_quotient_ofList`,
   `Module.Flat.isRegular_and_flat_quotient_ofList`): lifting weak regularity (and regularity when
   all elements lie in `maximalIdeal A`) together with `R`-flatness of the quotient from the closed
   fibre `N ⧸ ((maximalIdeal R).map (algebraMap R A) • ⊤)` to `N`.

## Main declarations

- `Algebra.IsRelativeCompleteIntersection`, `Algebra.isRelativeCompleteIntersection_iff`
- `Algebra.Presentation.isRelativeCompleteIntersection`,
  `Algebra.Presentation.isRelativeCompleteIntersection_of_ringKrullDim_fiber_le`
- `Algebra.IsRelativeCompleteIntersection.finitePresentation`,
  `Algebra.IsRelativeCompleteIntersection.ringKrullDim_fiber_le`,
  `Algebra.IsRelativeCompleteIntersection.ringKrullDim_tensorProduct_of_field`,
  `Algebra.IsRelativeCompleteIntersection.of_algEquiv`,
  `Algebra.IsRelativeCompleteIntersection.baseChange`,
  `Algebra.IsRelativeCompleteIntersection.mvPolynomial`,
  `Algebra.IsRelativeCompleteIntersection.mvPolynomial_fin`
- `Module.Flat.isWeaklyRegular_and_flat_quotient_ofList`,
  `Module.Flat.isRegular_and_flat_quotient_ofList`
-/

public section

open TensorProduct IsLocalRing RingTheory.Sequence
open scoped Pointwise

/-! ### 1. Relative global complete intersections -/

namespace Algebra

universe u v w

attribute [local instance] Fintype.ofFinite

variable (n : ℕ) (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- An `R`-algebra `S` is a **relative global complete intersection of relative dimension `n`** if
it admits a finite presentation `S = R[x₁, …, x_{n+c}] ⧸ (f₁, …, f_c)` such that every nontrivial
prime fibre `p.Fiber S = κ(p) ⊗[R] S` has Krull dimension `n`, without assuming flatness over
`R`. -/
class IsRelativeCompleteIntersection : Prop where
  /-- Existence of a finite presentation with `n + c` generators and `c` relations. -/
  exists_presentation : ∃ (ι σ : Type) (_ : Finite ι) (_ : Finite σ)
    (_ : Presentation R S ι σ), Nat.card ι = n + Nat.card σ
  /-- Every nontrivial prime fibre has Krull dimension `n`. -/
  ringKrullDim_fiber (p : Ideal R) [p.IsPrime] [Nontrivial (p.Fiber S)] :
    ringKrullDim (p.Fiber S) = n

/-- Characterization of `Algebra.IsRelativeCompleteIntersection` via presentation cardinality and
nontrivial prime-fibre Krull dimension. -/
@[simp, grind =]
theorem isRelativeCompleteIntersection_iff :
    IsRelativeCompleteIntersection n R S ↔
      (∃ (ι σ : Type) (_ : Finite ι) (_ : Finite σ) (_ : Presentation R S ι σ),
        Nat.card ι = n + Nat.card σ) ∧
      ∀ (p : Ideal R) [p.IsPrime] [Nontrivial (p.Fiber S)], ringKrullDim (p.Fiber S) = n :=
  ⟨fun h ↦ ⟨h.exists_presentation, fun p _ _ ↦ h.ringKrullDim_fiber p⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun p _ _ ↦ h₂ p⟩⟩

variable {n R S}

/-- A finite presentation with `n + c` generators and `c` relations whose nontrivial prime fibres
all have Krull dimension `n` exhibits `S` as a relative global complete intersection of relative
dimension `n`. -/
theorem Presentation.isRelativeCompleteIntersection {ι : Type w} {σ : Type*} [Finite ι] [Finite σ]
    (P : Presentation R S ι σ) (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime] [Nontrivial (p.Fiber S)], ringKrullDim (p.Fiber S) = n) :
    IsRelativeCompleteIntersection n R S where
  exists_presentation := ⟨_, _, inferInstance, inferInstance,
    P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm, by simpa using hP⟩
  ringKrullDim_fiber := hfib

/-- To show that a finite presentation with `n + c` generators and `c` relations defines a relative
global complete intersection of relative dimension `n`, it suffices that every prime fibre has Krull
dimension at most `n`: Krull's height theorem at a maximal ideal of any nontrivial fibre supplies
the reverse inequality. -/
theorem Presentation.isRelativeCompleteIntersection_of_ringKrullDim_fiber_le
    {ι : Type w} {σ : Type*} [Finite ι] [Finite σ] (P : Presentation R S ι σ)
    (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) :
    IsRelativeCompleteIntersection n R S := by
  refine P.isRelativeCompleteIntersection hP fun p _ _ ↦ le_antisymm (hfib p) ?_
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (p.Fiber S)
  have hlow := (P.baseChange p.ResidueField).dimension_le_height_of_isMaximal m
  rw [Presentation.dimension, hP, Nat.add_sub_cancel] at hlow
  exact (WithBot.coe_le_coe.mpr hlow).trans Ideal.height_le_ringKrullDim_of_isPrime

namespace IsRelativeCompleteIntersection

variable [h : IsRelativeCompleteIntersection n R S]

include h in
/-- Every relative global complete intersection is of finite presentation. -/
theorem finitePresentation : FinitePresentation R S := by
  obtain ⟨ι, σ, _, _, P, -⟩ := h.exists_presentation
  exact P.finitePresentation_of_isFinite

include h in
/-- Every prime fibre of a relative global complete intersection of relative dimension `n` has
Krull dimension at most `n`. -/
theorem ringKrullDim_fiber_le (p : Ideal R) [p.IsPrime] : ringKrullDim (p.Fiber S) ≤ n := by
  cases subsingleton_or_nontrivial (p.Fiber S)
  · simp [ringKrullDim_eq_bot_of_subsingleton]
  · exact (h.ringKrullDim_fiber p).le

include h in
/-- Any nontrivial field fibre `K ⊗[R] S` of a relative global complete intersection of relative
dimension `n` has Krull dimension `n`. -/
theorem ringKrullDim_tensorProduct_of_field (K : Type w) [Field K] [Algebra R K]
    [Nontrivial (K ⊗[R] S)] : ringKrullDim (K ⊗[R] S) = n := by
  have := h.finitePresentation
  let p := RingHom.ker (algebraMap R K)
  have : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨_, _⟩ := Ideal.exists_algebra_residueField_isScalarTower (F := K) p rfl
  let e : K ⊗[p.ResidueField] p.Fiber S ≃ₐ[K] K ⊗[R] S :=
    Algebra.TensorProduct.cancelBaseChange R p.ResidueField K K S
  have hdim : ringKrullDim (K ⊗[R] S) = ringKrullDim (p.Fiber S) :=
    (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).symm.trans
      (TauCeti.ringKrullDim_tensorProduct_field_of_finiteType K (p.Fiber S))
  cases subsingleton_or_nontrivial (p.Fiber S) with
  | inl _ =>
    rw [ringKrullDim_eq_bot_of_subsingleton (R := p.Fiber S), ringKrullDim_eq_bot_iff_subsingleton]
      at hdim
    exact absurd hdim (not_subsingleton _)
  | inr _ => rw [hdim, h.ringKrullDim_fiber p]

include h in
/-- Relative global complete intersections of relative dimension `n` are invariant under
`R`-algebra isomorphism. -/
theorem of_algEquiv {S' : Type*} [CommRing S'] [Algebra R S'] (e : S ≃ₐ[R] S') :
    IsRelativeCompleteIntersection n R S' := by
  obtain ⟨ι, σ, _, _, P, hP⟩ := h.exists_presentation
  refine (P.ofAlgEquiv e).isRelativeCompleteIntersection hP fun p _ _ ↦ ?_
  let f : p.Fiber S ≃ₐ[R] p.Fiber S' := Algebra.TensorProduct.congr .refl e
  have : Nontrivial (p.Fiber S) := f.toEquiv.nontrivial
  rw [← ringKrullDim_eq_of_ringEquiv f.toRingEquiv, h.ringKrullDim_fiber p]

include h in
/-- Relative global complete intersections of relative dimension `n` are stable under arbitrary
base change. -/
instance baseChange (T : Type w) [CommRing T] [Algebra R T] :
    IsRelativeCompleteIntersection n T (T ⊗[R] S) := by
  obtain ⟨ι, σ, _, _, P, hP⟩ := h.exists_presentation
  refine (P.baseChange T).isRelativeCompleteIntersection hP fun q _ _ ↦ ?_
  let e : q.Fiber (T ⊗[R] S) ≃ₐ[q.ResidueField] q.ResidueField ⊗[R] S :=
    Algebra.TensorProduct.cancelBaseChange R T q.ResidueField q.ResidueField S
  have : Nontrivial (q.ResidueField ⊗[R] S) := e.symm.toEquiv.nontrivial
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, h.ringKrullDim_tensorProduct_of_field]

variable (R) in
/-- A polynomial algebra over `R` in finitely many variables indexed by `ι` is a relative global
complete intersection of relative dimension `Nat.card ι`. -/
theorem mvPolynomial (ι : Type w) [Finite ι] :
    IsRelativeCompleteIntersection (Nat.card ι) R (MvPolynomial ι R) :=
  (Presentation.mvPolynomial.{0} R ι).isRelativeCompleteIntersection (by simp) fun p _ _ ↦ by
    rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.algebraTensorAlgEquiv R _).toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add]

variable (n R) in
/-- `MvPolynomial (Fin n) R` is a relative global complete intersection of relative dimension
`n` over `R`. -/
instance mvPolynomial_fin : IsRelativeCompleteIntersection n R (MvPolynomial (Fin n) R) := by
  have h := mvPolynomial R (Fin n)
  rwa [Nat.card_fin] at h

end IsRelativeCompleteIntersection

end Algebra

/-! ### 2. Iterated closed-fibre regularity and flatness -/

namespace Module.Flat

private noncomputable def quotSMulTopQuotEquiv {A N : Type*} [CommRing A] [AddCommGroup N]
    [Module A N] (I : Ideal A) (r : A) :
    QuotSMulTop r (N ⧸ (I • ⊤ : Submodule A N)) ≃ₗ[A]
      (QuotSMulTop r N) ⧸ (I • ⊤ : Submodule A (QuotSMulTop r N)) :=
  Submodule.quotEquivOfEq _ _ (QuotSMulTop.ker_mapQ_mkQ I r).symm ≪≫ₗ
    (Submodule.mapQ (I • ⊤ : Submodule A N) (I • ⊤ : Submodule A (QuotSMulTop r N))
      (r • ⊤ : Submodule A N).mkQ
      (Submodule.smul_top_le_comap_smul_top I _)).quotKerEquivOfSurjective
      (QuotSMulTop.mapQ_mkQ_surjective I r)

private lemma isWeaklyRegular_quotSMulTop_quot {A N : Type*} [CommRing A] [AddCommGroup N]
    [Module A N] (I : Ideal A) (r : A) (rs : List A)
    (hrs : IsWeaklyRegular (QuotSMulTop r (N ⧸ (I • ⊤ : Submodule A N))) rs) :
    IsWeaklyRegular ((QuotSMulTop r N) ⧸ (I • ⊤ : Submodule A (QuotSMulTop r N))) rs :=
  ((quotSMulTopQuotEquiv I r).isWeaklyRegular_congr rs).mp hrs

private lemma flat_of_algLinearEquiv {R A P₁ P₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup P₁] [Module R P₁] [Module A P₁] [IsScalarTower R A P₁]
    [AddCommGroup P₂] [Module R P₂] [Module A P₂] [IsScalarTower R A P₂]
    [Flat R P₂] (e : P₁ ≃ₗ[A] P₂) : Flat R P₁ :=
  Flat.of_linearEquiv (e.restrictScalars R)

private noncomputable def quotConsSMulEquiv {A N : Type*} [CommRing A] [AddCommGroup N]
    [Module A N] (r : A) (rs : List A) :
    (N ⧸ (Ideal.ofList (r :: rs) • ⊤ : Submodule A N)) ≃ₗ[A]
      (QuotSMulTop r N) ⧸ (Ideal.ofList rs • ⊤ : Submodule A (QuotSMulTop r N)) :=
  Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner N r rs

private noncomputable def quotNilSMulEquiv {A N : Type*} [CommRing A] [AddCommGroup N]
    [Module A N] : (N ⧸ (Ideal.ofList ([] : List A) • ⊤ : Submodule A N)) ≃ₗ[A] N :=
  Submodule.quotEquivOfEqBot _ (by rw [Ideal.ofList_nil, Submodule.bot_smul])

/-- Let `(R, 𝔪_R) → (A, 𝔪_A)` be a local homomorphism of Noetherian local rings and `N` a finite
`A`-module flat over `R`. If `rs : List A` is weakly regular on the closed fibre
`N ⧸ ((maximalIdeal R).map (algebraMap R A) • ⊤)`, then `rs` is weakly regular on `N` and the
quotient `N ⧸ (Ideal.ofList rs • ⊤)` is flat over `R`. -/
theorem isWeaklyRegular_and_flat_quotient_ofList {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing A] [IsNoetherianRing A]
    [IsLocalHom (algebraMap R A)] {rs : List A} :
    ∀ {N : Type*} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
      [Module.Finite A N] [Flat R N],
      IsWeaklyRegular (N ⧸ ((maximalIdeal R).map (algebraMap R A) • ⊤ : Submodule A N)) rs →
      IsWeaklyRegular N rs ∧ Flat R (N ⧸ (Ideal.ofList rs • ⊤ : Submodule A N)) := by
  induction rs with
  | nil =>
    intro N _ _ _ _ _ _ _
    exact ⟨IsWeaklyRegular.nil A N, flat_of_algLinearEquiv quotNilSMulEquiv⟩
  | cons r rs' ih =>
    intro N _ _ _ _ _ _ hrs
    obtain ⟨hr, hrs'⟩ := (isWeaklyRegular_cons_iff _ r rs').mp hrs
    have hrN : IsSMulRegular N r := isSMulRegular_of_isSMulRegular_quotient hr
    have hflat_r : Flat R (QuotSMulTop r N) := quotSMulTop_of_isSMulRegular_quotient hr
    have hrs'_quot :=
      isWeaklyRegular_quotSMulTop_quot ((maximalIdeal R).map (algebraMap R A)) r rs' hrs'
    obtain ⟨hweak, hflat⟩ := @ih (QuotSMulTop r N) _ _ _ _ _ hflat_r hrs'_quot
    have : Flat R _ := hflat
    exact ⟨IsWeaklyRegular.cons hrN hweak, flat_of_algLinearEquiv (quotConsSMulEquiv r rs')⟩

/-- Under the hypotheses of `Module.Flat.isWeaklyRegular_and_flat_quotient_ofList`, if moreover `N`
is nontrivial and every element of `rs` lies in `maximalIdeal A`, then `rs` is a regular sequence
on `N` and `N ⧸ (Ideal.ofList rs • ⊤)` is flat over `R`. -/
theorem isRegular_and_flat_quotient_ofList {R A N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N] [IsLocalRing R]
    [IsNoetherianRing R] [IsLocalRing A] [IsNoetherianRing A] [IsLocalHom (algebraMap R A)]
    [Module.Finite A N] [Flat R N] [Nontrivial N] {rs : List A}
    (hmem : ∀ r ∈ rs, r ∈ maximalIdeal A)
    (hrs : IsWeaklyRegular (N ⧸ ((maximalIdeal R).map (algebraMap R A) • ⊤ : Submodule A N)) rs) :
    IsRegular N rs ∧ Flat R (N ⧸ (Ideal.ofList rs • ⊤ : Submodule A N)) := by
  obtain ⟨hweak, hflat⟩ := isWeaklyRegular_and_flat_quotient_ofList hrs
  exact ⟨IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal N hmem hweak, hflat⟩

end Module.Flat

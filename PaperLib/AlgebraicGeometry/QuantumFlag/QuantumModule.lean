module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.QuantumProjectiveLine
public import PaperLib.AlgebraicGeometry.QuantumFlag.ParabolicAffineWeyl
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Curve-Class Lattices, Quantum Schubert Modules, and Constructive Rank-One `QH_T(ℙ¹)`

For a root pairing `P : RootPairing ι R M N` with base `b : P.Base` and parabolic subset
`J : Set b.support`, this module constructs the curve-class lattice `b.CorootQuotient J`, effective
curve monoid `b.effectiveCorootMonoid J`, parabolic minimal coset representatives
`b.ParabolicCosetRep J`, equivariant/quantum/localized Schubert free modules, and constructive
rank-one equivariant small quantum cohomology `AlgebraicGeometry.EquivariantQuantumP1`.

## Main declarations

- `RootPairing.Base.leviCorootSubmodule`, `RootPairing.Base.CorootQuotient`,
  `RootPairing.Base.corootQuotientMk`, `RootPairing.Base.corootQuotientEmptyEquiv`,
  `RootPairing.Base.effectiveCorootMonoid`, `RootPairing.Base.mem_effectiveCorootMonoid_iff`,
  `RootPairing.Base.corootQuotientCoord`,
  `RootPairing.Base.eq_zero_of_mem_of_neg_mem_effectiveCorootMonoid`.
- `RootPairing.Base.ParabolicCosetRep`, `RootPairing.Base.minParabolicCosetRep`,
  `RootPairing.Base.EffectiveQuantumCoeff`, `RootPairing.Base.LocalizedQuantumCoeff`,
  `RootPairing.Base.quantumCoeffToLocalizedAlgHom`, `RootPairing.Base.EquivariantFlagModule`,
  `RootPairing.Base.QuantumSchubertModule`, `RootPairing.Base.LocalizedQuantumModule`,
  `RootPairing.Base.quantumToLocalizedLinearMap`, `RootPairing.Base.localizedGeneratingSeriesEquiv`.
- `AlgebraicGeometry.EquivariantQuantumP1`, `AlgebraicGeometry.EquivariantQuantumP1.sigmaS`,
  `AlgebraicGeometry.EquivariantQuantumP1.schubertBasis`,
  `AlgebraicGeometry.EquivariantQuantumP1.equivSmallQuantumP1`,
  `AlgebraicGeometry.EquivariantQuantumP1.quotientAlgEquiv`,
  `AlgebraicGeometry.EquivariantQuantumP1.toLocalizedAlgHom`,
  `AlgebraicGeometry.EquivariantQuantumP1.modQuantumIdealAlgEquiv`,
  `AlgebraicGeometry.EquivariantQuantumP1.isNilpotent_sigmaS_zero_iff`,
  `AlgebraicGeometry.EquivariantQuantumP1.not_isNilpotent_sigmaS_zero_of_ne_zero`.
-/

public section

open Function Set Submodule
open scoped BigOperators

namespace RootPairing
namespace Base

/-! ### 1. Curve-class quotient lattice `Q^∨ / Q_J^∨` and effective curve monoid `Eff_J` -/

section CorootQuotientAndEffectiveMonoid

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- Levi coroot sublattice `Q_J^∨` as a `ℤ`-submodule of `P.corootSpan ℤ`. -/
def leviCorootSubmodule (J : Set b.support) : Submodule ℤ (P.corootSpan ℤ) :=
  (b.leviCorootSpan J).comap (P.corootSpan ℤ).subtype

theorem leviCorootSubmodule_def (J : Set b.support) :
    b.leviCorootSubmodule J = (b.leviCorootSpan J).comap (P.corootSpan ℤ).subtype := (rfl)

@[simp, grind =] theorem mem_leviCorootSubmodule_iff {J : Set b.support} {lam : P.corootSpan ℤ} :
    lam ∈ b.leviCorootSubmodule J ↔ lam.1 ∈ b.leviCorootSpan J := Iff.rfl

@[simp] theorem leviCorootSubmodule_empty : b.leviCorootSubmodule ∅ = ⊥ := by
  ext lam
  rw [mem_leviCorootSubmodule_iff, leviCorootSpan_empty, mem_bot, mem_bot, ← Submodule.coe_eq_zero]

@[simp] theorem leviCorootSubmodule_univ : b.leviCorootSubmodule univ = ⊤ := by
  ext lam; simp [lam.2]

/-- Curve-class quotient lattice `Q^∨ / Q_J^∨ = P.corootSpan ℤ ⧸ b.leviCorootSubmodule J`. -/
abbrev CorootQuotient (J : Set b.support) : Type _ := P.corootSpan ℤ ⧸ b.leviCorootSubmodule J

/-- Canonical `ℤ`-linear quotient projection `Q^∨ →ₗ[ℤ] Q^∨ / Q_J^∨`. -/
def corootQuotientMk (J : Set b.support) : P.corootSpan ℤ →ₗ[ℤ] b.CorootQuotient J :=
  (b.leviCorootSubmodule J).mkQ

theorem corootQuotientMk_def (J : Set b.support) :
    b.corootQuotientMk J = (b.leviCorootSubmodule J).mkQ := (rfl)

theorem corootQuotientMk_surjective (J : Set b.support) : Surjective (b.corootQuotientMk J) :=
  Submodule.mkQ_surjective _

/-- Equality in `b.CorootQuotient J` iff difference lies in `b.leviCorootSpan J`. -/
theorem corootQuotientMk_eq_iff {J : Set b.support} {lam₁ lam₂ : P.corootSpan ℤ} :
    b.corootQuotientMk J lam₁ = b.corootQuotientMk J lam₂ ↔
      lam₁.1 - lam₂.1 ∈ b.leviCorootSpan J := by
  rw [corootQuotientMk_def, mkQ_apply, mkQ_apply, Submodule.Quotient.eq,
    mem_leviCorootSubmodule_iff, Submodule.coe_sub]

theorem corootQuotientMk_eq_zero_iff {J : Set b.support} {lam : P.corootSpan ℤ} :
    b.corootQuotientMk J lam = 0 ↔ lam.1 ∈ b.leviCorootSpan J := by
  simpa using b.corootQuotientMk_eq_iff (lam₁ := lam) (lam₂ := 0)

/-- Parabolic coset invariance in `Q^∨ / Q_J^∨`: when `w⁻¹ * v ∈ W_J`, `v⁻¹(w(λ))` and `λ`
define the same curve class in `b.CorootQuotient J`. -/
theorem corootQuotientMk_coweightAct_inv_eq [CharZero R] [IsDomain R]
    [Finite ι] [P.IsCrystallographic] [P.IsReduced] {J : Set b.support} {v w : P.weylGroup}
    (hcoset : w⁻¹ * v ∈ (TauCeti.weylCoxeterSystem P b).parabolic J) (lam : P.corootSpan ℤ) :
    b.corootQuotientMk J
        ⟨P.coweightAct v⁻¹ (P.coweightAct w lam.1),
          P.coweightAct_mem_corootSpan v⁻¹ (P.coweightAct_mem_corootSpan w lam.2)⟩ =
      b.corootQuotientMk J lam :=
  b.corootQuotientMk_eq_iff.mpr (b.coweightAct_inv_coweightAct_sub_mem_leviCorootSpan hcoset lam)

/-- In the Borel case `J = ∅`, `b.CorootQuotient ∅ ≃ₗ[ℤ] P.corootSpan ℤ`. -/
noncomputable def corootQuotientEmptyEquiv : b.CorootQuotient ∅ ≃ₗ[ℤ] P.corootSpan ℤ :=
  (b.leviCorootSubmodule ∅).quotEquivOfEqBot b.leviCorootSubmodule_empty

theorem corootQuotientEmptyEquiv_def :
    b.corootQuotientEmptyEquiv =
      (b.leviCorootSubmodule ∅).quotEquivOfEqBot b.leviCorootSubmodule_empty := (rfl)

@[simp, grind =] theorem corootQuotientEmptyEquiv_mk (lam : P.corootSpan ℤ) :
    b.corootQuotientEmptyEquiv (b.corootQuotientMk ∅ lam) = lam :=
  Submodule.quotEquivOfEqBot_apply_mk _ _ lam

@[simp, grind =] theorem corootQuotientEmptyEquiv_symm_apply (lam : P.corootSpan ℤ) :
    b.corootQuotientEmptyEquiv.symm lam = b.corootQuotientMk ∅ lam :=
  Submodule.quotEquivOfEqBot_symm_apply _ _ lam

/-- Effective curve monoid `Eff_J ≤ Q^∨ / Q_J^∨`, generated by `α_i^∨ + Q_J^∨` for `i ∉ J`. -/
def effectiveCorootMonoid (J : Set b.support) : AddSubmonoid (b.CorootQuotient J) :=
  AddSubmonoid.closure ((fun i : b.support ↦ b.corootQuotientMk J (P.corootSpanMem ℤ i.1)) '' Jᶜ)

theorem effectiveCorootMonoid_def (J : Set b.support) :
    b.effectiveCorootMonoid J =
      AddSubmonoid.closure
        ((fun i : b.support ↦ b.corootQuotientMk J (P.corootSpanMem ℤ i.1)) '' Jᶜ) := (rfl)

theorem corootQuotientMk_coroot_mem_effectiveCorootMonoid {J : Set b.support} {i : b.support}
    (hi : i ∉ J) :
    b.corootQuotientMk J (P.corootSpanMem ℤ i.1) ∈ b.effectiveCorootMonoid J :=
  AddSubmonoid.subset_closure ⟨i, hi, rfl⟩

/-- Every Levi simple coroot (`j ∈ J`) projects to `0` in `b.CorootQuotient J`. -/
theorem corootQuotientMk_coroot_eq_zero_of_mem {J : Set b.support} {j : b.support} (hj : j ∈ J) :
    b.corootQuotientMk J (P.corootSpanMem ℤ j.1) = 0 :=
  b.corootQuotientMk_eq_zero_iff.mpr (b.coroot_mem_leviCorootSpan_of_mem hj)

/-- `β ∈ b.effectiveCorootMonoid J` iff `β` is an `ℕ`-combination of `α_i^∨ + Q_J^∨` (`i ∉ J`). -/
theorem mem_effectiveCorootMonoid_iff {J : Set b.support} {β : b.CorootQuotient J} :
    β ∈ b.effectiveCorootMonoid J ↔
      ∃ c : b.support → ℕ, (∀ j ∈ J, c j = 0) ∧
        β = ∑ i : b.support, c i • b.corootQuotientMk J (P.corootSpanMem ℤ i.1) := by
  classical
  constructor
  · intro hβ
    refine AddSubmonoid.closure_induction ?_ ⟨0, fun _ _ ↦ rfl, by simp⟩ ?_ hβ
    · rintro _ ⟨i₀, hi₀, rfl⟩
      refine ⟨Pi.single i₀ 1, fun j hj ↦ Pi.single_eq_of_ne (fun h : j = i₀ ↦ hi₀ (h ▸ hj)) 1, ?_⟩
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    · rintro _ _ _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
      refine ⟨c₁ + c₂, fun j hj ↦ by simp [hc₁ j hj, hc₂ j hj], ?_⟩
      simp_rw [Pi.add_apply, add_nsmul, Finset.sum_add_distrib]
  · rintro ⟨c, hcJ, rfl⟩
    exact sum_mem fun i _ ↦ by
      by_cases hi : i ∈ J
      · simp [hcJ i hi]
      · exact nsmul_mem (b.corootQuotientMk_coroot_mem_effectiveCorootMonoid hi) (c i)

section CharZeroPointedness

variable [CharZero R]

private noncomputable def toCorootBasisInt : Module.Basis b.support ℤ (P.corootSpan ℤ) :=
  Module.Basis.mk (v := fun i : b.support ↦ P.corootSpanMem ℤ i.1)
    (((P.corootSpan ℤ).subtype.linearIndependent_iff (by simp)).mp <|
      b.linearIndepOn_coroot.restrict_scalars' ℤ) <| by
    refine top_le_iff.mpr (Submodule.eq_top_iff'.mpr fun ⟨x, hx⟩ ↦ ?_)
    rw [← SetLike.mem_coe, ← (injective_subtype (P.corootSpan ℤ)).mem_set_image, ← map_coe]
    have himg : (P.corootSpan ℤ).subtype '' range (fun i : b.support ↦ P.corootSpanMem ℤ i.1) =
        P.coroot '' b.support := by
      ext y; constructor
      · rintro ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨P.corootSpanMem ℤ i, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
    rw [Submodule.map_span, himg, b.span_int_coroot_support]; exact hx

private lemma toCorootBasisInt_apply (i : b.support) :
    b.toCorootBasisInt i = P.corootSpanMem ℤ i.1 := by simp [toCorootBasisInt]

/-- Simple-coroot `ℤ`-coordinate functional on `b.CorootQuotient J` for `i ∉ J`. -/
noncomputable def corootQuotientCoord {J : Set b.support} {i : b.support} (hi : i ∉ J) :
    b.CorootQuotient J →ₗ[ℤ] ℤ :=
  (b.leviCorootSubmodule J).liftQ (b.toCorootBasisInt.coord i) <| by
    intro lam hlam
    have hsub : b.leviCorootSubmodule J ≤ span ℤ ((fun j ↦ b.toCorootBasisInt j) '' J) := by
      rintro ⟨x, hx⟩ hxJ
      rw [mem_leviCorootSubmodule_iff, leviCorootSpan_def] at hxJ
      have himg : P.coroot '' (Subtype.val '' J) =
          (P.corootSpan ℤ).subtype '' ((fun j : b.support ↦ b.toCorootBasisInt j) '' J) := by
        ext y; constructor
        · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
          exact ⟨b.toCorootBasisInt j, ⟨j, hj, rfl⟩, by simp [toCorootBasisInt_apply]⟩
        · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
          exact ⟨j.1, ⟨j, hj, rfl⟩, by simp [toCorootBasisInt_apply]⟩
      rw [himg, ← Submodule.map_span] at hxJ
      obtain ⟨z, hz, hzx⟩ := hxJ
      exact Subtype.ext hzx ▸ hz
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [LinearMap.mem_ker] at hx hy ⊢; rw [map_add, hx, hy, add_zero])
      (fun n _ _ hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; rw [map_smul, hx, smul_zero]) (hsub hlam)
    obtain ⟨j, hj, rfl⟩ := hz
    rw [LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (fun h : i = j ↦ hi (h ▸ hj))]

@[simp] theorem corootQuotientCoord_mk_coroot_self {J : Set b.support} {i : b.support}
    (hi : i ∉ J) : b.corootQuotientCoord hi (b.corootQuotientMk J (P.corootSpanMem ℤ i.1)) = 1 := by
  rw [corootQuotientCoord, corootQuotientMk_def, mkQ_apply, liftQ_apply,
    ← b.toCorootBasisInt_apply i, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]

theorem corootQuotientCoord_mk_coroot_of_ne {J : Set b.support} {i k : b.support} (hi : i ∉ J)
    (hki : k ≠ i) :
    b.corootQuotientCoord hi (b.corootQuotientMk J (P.corootSpanMem ℤ k.1)) = 0 := by
  rw [corootQuotientCoord, corootQuotientMk_def, mkQ_apply, liftQ_apply,
    ← b.toCorootBasisInt_apply k, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne hki.symm]

theorem corootQuotientCoord_nonneg_of_mem_effectiveCorootMonoid {J : Set b.support}
    {i : b.support} (hi : i ∉ J) {β : b.CorootQuotient J} (hβ : β ∈ b.effectiveCorootMonoid J) :
    0 ≤ b.corootQuotientCoord hi β := by
  obtain ⟨c, _, rfl⟩ := b.mem_effectiveCorootMonoid_iff.mp hβ
  rw [map_sum]; refine Finset.sum_nonneg fun k _ ↦ ?_; rw [map_nsmul]
  by_cases hki : k = i
  · subst hki; simp
  · rw [b.corootQuotientCoord_mk_coroot_of_ne hi hki, nsmul_zero]

/-- Positive witness: for `i ∉ J`, `α_i^∨ + Q_J^∨ ≠ 0` in `b.CorootQuotient J`. -/
theorem corootQuotientMk_coroot_ne_zero_of_notMem {J : Set b.support} {i : b.support}
    (hi : i ∉ J) : b.corootQuotientMk J (P.corootSpanMem ℤ i.1) ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (b.corootQuotientCoord hi) h0; simp at h1

theorem nontrivial_corootQuotient_of_notMem {J : Set b.support} {i : b.support} (hi : i ∉ J) :
    Nontrivial (b.CorootQuotient J) :=
  ⟨⟨b.corootQuotientMk J (P.corootSpanMem ℤ i.1), 0,
    b.corootQuotientMk_coroot_ne_zero_of_notMem hi⟩⟩

/-- Negative witness: for `i ∉ J`, `-(α_i^∨ + Q_J^∨) ∉ b.effectiveCorootMonoid J`. -/
theorem neg_corootQuotientMk_coroot_notMem_effectiveCorootMonoid {J : Set b.support}
    {i : b.support} (hi : i ∉ J) :
    -b.corootQuotientMk J (P.corootSpanMem ℤ i.1) ∉ b.effectiveCorootMonoid J := fun hmem ↦ by
  have hnn := b.corootQuotientCoord_nonneg_of_mem_effectiveCorootMonoid hi hmem; simp at hnn

/-- Strict pointedness of `b.effectiveCorootMonoid J`: if `β, -β ∈ Eff_J`, then `β = 0`. -/
theorem eq_zero_of_mem_of_neg_mem_effectiveCorootMonoid {J : Set b.support}
    {β : b.CorootQuotient J} (hβ : β ∈ b.effectiveCorootMonoid J)
    (hneg : -β ∈ b.effectiveCorootMonoid J) : β = 0 := by
  obtain ⟨c, hcJ, rfl⟩ := b.mem_effectiveCorootMonoid_iff.mp hβ
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ J
  · simp [hcJ i hi]
  · have h1 : (c i : ℤ) = b.corootQuotientCoord hi
        (∑ k : b.support, c k • b.corootQuotientMk J (P.corootSpanMem ℤ k.1)) := by
      rw [map_sum, Finset.sum_eq_single i]
      · simp
      · intro k _ hki; rw [map_nsmul, b.corootQuotientCoord_mk_coroot_of_ne hi hki, nsmul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim
    have h2 := b.corootQuotientCoord_nonneg_of_mem_effectiveCorootMonoid hi hneg
    rw [map_neg, ← h1] at h2
    have hci : c i = 0 := by omega
    simp [hci]

end CharZeroPointedness

/-! ### 2. Quantum parameter `S`-algebras `S[Eff_J]` and `S[Q^∨ / Q_J^∨]` -/

section QuantumParameterAlgebras

variable (S : Type*) [CommRing S] (J : Set b.support)

/-- Effective quantum coefficient `S`-algebra `S[Eff_J]`. -/
abbrev EffectiveQuantumCoeff : Type _ := AddMonoidAlgebra S (b.effectiveCorootMonoid J)

/-- Localized quantum coefficient `S`-algebra `S[Q^∨ / Q_J^∨]`. -/
abbrev LocalizedQuantumCoeff : Type _ := AddMonoidAlgebra S (b.CorootQuotient J)

/-- Localized quantum monomial `q^β = AddMonoidAlgebra.single β 1` in `S[Q^∨ / Q_J^∨]`. -/
noncomputable def quantumMonomial (β : b.CorootQuotient J) : b.LocalizedQuantumCoeff S J :=
  AddMonoidAlgebra.single β 1

theorem quantumMonomial_def (β : b.CorootQuotient J) :
    b.quantumMonomial S J β = AddMonoidAlgebra.single β 1 := (rfl)

@[simp] theorem quantumMonomial_zero : b.quantumMonomial S J 0 = 1 := (rfl)

@[simp] theorem quantumMonomial_add (β₁ β₂ : b.CorootQuotient J) :
    b.quantumMonomial S J (β₁ + β₂) = b.quantumMonomial S J β₁ * b.quantumMonomial S J β₂ := by
  simp [quantumMonomial_def, AddMonoidAlgebra.single_mul_single]

theorem quantumMonomial_mul_neg (β : b.CorootQuotient J) :
    b.quantumMonomial S J β * b.quantumMonomial S J (-β) = 1 := by
  rw [← quantumMonomial_add, add_neg_cancel, quantumMonomial_zero]

theorem quantumMonomial_coroot_eq_one_of_mem {J : Set b.support} {j : b.support} (hj : j ∈ J) :
    b.quantumMonomial S J (b.corootQuotientMk J (P.corootSpanMem ℤ j.1)) = 1 := by
  rw [b.corootQuotientMk_coroot_eq_zero_of_mem hj, quantumMonomial_zero]

/-- Canonical `S`-algebra inclusion `S[Eff_J] →ₐ[S] S[Q^∨ / Q_J^∨]`. -/
noncomputable def quantumCoeffToLocalizedAlgHom :
    b.EffectiveQuantumCoeff S J →ₐ[S] b.LocalizedQuantumCoeff S J :=
  AddMonoidAlgebra.mapDomainAlgHom S S (b.effectiveCorootMonoid J).subtype

theorem quantumCoeffToLocalizedAlgHom_def :
    b.quantumCoeffToLocalizedAlgHom S J =
      AddMonoidAlgebra.mapDomainAlgHom S S (b.effectiveCorootMonoid J).subtype := (rfl)

@[simp, grind =] theorem quantumCoeffToLocalizedAlgHom_single (β : b.effectiveCorootMonoid J)
    (s : S) :
    b.quantumCoeffToLocalizedAlgHom S J (AddMonoidAlgebra.single β s) =
      AddMonoidAlgebra.single β.1 s := by simp [quantumCoeffToLocalizedAlgHom_def]

theorem quantumCoeffToLocalizedAlgHom_injective : Injective (b.quantumCoeffToLocalizedAlgHom S J) :=
  AddMonoidAlgebra.mapDomain_injective Subtype.val_injective

/-- Properness witness: when `[Nontrivial S]` and `i ∉ J`, `S[Eff_J] →ₐ[S] S[Q^∨ / Q_J^∨]` is not
surjective. -/
theorem not_surjective_quantumCoeffToLocalizedAlgHom_of_notMem [CharZero R] [Nontrivial S]
    {J : Set b.support} {i : b.support} (hi : i ∉ J) :
    ¬ Surjective (b.quantumCoeffToLocalizedAlgHom S J) := by
  intro hsurj
  set β := -b.corootQuotientMk J (P.corootSpanMem ℤ i.1)
  obtain ⟨f, hf⟩ := hsurj (b.quantumMonomial S J β)
  have hnot : β ∉ range (b.effectiveCorootMonoid J).subtype := by
    rintro ⟨⟨_, hm⟩, rfl⟩
    exact b.neg_corootQuotientMk_coroot_notMem_effectiveCorootMonoid hi hm
  have hcoeff := congrArg (fun g : b.LocalizedQuantumCoeff S J ↦ g.coeff β) hf
  rw [quantumCoeffToLocalizedAlgHom_def, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_of_notMem_range f.coeff β hnot,
    quantumMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hcoeff
  exact zero_ne_one hcoeff

end QuantumParameterAlgebras

end CorootQuotientAndEffectiveMonoid

/-! ### 3. Parabolic minimal coset representatives `W^J` and Schubert free modules -/

section ParabolicSchubertModules

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Minimal parabolic left-coset representatives `W^J` of `W / W_J`. -/
abbrev ParabolicCosetRep (J : Set b.support) : Type _ :=
  {v : P.weylGroup // (TauCeti.weylCoxeterSystem P b).IsMinimalCosetRep J v}

instance instFiniteParabolicCosetRep (J : Set b.support) : Finite (b.ParabolicCosetRep J) := by
  have := P.finite_weylGroup_of_base b; infer_instance

/-- Explicit `Fintype` structure on `b.ParabolicCosetRep J` when `[Finite ι]`. -/
@[instance_reducible] noncomputable def fintypeParabolicCosetRep (J : Set b.support) :
    Fintype (b.ParabolicCosetRep J) := Fintype.ofFinite (b.ParabolicCosetRep J)

noncomputable instance instOneParabolicCosetRep (J : Set b.support) :
    One (b.ParabolicCosetRep J) := ⟨⟨1, (TauCeti.weylCoxeterSystem P b).isMinimalCosetRep_one J⟩⟩

@[simp] theorem coe_one_parabolicCosetRep (J : Set b.support) :
    ((1 : b.ParabolicCosetRep J) : P.weylGroup) = 1 := (rfl)

/-- Unique minimal coset representative `w̃ ∈ W^J` in `w W_J`. -/
noncomputable def minParabolicCosetRep (J : Set b.support) (w : P.weylGroup) :
    b.ParabolicCosetRep J :=
  ⟨(TauCeti.weylCoxeterSystem P b).minimalCosetRep J w,
    (TauCeti.weylCoxeterSystem P b).isMinimalCosetRep_minimalCosetRep J w⟩

theorem minParabolicCosetRep_def (J : Set b.support) (w : P.weylGroup) :
    b.minParabolicCosetRep J w =
      ⟨(TauCeti.weylCoxeterSystem P b).minimalCosetRep J w,
        (TauCeti.weylCoxeterSystem P b).isMinimalCosetRep_minimalCosetRep J w⟩ := (rfl)

theorem coe_minParabolicCosetRep (J : Set b.support) (w : P.weylGroup) :
    (b.minParabolicCosetRep J w : P.weylGroup) =
      (TauCeti.weylCoxeterSystem P b).minimalCosetRep J w := (rfl)

@[simp] theorem inv_minParabolicCosetRep_mul_mem (J : Set b.support) (w : P.weylGroup) :
    (b.minParabolicCosetRep J w).1⁻¹ * w ∈ (TauCeti.weylCoxeterSystem P b).parabolic J := by
  rw [coe_minParabolicCosetRep]
  simpa [mul_inv_rev] using
    inv_mem ((TauCeti.weylCoxeterSystem P b).inv_mul_minimalCosetRep_mem J w)

@[simp] theorem inv_mul_minParabolicCosetRep_mem (J : Set b.support) (w : P.weylGroup) :
    w⁻¹ * (b.minParabolicCosetRep J w).1 ∈ (TauCeti.weylCoxeterSystem P b).parabolic J := by
  rw [coe_minParabolicCosetRep]
  exact (TauCeti.weylCoxeterSystem P b).inv_mul_minimalCosetRep_mem J w

theorem minParabolicCosetRep_eq_self {J : Set b.support} {v : P.weylGroup}
    (hv : (TauCeti.weylCoxeterSystem P b).IsMinimalCosetRep J v) :
    b.minParabolicCosetRep J v = ⟨v, hv⟩ :=
  Subtype.ext (hv.minimalCosetRep_eq (TauCeti.weylCoxeterSystem P b))

@[simp] theorem minParabolicCosetRep_coe (J : Set b.support) (v : b.ParabolicCosetRep J) :
    b.minParabolicCosetRep J v.1 = v := b.minParabolicCosetRep_eq_self v.2

@[simp] theorem minParabolicCosetRep_one (J : Set b.support) : b.minParabolicCosetRep J 1 = 1 :=
  b.minParabolicCosetRep_coe J 1

theorem minParabolicCosetRep_eq_iff {J : Set b.support} {w : P.weylGroup}
    {v : b.ParabolicCosetRep J} :
    b.minParabolicCosetRep J w = v ↔ w⁻¹ * v.1 ∈ (TauCeti.weylCoxeterSystem P b).parabolic J := by
  rw [Subtype.ext_iff, coe_minParabolicCosetRep, eq_comm,
    (TauCeti.weylCoxeterSystem P b).eq_minimalCosetRep_iff]
  exact ⟨And.right, fun h ↦ ⟨v.2, h⟩⟩

theorem minParabolicCosetRep_eq_minParabolicCosetRep_iff {J : Set b.support}
    {w₁ w₂ : P.weylGroup} :
    b.minParabolicCosetRep J w₁ = b.minParabolicCosetRep J w₂ ↔
      w₁⁻¹ * w₂ ∈ (TauCeti.weylCoxeterSystem P b).parabolic J := by
  rw [Subtype.ext_iff, coe_minParabolicCosetRep, coe_minParabolicCosetRep,
    (TauCeti.weylCoxeterSystem P b).minimalCosetRep_eq_minimalCosetRep_iff]

theorem corootQuotientMk_minParabolicCosetRep_inv_coweightAct (J : Set b.support)
    (w : P.weylGroup) (lam : P.corootSpan ℤ) :
    b.corootQuotientMk J
        ⟨P.coweightAct (b.minParabolicCosetRep J w).1⁻¹ (P.coweightAct w lam.1),
          P.coweightAct_mem_corootSpan _ (P.coweightAct_mem_corootSpan w lam.2)⟩ =
      b.corootQuotientMk J lam :=
  b.corootQuotientMk_coweightAct_inv_eq (b.inv_mul_minParabolicCosetRep_mem J w) lam

section SchubertFreeModules

variable (S : Type*) [CommRing S] (J : Set b.support)

/-- Underlying free `S`-module `H_T(G/P_J) = ⨁_{v ∈ W^J} S σ_v`. -/
abbrev EquivariantFlagModule : Type _ := b.ParabolicCosetRep J →₀ S

/-- Equivariant Schubert class `σ_v ∈ b.EquivariantFlagModule S J` (`v ∈ W^J`). -/
noncomputable def equivariantSchubertClass (v : b.ParabolicCosetRep J) :
    b.EquivariantFlagModule S J := Finsupp.single v 1

theorem equivariantSchubertClass_def (v : b.ParabolicCosetRep J) :
    b.equivariantSchubertClass S J v = Finsupp.single v 1 := (rfl)

/-- Canonical `S`-basis `{σ_v}_{v ∈ W^J}` of `b.EquivariantFlagModule S J`. -/
noncomputable def equivariantSchubertBasis :
    Module.Basis (b.ParabolicCosetRep J) S (b.EquivariantFlagModule S J) := Finsupp.basisSingleOne

@[simp, grind =] theorem equivariantSchubertBasis_apply (v : b.ParabolicCosetRep J) :
    b.equivariantSchubertBasis S J v = b.equivariantSchubertClass S J v :=
  congrFun Finsupp.coe_basisSingleOne v

/-- Underlying free `S[Eff_J]`-module `⨁_{v ∈ W^J} S[Eff_J] σ_v` of `QH_T(G/P_J)`. -/
abbrev QuantumSchubertModule : Type _ := b.ParabolicCosetRep J →₀ b.EffectiveQuantumCoeff S J

/-- Quantum Schubert class `σ_v ∈ b.QuantumSchubertModule S J` (`v ∈ W^J`). -/
noncomputable def quantumSchubertClass (v : b.ParabolicCosetRep J) :
    b.QuantumSchubertModule S J := Finsupp.single v 1

theorem quantumSchubertClass_def (v : b.ParabolicCosetRep J) :
    b.quantumSchubertClass S J v = Finsupp.single v 1 := (rfl)

/-- Canonical `S[Eff_J]`-basis `{σ_v}_{v ∈ W^J}` of `b.QuantumSchubertModule S J`. -/
noncomputable def quantumSchubertBasis :
    Module.Basis (b.ParabolicCosetRep J) (b.EffectiveQuantumCoeff S J)
      (b.QuantumSchubertModule S J) := Finsupp.basisSingleOne

@[simp, grind =] theorem quantumSchubertBasis_apply (v : b.ParabolicCosetRep J) :
    b.quantumSchubertBasis S J v = b.quantumSchubertClass S J v :=
  congrFun Finsupp.coe_basisSingleOne v

/-- Underlying free `S[Q^∨ / Q_J^∨]`-module of localized quantum cohomology
`QH_T(G/P_J)[Eff_J⁻¹]`. -/
abbrev LocalizedQuantumModule : Type _ := b.ParabolicCosetRep J →₀ b.LocalizedQuantumCoeff S J

/-- Localized Schubert class `σ_v ∈ b.LocalizedQuantumModule S J` (`v ∈ W^J`). -/
noncomputable def localizedSchubertClass (v : b.ParabolicCosetRep J) :
    b.LocalizedQuantumModule S J := Finsupp.single v 1

theorem localizedSchubertClass_def (v : b.ParabolicCosetRep J) :
    b.localizedSchubertClass S J v = Finsupp.single v 1 := (rfl)

/-- Canonical `S[Q^∨ / Q_J^∨]`-basis `{σ_v}_{v ∈ W^J}` of `b.LocalizedQuantumModule S J`. -/
noncomputable def localizedSchubertBasis :
    Module.Basis (b.ParabolicCosetRep J) (b.LocalizedQuantumCoeff S J)
      (b.LocalizedQuantumModule S J) := Finsupp.basisSingleOne

@[simp, grind =] theorem localizedSchubertBasis_apply (v : b.ParabolicCosetRep J) :
    b.localizedSchubertBasis S J v = b.localizedSchubertClass S J v :=
  congrFun Finsupp.coe_basisSingleOne v

/-- Semilinear localization map `b.QuantumSchubertModule S J →ₗ[S] b.LocalizedQuantumModule S J`. -/
noncomputable def quantumToLocalizedLinearMap :
    b.QuantumSchubertModule S J →ₗ[S] b.LocalizedQuantumModule S J :=
  Finsupp.mapRange.linearMap (b.quantumCoeffToLocalizedAlgHom S J).toLinearMap

theorem quantumToLocalizedLinearMap_def :
    b.quantumToLocalizedLinearMap S J =
      Finsupp.mapRange.linearMap (b.quantumCoeffToLocalizedAlgHom S J).toLinearMap := (rfl)

@[simp, grind =] theorem quantumToLocalizedLinearMap_apply (x : b.QuantumSchubertModule S J)
    (v : b.ParabolicCosetRep J) :
    b.quantumToLocalizedLinearMap S J x v = b.quantumCoeffToLocalizedAlgHom S J (x v) := (rfl)

@[simp] theorem quantumToLocalizedLinearMap_quantumSchubertClass (v : b.ParabolicCosetRep J) :
    b.quantumToLocalizedLinearMap S J (b.quantumSchubertClass S J v) =
      b.localizedSchubertClass S J v := by
  simp [quantumToLocalizedLinearMap_def, quantumSchubertClass_def, localizedSchubertClass_def]

@[simp] theorem quantumToLocalizedLinearMap_smul (c : b.EffectiveQuantumCoeff S J)
    (x : b.QuantumSchubertModule S J) :
    b.quantumToLocalizedLinearMap S J (c • x) =
      b.quantumCoeffToLocalizedAlgHom S J c • b.quantumToLocalizedLinearMap S J x := by
  ext v; simp [map_mul]

theorem quantumToLocalizedLinearMap_injective : Injective (b.quantumToLocalizedLinearMap S J) :=
  Finsupp.mapRange_injective _ (map_zero _) (b.quantumCoeffToLocalizedAlgHom_injective S J)

/-- Degree-zero `S`-linear inclusion `H_T(G/P_J) →ₗ[S] QH_T(G/P_J)[Eff_J⁻¹]`. -/
noncomputable def equivariantToLocalizedLinearMap :
    b.EquivariantFlagModule S J →ₗ[S] b.LocalizedQuantumModule S J :=
  Finsupp.mapRange.linearMap (AddMonoidAlgebra.lsingle 0)

theorem equivariantToLocalizedLinearMap_def :
    b.equivariantToLocalizedLinearMap S J =
      Finsupp.mapRange.linearMap (AddMonoidAlgebra.lsingle 0) := (rfl)

@[simp] theorem equivariantToLocalizedLinearMap_equivariantSchubertClass
    (v : b.ParabolicCosetRep J) :
    b.equivariantToLocalizedLinearMap S J (b.equivariantSchubertClass S J v) =
      b.localizedSchubertClass S J v := by
  simp [equivariantToLocalizedLinearMap_def, equivariantSchubertClass_def,
    localizedSchubertClass_def, AddMonoidAlgebra.one_def]

/-- Canonical `S`-linear equivalence packaging a curve-class family
`evPush : b.CorootQuotient J →₀ b.EquivariantFlagModule S J` into `∑_β q^β evPush(β)`. -/
noncomputable def localizedGeneratingSeriesEquiv :
    (b.CorootQuotient J →₀ b.EquivariantFlagModule S J) ≃ₗ[S] b.LocalizedQuantumModule S J :=
  (Finsupp.curryLinearEquiv S).symm ≪≫ₗ
    Finsupp.domLCongr (Equiv.prodComm (b.CorootQuotient J) (b.ParabolicCosetRep J)) ≪≫ₗ
    Finsupp.curryLinearEquiv S ≪≫ₗ
    Finsupp.mapRange.linearEquiv (AddMonoidAlgebra.coeffLinearEquiv S).symm

theorem localizedGeneratingSeriesEquiv_def :
    b.localizedGeneratingSeriesEquiv S J =
      ((Finsupp.curryLinearEquiv S).symm ≪≫ₗ
        Finsupp.domLCongr (Equiv.prodComm (b.CorootQuotient J) (b.ParabolicCosetRep J)) ≪≫ₗ
        Finsupp.curryLinearEquiv S ≪≫ₗ
        Finsupp.mapRange.linearEquiv (AddMonoidAlgebra.coeffLinearEquiv S).symm) := (rfl)

@[simp, grind =] theorem coeff_localizedGeneratingSeriesEquiv_apply
    (evPush : b.CorootQuotient J →₀ b.EquivariantFlagModule S J)
    (v : b.ParabolicCosetRep J) (β : b.CorootQuotient J) :
    ((b.localizedGeneratingSeriesEquiv S J evPush) v).coeff β = evPush β v := (rfl)

@[simp] theorem localizedGeneratingSeriesEquiv_single (β : b.CorootQuotient J)
    (x : b.EquivariantFlagModule S J) :
    b.localizedGeneratingSeriesEquiv S J (Finsupp.single β x) =
      b.quantumMonomial S J β • b.equivariantToLocalizedLinearMap S J x := by
  classical
  ext v γ; rw [coeff_localizedGeneratingSeriesEquiv_apply]
  change (Finsupp.single β x) γ v =
    (b.quantumMonomial S J β * (b.equivariantToLocalizedLinearMap S J x v)).coeff γ
  rw [equivariantToLocalizedLinearMap_def, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply, AddMonoidAlgebra.lsingle_apply, quantumMonomial_def,
    AddMonoidAlgebra.single_mul_single, one_mul, add_zero, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> rfl

theorem localizedGeneratingSeriesEquiv_eq_sum
    (evPush : b.CorootQuotient J →₀ b.EquivariantFlagModule S J) :
    b.localizedGeneratingSeriesEquiv S J evPush =
      evPush.sum (fun β x ↦ b.quantumMonomial S J β • b.equivariantToLocalizedLinearMap S J x) := by
  conv_lhs => rw [← Finsupp.sum_single evPush]
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun β _ ↦ b.localizedGeneratingSeriesEquiv_single S J β _

end SchubertFreeModules

end ParabolicSchubertModules

end Base
end RootPairing

/-! ### 4. Constructive Rank-One Equivariant Quantum Cohomology `QH_T(ℙ¹)` and `QH_T(ℙ¹)[q⁻¹]` -/

namespace AlgebraicGeometry

/-- Constructive rank-one equivariant small quantum cohomology algebra `EquivariantQuantumP1 A α q`
on `A × A` (`c₀ • σ_1 + c₁ • σ_s`) with unit `(1, 0)` and multiplication
`(a₀, a₁) * (b₀, b₁) = (a₀ * b₀ + q * a₁ * b₁, a₀ * b₁ + a₁ * b₀ + α * a₁ * b₁)`. -/
@[ext]
structure EquivariantQuantumP1 (A : Type*) (α q : A) where
  /-- Identity Schubert (`σ_1`) coordinate. -/
  c₀ : A
  /-- Simple-reflection Schubert (`σ_s`) coordinate. -/
  c₁ : A

namespace EquivariantQuantumP1

open PaperLib.AlgebraicGeometry

section SMul

variable {R A : Type*} [SMul R A] {α q : A}

instance instSMul : SMul R (EquivariantQuantumP1 A α q) := ⟨fun r u ↦ ⟨r • u.c₀, r • u.c₁⟩⟩

@[simp, grind =] theorem smul_c₀ (r : R) (u : EquivariantQuantumP1 A α q) :
    (r • u).c₀ = r • u.c₀ := (rfl)

@[simp, grind =] theorem smul_c₁ (r : R) (u : EquivariantQuantumP1 A α q) :
    (r • u).c₁ = r • u.c₁ := (rfl)

end SMul

section RingAndAlgebra

variable {R A : Type*} [CommRing A] {α q : A}

instance instZero : Zero (EquivariantQuantumP1 A α q) := ⟨⟨0, 0⟩⟩

instance instOne : One (EquivariantQuantumP1 A α q) := ⟨⟨1, 0⟩⟩

instance instAdd : Add (EquivariantQuantumP1 A α q) := ⟨fun u v ↦ ⟨u.c₀ + v.c₀, u.c₁ + v.c₁⟩⟩

instance instNeg : Neg (EquivariantQuantumP1 A α q) := ⟨fun u ↦ ⟨-u.c₀, -u.c₁⟩⟩

instance instSub : Sub (EquivariantQuantumP1 A α q) := ⟨fun u v ↦ ⟨u.c₀ - v.c₀, u.c₁ - v.c₁⟩⟩

instance instMul : Mul (EquivariantQuantumP1 A α q) :=
  ⟨fun u v ↦ ⟨u.c₀ * v.c₀ + q * u.c₁ * v.c₁, u.c₀ * v.c₁ + u.c₁ * v.c₀ + α * u.c₁ * v.c₁⟩⟩

instance instNatCast : NatCast (EquivariantQuantumP1 A α q) := ⟨fun n ↦ ⟨n, 0⟩⟩

instance instIntCast : IntCast (EquivariantQuantumP1 A α q) := ⟨fun n ↦ ⟨n, 0⟩⟩

@[simp, grind =] theorem zero_c₀ : (0 : EquivariantQuantumP1 A α q).c₀ = 0 := (rfl)

@[simp, grind =] theorem zero_c₁ : (0 : EquivariantQuantumP1 A α q).c₁ = 0 := (rfl)

@[simp, grind =] theorem one_c₀ : (1 : EquivariantQuantumP1 A α q).c₀ = 1 := (rfl)

@[simp, grind =] theorem one_c₁ : (1 : EquivariantQuantumP1 A α q).c₁ = 0 := (rfl)

@[simp, grind =] theorem add_c₀ (u v : EquivariantQuantumP1 A α q) :
    (u + v).c₀ = u.c₀ + v.c₀ := (rfl)

@[simp, grind =] theorem add_c₁ (u v : EquivariantQuantumP1 A α q) :
    (u + v).c₁ = u.c₁ + v.c₁ := (rfl)

@[simp, grind =] theorem neg_c₀ (u : EquivariantQuantumP1 A α q) : (-u).c₀ = -u.c₀ := (rfl)

@[simp, grind =] theorem neg_c₁ (u : EquivariantQuantumP1 A α q) : (-u).c₁ = -u.c₁ := (rfl)

@[simp, grind =] theorem sub_c₀ (u v : EquivariantQuantumP1 A α q) :
    (u - v).c₀ = u.c₀ - v.c₀ := (rfl)

@[simp, grind =] theorem sub_c₁ (u v : EquivariantQuantumP1 A α q) :
    (u - v).c₁ = u.c₁ - v.c₁ := (rfl)

@[simp, grind =] theorem mul_c₀ (u v : EquivariantQuantumP1 A α q) :
    (u * v).c₀ = u.c₀ * v.c₀ + q * u.c₁ * v.c₁ := (rfl)

@[simp, grind =] theorem mul_c₁ (u v : EquivariantQuantumP1 A α q) :
    (u * v).c₁ = u.c₀ * v.c₁ + u.c₁ * v.c₀ + α * u.c₁ * v.c₁ := (rfl)

@[simp, grind =] theorem natCast_c₀ (n : ℕ) : (n : EquivariantQuantumP1 A α q).c₀ = n := (rfl)

@[simp, grind =] theorem natCast_c₁ (n : ℕ) : (n : EquivariantQuantumP1 A α q).c₁ = 0 := (rfl)

@[simp, grind =] theorem intCast_c₀ (n : ℤ) : (n : EquivariantQuantumP1 A α q).c₀ = n := (rfl)

@[simp, grind =] theorem intCast_c₁ (n : ℤ) : (n : EquivariantQuantumP1 A α q).c₁ = 0 := (rfl)

instance instCommRing : CommRing (EquivariantQuantumP1 A α q) where
  add_assoc u v w := by ext <;> simp [add_assoc]
  zero_add u := by ext <;> simp
  add_zero u := by ext <;> simp
  nsmul n u := n • u
  nsmul_zero u := by ext <;> simp
  nsmul_succ n u := by ext <;> simp <;> ring
  zsmul n u := n • u
  zsmul_zero' u := by ext <;> simp
  zsmul_succ' n u := by ext <;> simp [Nat.succ_eq_add_one] <;> ring
  zsmul_neg' n u := by ext <;> simp [Int.negSucc_eq] <;> ring
  neg_add_cancel u := by ext <;> simp
  add_comm u v := by ext <;> simp [add_comm]
  sub_eq_add_neg u v := by ext <;> simp [sub_eq_add_neg]
  natCast n := n
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast n := n
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp
  left_distrib u v w := by ext <;> simp <;> ring
  right_distrib u v w := by ext <;> simp <;> ring
  zero_mul u := by ext <;> simp
  mul_zero u := by ext <;> simp
  mul_assoc u v w := by ext <;> simp <;> ring
  one_mul u := by ext <;> simp
  mul_one u := by ext <;> simp
  mul_comm u v := by ext <;> simp <;> ring

instance instAlgebra [CommSemiring R] [Algebra R A] : Algebra R (EquivariantQuantumP1 A α q) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R A r, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun r s ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun r s ↦ by ext <;> simp }
  commutes' r u := by ext <;> simp [mul_comm]
  smul_def' r u := by ext <;> simp [Algebra.smul_def]

instance instIsScalarTower [SMul R A] [IsScalarTower R A A] :
    IsScalarTower R A (EquivariantQuantumP1 A α q) where
  smul_assoc r a u := by ext <;> simp [smul_mul_assoc]

@[grind =] theorem algebraMap_apply [CommSemiring R] [Algebra R A] (r : R) :
    algebraMap R (EquivariantQuantumP1 A α q) r = ⟨algebraMap R A r, 0⟩ := (rfl)

@[simp, grind =] theorem algebraMap_c₀ [CommSemiring R] [Algebra R A] (r : R) :
    (algebraMap R (EquivariantQuantumP1 A α q) r).c₀ = algebraMap R A r := (rfl)

@[simp, grind =] theorem algebraMap_c₁ [CommSemiring R] [Algebra R A] (r : R) :
    (algebraMap R (EquivariantQuantumP1 A α q) r).c₁ = 0 := (rfl)

variable (A α q) in
/-- Simple-reflection Schubert generator `σ_s = ⟨0, 1⟩` in `EquivariantQuantumP1 A α q`. -/
def sigmaS : EquivariantQuantumP1 A α q := ⟨0, 1⟩

theorem sigmaS_def : sigmaS A α q = ⟨0, 1⟩ := (rfl)

@[simp, grind =] theorem sigmaS_c₀ : (sigmaS A α q).c₀ = 0 := (rfl)

@[simp, grind =] theorem sigmaS_c₁ : (sigmaS A α q).c₁ = 1 := (rfl)

/-- Fundamental equivariant quantum relation `σ_s * σ_s = α • σ_s + q • 1`. -/
theorem sigmaS_mul_sigmaS :
    sigmaS A α q * sigmaS A α q = α • sigmaS A α q + q • (1 : EquivariantQuantumP1 A α q) := by
  ext <;> simp

@[simp] theorem sigmaS_sq :
    (sigmaS A α q) ^ 2 = α • sigmaS A α q + q • (1 : EquivariantQuantumP1 A α q) := by
  rw [sq, sigmaS_mul_sigmaS]

theorem sigmaS_mul_sub_smul_one :
    sigmaS A α q * (sigmaS A α q - α • 1) = q • (1 : EquivariantQuantumP1 A α q) := by
  ext <;> simp

theorem sigmaS_ne_zero [Nontrivial A] : sigmaS A α q ≠ 0 := fun h ↦
  one_ne_zero (by simpa using congrArg EquivariantQuantumP1.c₁ h : (1 : A) = 0)

instance instNontrivial [Nontrivial A] : Nontrivial (EquivariantQuantumP1 A α q) :=
  ⟨⟨sigmaS A α q, 0, sigmaS_ne_zero⟩⟩

theorem eq_smul_one_add_smul_sigmaS (u : EquivariantQuantumP1 A α q) :
    u = u.c₀ • 1 + u.c₁ • sigmaS A α q := by ext <;> simp

variable (A α q) in
/-- Coordinate `A`-linear equivalence `EquivariantQuantumP1 A α q ≃ₗ[A] (Fin 2 → A)`. -/
def coordEquivFun : EquivariantQuantumP1 A α q ≃ₗ[A] (Fin 2 → A) where
  toFun u := ![u.c₀, u.c₁]
  invFun f := ⟨f 0, f 1⟩
  left_inv u := by ext <;> simp
  right_inv f := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' a u := by ext i; fin_cases i <;> simp

variable (A α q) in
/-- Free rank-two Schubert `A`-basis `{1, sigmaS}` of `EquivariantQuantumP1 A α q`. -/
noncomputable def schubertBasis : Module.Basis (Fin 2) A (EquivariantQuantumP1 A α q) :=
  Module.Basis.ofRepr ((coordEquivFun A α q) ≪≫ₗ (Finsupp.linearEquivFunOnFinite A A (Fin 2)).symm)

@[simp] theorem schubertBasis_zero : schubertBasis A α q 0 = 1 := by
  ext <;> simp [schubertBasis, coordEquivFun]

@[simp] theorem schubertBasis_one : schubertBasis A α q 1 = sigmaS A α q := by
  ext <;> simp [schubertBasis, coordEquivFun]

instance instModuleFree : Module.Free A (EquivariantQuantumP1 A α q) :=
  Module.Free.of_basis (schubertBasis A α q)

variable (A q) in
/-- Non-equivariant specialization `α = 0` identifies `EquivariantQuantumP1 A 0 q` with
`SmallQuantumP1 A q` as an `A`-algebra. -/
def equivSmallQuantumP1 : EquivariantQuantumP1 A 0 q ≃ₐ[A] SmallQuantumP1 A q where
  toFun u := ⟨u.c₀, u.c₁⟩
  invFun v := ⟨v.u₀, v.u₁⟩
  left_inv u := by ext <;> rfl
  right_inv v := by ext <;> rfl
  map_mul' u v := by ext <;> simp
  map_add' u v := by ext <;> rfl
  commutes' _ := by ext <;> rfl

@[simp, grind =] theorem equivSmallQuantumP1_sigmaS :
    equivSmallQuantumP1 A q (sigmaS A 0 q) = SmallQuantumP1.gen A q := (rfl)

@[simp, grind =] theorem equivSmallQuantumP1_symm_gen :
    (equivSmallQuantumP1 A q).symm (SmallQuantumP1.gen A q) = sigmaS A 0 q := (rfl)

variable (A α q) in
private noncomputable def fromQuotientHom :
    (Polynomial A ⧸
        Ideal.span {Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X - Polynomial.C q}) →ₐ[A]
      EquivariantQuantumP1 A α q :=
  Ideal.Quotient.liftₐ
    (Ideal.span {Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X - Polynomial.C q})
    (Polynomial.aeval (sigmaS A α q)) fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp; rcases hp with ⟨g, rfl⟩
      have hrel : Polynomial.aeval (sigmaS A α q)
          (Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X - Polynomial.C q) = 0 := by
        ext <;> simp [map_sub, map_mul, map_pow, Polynomial.aeval_C]
      rw [map_mul, hrel, zero_mul]

variable (A α q) in
private noncomputable def toQuotientHom :
    EquivariantQuantumP1 A α q →ₐ[A]
      (Polynomial A ⧸
        Ideal.span {Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X - Polynomial.C q}) where
  toFun u := Ideal.Quotient.mk
    (Ideal.span {Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X - Polynomial.C q})
    (Polynomial.C u.c₀ + Polynomial.C u.c₁ * Polynomial.X)
  map_one' := by simp
  map_mul' u v := by
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-(Polynomial.C u.c₁ * Polynomial.C v.c₁), ?_⟩
    simp only [mul_c₀, mul_c₁, Polynomial.C_add, Polynomial.C_mul]; ring
  map_zero' := by simp
  map_add' u v := by
    rw [← map_add]; congr 1; simp only [add_c₀, add_c₁, Polynomial.C_add]; ring
  commutes' _ := by simp only [algebraMap_apply, map_zero, zero_mul, add_zero]; rfl

@[simp] private lemma fromQuotientHom_mk (p : Polynomial A) :
    fromQuotientHom A α q
        (Ideal.Quotient.mk
          (Ideal.span {Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X - Polynomial.C q}) p) =
      Polynomial.aeval (sigmaS A α q) p := (rfl)

@[simp] private lemma toQuotientHom_apply (u : EquivariantQuantumP1 A α q) :
    toQuotientHom A α q u =
      Ideal.Quotient.mk
        (Ideal.span {Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X - Polynomial.C q})
        (Polynomial.C u.c₀ + Polynomial.C u.c₁ * Polynomial.X) := (rfl)

variable (A α q) in
/-- Explicit polynomial quotient `A`-algebra isomorphism
`A[X] / (X^2 - α X - q) ≃ₐ[A] EquivariantQuantumP1 A α q` sending `X̄ ↦ sigmaS A α q`. -/
noncomputable def quotientAlgEquiv :
    (Polynomial A ⧸
        Ideal.span {Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X - Polynomial.C q}) ≃ₐ[A]
      EquivariantQuantumP1 A α q :=
  AlgEquiv.ofAlgHom (fromQuotientHom A α q) (toQuotientHom A α q)
    (AlgHom.ext fun u ↦ by ext <;> simp)
    (AlgHom.ext fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hp : ((toQuotientHom A α q).comp (fromQuotientHom A α q)).comp
          (Ideal.Quotient.mkₐ A
            (Ideal.span {Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X - Polynomial.C q})) =
          Ideal.Quotient.mkₐ A
            (Ideal.span {Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X - Polynomial.C q}) := by
        apply Polynomial.algHom_ext; simp
      exact DFunLike.congr_fun hp p)

@[simp, grind =] theorem quotientAlgEquiv_mk (p : Polynomial A) :
    quotientAlgEquiv A α q
        (Ideal.Quotient.mk
          (Ideal.span {Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X - Polynomial.C q}) p) =
      Polynomial.aeval (sigmaS A α q) p := (rfl)

@[simp, grind =] theorem quotientAlgEquiv_symm_apply (u : EquivariantQuantumP1 A α q) :
    (quotientAlgEquiv A α q).symm u =
      Ideal.Quotient.mk
        (Ideal.span {Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X - Polynomial.C q})
        (Polynomial.C u.c₀ + Polynomial.C u.c₁ * Polynomial.X) := (rfl)

end RingAndAlgebra

/-! ### 5. Localization `QH_T(ℙ¹) ↪ QH_T(ℙ¹)[q⁻¹]` and mod-`(q)` separating witness -/

section LocalizationAndWitness

variable (S : Type*) [CommRing S] (α : S)

/-- Canonical injective `S`-algebra inclusion `S[q] = Polynomial S →ₐ[S] AddMonoidAlgebra S ℤ`. -/
noncomputable def polyToLaurentAlgHom : Polynomial S →ₐ[S] AddMonoidAlgebra S ℤ :=
  AddMonoidAlgebra.mapDomainAlgHom S S Int.ofNatHom

theorem polyToLaurentAlgHom_injective : Injective (polyToLaurentAlgHom S) :=
  AddMonoidAlgebra.mapDomain_injective Int.ofNat_injective

@[simp] theorem polyToLaurentAlgHom_C (s : S) :
    polyToLaurentAlgHom S (Polynomial.C s) = AddMonoidAlgebra.single 0 s := by
  change AddMonoidAlgebra.mapDomain Int.ofNatHom (AddMonoidAlgebra.single 0 s) = _
  simp

@[simp] theorem polyToLaurentAlgHom_X :
    polyToLaurentAlgHom S Polynomial.X = AddMonoidAlgebra.single 1 1 := by
  change AddMonoidAlgebra.mapDomain Int.ofNatHom (AddMonoidAlgebra.single 1 1) = _
  simp

/-- Injective localization `S`-algebra homomorphism `QH_T(ℙ¹) →ₐ[S] QH_T(ℙ¹)[q⁻¹]`. -/
noncomputable def toLocalizedAlgHom :
    EquivariantQuantumP1 (Polynomial S) (Polynomial.C α) Polynomial.X →ₐ[S]
      EquivariantQuantumP1 (AddMonoidAlgebra S ℤ) (AddMonoidAlgebra.single 0 α)
        (AddMonoidAlgebra.single 1 1) where
  toFun u := ⟨polyToLaurentAlgHom S u.c₀, polyToLaurentAlgHom S u.c₁⟩
  map_one' := by refine EquivariantQuantumP1.ext ?_ ?_ <;> simp
  map_mul' u v := by refine EquivariantQuantumP1.ext ?_ ?_ <;> simp [map_add, map_mul]
  map_zero' := by refine EquivariantQuantumP1.ext ?_ ?_ <;> simp
  map_add' u v := by refine EquivariantQuantumP1.ext ?_ ?_ <;> simp [map_add]
  commutes' s := by refine EquivariantQuantumP1.ext (by simp [Polynomial.algebraMap_eq]) (by simp)

@[simp, grind =] theorem toLocalizedAlgHom_sigmaS :
    toLocalizedAlgHom S α (sigmaS (Polynomial S) (Polynomial.C α) Polynomial.X) =
      sigmaS (AddMonoidAlgebra S ℤ) (AddMonoidAlgebra.single 0 α)
        (AddMonoidAlgebra.single 1 1) := by
  refine EquivariantQuantumP1.ext ?_ ?_ <;> simp [toLocalizedAlgHom]

theorem toLocalizedAlgHom_injective : Injective (toLocalizedAlgHom S α) := fun _ _ h ↦
  EquivariantQuantumP1.ext
    (polyToLaurentAlgHom_injective S (congrArg c₀ h))
    (polyToLaurentAlgHom_injective S (congrArg c₁ h))

theorem isUnit_quantumParam_localized :
    IsUnit (algebraMap (AddMonoidAlgebra S ℤ)
      (EquivariantQuantumP1 (AddMonoidAlgebra S ℤ) (AddMonoidAlgebra.single 0 α)
        (AddMonoidAlgebra.single 1 1)) (AddMonoidAlgebra.single 1 1)) := by
  refine isUnit_iff_exists_inv.mpr
    ⟨algebraMap (AddMonoidAlgebra S ℤ) _ (AddMonoidAlgebra.single (-1) 1), ?_⟩
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul, add_neg_cancel]; rfl

/-- Ideal `(q)` in `QH_T(ℙ¹) = EquivariantQuantumP1 S[q] α q` generated by `q = Polynomial.X`. -/
noncomputable def quantumParamIdeal :
    Ideal (EquivariantQuantumP1 (Polynomial S) (Polynomial.C α) Polynomial.X) :=
  let qElem : EquivariantQuantumP1 (Polynomial S) (Polynomial.C α) Polynomial.X :=
    algebraMap (Polynomial S) _ Polynomial.X
  Ideal.span {qElem}

/-- Reducing `QH_T(ℙ¹)` modulo `(q)` recovers `EquivariantQuantumP1 S α 0`. -/
noncomputable def modQuantumIdealAlgEquiv :
    (EquivariantQuantumP1 (Polynomial S) (Polynomial.C α) Polynomial.X ⧸
        quantumParamIdeal S α) ≃ₐ[S]
      EquivariantQuantumP1 S α 0 := by
  let evZero : EquivariantQuantumP1 (Polynomial S) (Polynomial.C α) Polynomial.X →ₐ[S]
      EquivariantQuantumP1 S α 0 :=
    { toFun := fun u ↦ ⟨Polynomial.constantCoeff u.c₀, Polynomial.constantCoeff u.c₁⟩
      map_one' := by ext <;> simp
      map_mul' := fun u v ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun u v ↦ by ext <;> simp
      commutes' := fun s ↦ by
        ext
        · change Polynomial.constantCoeff (Polynomial.C s) = s; simp
        · simp }
  let liftHom := Ideal.Quotient.liftₐ (quantumParamIdeal S α) evZero fun u hu ↦ by
    rw [quantumParamIdeal, Ideal.mem_span_singleton] at hu; rcases hu with ⟨g, rfl⟩
    have hX : evZero (algebraMap (Polynomial S) _ Polynomial.X) = 0 := by ext <;> simp [evZero]
    rw [map_mul, hX, zero_mul]
  let invHom : EquivariantQuantumP1 S α 0 →ₐ[S]
      (EquivariantQuantumP1 (Polynomial S) (Polynomial.C α) Polynomial.X ⧸ quantumParamIdeal S α) :=
    { toFun := fun v ↦ Ideal.Quotient.mk _ ⟨Polynomial.C v.c₀, Polynomial.C v.c₁⟩
      map_one' := by
        rw [← map_one (Ideal.Quotient.mk (quantumParamIdeal S α))]
        congr 1; refine EquivariantQuantumP1.ext ?_ ?_ <;> simp
      map_mul' := fun u v ↦ by
        rw [← map_mul, Ideal.Quotient.eq, quantumParamIdeal, Ideal.mem_span_singleton]
        refine ⟨⟨-(Polynomial.C u.c₁ * Polynomial.C v.c₁), 0⟩, ?_⟩
        refine EquivariantQuantumP1.ext ?_ ?_ <;>
          simp only [sub_c₀, sub_c₁, mul_c₀, mul_c₁, algebraMap_c₀, algebraMap_c₁,
            Algebra.algebraMap_self, RingHom.id_apply, Polynomial.C_add, Polynomial.C_mul,
            map_zero] <;> ring
      map_zero' := by
        rw [← map_zero (Ideal.Quotient.mk (quantumParamIdeal S α))]
        congr 1; refine EquivariantQuantumP1.ext ?_ ?_ <;> simp
      map_add' := fun u v ↦ by
        rw [← map_add]; congr 1; refine EquivariantQuantumP1.ext ?_ ?_ <;> simp [Polynomial.C_add]
      commutes' := fun s ↦ by
        change Ideal.Quotient.mk _ _ =
          Ideal.Quotient.mk _
            (algebraMap S (EquivariantQuantumP1 (Polynomial S) (Polynomial.C α) Polynomial.X) s)
        congr 1; refine EquivariantQuantumP1.ext ?_ ?_ <;> simp [Polynomial.algebraMap_eq] }
  refine AlgEquiv.ofAlgHom liftHom invHom
    (AlgHom.ext fun v ↦ by ext <;> simp [liftHom, invHom, evZero])
    (AlgHom.ext fun x ↦ ?_)
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk _ ⟨Polynomial.C (Polynomial.constantCoeff u.c₀),
    Polynomial.C (Polynomial.constantCoeff u.c₁)⟩ = Ideal.Quotient.mk _ u
  rw [Ideal.Quotient.eq, quantumParamIdeal, Ideal.mem_span_singleton]
  refine ⟨⟨-u.c₀.divX, -u.c₁.divX⟩, EquivariantQuantumP1.ext ?_ ?_⟩ <;>
    simp only [sub_c₀, sub_c₁, mul_c₀, mul_c₁, algebraMap_c₀, algebraMap_c₁,
      Algebra.algebraMap_self, RingHom.id_apply, Polynomial.constantCoeff_apply]
  · linear_combination Polynomial.X_mul_divX_add u.c₀
  · linear_combination Polynomial.X_mul_divX_add u.c₁

@[simp] theorem modQuantumIdealAlgEquiv_mk_sigmaS :
    modQuantumIdealAlgEquiv S α
        (Ideal.Quotient.mk (quantumParamIdeal S α)
          (sigmaS (Polynomial S) (Polynomial.C α) Polynomial.X)) = sigmaS S α 0 := by
  ext <;> simp [modQuantumIdealAlgEquiv]

theorem sigmaS_zero_pow_succ (n : ℕ) : (sigmaS S α 0) ^ (n + 1) = (α ^ n) • sigmaS S α 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Algebra.smul_mul_assoc, sigmaS_mul_sigmaS, zero_smul, add_zero, smul_smul,
      pow_succ]

/-- `sigmaS S α 0` is nilpotent in `EquivariantQuantumP1 S α 0` iff `α` is nilpotent in `S`. -/
theorem isNilpotent_sigmaS_zero_iff : IsNilpotent (sigmaS S α 0) ↔ IsNilpotent α := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | n
    · have h10 : (1 : S) = 0 := by simpa using congrArg c₀ hk
      exact ⟨1, by rw [pow_one, ← mul_one α, h10, mul_zero]⟩
    · rw [sigmaS_zero_pow_succ] at hk
      exact ⟨n, by simpa using congrArg c₁ hk⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by rw [sigmaS_zero_pow_succ, hn, zero_smul]⟩

end LocalizationAndWitness

/-- Separating witness: over any reduced ring `S`, `sigmaS S α 0` is not nilpotent when `α ≠ 0`. -/
theorem not_isNilpotent_sigmaS_zero_of_ne_zero {S : Type*} [CommRing S] [IsReduced S] {α : S}
    (hα : α ≠ 0) : ¬ IsNilpotent (sigmaS S α 0) := by
  rw [isNilpotent_sigmaS_zero_iff]; exact fun hnil ↦ hα (hnil.eq_zero)

/-- Over a reduced ring `S`, `sigmaS` mod `(q)` is not nilpotent whenever `α ≠ 0`. -/
theorem not_isNilpotent_mk_sigmaS_mod_q_of_ne_zero {S : Type*} [CommRing S] [IsReduced S]
    {α : S} (hα : α ≠ 0) :
    ¬ IsNilpotent (Ideal.Quotient.mk (quantumParamIdeal S α)
        (sigmaS (Polynomial S) (Polynomial.C α) Polynomial.X)) := by
  rintro ⟨n, hn⟩
  have himg := congrArg (modQuantumIdealAlgEquiv S α) hn
  rw [map_pow, map_zero, modQuantumIdealAlgEquiv_mk_sigmaS] at himg
  exact not_isNilpotent_sigmaS_zero_of_ne_zero hα ⟨n, himg⟩

end EquivariantQuantumP1
end AlgebraicGeometry

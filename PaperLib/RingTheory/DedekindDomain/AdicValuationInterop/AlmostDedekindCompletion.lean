/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.DedekindDomain.AlmostDedekind
public import PaperLib.RingTheory.DedekindDomain.FiniteCharacter
public import PaperLib.RingTheory.Valuation.AlgebraicExtension
public import PaperLib.RingTheory.Valuation.Composite
public import PaperLib.RingTheory.Valuation.ConvexSpectrum
public import PaperLib.RingTheory.Valuation.FundamentalInequality
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete

import PaperLib.RingTheory.AdicCompletion.Semilocal
import PaperLib.RingTheory.Valuation.AdicCompletionInterop.DerivedCofinalCompletion
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands

/-!
# Composite Valuations, Prolongation Inequalities, and Almost Dedekind Local Completions

This module bridges valuation-theoretic refinements and prolongations with almost Dedekind domains
and their maximal-ideal adic completions, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Composite valuations and convex subgroups**: connects residue-field pullbacks
   `A.comapResidue B` and lexicographic composite valuations `Valuation.lexComposite v s hs w` with
   kernel convex subgroups `TauCeti.ConvexSubgroup (C.ValueGroup)ˣ`, overring order isomorphisms,
   refinement intervals, and prime spectra of valuation subrings.
2. **Additive prolongations and the fundamental inequality**: bridges additive valuations
   `w : AddValuation L (WithTop Γ)` prolonging `v₀ : AddValuation K (WithTop Γ)` (including
   `AdjoinRoot F` quotients and simple intermediate extensions `K⟮α⟯`) with the multiplicative
   ramification index `e(B / A)` and residue degree `f(B / A)`, proving
   `e(B / A) * f(B / A) ≤ [L : K]` and `∑ w, e(𝒪_w / 𝒪_{v₀}) * f(𝒪_w / 𝒪_{v₀}) ≤ [L : K]`.
3. **Almost Dedekind domains, local completions, and Dedekind characterization**: proves that every
   almost Dedekind domain `D` is integrally closed, that for every nonzero maximal ideal `M` of an
   almost Dedekind domain `D` (without Noetherianity or finite generation of `M` in `D`) the adic
   completion `AdicCompletion M D` is a complete discrete valuation ring and derived complete, and
   establishes the equivalence of `IsDedekindDomain D`, `IsNoetherianRing D`, and
   `HasFiniteMaxCharacter D` for almost Dedekind domains.

## Main definitions

* `PaperLib.AdicValuationInterop.compositeOverringOrderIsoConvexSubgroup`: order isomorphism
  between valuation overrings of `A` and convex subgroups of `(A.ValueGroup)ˣ`.
* `PaperLib.AdicValuationInterop.compositeRefinementOrderIsoConvexSubgroup`: order isomorphism
  between intermediate valuation subrings `C ≤ D ≤ A` and convex subgroups of `(C.ValueGroup)ˣ`
  contained in `C.convexSubgroupOfLE A hCA`.
* `PaperLib.AdicValuationInterop.lexInnerConvexSubgroup`,
  `PaperLib.AdicValuationInterop.lexInnerConvexSubgroupOrderMulEquiv`: inner kernel convex subgroup
  of `v.lexComposite s hs w` and its order-multiplicative equivalence with
  `(w.valuationSubring.ValueGroup)ˣ`.
* `PaperLib.AdicValuationInterop.almostDedekindLocalCompletionResidueFieldEquiv`: canonical
  residue-field ring isomorphism `ResidueField (AdicCompletion M D) ≃+* ResidueField D_M`.

## Main results

* `PaperLib.AdicValuationInterop.compositeValuation_convexSubgroup_corresp`,
  `PaperLib.AdicValuationInterop.overringOrderIsoConvexSubgroup_comapResidue`,
  `PaperLib.AdicValuationInterop.primeSpectrum_comapResidue_corresp`,
  `PaperLib.AdicValuationInterop.lexComposite_convexSubgroup_corresp`: composite valuation and
  lexicographic convex-subgroup correspondences.
* `PaperLib.AdicValuationInterop.algebraicExtension_ramificationResidue_le`,
  `PaperLib.AdicValuationInterop.algebraicExtension_sum_ramificationResidue_le`,
  `PaperLib.AdicValuationInterop.adjoinRoot_sum_ramificationResidue_le`,
  `PaperLib.AdicValuationInterop.simpleIntermediateField_ramificationResidue_le`:
  single-prolongation and sum fundamental inequalities for additive valuations.
* `PaperLib.AdicValuationInterop.almostDedekind_isIntegrallyClosed`,
  `PaperLib.AdicValuationInterop.almostDedekind_localCompletion_isLocalDomain`,
  `PaperLib.AdicValuationInterop.almostDedekind_localCompletion_isDVR`,
  `PaperLib.AdicValuationInterop.almostDedekind_localCompletion_isAdicComplete_and_derivedComplete`,
  `PaperLib.AdicValuationInterop.almostDedekind_localCompletion_algebraMap_injective`,
  `PaperLib.AdicValuationInterop.dedekindDomain_adicCompletion_isDVR`: integral closure and local
  DVR completion properties of almost Dedekind domains.
* `PaperLib.AdicValuationInterop.almostDedekind_dedekind_iff_noetherian_bridge`,
  `PaperLib.AdicValuationInterop.almostDedekind_dedekind_iff_finiteMaxCharacter_bridge`,
  `PaperLib.AdicValuationInterop.almostDedekind_noetherian_iff_finiteMaxCharacter`,
  `PaperLib.AdicValuationInterop.almostDedekind_dedekind_tfae`: characterizations of Dedekind
  domains among almost Dedekind domains.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Ch. 5, 9, 10, MR242802.
* [N. Bourbaki, *Commutative algebra. Chapters 1--7*][bourbaki1989b] (1989), 2nd printing,
  Springer-Verlag, Berlin, Ch. VI, §§4, 8, ISBN 3-540-19371-5.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  §§8, 10--11, doi:10.1017/CBO9781139171762, ISBN 9781139171762.
* [J.-P. Serre, *Corps locaux*][serre1968] (1968), 2nd ed., Publications de l'Université de
  Nancago VIII, Hermann, Paris, Ch. I--II, MR354618.

## Tags

composite valuation, convex subgroup, fundamental inequality, almost Dedekind domain,
adic completion, discrete valuation ring
-/

public section

namespace PaperLib.AdicValuationInterop

open Function Ideal IsLocalRing Polynomial ValuationSubring

universe u v w

/-! ### 1. Composite Valuations, Convex Subgroups, Overrings, and Lexicographic Products -/

section CompositeConvexSpectrum

variable {K : Type u} [Field K]

/-- Order isomorphism between valuation overrings `{S : ValuationSubring K // A ≤ S}` of `A` and
convex subgroups `TauCeti.ConvexSubgroup (A.ValueGroup)ˣ`. -/
@[expose]
noncomputable def compositeOverringOrderIsoConvexSubgroup (A : ValuationSubring K) :
    {S : ValuationSubring K // A ≤ S} ≃o TauCeti.ConvexSubgroup (A.ValueGroup)ˣ :=
  A.overringOrderIsoConvexSubgroup

/-- Forward evaluation of `compositeOverringOrderIsoConvexSubgroup`. -/
@[simp]
theorem compositeOverringOrderIsoConvexSubgroup_apply (A : ValuationSubring K)
    (S : {S : ValuationSubring K // A ≤ S}) :
    compositeOverringOrderIsoConvexSubgroup A S = A.convexSubgroupOfLE S.1 S.2 :=
  A.overringOrderIsoConvexSubgroup_apply S

/-- Inverse evaluation of `compositeOverringOrderIsoConvexSubgroup`. -/
@[simp]
theorem compositeOverringOrderIsoConvexSubgroup_symm_apply (A : ValuationSubring K)
    (H : TauCeti.ConvexSubgroup (A.ValueGroup)ˣ) :
    (compositeOverringOrderIsoConvexSubgroup A).symm H =
      ⟨A.ofConvexSubgroup H, A.le_ofConvexSubgroup H⟩ :=
  A.overringOrderIsoConvexSubgroup_symm_apply H

/-- **Composite valuation and convex subgroup correspondence**: for a valuation subring
`A : ValuationSubring K` and a residue valuation subring
`B : ValuationSubring (IsLocalRing.ResidueField A)`, the pullback `C = A.comapResidue B` satisfies:
1. `(B.ValueGroup)ˣ` is order-multiplicatively isomorphic to the kernel convex subgroup
   `H_{C, A} = C.convexSubgroupOfLE A (A.comapResidue_le B)` in `(C.ValueGroup)ˣ`;
2. coarsening `C` by `H_{C, A}` recovers `A`;
3. pushing `C` forward to `IsLocalRing.ResidueField A` recovers `B`. -/
theorem compositeValuation_convexSubgroup_corresp (A : ValuationSubring K)
    (B : ValuationSubring (IsLocalRing.ResidueField A)) :
    Nonempty ((B.ValueGroup)ˣ ≃*o
      (A.comapResidue B).convexSubgroupOfLE A (A.comapResidue_le B)) ∧
      (A.comapResidue B).ofConvexSubgroup
        ((A.comapResidue B).convexSubgroupOfLE A (A.comapResidue_le B)) = A ∧
      A.mapResidue (A.comapResidue B) (A.comapResidue_le B) = B :=
  ⟨⟨A.valueGroupUnitsEquivConvexSubgroup B⟩,
    (A.comapResidue B).ofConvexSubgroup_convexSubgroupOfLE A (A.comapResidue_le B),
    A.mapResidue_comapResidue B⟩

/-- Under `compositeOverringOrderIsoConvexSubgroup` on `C = A.comapResidue B`, the intermediate
valuation subring `A` corresponds to `(A.comapResidue B).convexSubgroupOfLE A _`. -/
theorem overringOrderIsoConvexSubgroup_comapResidue (A : ValuationSubring K)
    (B : ValuationSubring (IsLocalRing.ResidueField A)) :
    compositeOverringOrderIsoConvexSubgroup (A.comapResidue B) ⟨A, A.comapResidue_le B⟩ =
      (A.comapResidue B).convexSubgroupOfLE A (A.comapResidue_le B) :=
  compositeOverringOrderIsoConvexSubgroup_apply (A.comapResidue B) ⟨A, A.comapResidue_le B⟩

/-- Under `primeSpectrumOrderIsoConvexSubgroup` on `C = A.comapResidue B`, the prime ideal
`C.idealOfLE A (A.comapResidue_le B)` of `C` corresponds to the kernel convex subgroup
`C.convexSubgroupOfLE A (A.comapResidue_le B)`. -/
theorem primeSpectrum_comapResidue_corresp (A : ValuationSubring K)
    (B : ValuationSubring (IsLocalRing.ResidueField A)) :
    let C := A.comapResidue B
    let hCA := A.comapResidue_le B
    let P : PrimeSpectrum C := ⟨C.idealOfLE A hCA, inferInstance⟩
    C.primeSpectrumOrderIsoConvexSubgroup (OrderDual.toDual P) = C.convexSubgroupOfLE A hCA := by
  dsimp only
  rw [ValuationSubring.primeSpectrumOrderIsoConvexSubgroup_apply]
  simp only [OrderDual.ofDual_toDual, ValuationSubring.ofPrime_idealOfLE_comapResidue]

/-- Order isomorphism between intermediate valuation subrings
`{D : ValuationSubring K // C ≤ D ∧ D ≤ A}` and convex subgroups of `(C.ValueGroup)ˣ` contained
in `C.convexSubgroupOfLE A hCA`. -/
@[expose]
noncomputable def compositeRefinementOrderIsoConvexSubgroup {C A : ValuationSubring K}
    (hCA : C ≤ A) :
    {D : ValuationSubring K // C ≤ D ∧ D ≤ A} ≃o
      {H : TauCeti.ConvexSubgroup (C.ValueGroup)ˣ // H ≤ C.convexSubgroupOfLE A hCA} where
  toFun D := ⟨C.convexSubgroupOfLE D.1 D.2.1, C.convexSubgroupOfLE_mono D.2.2⟩
  invFun H := ⟨C.ofConvexSubgroup H.1, C.le_ofConvexSubgroup H.1,
    (C.ofConvexSubgroup_mono H.2).trans_eq (C.ofConvexSubgroup_convexSubgroupOfLE A hCA)⟩
  left_inv D := Subtype.ext (C.ofConvexSubgroup_convexSubgroupOfLE D.1 D.2.1)
  right_inv H := Subtype.ext (C.convexSubgroupOfLE_ofConvexSubgroup H.1)
  map_rel_iff' {D₁ D₂} := by
    change C.convexSubgroupOfLE D₁.1 D₁.2.1 ≤ C.convexSubgroupOfLE D₂.1 D₂.2.1 ↔ D₁.1 ≤ D₂.1
    rw [← C.overringOrderIsoConvexSubgroup_apply ⟨D₁.1, D₁.2.1⟩,
      ← C.overringOrderIsoConvexSubgroup_apply ⟨D₂.1, D₂.2.1⟩]
    exact (C.overringOrderIsoConvexSubgroup (K := K)).map_rel_iff
      (a := ⟨D₁.1, D₁.2.1⟩) (b := ⟨D₂.1, D₂.2.1⟩)

/-- Forward evaluation of `compositeRefinementOrderIsoConvexSubgroup`. -/
@[simp]
theorem compositeRefinementOrderIsoConvexSubgroup_apply {C A : ValuationSubring K} (hCA : C ≤ A)
    (D : {D : ValuationSubring K // C ≤ D ∧ D ≤ A}) :
    (compositeRefinementOrderIsoConvexSubgroup hCA D).1 = C.convexSubgroupOfLE D.1 D.2.1 :=
  rfl

/-- Inverse evaluation of `compositeRefinementOrderIsoConvexSubgroup`. -/
@[simp]
theorem compositeRefinementOrderIsoConvexSubgroup_symm_apply {C A : ValuationSubring K}
    (hCA : C ≤ A)
    (H : {H : TauCeti.ConvexSubgroup (C.ValueGroup)ˣ // H ≤ C.convexSubgroupOfLE A hCA}) :
    ((compositeRefinementOrderIsoConvexSubgroup hCA).symm H).1 = C.ofConvexSubgroup H.1 :=
  rfl

section LexCompositeBridge

variable {Γ₀ Δ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Δ₀]

/-- For any lexicographic composite valuation `v.lexComposite s hs w`, its valuation subring
is contained in `v.valuationSubring`. -/
theorem lexComposite_valuationSubring_le (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) :
    (v.lexComposite s hs w).valuationSubring ≤ v.valuationSubring := by
  rw [Valuation.valuationSubring_lexComposite]
  exact v.valuationSubring.comapResidue_le w.valuationSubring

/-- The inner kernel convex subgroup inside the value-group units of
`v.lexComposite s hs w`, corresponding to the coarsening overring `v.valuationSubring`. -/
@[expose]
noncomputable def lexInnerConvexSubgroup (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) :
    TauCeti.ConvexSubgroup ((v.lexComposite s hs w).valuationSubring.ValueGroup)ˣ :=
  (v.lexComposite s hs w).valuationSubring.convexSubgroupOfLE v.valuationSubring
    (lexComposite_valuationSubring_le v s hs w)

/-- Definitional unfolding of `lexInnerConvexSubgroup`. -/
theorem lexInnerConvexSubgroup_def (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) :
    lexInnerConvexSubgroup v s hs w =
      (v.lexComposite s hs w).valuationSubring.convexSubgroupOfLE v.valuationSubring
        (lexComposite_valuationSubring_le v s hs w) :=
  rfl

private noncomputable def convexSubgroupOfLEEquivOfEq {C₁ C₂ A : ValuationSubring K}
    (hC : C₁ = C₂) (h₁ : C₁ ≤ A) (h₂ : C₂ ≤ A) :
    C₁.convexSubgroupOfLE A h₁ ≃*o C₂.convexSubgroupOfLE A h₂ := by
  cases hC
  exact OrderMonoidIso.refl _

/-- Canonical order-multiplicative isomorphism between `(w.valuationSubring.ValueGroup)ˣ` and
`lexInnerConvexSubgroup v s hs w` for a lexicographic composite valuation
`v.lexComposite s hs w`. -/
noncomputable def lexInnerConvexSubgroupOrderMulEquiv (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) :
    (w.valuationSubring.ValueGroup)ˣ ≃*o lexInnerConvexSubgroup v s hs w :=
  (v.valuationSubring.valueGroupUnitsEquivConvexSubgroup w.valuationSubring).trans
    (convexSubgroupOfLEEquivOfEq (Valuation.valuationSubring_lexComposite v s hs w).symm
      (v.valuationSubring.comapResidue_le w.valuationSubring)
      (lexComposite_valuationSubring_le v s hs w))

/-- Coarsening `(v.lexComposite s hs w).valuationSubring` by `lexInnerConvexSubgroup v s hs w`
recovers `v.valuationSubring`. -/
@[simp]
theorem ofConvexSubgroup_lexInnerConvexSubgroup (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) :
    (v.lexComposite s hs w).valuationSubring.ofConvexSubgroup
      (lexInnerConvexSubgroup v s hs w) = v.valuationSubring :=
  (v.lexComposite s hs w).valuationSubring.ofConvexSubgroup_convexSubgroupOfLE
    v.valuationSubring (lexComposite_valuationSubring_le v s hs w)

/-- **Lexicographic composite valuation and convex subgroup correspondence**: for any
`v : Valuation K Γ₀`, section `s : Γ₀ˣ →* Kˣ` with `∀ γ, v (s γ) = γ`, and residue valuation
`w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀`:
1. `(v.lexComposite s hs w).valuationSubring = v.valuationSubring.comapResidue w.valuationSubring`;
2. `(w.valuationSubring.ValueGroup)ˣ ≃*o lexInnerConvexSubgroup v s hs w`;
3. coarsening `(v.lexComposite s hs w).valuationSubring` by `lexInnerConvexSubgroup v s hs w`
   recovers `v.valuationSubring`, and pushing `(v.lexComposite s hs w).valuationSubring` forward to
   `IsLocalRing.ResidueField v.valuationSubring` recovers `w.valuationSubring`. -/
theorem lexComposite_convexSubgroup_corresp (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ)
    (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀) :
    (v.lexComposite s hs w).valuationSubring =
        v.valuationSubring.comapResidue w.valuationSubring ∧
      Nonempty ((w.valuationSubring.ValueGroup)ˣ ≃*o lexInnerConvexSubgroup v s hs w) ∧
      (v.lexComposite s hs w).valuationSubring.ofConvexSubgroup
        (lexInnerConvexSubgroup v s hs w) = v.valuationSubring ∧
      v.valuationSubring.mapResidue (v.lexComposite s hs w).valuationSubring
        (lexComposite_valuationSubring_le v s hs w) = w.valuationSubring := by
  refine ⟨Valuation.valuationSubring_lexComposite v s hs w,
    ⟨lexInnerConvexSubgroupOrderMulEquiv v s hs w⟩,
    ofConvexSubgroup_lexInnerConvexSubgroup v s hs w, ?_⟩
  have hsub : (v.lexComposite s hs w).valuationSubring =
      v.valuationSubring.comapResidue w.valuationSubring :=
    Valuation.valuationSubring_lexComposite v s hs w
  ext r
  simp only [ValuationSubring.mem_mapResidue_iff, hsub]
  exact (v.valuationSubring.mem_mapResidue_iff (C :=
    v.valuationSubring.comapResidue w.valuationSubring)
    (hCA := v.valuationSubring.comapResidue_le w.valuationSubring)).symm.trans
    (by rw [v.valuationSubring.mapResidue_comapResidue])

end LexCompositeBridge

end CompositeConvexSpectrum

/-! ### 2. Additive Prolongations, AdjoinRoot Quotients, and the Fundamental Inequality -/

section ProlongationInequality

variable {K : Type u} {L : Type v} {Γ : Type w}
  [Field K] [Field L] [Algebra K L]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Every additive valuation prolongation `w : AddValuation L (WithTop Γ)` of
`v₀ : AddValuation K (WithTop Γ)` (`w.comap (algebraMap K L) = v₀`) induces a valuation subring
`w.valuationSubring ∈ v₀.valuationSubring.extensions L` and a multiplicative valuation extension
`v₀.valuationSubring.valuation.HasExtension w.valuationSubring.valuation`. -/
theorem algebraicExtension_valuationSubring_mem_extensions
    (v₀ : AddValuation K (WithTop Γ)) (w : AddValuation L (WithTop Γ))
    (hw : w.comap (algebraMap K L) = v₀) :
    w.valuationSubring ∈ v₀.valuationSubring.extensions L ∧
      v₀.valuationSubring.valuation.HasExtension w.valuationSubring.valuation := by
  have hmem : w.valuationSubring ∈ v₀.valuationSubring.extensions L := by
    rw [ValuationSubring.mem_extensions_iff, ← AddValuation.valuationSubring_comap, hw]
  exact ⟨hmem, (v₀.valuationSubring.hasExtension_valuation_iff w.valuationSubring).mpr hmem⟩

/-- **Single-prolongation fundamental inequality (`ramificationIndex * residueDegree ≤ [L : K]`)**:
for any finite extension `L / K`, any `v₀ : AddValuation K (WithTop Γ)`, and any prolongation
`w : AddValuation L (WithTop Γ)` with `w.comap (algebraMap K L) = v₀`, the ramification index and
residue degree of `w.valuationSubring` over `v₀.valuationSubring` satisfy
`e * f ≤ Module.finrank K L`. -/
theorem algebraicExtension_ramificationResidue_le [FiniteDimensional K L]
    (v₀ : AddValuation K (WithTop Γ)) (w : AddValuation L (WithTop Γ))
    (hw : w.comap (algebraMap K L) = v₀) :
    let _instExt : v₀.valuationSubring.valuation.HasExtension w.valuationSubring.valuation :=
      (algebraicExtension_valuationSubring_mem_extensions v₀ w hw).2
    v₀.valuationSubring.ramificationIndex w.valuationSubring *
      v₀.valuationSubring.residueDegree w.valuationSubring ≤ Module.finrank K L := by
  let _instExt : v₀.valuationSubring.valuation.HasExtension w.valuationSubring.valuation :=
    (algebraicExtension_valuationSubring_mem_extensions v₀ w hw).2
  exact v₀.valuationSubring.ramificationIndex_mul_residueDegree_le_finrank w.valuationSubring

/-- Base-free form of `algebraicExtension_ramificationResidue_le` using `ramificationIndexOver`
and `residueDegreeOver`. -/
theorem algebraicExtension_ramificationResidueOver_le [FiniteDimensional K L]
    (v₀ : AddValuation K (WithTop Γ)) (w : AddValuation L (WithTop Γ))
    (hw : w.comap (algebraMap K L) = v₀) :
    w.valuationSubring.ramificationIndexOver K * w.valuationSubring.residueDegreeOver K ≤
      Module.finrank K L := by
  let _instExt : v₀.valuationSubring.valuation.HasExtension w.valuationSubring.valuation :=
    (algebraicExtension_valuationSubring_mem_extensions v₀ w hw).2
  rw [← v₀.valuationSubring.ramificationIndex_eq_ramificationIndexOver w.valuationSubring,
    ← v₀.valuationSubring.residueDegree_eq_residueDegreeOver w.valuationSubring]
  exact v₀.valuationSubring.ramificationIndex_mul_residueDegree_le_finrank w.valuationSubring

/-- **Sum fundamental inequality over distinct additive prolongations**: for any finite extension
`L / K`, any `v₀ : AddValuation K (WithTop Γ)`, and any finite set `s` of additive prolongations
`w : AddValuation L (WithTop Γ)` (`w.comap (algebraMap K L) = v₀`),
`∑ w ∈ s, w.1.valuationSubring.ramificationIndexOver K * w.1.valuationSubring.residueDegreeOver K ≤
  Module.finrank K L`. -/
theorem algebraicExtension_sum_ramificationResidue_le [FiniteDimensional K L]
    (v₀ : AddValuation K (WithTop Γ))
    (s : Finset {w : AddValuation L (WithTop Γ) // w.comap (algebraMap K L) = v₀}) :
    ∑ w ∈ s,
      w.1.valuationSubring.ramificationIndexOver K *
        w.1.valuationSubring.residueDegreeOver K ≤ Module.finrank K L := by
  classical
  let φ : {w : AddValuation L (WithTop Γ) // w.comap (algebraMap K L) = v₀} →
      ValuationSubring L := fun w ↦ w.1.valuationSubring
  have hφ_inj : Function.Injective φ := fun w₁ w₂ h ↦
    Subtype.ext (AddValuation.valuationSubring_eq_of_comap_eq (w₁.2.trans w₂.2.symm) h)
  rw [← Finset.sum_image (f := fun B : ValuationSubring L ↦
      B.ramificationIndexOver K * B.residueDegreeOver K) (fun _ _ _ _ h ↦ hφ_inj h)]
  refine v₀.valuationSubring.sum_ramificationIndexOver_mul_residueDegreeOver_le_finrank
    (s.image φ) ?_
  intro B hB
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hB
  exact (algebraicExtension_valuationSubring_mem_extensions v₀ w.1 w.2).1

/-- **AdjoinRoot prolongation fundamental inequality**: for an irreducible polynomial `F : K[X]` and
any additive valuation `ν : AddValuation K[X] (WithTop Γ)` with `ν.supp = Ideal.span {F}` and
`ν.comap Polynomial.C = v₀`, the induced valuation `w = (v₀.adjoinRootExtensionEquiv F ⟨ν, ...⟩).1`
on `AdjoinRoot F` satisfies `e(𝒪_w / 𝒪_{v₀}) * f(𝒪_w / 𝒪_{v₀}) ≤ F.natDegree`. -/
theorem adjoinRoot_valuationSubring_ramificationIndex_mul_residueDegree_le
    (F : K[X]) [Fact (Irreducible F)] (v₀ : AddValuation K (WithTop Γ))
    (ν : AddValuation K[X] (WithTop Γ))
    (hsupp : ν.supp = Ideal.span {F}) (hcomap : ν.comap Polynomial.C = v₀) :
    let w := (v₀.adjoinRootExtensionEquiv (Fact.out : Irreducible F) ⟨ν, hsupp, hcomap⟩).1
    w.valuationSubring.ramificationIndexOver K * w.valuationSubring.residueDegreeOver K ≤
      F.natDegree := by
  let w := (v₀.adjoinRootExtensionEquiv (Fact.out : Irreducible F) ⟨ν, hsupp, hcomap⟩).1
  have hw : w.comap (algebraMap K (AdjoinRoot F)) = v₀ :=
    (v₀.adjoinRootExtensionEquiv (Fact.out : Irreducible F) ⟨ν, hsupp, hcomap⟩).2
  have hF0 : F ≠ 0 := (Fact.out : Irreducible F).ne_zero
  let pb : PowerBasis K (AdjoinRoot F) := AdjoinRoot.powerBasis hF0
  let _instFD : FiniteDimensional K (AdjoinRoot F) := Module.Finite.of_basis pb.basis
  have hdim : Module.finrank K (AdjoinRoot F) = F.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim hF0]
  exact hdim ▸ algebraicExtension_ramificationResidueOver_le v₀ w hw

/-- **AdjoinRoot sum fundamental inequality**: for any irreducible polynomial `F : K[X]` and any
finite collection `s` of distinct polynomial valuations `ν` with support `Ideal.span {F}` extending
`v₀` on constants,
`∑ ν ∈ s, e(𝒪_{w_ν} / 𝒪_{v₀}) * f(𝒪_{w_ν} / 𝒪_{v₀}) ≤ F.natDegree`. -/
theorem adjoinRoot_sum_ramificationResidue_le
    (F : K[X]) [Fact (Irreducible F)] (v₀ : AddValuation K (WithTop Γ))
    (s : Finset {ν : AddValuation K[X] (WithTop Γ) //
      ν.supp = Ideal.span {F} ∧ ν.comap Polynomial.C = v₀}) :
    ∑ ν ∈ s,
      (v₀.adjoinRootExtensionEquiv (Fact.out : Irreducible F)
          ν).1.valuationSubring.ramificationIndexOver K *
        (v₀.adjoinRootExtensionEquiv (Fact.out : Irreducible F)
          ν).1.valuationSubring.residueDegreeOver K ≤
      F.natDegree := by
  classical
  have hF0 : F ≠ 0 := (Fact.out : Irreducible F).ne_zero
  let pb : PowerBasis K (AdjoinRoot F) := AdjoinRoot.powerBasis hF0
  let _instFD : FiniteDimensional K (AdjoinRoot F) := Module.Finite.of_basis pb.basis
  have hdim : Module.finrank K (AdjoinRoot F) = F.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim hF0]
  let ψ : {ν : AddValuation K[X] (WithTop Γ) //
        ν.supp = Ideal.span {F} ∧ ν.comap Polynomial.C = v₀} →
      {w : AddValuation (AdjoinRoot F) (WithTop Γ) //
        w.comap (algebraMap K (AdjoinRoot F)) = v₀} :=
    fun ν ↦ v₀.adjoinRootExtensionEquiv (Fact.out : Irreducible F) ν
  have hψ_inj : Function.Injective ψ :=
    (v₀.adjoinRootExtensionEquiv (Fact.out : Irreducible F)).injective
  have hsum :
      (∑ ν ∈ s,
        (v₀.adjoinRootExtensionEquiv (Fact.out : Irreducible F)
          ν).1.valuationSubring.ramificationIndexOver K *
        (v₀.adjoinRootExtensionEquiv (Fact.out : Irreducible F)
          ν).1.valuationSubring.residueDegreeOver K) =
      ∑ w ∈ s.image ψ,
        w.1.valuationSubring.ramificationIndexOver K *
          w.1.valuationSubring.residueDegreeOver K :=
    (Finset.sum_image (f := fun w :
        {w : AddValuation (AdjoinRoot F) (WithTop Γ) //
          w.comap (algebraMap K (AdjoinRoot F)) = v₀} ↦
        w.1.valuationSubring.ramificationIndexOver K *
          w.1.valuationSubring.residueDegreeOver K)
      (fun _ _ _ _ h ↦ hψ_inj h)).symm
  rw [hsum, ← hdim]
  exact algebraicExtension_sum_ramificationResidue_le v₀ (s.image ψ)

/-- **Simple intermediate field fundamental inequality**: for an algebraic element `α : L` over `K`,
every valuation subring `B` of `K⟮α⟯` extending `A = B.comap (algebraMap K K⟮α⟯)` satisfies
`A.ramificationIndex B * A.residueDegree B ≤ (minpoly K α).natDegree`. -/
theorem simpleIntermediateField_ramificationResidue_le (α : L) (hα : IsAlgebraic K α)
    (B : ValuationSubring (IntermediateField.adjoin K ({α} : Set L))) :
    let A := B.comap (algebraMap K (IntermediateField.adjoin K ({α} : Set L)))
    A.ramificationIndex B * A.residueDegree B ≤ (minpoly K α).natDegree := by
  let A := B.comap (algebraMap K (IntermediateField.adjoin K ({α} : Set L)))
  have hint : IsIntegral K α := isAlgebraic_iff_isIntegral.mp hα
  let _instFD : FiniteDimensional K (IntermediateField.adjoin K ({α} : Set L)) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hfin : Module.finrank K (IntermediateField.adjoin K ({α} : Set L)) =
      (minpoly K α).natDegree :=
    IntermediateField.adjoin.finrank hint
  exact hfin ▸ A.ramificationIndex_mul_residueDegree_le_finrank B

end ProlongationInequality

/-! ### 3. Almost Dedekind Domains, Local Completions, and Dedekind Characterization -/

section AlmostDedekindCompletions

open RingTheory.AdicValuationInterop

/-- Every almost Dedekind domain `D` is integrally closed (`IsIntegrallyClosed D`). -/
theorem almostDedekind_isIntegrallyClosed (D : Type u) [CommRing D] [IsDomain D]
    (hD : IsAlmostDedekindDomain D) : IsIntegrallyClosed D := by
  refine IsIntegrallyClosed.of_localization_maximal fun P hP0 _ ↦ ?_
  let _instDVR : IsDiscreteValuationRing (Localization.AtPrime P) := hD P hP0
  exact inferInstance

/-- For any nonzero maximal ideal `M` of an almost Dedekind domain `D` (without Noetherianity or
finite generation of `M` in `D`), the adic completion `AdicCompletion M D` is a local integral
domain. -/
theorem almostDedekind_localCompletion_isLocalDomain (D : Type u) [CommRing D] [IsDomain D]
    (hD : IsAlmostDedekindDomain D) (M : Ideal D) [M.IsMaximal] (hM : M ≠ ⊥) :
    IsLocalRing (AdicCompletion M D) ∧ IsDomain (AdicCompletion M D) := by
  let Rₘ := Localization.AtPrime M
  let _instDVR : IsDiscreteValuationRing Rₘ := hD M hM
  let e : AdicCompletion M D ≃+* AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ :=
    (AdicCompletion.localizationAtPrimeAlgEquiv M).toRingEquiv
  let _instLoc : IsLocalRing (AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ) :=
    (dvr_adicCompletion_isLocalDomain Rₘ).1
  let _instDom : IsDomain (AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ) :=
    (dvr_adicCompletion_isLocalDomain Rₘ).2
  exact ⟨e.symm.isLocalRing, e.toMulEquiv.isDomain _⟩

/-- **Local completions of almost Dedekind domains are DVRs**: for any nonzero maximal ideal `M` of
an almost Dedekind domain `D`, the `M`-adic completion `AdicCompletion M D` is a discrete valuation
ring. -/
theorem almostDedekind_localCompletion_isDVR (D : Type u) [CommRing D] [IsDomain D]
    (hD : IsAlmostDedekindDomain D) (M : Ideal D) [M.IsMaximal] (hM : M ≠ ⊥) :
    @IsDiscreteValuationRing (AdicCompletion M D) _
      (almostDedekind_localCompletion_isLocalDomain D hD M hM).2 := by
  let Rₘ := Localization.AtPrime M
  let _instDVR : IsDiscreteValuationRing Rₘ := hD M hM
  let e : AdicCompletion M D ≃+* AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ :=
    (AdicCompletion.localizationAtPrimeAlgEquiv M).toRingEquiv
  let _instDom : IsDomain (AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ) :=
    (dvr_adicCompletion_isLocalDomain Rₘ).2
  let _instDVRhat : IsDiscreteValuationRing (AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ) :=
    dvr_adicCompletion_isDiscreteValuationRing Rₘ
  let _instDomM : IsDomain (AdicCompletion M D) :=
    (almostDedekind_localCompletion_isLocalDomain D hD M hM).2
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm

/-- For any nonzero maximal ideal `M` of an almost Dedekind domain `D`, `D̂_M = AdicCompletion M D`
is both `maximalIdeal D̂_M`-adically complete and derived `maximalIdeal D̂_M`-complete. -/
theorem almostDedekind_localCompletion_isAdicComplete_and_derivedComplete
    (D : Type u) [CommRing D] [IsDomain D]
    (hD : IsAlmostDedekindDomain D) (M : Ideal D) [M.IsMaximal] (hM : M ≠ ⊥) :
    let _instLoc : IsLocalRing (AdicCompletion M D) :=
      (almostDedekind_localCompletion_isLocalDomain D hD M hM).1
    IsAdicComplete (IsLocalRing.maximalIdeal (AdicCompletion M D)) (AdicCompletion M D) ∧
      TauCeti.IsDerivedComplete
        (IsLocalRing.maximalIdeal (AdicCompletion M D)) (AdicCompletion M D) := by
  let Rₘ := Localization.AtPrime M
  let _instDVR_Rₘ : IsDiscreteValuationRing Rₘ := hD M hM
  let _instLoc : IsLocalRing (AdicCompletion M D) :=
    (almostDedekind_localCompletion_isLocalDomain D hD M hM).1
  let _instLocRₘ : IsLocalRing (AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ) :=
    (dvr_adicCompletion_isLocalDomain Rₘ).1
  let _instAdicRₘ : IsAdicComplete (IsLocalRing.maximalIdeal
      (AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ))
      (AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ) :=
    dvr_adicCompletion_isAdicComplete Rₘ
  let e : AdicCompletion M D ≃+* AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ :=
    (AdicCompletion.localizationAtPrimeAlgEquiv M).toRingEquiv
  let hadic : IsAdicComplete
      (IsLocalRing.maximalIdeal (AdicCompletion M D)) (AdicCompletion M D) :=
    (IsAdicComplete.congr_ringEquiv _ e).mp
      ((IsLocalRing.map_ringEquiv_maximalIdeal e).symm ▸ _instAdicRₘ)
  exact ⟨hadic, TauCeti.IsDerivedComplete.of_isAdicComplete⟩

/-- For any nonzero maximal ideal `M` of an almost Dedekind domain `D`, the canonical algebra map
`D →+* AdicCompletion M D` is injective. -/
theorem almostDedekind_localCompletion_algebraMap_injective
    (D : Type u) [CommRing D] [IsDomain D]
    (hD : IsAlmostDedekindDomain D) (M : Ideal D) [M.IsMaximal] (hM : M ≠ ⊥) :
    Injective (algebraMap D (AdicCompletion M D)) := by
  let Rₘ := Localization.AtPrime M
  let _instDVR : IsDiscreteValuationRing Rₘ := hD M hM
  have hcomp : (algebraMap Rₘ (AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ)).comp
      (algebraMap D Rₘ) =
      (AdicCompletion.localizationAtPrimeAlgEquiv M).toRingHom.comp
        (algebraMap D (AdicCompletion M D)) := by
    refine RingHom.ext fun x ↦ ?_
    exact (IsScalarTower.algebraMap_apply D Rₘ
      (AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ) x).trans
      ((AdicCompletion.localizationAtPrimeAlgEquiv M).commutes x).symm
  have hinj1 : Injective (algebraMap D Rₘ) :=
    IsLocalization.injective Rₘ M.primeCompl_le_nonZeroDivisors
  have hinj2 : Injective (algebraMap Rₘ (AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ)) :=
    dvr_adicCompletion_algebraMap_injective Rₘ
  have hinj_lhs : Injective
      ((AdicCompletion.localizationAtPrimeAlgEquiv M).toRingHom.comp
        (algebraMap D (AdicCompletion M D))) := by
    rw [← hcomp]
    exact hinj2.comp hinj1
  exact Injective.of_comp hinj_lhs

/-- For any nonzero maximal ideal `M` of an almost Dedekind domain `D`, the residue field of
`AdicCompletion M D` is canonically ring-isomorphic to the residue field of
`Localization.AtPrime M`. -/
noncomputable def almostDedekindLocalCompletionResidueFieldEquiv
    (D : Type u) [CommRing D] [IsDomain D]
    (hD : IsAlmostDedekindDomain D) (M : Ideal D) [M.IsMaximal] (hM : M ≠ ⊥) :
    @IsLocalRing.ResidueField (AdicCompletion M D) _
        (almostDedekind_localCompletion_isLocalDomain D hD M hM).1 ≃+*
      IsLocalRing.ResidueField (Localization.AtPrime M) := by
  let Rₘ := Localization.AtPrime M
  let _instDVR : IsDiscreteValuationRing Rₘ := hD M hM
  let _instLocM : IsLocalRing (AdicCompletion M D) :=
    (almostDedekind_localCompletion_isLocalDomain D hD M hM).1
  let _instLocRₘ : IsLocalRing (AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ) :=
    (dvr_adicCompletion_isLocalDomain Rₘ).1
  let e1 : IsLocalRing.ResidueField (AdicCompletion M D) ≃+*
      IsLocalRing.ResidueField (AdicCompletion (IsLocalRing.maximalIdeal Rₘ) Rₘ) :=
    IsLocalRing.ResidueField.mapEquiv (AdicCompletion.localizationAtPrimeAlgEquiv M).toRingEquiv
  exact e1.trans (dvrAdicCompletionResidueFieldEquiv Rₘ)

/-- In any Dedekind domain `D`, the completion `AdicCompletion M D` at every nonzero maximal ideal
`M` is a discrete valuation ring. -/
theorem dedekindDomain_adicCompletion_isDVR (D : Type u) [CommRing D]
    [IsDedekindDomain D] (M : Ideal D) [M.IsMaximal] (hM : M ≠ ⊥) :
    @IsDiscreteValuationRing (AdicCompletion M D) _
      (almostDedekind_localCompletion_isLocalDomain D
        (IsAlmostDedekindDomain.of_isDedekindDomain D) M hM).2 :=
  almostDedekind_localCompletion_isDVR D (IsAlmostDedekindDomain.of_isDedekindDomain D) M hM

/-- **Almost Dedekind and Noetherian characterization of Dedekind domains**: an integral domain
`D` is a Dedekind domain if and only if `D` is an almost Dedekind domain and Noetherian. -/
theorem almostDedekind_dedekind_iff_noetherian_bridge (D : Type u) [CommRing D] [IsDomain D] :
    IsDedekindDomain D ↔ IsAlmostDedekindDomain D ∧ IsNoetherianRing D := by
  refine ⟨fun hDed ↦ ⟨IsAlmostDedekindDomain.of_isDedekindDomain D, inferInstance⟩,
    fun ⟨hAD, hNoeth⟩ ↦ ?_⟩
  refine isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr ⟨hNoeth, fun P hP0 _ ↦ ?_⟩
  let _instMax : P.IsMaximal := hAD.isMaximal_of_isPrime hP0
  exact hAD P hP0

/-- **Almost Dedekind and finite maximal character characterization of Dedekind domains**: an
integral domain `D` is a Dedekind domain if and only if `D` is an almost Dedekind domain with
finite maximal character. -/
theorem almostDedekind_dedekind_iff_finiteMaxCharacter_bridge
    (D : Type u) [CommRing D] [IsDomain D] :
    IsDedekindDomain D ↔ IsAlmostDedekindDomain D ∧ HasFiniteMaxCharacter D :=
  isDedekindDomain_iff_isAlmostDedekindDomain_and_hasFiniteMaxCharacter

/-- For any almost Dedekind domain `D`, Noetherianity of `D` is equivalent to
`HasFiniteMaxCharacter D`. -/
theorem almostDedekind_noetherian_iff_finiteMaxCharacter (D : Type u) [CommRing D] [IsDomain D]
    (hD : IsAlmostDedekindDomain D) :
    IsNoetherianRing D ↔ HasFiniteMaxCharacter D := by
  have h1 := almostDedekind_dedekind_iff_noetherian_bridge D
  have h2 := almostDedekind_dedekind_iff_finiteMaxCharacter_bridge D
  exact ⟨fun hN ↦ (h2.mp (h1.mpr ⟨hD, hN⟩)).2, fun hF ↦ (h1.mp (h2.mpr ⟨hD, hF⟩)).2⟩

/-- **TFAE characterization of Dedekind domains among almost Dedekind domains**: for any almost
Dedekind domain `D`, the conditions `IsDedekindDomain D`, `IsNoetherianRing D`, and
`HasFiniteMaxCharacter D` are mutually equivalent. -/
theorem almostDedekind_dedekind_tfae (D : Type u) [CommRing D] [IsDomain D]
    (hD : IsAlmostDedekindDomain D) :
    List.TFAE [IsDedekindDomain D, IsNoetherianRing D, HasFiniteMaxCharacter D] := by
  tfae_have 1 ↔ 2 := by
    rw [almostDedekind_dedekind_iff_noetherian_bridge, and_iff_right hD]
  tfae_have 2 ↔ 3 := almostDedekind_noetherian_iff_finiteMaxCharacter D hD
  tfae_finish

end AlmostDedekindCompletions

/-! ### 4. Concrete Witnesses and Non-Vacuity -/

section Witnesses

private lemma ringKrullDim_heightOneSpectrum_valuationSubring
    {R L : Type*} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L] [IsFractionRing R L]
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    ringKrullDim (v.valuation L).valuationSubring = 1 := by
  have heq := v.valuationSubringAtPrime_eq_valuationSubring (K := L)
  have hne : v.valuationSubringAtPrime L ≠ ⊤ := by
    rw [heq, ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
    exact inferInstance
  exact heq ▸ ValuationSubring.ringKrullDim_eq_one_of_krullDimLE_one_of_ne_top hne

/-- For any lexicographic composite valuation `v.lexComposite s hs w` where
`v.valuationSubring` and `w.valuationSubring` have Krull dimension `1`, the composite valuation
subring has Krull dimension `2`, `lexInnerConvexSubgroup v s hs w` lies strictly between `⊥` and
`⊤`, and coarsening by `lexInnerConvexSubgroup v s hs w` recovers `v.valuationSubring`. -/
theorem lexInnerConvexSubgroup_nontrivial_of_ringKrullDim_eq_one
    {K : Type u} [Field K] {Γ₀ Δ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Δ₀]
    (v : Valuation K Γ₀) (s : Γ₀ˣ →* Kˣ) (hs : ∀ γ : Γ₀ˣ, v (s γ : K) = γ)
    (w : Valuation (IsLocalRing.ResidueField v.valuationSubring) Δ₀)
    (hv : ringKrullDim v.valuationSubring = 1)
    (hw : ringKrullDim w.valuationSubring = 1) :
    let C := (v.lexComposite s hs w).valuationSubring
    let H := lexInnerConvexSubgroup v s hs w
    ringKrullDim C = 2 ∧ (⊥ < H ∧ H < ⊤) ∧ C.ofConvexSubgroup H = v.valuationSubring := by
  intro C H
  have hsub : C = v.valuationSubring.comapResidue w.valuationSubring :=
    Valuation.valuationSubring_lexComposite v s hs w
  have hdimC : ringKrullDim C = 2 :=
    hsub ▸ ValuationSubring.ringKrullDim_comapResidue_eq_two
      v.valuationSubring w.valuationSubring hv hw
  refine ⟨hdimC, ⟨?_, ?_⟩, ofConvexSubgroup_lexInnerConvexSubgroup v s hs w⟩
  · rw [bot_lt_iff_ne_bot]
    intro hbot
    have hCA : C = v.valuationSubring := by
      calc C = C.ofConvexSubgroup ⊥ := C.ofConvexSubgroup_bot.symm
        _ = C.ofConvexSubgroup H := by rw [hbot]
        _ = v.valuationSubring := ofConvexSubgroup_lexInnerConvexSubgroup v s hs w
    have h21 : (2 : WithBot ℕ∞) = 1 := hdimC.symm.trans (hCA ▸ hv)
    exact absurd h21 (by decide)
  · rw [lt_top_iff_ne_top]
    intro htop
    have hAtop : v.valuationSubring = ⊤ := by
      calc v.valuationSubring = C.ofConvexSubgroup H :=
            (ofConvexSubgroup_lexInnerConvexSubgroup v s hs w).symm
        _ = C.ofConvexSubgroup ⊤ := by rw [htop]
        _ = ⊤ := C.ofConvexSubgroup_top
    exact ValuationSubring.ne_top_of_ringKrullDim_eq_one hv hAtop

-- Concrete rank-`2` composite valuation witness on `RatFunc ℚ`: for the lexicographic composite
-- of `RatFunc.xAdicValuation` (with section `RatFunc.xAdicSection`) and the residue `2`-adic
-- valuation, `C = v.valuationSubring` has Krull dimension `2`, `⊥ < H < ⊤`, and `C_H = 𝒪_{v_X}`.
example :
    let w := (RatFunc.twoPrime.valuation ℚ).comap RatFunc.xAdicResidueFieldEquiv.toRingHom
    let v := RatFunc.xAdicValuation.lexComposite RatFunc.xAdicSection
      RatFunc.xAdicSection_spec w
    let C := v.valuationSubring
    let H := lexInnerConvexSubgroup RatFunc.xAdicValuation RatFunc.xAdicSection
      RatFunc.xAdicSection_spec w
    ringKrullDim C = 2 ∧
      (⊥ < H ∧ H < ⊤) ∧
      C.ofConvexSubgroup H = RatFunc.xAdicValuation.valuationSubring := by
  intro w
  have hdimA : ringKrullDim RatFunc.xAdicValuation.valuationSubring = 1 := by
    have hA : RatFunc.xAdicValuation.valuationSubring =
        ((Polynomial.idealX ℚ).valuation (RatFunc ℚ)).valuationSubring := by
      rw [← RatFunc.xAdicValuation_def]
    rw [hA]
    exact ringKrullDim_heightOneSpectrum_valuationSubring (Polynomial.idealX ℚ)
  have hdimB : ringKrullDim w.valuationSubring = 1 := by
    have hcomap : w.valuationSubring = (RatFunc.twoPrime.valuation ℚ).valuationSubring.comap
        RatFunc.xAdicResidueFieldEquiv.toRingHom := rfl
    let hequiv :
        (w.valuationSubring : Type _) ≃+* (RatFunc.twoPrime.valuation ℚ).valuationSubring :=
      { toFun := fun x ↦ ⟨RatFunc.xAdicResidueFieldEquiv x.1, by
          have hx : x.1 ∈ (RatFunc.twoPrime.valuation ℚ).valuationSubring.comap
              RatFunc.xAdicResidueFieldEquiv.toRingHom := hcomap ▸ x.2
          exact ValuationSubring.mem_comap.mp hx⟩
        invFun := fun y ↦ ⟨RatFunc.xAdicResidueFieldEquiv.symm y.1, by
          rw [hcomap, ValuationSubring.mem_comap]
          change RatFunc.xAdicResidueFieldEquiv (RatFunc.xAdicResidueFieldEquiv.symm y.1) ∈ _
          rw [RatFunc.xAdicResidueFieldEquiv.apply_symm_apply]
          exact y.2⟩
        left_inv := fun x ↦ Subtype.ext (RatFunc.xAdicResidueFieldEquiv.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (RatFunc.xAdicResidueFieldEquiv.apply_symm_apply y.1)
        map_mul' := fun x y ↦ Subtype.ext (map_mul RatFunc.xAdicResidueFieldEquiv x.1 y.1)
        map_add' := fun x y ↦ Subtype.ext (map_add RatFunc.xAdicResidueFieldEquiv x.1 y.1) }
    rw [RingEquiv.ringKrullDim hequiv]
    exact ringKrullDim_heightOneSpectrum_valuationSubring RatFunc.twoPrime
  exact lexInnerConvexSubgroup_nontrivial_of_ringKrullDim_eq_one
    RatFunc.xAdicValuation RatFunc.xAdicSection RatFunc.xAdicSection_spec w hdimA hdimB

-- Concrete almost Dedekind local completion witness on `ℤ`: for every prime `p`,
-- `AdicCompletion (Ideal.span {(p : ℤ)}) ℤ` is a nontrivial DVR receiving an injection from `ℤ`.
example (p : ℕ) [Fact p.Prime] :
    let M : Ideal ℤ := Ideal.span {(p : ℤ)}
    let _instMax : M.IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible
        (Iff.mp Nat.prime_iff_prime_int Fact.out).irreducible
    have hM0 : M ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
      exact (Fact.out : p.Prime).ne_zero
    let hAD := IsAlmostDedekindDomain.of_isDedekindDomain ℤ
    Nontrivial (AdicCompletion M ℤ) ∧
      @IsDiscreteValuationRing (AdicCompletion M ℤ) _
        (almostDedekind_localCompletion_isLocalDomain ℤ hAD M hM0).2 ∧
      Injective (algebraMap ℤ (AdicCompletion M ℤ)) := by
  dsimp only
  let M : Ideal ℤ := Ideal.span {(p : ℤ)}
  let _instMax : M.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Iff.mp Nat.prime_iff_prime_int Fact.out).irreducible
  have hM0 : M ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact (Fact.out : p.Prime).ne_zero
  let hAD := IsAlmostDedekindDomain.of_isDedekindDomain ℤ
  let instLoc : IsLocalRing (AdicCompletion M ℤ) :=
    (almostDedekind_localCompletion_isLocalDomain ℤ hAD M hM0).1
  exact ⟨instLoc.toNontrivial,
    almostDedekind_localCompletion_isDVR ℤ hAD M hM0,
    almostDedekind_localCompletion_algebraMap_injective ℤ hAD M hM0⟩

-- Concrete `AdjoinRoot` prolongation witness over `ℚ`: `F = X ^ 2 - 2` is irreducible, and any
-- polynomial valuation `ν` with support `(F)` extending `ratTrivialVal` satisfies `1 ≤ e * f ≤ 2`.
example (ν : AddValuation ℚ[X] (WithTop ℤ))
    (hsupp : ν.supp = Ideal.span {(X ^ 2 - C (2 : ℚ) : ℚ[X])})
    (hcomap : ν.comap Polynomial.C = AddValuation.ratTrivialVal) :
    ∃ hirr : Irreducible (X ^ 2 - C (2 : ℚ)),
      let _instIrr : Fact (Irreducible (X ^ 2 - C (2 : ℚ))) := ⟨hirr⟩
      let w := (AddValuation.ratTrivialVal.adjoinRootExtensionEquiv hirr ⟨ν, hsupp, hcomap⟩).1
      1 ≤ w.valuationSubring.ramificationIndexOver ℚ *
          w.valuationSubring.residueDegreeOver ℚ ∧
        w.valuationSubring.ramificationIndexOver ℚ *
          w.valuationSubring.residueDegreeOver ℚ ≤ 2 := by
  let F : ℚ[X] := X ^ 2 - C (2 : ℚ)
  have hirr : Irreducible F := by
    simpa [F] using TauCeti.Multiquadratic.irreducible_X_sq_sub_C_natCast_of_prime Nat.prime_two
  let _instIrr : Fact (Irreducible F) := ⟨hirr⟩
  let _instField : Field (AdjoinRoot F) := AdjoinRoot.instField
  let w := (AddValuation.ratTrivialVal.adjoinRootExtensionEquiv hirr ⟨ν, hsupp, hcomap⟩).1
  have hw : w.comap (algebraMap ℚ (AdjoinRoot F)) = AddValuation.ratTrivialVal :=
    (AddValuation.ratTrivialVal.adjoinRootExtensionEquiv hirr ⟨ν, hsupp, hcomap⟩).2
  let _instExt : AddValuation.ratTrivialVal.valuationSubring.valuation.HasExtension
      w.valuationSubring.valuation :=
    (algebraicExtension_valuationSubring_mem_extensions AddValuation.ratTrivialVal w hw).2
  have h1 : 1 ≤ w.valuationSubring.ramificationIndexOver ℚ *
      w.valuationSubring.residueDegreeOver ℚ := by
    rw [← AddValuation.ratTrivialVal.valuationSubring.ramificationIndex_eq_ramificationIndexOver
        w.valuationSubring,
      ← AddValuation.ratTrivialVal.valuationSubring.residueDegree_eq_residueDegreeOver
        w.valuationSubring]
    exact one_le_mul_of_one_le_of_one_le
      (AddValuation.ratTrivialVal.valuationSubring.one_le_ramificationIndex w.valuationSubring)
      (AddValuation.ratTrivialVal.valuationSubring.one_le_residueDegree w.valuationSubring)
  have hdeg : F.natDegree = 2 := by
    change (X ^ 2 - C (2 : ℚ) : ℚ[X]).natDegree = 2
    compute_degree!
  have h2 := adjoinRoot_valuationSubring_ramificationIndex_mul_residueDegree_le
    F AddValuation.ratTrivialVal ν hsupp hcomap
  rw [hdeg] at h2
  exact ⟨hirr, h1, h2⟩

end Witnesses

end PaperLib.AdicValuationInterop

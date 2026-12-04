/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRingAcyclicity
public import PaperLib.FieldTheory.IsAlgClosed.BrauerC1
public import PaperLib.FieldTheory.IsAlgClosed.TsenLang

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete

/-!
# Native Test-Ring Curve Cohomology Foundations: `TestOver` Bridge, `ℙ¹`, and Test Fields

This module builds the unconditional native `TestRing` cohomology foundation over an algebraically
closed field `Ω` with a prime `ℓ` invertible in `Ω`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **`TestRing`–`TestOver Ω` bridge**: Shapiro equivalence identifying `H^q_Test(X, F)` with
   `TestOver Ω`-cohomology of `overPoints π` for any `π : X ⟶ reprBy Ω`.
2. **Characteristic-free `ℙ¹_Ω` cohomology and finiteness**: extends
   `hasLineFormula_locallyConstant` to every algebraically closed `Ω` with `IsUnit (ℓ : Ω)`,
   giving `H^0(ℙ¹_Ω, ℤ/ℓ) ≃+ ZMod ℓ`, `H^2(ℙ¹_Ω, ℤ/ℓ) ≃+ ZMod ℓ`, vanishing elsewhere, and
   finiteness of `TotalH` on `𝔸¹_Ω` and any charted (e.g., smooth proper) scheme over `Spec Ω`.
3. **Locally constant test rings, perfection invariance, and separable closure**: `IsTest` for
   `LocallyConstant X K`, `isReduced_eq_zero_of_forall_mem_prime`,
   `PrimeSpectrum (LocallyConstant X K) ≃ₜ X`, idempotent evaluation `evalLocConst`,
   `testSpec Ω (PerfectClosure K p) ≅ testSpec Ω K`, `Field.IsC1` permanence, and pointwise
   surjectivity of `testSpec Ω (SeparableClosure K') ⟶ testSpec Ω K'`.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4, Tome 3*, LNM **305**, Springer, 1973.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. **33**, Princeton Univ. Press, 1980.
* J.-P. Serre, *Galois Cohomology*, Springer Monographs in Mathematics, Springer, 1997.
-/

public section
noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped _root_.AlgebraicGeometry.Scheme

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### Section 1: Exact `TestRing` ↔ `TestOver Ω` Comparison Bridge -/

section TestOverBridge

variable {Ω : Type} [CommRing Ω]


end TestOverBridge

/-! ### Section 2: Characteristic-Free `ℙ¹_Ω` Cohomology and `GoodPairs` Finiteness -/

section ProjLineAndFiniteness

private theorem exists_algClosed_common_extension_over (F k₁ k₂ : Type) [Field F] [Field k₁]
    [Field k₂] [Algebra F k₁] [Algebra F k₂] :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L), Nonempty (k₁ →+* L) ∧ Nonempty (k₂ →+* L) := by
  classical
  let b₁ := Module.Basis.ofVectorSpace F k₁; let b₂ := Module.Basis.ofVectorSpace F k₂
  have hne {K : Type} [Field K] [Algebra F K] {ι : Type} (b : Module.Basis ι F K) :
      (b.repr (1 : K)).support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h ↦
    one_ne_zero (b.repr.injective (h.trans (map_zero _).symm))
  have : Nontrivial (TensorProduct F k₁ k₂) :=
    ⟨⟨(b₁.tensorProduct b₂) ((hne b₁).choose, (hne b₂).choose), 0, (b₁.tensorProduct b₂).ne_zero _⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct F k₁ k₂)
  let Q := TensorProduct F k₁ k₂ ⧸ m; let _ : Field Q := Ideal.Quotient.field m
  let L := AlgebraicClosure Q; let q := (algebraMap Q L).comp (Ideal.Quotient.mk m)
  exact ⟨L, inferInstance, inferInstance,
    ⟨q.comp (Algebra.TensorProduct.includeLeftRingHom : k₁ →+* TensorProduct F k₁ k₂)⟩,
    ⟨q.comp (Algebra.TensorProduct.includeRight (R := F) (A := k₁) (B := k₂)).toRingHom⟩⟩

private theorem charP_of_prime_eq_zero_local {R : Type*} [CommRing R] [Nontrivial R]
    {p : ℕ} (hp : Nat.Prime p) (h : (p : R) = 0) : CharP R p :=
  (hp.eq_one_or_self_of_dvd _ (ringChar.dvd h)).elim
    (fun h1 ↦ absurd h1 (CharP.char_ne_one R (ringChar R))) (· ▸ ringChar.charP R)

private theorem exists_algClosed_common_extension {k₁ k₂ : Type} [Field k₁] [Field k₂]
    (hchar : ringChar k₁ = ringChar k₂) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L), Nonempty (k₁ →+* L) ∧ Nonempty (k₂ →+* L) := by
  by_cases h0 : ringChar k₁ = 0
  · have : CharP k₁ 0 := h0 ▸ ringChar.charP k₁
    have : CharP k₂ 0 := (hchar.symm.trans h0) ▸ ringChar.charP k₂
    have := CharP.charP_to_charZero k₁; have := CharP.charP_to_charZero k₂
    exact exists_algClosed_common_extension_over ℚ k₁ k₂
  · have hp : Nat.Prime (ringChar k₁) := (CharP.char_is_prime_or_zero k₁ _).resolve_right h0
    let p := ringChar k₁; have : Fact p.Prime := ⟨hp⟩; have : CharP k₁ p := ringChar.charP k₁
    have : CharP k₂ p := charP_of_prime_eq_zero_local hp (by
      have : CharP k₂ (ringChar k₂) := ringChar.charP k₂
      rw [show p = ringChar k₂ from hchar]; exact CharP.cast_eq_zero k₂ _)
    let _ := ZMod.algebra k₁ p; let _ := ZMod.algebra k₂ p
    exact exists_algClosed_common_extension_over (ZMod p) k₁ k₂


end ProjLineAndFiniteness

/-! ### Section 3: Native `TestRing` Field Cohomology (Tsen–Brauer and Kummer) -/

section FieldTestCohomology


/-- In a reduced commutative ring, an element lying in every prime ideal is zero. -/
theorem isReduced_eq_zero_of_forall_mem_prime {B : Type*} [CommRing B] [IsReduced B]
    {a : B} (h : ∀ P : PrimeSpectrum B, a ∈ P.asIdeal) : a = 0 :=
  IsReduced.eq_zero a (show a ∈ nilradical B by
    rw [nilradical_eq_sInf]; exact Ideal.mem_sInf.mpr fun I hI ↦ h ⟨I, hI⟩)

/-- For profinite `X` and a field `K`, `PrimeSpectrum (LocallyConstant X K) ≃ₜ X`. -/
@[expose] def primeSpectrumLocallyConstantHomeo (X K : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [Field K] :
    PrimeSpectrum (LocallyConstant X K) ≃ₜ X := by
  classical
  have : ZeroDimensionalSpace X := inferInstance
  have hchar_mul (U V : Set X) (hU : IsClopen U) (hV : IsClopen V) :
      LocallyConstant.charFn K hU * LocallyConstant.charFn K hV =
        LocallyConstant.charFn K (hU.inter hV) := by
    ext x; by_cases hxU : x ∈ U <;> by_cases hxV : x ∈ V <;>
      simp [LocallyConstant.coe_charFn, Set.indicator, hxU, hxV]
  have hchar_compl (U : Set X) (hU : IsClopen U) :
      LocallyConstant.charFn K hU + LocallyConstant.charFn K hU.compl = 1 := by
    ext x; by_cases hxU : x ∈ U <;> simp [LocallyConstant.coe_charFn, Set.indicator, hxU]
  let S (P : PrimeSpectrum (LocallyConstant X K)) :=
    {U : TopologicalSpace.Clopens X // LocallyConstant.charFn K U.isClopen ∉ P.asIdeal}
  have hne (P : PrimeSpectrum (LocallyConstant X K)) : (⋂ U : S P, (U.1 : Set X)).Nonempty := by
    have : Nonempty (S P) := ⟨⟨⊤, by
      have h1 : LocallyConstant.charFn K isClopen_univ = (1 : LocallyConstant X K) := by
        ext x; simp [LocallyConstant.coe_charFn]
      exact h1.symm ▸ P.isPrime.one_notMem⟩⟩
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_ ?_
      (fun U ↦ U.1.isClopen.isClosed.isCompact) (fun U ↦ U.1.isClopen.isClosed)
    · intro U V
      refine ⟨⟨U.1 ⊓ V.1, ?_⟩, Set.inter_subset_left, Set.inter_subset_right⟩
      rw [← hchar_mul U.1 V.1 U.1.isClopen V.1.isClopen]; exact P.isPrime.mul_notMem U.2 V.2
    · intro U; by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : LocallyConstant.charFn K U.1.isClopen = 0 := by
        ext x; have : x ∉ (U.1 : Set X) := by rw [hempty]; exact Set.notMem_empty x
        simp [LocallyConstant.coe_charFn, Set.indicator, this]
      exact U.2 (h0 ▸ P.asIdeal.zero_mem)
  let toX (P : PrimeSpectrum (LocallyConstant X K)) : X := (hne P).some
  have hmem_iff (P : PrimeSpectrum (LocallyConstant X K)) (U : Set X) (hU : IsClopen U) :
      toX P ∈ U ↔ LocallyConstant.charFn K hU ∉ P.asIdeal :=
    ⟨fun hmem hP ↦ Set.mem_iInter.mp (hne P).some_mem ⟨⟨Uᶜ, hU.compl⟩, fun hPc ↦
        P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
          (hchar_compl U hU ▸ P.asIdeal.add_mem hP hPc))⟩ hmem,
      fun hnot ↦ Set.mem_iInter.mp (hne P).some_mem ⟨⟨U, hU⟩, hnot⟩⟩
  let ofX (x : X) : PrimeSpectrum (LocallyConstant X K) :=
    ⟨RingHom.ker (LocallyConstant.evalRingHom x),
      RingHom.ker_isPrime (LocallyConstant.evalRingHom (Y := K) x)⟩
  exact
    { toFun := toX
      invFun := ofX
      left_inv := fun P ↦ PrimeSpectrum.ext <| le_antisymm
        (fun f hf ↦ by
          have hU := f.isLocallyConstant.isClopen_fiber 0
          have hmul : f * LocallyConstant.charFn K hU = 0 := by
            ext x; by_cases hx : f x = 0 <;> simp [LocallyConstant.coe_charFn, Set.indicator, hx]
          exact (P.isPrime.mem_or_mem (hmul ▸ P.asIdeal.zero_mem)).resolve_right
            ((hmem_iff P _ hU).mp hf))
        (fun f hf ↦ by
          change f (toX P) = 0; by_contra hne0
          have hU := f.isLocallyConstant.isClopen_fiber (f (toX P))
          have hmul : LocallyConstant.charFn K hU =
              (LocallyConstant.const X (f (toX P))⁻¹ * LocallyConstant.charFn K hU) * f := by
            ext x; by_cases hx : f x = f (toX P) <;>
              simp [LocallyConstant.coe_charFn, Set.indicator, hx, inv_mul_cancel₀ hne0]
          exact ((hmem_iff P _ hU).mp rfl) (hmul ▸ P.asIdeal.mul_mem_left _ hf))
      right_inv := fun x ↦ by
        by_contra hne'
        obtain ⟨U, hU, hxU, hnot⟩ := exists_isClopen_of_totally_separated hne'
        have h1 : LocallyConstant.charFn K hU x ≠ 0 := (hmem_iff (ofX x) U hU).mp hxU
        exact h1 (by simp [LocallyConstant.coe_charFn, Set.indicator, Set.notMem_of_mem_compl hnot])
      continuous_toFun := isTopologicalBasis_isClopen.continuous_iff.mpr fun U hU ↦ by
        have heq : toX ⁻¹' U = PrimeSpectrum.basicOpen (LocallyConstant.charFn K hU) := by
          ext P; exact hmem_iff P U hU
        rw [heq]; exact (PrimeSpectrum.basicOpen _).isOpen
      continuous_invFun := PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr <| by
        rintro _ ⟨f, rfl⟩
        have heq : ofX ⁻¹' PrimeSpectrum.basicOpen f = f ⁻¹' {0}ᶜ := by
          ext x
          change f ∉ RingHom.ker (LocallyConstant.evalRingHom (Y := K) x) ↔ f x ≠ 0
          rfl
        rw [heq]; exact (f.isLocallyConstant.isClosed_fiber 0).isOpen_compl }

theorem primeSpectrumLocallyConstantHomeo_symm_asIdeal (X K : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [Field K] (x : X) :
    ((primeSpectrumLocallyConstantHomeo X K).symm x).asIdeal =
      RingHom.ker (LocallyConstant.evalRingHom (Y := K) x) := rfl

/-- Underlying idempotent sum evaluating a locally constant function on `PrimeSpectrum B`. -/
@[expose] def evalLocConstFun {Ω K B : Type} [CommRing Ω] [Field K] [Algebra Ω K]
    [CommRing B] [Algebra Ω B] (α : K →ₐ[Ω] B) (f : LocallyConstant (PrimeSpectrum B) K) : B :=
  let _ := Classical.propDecidable
  ∑ c ∈ f.range_finite.toFinset,
    (PrimeSpectrum.isIdempotentElemEquivClopens (R := B).symm
      ⟨f ⁻¹' {c}, f.isLocallyConstant.isClopen_fiber c⟩).1 * α c

theorem evalLocConstFun_sub_mem {Ω K B : Type} [CommRing Ω] [Field K] [Algebra Ω K]
    [CommRing B] [Algebra Ω B] (α : K →ₐ[Ω] B)
    (f : LocallyConstant (PrimeSpectrum B) K) (P : PrimeSpectrum B) :
    evalLocConstFun α f - α (f P) ∈ P.asIdeal := by
  classical
  let c₀ := f P
  have hc₀ : c₀ ∈ f.range_finite.toFinset := f.range_finite.mem_toFinset.mpr ⟨P, rfl⟩
  let e (c : K) := PrimeSpectrum.isIdempotentElemEquivClopens (R := B).symm
    ⟨f ⁻¹' {c}, f.isLocallyConstant.isClopen_fiber c⟩
  have he (c : K) : P ∈ PrimeSpectrum.basicOpen (e c).1 ↔ f P = c := by
    have h := PrimeSpectrum.basicOpen_isIdempotentElemEquivClopens_symm
      (⟨f ⁻¹' {c}, f.isLocallyConstant.isClopen_fiber c⟩ :
        TopologicalSpace.Clopens (PrimeSpectrum B))
    exact (SetLike.ext_iff.mp h P).trans Iff.rfl
  have h0 : (e c₀).1 * α c₀ - α c₀ ∈ P.asIdeal := by
    have hmul : (e c₀).1 * ((e c₀).1 - 1) = 0 := by rw [mul_sub, mul_one, (e c₀).2, sub_self]
    have h1 : (e c₀).1 - 1 ∈ P.asIdeal :=
      (P.isPrime.mem_or_mem (hmul ▸ P.asIdeal.zero_mem)).resolve_left ((he c₀).mpr rfl)
    simpa [sub_mul] using P.asIdeal.mul_mem_right (α c₀) h1
  have hsplit : evalLocConstFun α f - α c₀ =
      ((e c₀).1 * α c₀ - α c₀) + ∑ c ∈ f.range_finite.toFinset.erase c₀, (e c).1 * α c := by
    unfold evalLocConstFun
    rw [← Finset.add_sum_erase _ _ hc₀]; ring
  rw [hsplit]
  refine P.asIdeal.add_mem h0 (P.asIdeal.sum_mem fun c hc ↦ P.asIdeal.mul_mem_right (α c) ?_)
  exact not_not.mp fun hnot ↦ Finset.ne_of_mem_erase hc ((he c).mp hnot).symm

/-- Evaluation of locally constant `K`-valued functions on `PrimeSpectrum B` into a reduced
`Ω`-algebra `B` along `α : K →ₐ[Ω] B`, via idempotent lifting. -/
@[expose] def evalLocConst {Ω K B : Type} [CommRing Ω] [Field K] [Algebra Ω K]
    [CommRing B] [Algebra Ω B] [IsReduced B] (α : K →ₐ[Ω] B) :
    LocallyConstant (PrimeSpectrum B) K →ₐ[Ω] B where
  toFun := evalLocConstFun α
  map_one' := sub_eq_zero.mp <| isReduced_eq_zero_of_forall_mem_prime fun P ↦ by
    simpa using evalLocConstFun_sub_mem α 1 P
  map_mul' f g := sub_eq_zero.mp <| isReduced_eq_zero_of_forall_mem_prime fun P ↦ by
    have h1 := evalLocConstFun_sub_mem α (f * g) P
    have h2 := evalLocConstFun_sub_mem α f P; have h3 := evalLocConstFun_sub_mem α g P
    have heq : evalLocConstFun α (f * g) - evalLocConstFun α f * evalLocConstFun α g =
        (evalLocConstFun α (f * g) - α (f P) * α (g P)) -
          (evalLocConstFun α f - α (f P)) * evalLocConstFun α g -
          α (f P) * (evalLocConstFun α g - α (g P)) := by ring
    rw [heq]; exact P.asIdeal.sub_mem (P.asIdeal.sub_mem (by simpa using h1)
      (P.asIdeal.mul_mem_right _ h2)) (P.asIdeal.mul_mem_left _ h3)
  map_zero' := sub_eq_zero.mp <| isReduced_eq_zero_of_forall_mem_prime fun P ↦ by
    simpa using evalLocConstFun_sub_mem α 0 P
  map_add' f g := sub_eq_zero.mp <| isReduced_eq_zero_of_forall_mem_prime fun P ↦ by
    have h1 := evalLocConstFun_sub_mem α (f + g) P
    have h2 := evalLocConstFun_sub_mem α f P; have h3 := evalLocConstFun_sub_mem α g P
    have heq : evalLocConstFun α (f + g) - (evalLocConstFun α f + evalLocConstFun α g) =
        (evalLocConstFun α (f + g) - (α (f P) + α (g P))) -
          (evalLocConstFun α f - α (f P)) - (evalLocConstFun α g - α (g P)) := by ring
    rw [heq]; exact P.asIdeal.sub_mem (P.asIdeal.sub_mem (by simpa using h1) h2) h3
  commutes' a := sub_eq_zero.mp <| isReduced_eq_zero_of_forall_mem_prime fun P ↦ by
    simpa [AlgHom.commutes] using evalLocConstFun_sub_mem α (algebraMap Ω _ a) P


/-- Subgroup `ℓ • G` of `ℓ`-multiples in an additive commutative group `G`. -/
abbrev nsmulRange (G : Type*) [AddCommGroup G] (ℓ : ℕ) : AddSubgroup G :=
  (AddMonoidHom.mk' (fun x : G ↦ ℓ • x) fun _ _ ↦ nsmul_add _ _ _).range


end FieldTestCohomology

end PaperLib.AlgebraicGeometry.Cohomology.Etale

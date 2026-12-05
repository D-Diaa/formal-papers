/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.Algebra.Homology.SpectralSequence.SerreClass
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Existence
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
public import TauCeti.AlgebraicTopology.SerreClass.PowerTorsion
public import TauCeti.AlgebraicTopology.SerreClass.Torsion
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.Topology.Homotopy.HomotopyGroup.Product

/-!
# Arlettaz Power-Map Hurewicz Injectivity and Rational Milnor–Moore for H-Spaces

For a homotopy-commutative H-space `(X, e, μ)`, the power map `[k] : X ⟶ X` acts as `a ↦ a ^ k` on
`πₘ(X, e)` (`m ≥ 1`), while higher-weight fiber/base homology terms of the Whitehead tower
`X⟨n - 1⟩ → X` in degrees `≤ n + 1` are killed by a power of `∏_{w=2}^{n+1}(X - k^w)`. Evaluating
at `k` yields `D(k, n) = ∏_{w=2}^{n+1}(k - k^w)`: for prime `r > n + 1` a primitive root mod `r`
makes `D(k, n)` invertible in `ZMod r` and `ℤ_{(r)}`, whereas `r ≤ n + 1` forces `r ∣ D(k, n)`;
over `ℚ`, `k = 2` makes `D(2, n) ≠ 0`, yielding rational Milnor–Moore injectivity into the
weight-1 (`ψ₂ = 2`) eigenspace and rational even vanishing under standard Lean axioms.

## Main definitions

* `eigenweightDiscriminant`, `higherWeightPoly`, `IntLocalizedAtPrime`, `isKilledByPolyPower`,
  `HasPowerWeightAnnihilation`, `rationalWeightOneEigenspace`, `primePredTorsionSubgroup`,
  `smoothTorsionSubgroup`, `largePrimeTorsionSubgroup`, `largePrimeQuotientEquiv`,
  `largePrimeEmbeddingOfCoprimeKer`, `HomotopyCommHSpace`, `HomotopyCommHSpace.powerMap`,
  `whiteheadHurewiczEquiv`, `kerHurewiczEquivKerCoverProj`, `largePrimeHurewiczEmbedding`.

## Main results

* `exists_isCoprime_eigenweightDiscriminant`, `eigenweightDiscriminant_two_ne_zero`,
  `dvd_eigenweightDiscriminant_of_le`, `spectralSequence_edge_ker_isKilledByPolyPower`,
  `ker_comp_hasPowerWeightAnnihilation_of_exactChain`,
  `injective_baseChange_localized_of_powerWeight`, `injective_baseChange_rat_of_powerWeight`,
  `isAddTorsion_of_rationalWeightOneEigenspace_eq_bot`,
  `finite_of_fg_of_rationalWeightOneEigenspace_eq_bot`,
  `HomotopyCommHSpace.homotopyGroupMap_powerMap`,
  `singularHomologyIntMap_powerMap_hurewiczIntHom`,
  `hurewiczIntHom_eq_nConnectedCoverProj_comp_whiteheadHurewiczEquiv`.

## References

* D. Arlettaz, K-Theory **6** (1992), 347–361.
* J. W. Milnor and J. C. Moore, Ann. of Math. (2) **81** (1965), 211–264.
* J.-P. Serre, Ann. of Math. (2) **58** (1953), 258–294.
* G. W. Whitehead, *Elements of Homotopy Theory*, Springer, 1978.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 4.2–4.3.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Polynomial TauCeti
open scoped BigOperators TensorProduct Topology Topology.Homotopy

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz

universe u v

/-! ### 1. Vandermonde / Primitive-Root Unit Lemma and Fermat Sharpness -/

/-- The eigenweight Vandermonde discriminant `∏_{w=2}^{n+1} (k - k^w)`. -/
def eigenweightDiscriminant (k : ℤ) (n : ℕ) : ℤ := ∏ w ∈ Finset.Icc 2 (n + 1), (k - k ^ w)

/-- The higher-eigenweight annihilator polynomial `∏_{w=2}^{n+1} (X - k^w) ∈ ℤ[X]`. -/
@[expose] def higherWeightPoly (k : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∏ w ∈ Finset.Icc 2 (n + 1), (Polynomial.X - Polynomial.C (k ^ w))

/-- Evaluating `higherWeightPoly k n` at `k` recovers `eigenweightDiscriminant k n`. -/
@[simp] theorem eval_higherWeightPoly (k : ℤ) (n : ℕ) :
    (higherWeightPoly k n).eval k = eigenweightDiscriminant k n := by
  simp [higherWeightPoly, eigenweightDiscriminant, Polynomial.eval_prod]

/-- The multiplicative submonoid `{m : ℤ | ¬ (r : ℤ) ∣ m}` complementary to `(r)`. -/
def intPrimeCompl (r : ℕ) [hr : Fact r.Prime] : Submonoid ℤ where
  carrier := {m : ℤ | ¬ (r : ℤ) ∣ m}
  one_mem' h := (Nat.prime_iff_prime_int.mp hr.out).not_isUnit (isUnit_of_dvd_one h)
  mul_mem' ha hb hab := ((Nat.prime_iff_prime_int.mp hr.out).dvd_or_dvd hab).elim ha hb

/-- The localization `ℤ_{(r)}` of `ℤ` at a prime `r`. -/
abbrev IntLocalizedAtPrime (r : ℕ) [Fact r.Prime] : Type := Localization (intPrimeCompl r)

/-- `IntLocalizedAtPrime r` is the localization of `ℤ` at `Ideal.span {(r : ℤ)}`. -/
theorem isLocalization_atPrime_intLocalizedAtPrime (r : ℕ) [Fact r.Prime]
    [(Ideal.span ({(r : ℤ)} : Set ℤ)).IsPrime] :
    IsLocalization.AtPrime (IntLocalizedAtPrime r) (Ideal.span ({(r : ℤ)} : Set ℤ)) := by
  have heq : intPrimeCompl r = (Ideal.span ({(r : ℤ)} : Set ℤ)).primeCompl := by
    ext m
    simp [intPrimeCompl, Ideal.mem_span_singleton]
  rw [IsLocalization.AtPrime, ← heq]
  infer_instance

/-- An integer whose reduction mod a prime `r` is a unit is coprime to `r` in `ℤ`. -/
theorem isCoprime_of_isUnit_zmod {r : ℕ} [hr : Fact r.Prime] {m : ℤ}
    (hm : IsUnit (m : ZMod r)) : IsCoprime m (r : ℤ) := by
  have hndvd : ¬ (r : ℤ) ∣ m := fun hd ↦
    not_isUnit_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd m r).mpr hd ▸ hm)
  exact ((Nat.prime_iff_prime_int.mp hr.out).coprime_iff_not_dvd.mpr hndvd).symm

/-- **Primitive-Root Unit Lemma (mod `r`).** For prime `r > n + 1`, a primitive root mod `r`
lifts to `1 ≤ k < r` with `eigenweightDiscriminant k n` a unit in `ZMod r`. -/
theorem exists_nat_isUnit_eigenweightDiscriminant_zmod {r : ℕ} [hr : Fact r.Prime] {n : ℕ}
    (h : n + 1 < r) :
    ∃ k : ℕ, 1 ≤ k ∧ k < r ∧ IsUnit ((eigenweightDiscriminant k n : ℤ) : ZMod r) := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
  have hord : orderOf g = r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hr.out]
  refine ⟨(g : ZMod r).val, Nat.pos_of_ne_zero fun h0 ↦ g.ne_zero ((ZMod.val_eq_zero _).mp h0),
    ZMod.val_lt (g : ZMod r), ?_⟩
  rw [isUnit_iff_ne_zero]
  simp only [eigenweightDiscriminant, Int.cast_prod, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
    ZMod.natCast_zmod_val, Finset.prod_ne_zero_iff]
  intro w hw hzero
  rw [Finset.mem_Icc] at hw
  have hfac : (g : ZMod r) * (1 - (g : ZMod r) ^ (w - 1)) = 0 := by
    rw [mul_sub, mul_one, ← pow_succ', show w - 1 + 1 = w by omega]
    exact hzero
  have hgpow : g ^ (w - 1) = 1 := Units.ext <| by
    simpa using (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left g.ne_zero)).symm
  have hle : r - 1 ≤ w - 1 := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one hgpow)
  omega

/-- **Vandermonde / Primitive-Root Unit Lemma (over `ℤ`, `ZMod r`, and `ℤ_{(r)}`).** -/
theorem exists_isCoprime_eigenweightDiscriminant {r : ℕ} [hr : Fact r.Prime] {n : ℕ}
    (h : n + 1 < r) :
    ∃ k : ℕ, 1 ≤ k ∧ k < r ∧
      IsCoprime (eigenweightDiscriminant k n) (r : ℤ) ∧
      IsUnit ((eigenweightDiscriminant k n : ℤ) : ZMod r) ∧
      IsUnit (algebraMap ℤ (IntLocalizedAtPrime r) (eigenweightDiscriminant k n)) := by
  obtain ⟨k, hk1, hkr, hu⟩ := exists_nat_isUnit_eigenweightDiscriminant_zmod (r := r) h
  have hndvd : ¬ (r : ℤ) ∣ eigenweightDiscriminant k n := fun hd ↦
    not_isUnit_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hd ▸ hu)
  exact ⟨k, hk1, hkr, isCoprime_of_isUnit_zmod hu, hu,
    IsLocalization.map_units (IntLocalizedAtPrime r) (⟨_, hndvd⟩ : intPrimeCompl r)⟩

/-- For any integer `k` with `|k| > 1`, `eigenweightDiscriminant k n ≠ 0`. -/
theorem eigenweightDiscriminant_ne_zero_of_one_lt_abs {k : ℤ} (hk : 1 < |k|) (n : ℕ) :
    eigenweightDiscriminant k n ≠ 0 := by
  rw [eigenweightDiscriminant, Finset.prod_ne_zero_iff]
  intro w hw hzero
  have habs : |k| = |k| ^ w := by rw [← abs_pow, ← sub_eq_zero.mp hzero]
  have hpow : |k| ^ 2 ≤ |k| ^ w := pow_le_pow_right₀ (by omega) (Finset.mem_Icc.mp hw).1
  nlinarith

/-- Over `ℚ`, `k = 2` makes `∏_{w=2}^{n+1} (2 - 2^w)` nonzero (invertible in `ℚ`). -/
theorem eigenweightDiscriminant_two_ne_zero (n : ℕ) : eigenweightDiscriminant 2 n ≠ 0 :=
  eigenweightDiscriminant_ne_zero_of_one_lt_abs (by norm_num) n

/-- **Fermat Sharpness.** Whenever `r ≤ n + 1` for prime `r`, `r ∣ eigenweightDiscriminant k n`. -/
theorem dvd_eigenweightDiscriminant_of_le {r : ℕ} [hr : Fact r.Prime] {n : ℕ}
    (h : r ≤ n + 1) (k : ℤ) : (r : ℤ) ∣ eigenweightDiscriminant k n := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, eigenweightDiscriminant, Int.cast_prod]
  refine Finset.prod_eq_zero (i := r) (Finset.mem_Icc.mpr ⟨hr.out.two_le, h⟩) ?_
  simp only [Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]

/-- Whenever `r ≤ n + 1` for prime `r`, `eigenweightDiscriminant k n` is never a unit mod `r`. -/
theorem not_isUnit_eigenweightDiscriminant_zmod_of_le {r : ℕ} [Fact r.Prime] {n : ℕ}
    (h : r ≤ n + 1) (k : ℤ) : ¬ IsUnit ((eigenweightDiscriminant k n : ℤ) : ZMod r) := by
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr (dvd_eigenweightDiscriminant_of_le h k)]
  exact not_isUnit_zero

/-! ### 2. Polynomial-Power Serre Class, Spectral Sequences, and Eigenweight Engine -/

/-- The Serre class on `ModuleCat ℤ[X]` of modules annihilated by some power of `P ∈ ℤ[X]`. -/
@[expose] def isKilledByPolyPower (P : Polynomial ℤ) :
    ObjectProperty (ModuleCat.{u} (Polynomial ℤ)) :=
  fun M ↦ ∃ m : ℕ, ∀ x : M, (P ^ m) • x = 0

/-- `ℤ[X]`-modules annihilated by a power of `P` form a Serre class in `ModuleCat ℤ[X]`. -/
instance isSerreClass_isKilledByPolyPower (P : Polynomial ℤ) :
    (isKilledByPolyPower.{u} P).IsSerreClass where
  exists_zero := ⟨ModuleCat.of (Polynomial ℤ) PUnit,
    ModuleCat.isZero_iff_subsingleton.mpr inferInstance, ⟨0, fun _ ↦ Subsingleton.elim _ _⟩⟩
  prop_of_mono {M N} f hf hN := by
    obtain ⟨m, hm⟩ := hN
    exact ⟨m, fun x ↦ (ModuleCat.mono_iff_injective f).1 hf (by rw [map_smul, hm, map_zero])⟩
  prop_of_epi {M N} f hf hM := by
    obtain ⟨m, hm⟩ := hM
    refine ⟨m, fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective f).1 hf y
    rw [← map_smul, hm, map_zero]
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    obtain ⟨m₁, hm₁⟩ := h₁
    obtain ⟨m₃, hm₃⟩ := h₃
    refine ⟨m₁ + m₃, fun x₂ ↦ ?_⟩
    obtain ⟨x₁, hx₁⟩ := (ShortComplex.moduleCat_exact_iff S).1 hS.exact ((P ^ m₃) • x₂)
      (by rw [map_smul, hm₃])
    rw [pow_add, mul_smul, ← hx₁, ← map_smul, hm₁, map_zero]

/-- Spectral-sequence terms in `isKilledByPolyPower (higherWeightPoly k n)` persist to later
pages via `CategoryTheory.SpectralSequence.prop_page_X_of_le`. -/
theorem spectralSequence_page_isKilledByPolyPower_of_le {κ : Type*} {c : ℤ → ComplexShape κ}
    {r₀ : ℤ} (E : SpectralSequence (ModuleCat.{u} (Polynomial ℤ)) c r₀) (k : ℤ) (n : ℕ)
    {r : ℤ} (hr : r₀ ≤ r) {pq : κ}
    (h : isKilledByPolyPower (higherWeightPoly k n) ((E.page r).X pq)) (r' : ℤ) (hrr' : r ≤ r') :
    isKilledByPolyPower (higherWeightPoly k n) ((E.page r' (hr.trans hrr')).X pq) :=
  E.prop_page_X_of_le (isKilledByPolyPower (higherWeightPoly k n)) hr h r' hrr'

private def spectralSequenceStepProj {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence (ModuleCat.{u} (Polynomial ℤ)) c r₀) {s : ℤ} (hs : r₀ ≤ s) (pq₀ : κ)
    (hout : ((E.page s hs).sc pq₀).g = 0) :
    (E.page s hs).X pq₀ ⟶ (E.page (s + 1) (hs.trans (Int.le_add_one le_rfl))).X pq₀ :=
  have : IsIso ((E.page s hs).sc pq₀).iCycles := ((E.page s hs).sc pq₀).isIso_iCycles hout
  inv ((E.page s hs).sc pq₀).iCycles ≫ ((E.page s hs).sc pq₀).homologyπ ≫
    (E.iso s (s + 1) pq₀ rfl hs).hom

private theorem spectralSequenceStepProj_ker_isKilledByPolyPower {κ : Type*}
    {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence (ModuleCat.{u} (Polynomial ℤ)) c r₀) (P : Polynomial ℤ)
    {s : ℤ} (hs : r₀ ≤ s) (pq₀ : κ) (hout : ((E.page s hs).sc pq₀).g = 0)
    (hin : ((E.page s hs).sc pq₀).f = 0 ∨ isKilledByPolyPower P ((E.page s hs).sc pq₀).X₁) :
    isKilledByPolyPower P (ModuleCat.of (Polynomial ℤ)
      (LinearMap.ker (spectralSequenceStepProj E hs pq₀ hout).hom)) := by
  let S := (E.page s hs).sc pq₀
  have : IsIso S.iCycles := S.isIso_iCycles hout
  have hker_le : LinearMap.ker (spectralSequenceStepProj E hs pq₀ hout).hom ≤
      LinearMap.range S.f.hom := fun x hx ↦ by
    have hπ : S.homologyπ (inv S.iCycles x) = 0 :=
      (ModuleCat.mono_iff_injective (E.iso s (s + 1) pq₀ rfl hs).hom).1 inferInstance <| by
        simpa [spectralSequenceStepProj, S] using hx
    have hex := ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ) S.homologyIsCokernel
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex (inv S.iCycles x) hπ
    refine ⟨y, ?_⟩
    have h2 : S.iCycles (S.toCycles y) = x := by
      rw [hy]
      change (inv S.iCycles ≫ S.iCycles) x = x
      simp
    exact (show S.iCycles (S.toCycles y) = S.f y by
      change (S.toCycles ≫ S.iCycles) y = S.f y
      rw [ShortComplex.toCycles_i]).symm.trans h2
  rcases hin with hf0 | ⟨m, hm⟩
  · exact ⟨0, fun x ↦ Subtype.ext <| by
      obtain ⟨y, hy⟩ := hker_le x.2
      simp [show (x : (E.page s hs).X pq₀) = 0 by
        rw [← hy, hf0]
        rfl]⟩
  · exact ⟨m, fun x ↦ Subtype.ext <| by
      obtain ⟨y, hy⟩ := hker_le x.2
      change (P ^ m) • (x : (E.page s hs).X pq₀) = 0
      rw [← hy, ← map_smul, hm y, map_zero]⟩

/-- **Spectral-Sequence Edge Kernel Annihilation.** If outgoing differentials vanish on `r ≤ s < r'`
and incoming sources on page `r` lie in `isKilledByPolyPower P`, there is an epimorphism
`(E.page r).X pq₀ ⟶ (E.page r').X pq₀` with kernel in `isKilledByPolyPower P`. -/
theorem spectralSequence_edge_ker_isKilledByPolyPower {κ : Type*} {c : ℤ → ComplexShape κ}
    {r₀ : ℤ} (E : SpectralSequence (ModuleCat.{u} (Polynomial ℤ)) c r₀) (P : Polynomial ℤ)
    {r : ℤ} (hr : r₀ ≤ r) (pq₀ : κ) (r' : ℤ) (hrr' : r ≤ r')
    (hout : ∀ s (hs : r ≤ s), s < r' → ((E.page s (hr.trans hs)).sc pq₀).g = 0)
    (hin : ∀ s, r ≤ s → s < r' →
      (c s).Rel ((c s).prev pq₀) pq₀ → isKilledByPolyPower P ((E.page r).X ((c s).prev pq₀))) :
    ∃ π : (E.page r).X pq₀ ⟶ (E.page r' (hr.trans hrr')).X pq₀,
      Epi π ∧ isKilledByPolyPower P (ModuleCat.of (Polynomial ℤ) (LinearMap.ker π.hom)) := by
  induction r', hrr' using Int.leInduction with
  | base => exact ⟨𝟙 _, inferInstance,
      ⟨0, fun x ↦ Subtype.ext (by
        rw [pow_zero, one_smul]
        exact x.2)⟩⟩
  | succ r' hrr' ih =>
    obtain ⟨π₁, _, ⟨m₁, hm₁⟩⟩ := ih
      (fun s hs hlt ↦ hout s hs (by omega)) (fun s hs hlt hrel ↦ hin s hs (by omega) hrel)
    have hout' := hout r' hrr' (by omega)
    let π₂ := spectralSequenceStepProj E (hr.trans hrr') pq₀ hout'
    have : IsIso ((E.page r' (hr.trans hrr')).sc pq₀).iCycles :=
      ((E.page r' (hr.trans hrr')).sc pq₀).isIso_iCycles hout'
    have : Epi π₂ := by
      dsimp only [π₂, spectralSequenceStepProj]
      infer_instance
    have hin' : ((E.page r' (hr.trans hrr')).sc pq₀).f = 0 ∨
        isKilledByPolyPower P ((E.page r' (hr.trans hrr')).sc pq₀).X₁ := by
      by_cases hrel : (c r').Rel ((c r').prev pq₀) pq₀
      · exact Or.inr (E.prop_page_X_of_le (isKilledByPolyPower P) hr
          (hin r' hrr' (by omega) hrel) r' hrr')
      · exact Or.inl ((E.page r' (hr.trans hrr')).shape _ _ hrel)
    obtain ⟨m₂, hm₂⟩ := spectralSequenceStepProj_ker_isKilledByPolyPower E P
      (hr.trans hrr') pq₀ hout' hin'
    refine ⟨π₁ ≫ π₂, epi_comp _ _, ⟨m₁ + m₂, fun x ↦ Subtype.ext ?_⟩⟩
    have hstep : π₁ ((P ^ m₂) • x.1) = 0 := by
      rw [map_smul]
      exact congrArg Subtype.val (hm₂ ⟨π₁ x.1, x.2⟩)
    simpa [pow_add, mul_smul] using congrArg Subtype.val (hm₁ ⟨(P ^ m₂) • x.1, hstep⟩)

/-! #### Algebraic Power-Weight Annihilation, Exact Chains, and Scalar-`k` Reduction -/

/-- A `ℤ`-module `A` with endomorphism `ψ` satisfies **power-weight annihilation** at `(k, n)` if
some power of `∏_{w=2}^{n+1} (ψ - k^w · id)` annihilates `A`. -/
@[expose] def HasPowerWeightAnnihilation {A : Type u} [AddCommGroup A] [Module ℤ A]
    (ψ : Module.End ℤ A) (k : ℤ) (n : ℕ) : Prop :=
  ∃ m : ℕ, ∀ x : A, ((Polynomial.aeval ψ (higherWeightPoly k n)) ^ m) x = 0

/-- Intertwining `ℤ`-linear maps commute with polynomial evaluations of endomorphisms. -/
theorem comp_aeval_eq_aeval_comp {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B]
    [Module ℤ B] {ψA : Module.End ℤ A} {ψB : Module.End ℤ B} (f : A →ₗ[ℤ] B)
    (hf : f.comp ψA = ψB.comp f) (P : Polynomial ℤ) :
    f.comp (Polynomial.aeval ψA P) = (Polynomial.aeval ψB P).comp f := by
  obtain rfl := Subsingleton.elim ‹Module ℤ A› (AddCommGroup.toIntModule A)
  obtain rfl := Subsingleton.elim ‹Module ℤ B› (AddCommGroup.toIntModule B)
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  | monomial d a =>
    have hpow : f.comp (ψA ^ d) = (ψB ^ d).comp f := by
      induction d with
      | zero =>
        ext x
        rfl
      | succ d ih =>
        ext x
        have h1 := LinearMap.congr_fun ih (ψA x)
        have h2 := LinearMap.congr_fun hf x
        simp only [pow_succ, mul_apply_eq_comp, LinearMap.comp_apply] at h1 h2 ⊢
        rw [h1, h2]
    ext x
    simp only [Polynomial.aeval_monomial, LinearMap.comp_apply, mul_apply_eq_comp,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
    rw [map_zsmul]
    exact congrArg (a • ·) (LinearMap.congr_fun hpow x)

/-- Evaluating a polynomial on `k • id` yields scalar multiplication by `P.eval k`. -/
theorem aeval_zsmul_id {A : Type*} [AddCommGroup A] [Module ℤ A] (k : ℤ) (P : Polynomial ℤ)
    (x : A) :
    Polynomial.aeval (k • (LinearMap.id : Module.End ℤ A)) P x = (P.eval k) • x := by
  obtain rfl := Subsingleton.elim ‹Module ℤ A› (AddCommGroup.toIntModule A)
  rw [show k • (LinearMap.id : Module.End ℤ A) = algebraMap ℤ (Module.End ℤ A) k from
    (Algebra.algebraMap_eq_smul_one k).symm, Polynomial.aeval_algebraMap_apply,
    Algebra.algebraMap_eq_smul_one]
  rfl

/-- Power-weight annihilation descends along equivariant surjections. -/
theorem HasPowerWeightAnnihilation.of_surjective {A B : Type*} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B] {ψA : Module.End ℤ A} {ψB : Module.End ℤ B} {k : ℤ} {n : ℕ}
    (hA : HasPowerWeightAnnihilation ψA k n) (f : A →ₗ[ℤ] B) (hfsurj : Function.Surjective f)
    (hf : f.comp ψA = ψB.comp f) : HasPowerWeightAnnihilation ψB k n := by
  obtain ⟨m, hm⟩ := hA
  refine ⟨m, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hfsurj y
  have hx := LinearMap.congr_fun (comp_aeval_eq_aeval_comp f hf ((higherWeightPoly k n) ^ m)) x
  simp only [map_pow, LinearMap.comp_apply] at hx
  rw [← hx, hm x, map_zero]

/-- Power-weight annihilation is preserved by exact sequences `A → B → C` of equivariant maps. -/
theorem HasPowerWeightAnnihilation.of_exact {A B C : Type*} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B] [AddCommGroup C] [Module ℤ C]
    {ψA : Module.End ℤ A} {ψB : Module.End ℤ B} {ψC : Module.End ℤ C}
    {k : ℤ} {n : ℕ} (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (hex : Function.Exact f g)
    (hf : f.comp ψA = ψB.comp f) (hg : g.comp ψB = ψC.comp g)
    (hA : HasPowerWeightAnnihilation ψA k n) (hC : HasPowerWeightAnnihilation ψC k n) :
    HasPowerWeightAnnihilation ψB k n := by
  obtain ⟨mA, hmA⟩ := hA
  obtain ⟨mC, hmC⟩ := hC
  refine ⟨mA + mC, fun b ↦ ?_⟩
  have hg' := LinearMap.congr_fun (comp_aeval_eq_aeval_comp g hg ((higherWeightPoly k n) ^ mC)) b
  simp only [map_pow, LinearMap.comp_apply] at hg'
  obtain ⟨a, ha⟩ := (hex _).mp (by rw [hg', hmC (g b)])
  have hf' := LinearMap.congr_fun (comp_aeval_eq_aeval_comp f hf ((higherWeightPoly k n) ^ mA)) a
  simp only [map_pow, LinearMap.comp_apply] at hf'
  rw [pow_add, mul_apply_eq_comp, ← ha, ← hf', hmA a, map_zero]

/-- **Filtered-Kernel Annihilation.** A finite ascending filtration `0 = F 0 ≤ … ≤ F L = ⊤` whose
successive subquotients satisfy `HasPowerWeightAnnihilation` implies it on `A`. -/
theorem HasPowerWeightAnnihilation.of_filtration {A : Type*} [AddCommGroup A] [Module ℤ A]
    (ψ : Module.End ℤ A) (k : ℤ) (n : ℕ) (L : ℕ) (F : ℕ → Submodule ℤ A)
    (hF0 : F 0 = ⊥) (hFL : F L = ⊤)
    (hstep : ∀ j < L, ∃ m : ℕ, ∀ x ∈ F (j + 1),
      ((Polynomial.aeval ψ (higherWeightPoly k n)) ^ m) x ∈ F j) :
    HasPowerWeightAnnihilation ψ k n := by
  have hsub : ∀ i ≤ L, ∃ m : ℕ, ∀ x ∈ F i,
      ((Polynomial.aeval ψ (higherWeightPoly k n)) ^ m) x = 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨0, fun x hx ↦ by
        rw [hF0, Submodule.mem_bot] at hx
        simp [hx]⟩
    | succ i ih =>
      intro hi
      obtain ⟨m₁, hm₁⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨m₂, hm₂⟩ := hstep i hi
      exact ⟨m₁ + m₂, fun x hx ↦ by
        rw [pow_add, mul_apply_eq_comp]
        exact hm₁ _ (hm₂ x hx)⟩
  obtain ⟨m, hm⟩ := hsub L le_rfl
  exact ⟨m, fun x ↦ hm x (by
    rw [hFL]
    trivial)⟩

/-- **Exact-Chain Kernel Annihilation.** For a finite chain `A 0 → … → A L` of equivariant maps
with `ker (f j) ≤ range (d j)` and `D j` satisfying `HasPowerWeightAnnihilation`, the kernel of
the composite `A 0 → A L` satisfies `HasPowerWeightAnnihilation`. -/
theorem ker_comp_hasPowerWeightAnnihilation_of_exactChain {L : ℕ}
    (A : ℕ → Type u) [∀ j, AddCommGroup (A j)] [∀ j, Module ℤ (A j)]
    (ψ : ∀ j, Module.End ℤ (A j))
    (f : ∀ j, A j →ₗ[ℤ] A (j + 1)) (hf : ∀ j < L, (f j).comp (ψ j) = (ψ (j + 1)).comp (f j))
    (D : ℕ → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module ℤ (D j)]
    (ψD : ∀ j, Module.End ℤ (D j))
    (d : ∀ j, D j →ₗ[ℤ] A j) (hd : ∀ j < L, (d j).comp (ψD j) = (ψ j).comp (d j))
    (hex : ∀ j < L, LinearMap.ker (f j) ≤ LinearMap.range (d j))
    (k : ℤ) (n : ℕ) (hD : ∀ j < L, HasPowerWeightAnnihilation (ψD j) k n) :
    ∃ (comp : A 0 →ₗ[ℤ] A L),
      comp.comp (ψ 0) = (ψ L).comp comp ∧
      ∃ m : ℕ, ∀ x ∈ LinearMap.ker comp,
        ((Polynomial.aeval (ψ 0) (higherWeightPoly k n)) ^ m) x = 0 := by
  induction L with
  | zero => exact ⟨LinearMap.id, rfl, 0, fun x hx ↦ by simpa using hx⟩
  | succ L ih =>
    obtain ⟨comp', hcomp', m', hm'⟩ := ih
      (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hd j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hex j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hD j (Nat.lt_succ_of_lt hj))
    refine ⟨(f L).comp comp', by
      rw [LinearMap.comp_assoc, hcomp', ← LinearMap.comp_assoc, hf L (Nat.lt_succ_self L),
        LinearMap.comp_assoc], ?_⟩
    obtain ⟨mL, hmL⟩ := hD L (Nat.lt_succ_self L)
    refine ⟨m' + mL, fun x hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := hex L (Nat.lt_succ_self L) (by simpa using hx)
    have hD' := LinearMap.congr_fun (comp_aeval_eq_aeval_comp (d L)
      (hd L (Nat.lt_succ_self L)) ((higherWeightPoly k n) ^ mL)) y
    have hC' := LinearMap.congr_fun
      (comp_aeval_eq_aeval_comp comp' hcomp' ((higherWeightPoly k n) ^ mL)) x
    simp only [map_pow, LinearMap.comp_apply] at hD' hC'
    rw [pow_add, mul_apply_eq_comp]
    exact hm' _ (by rw [LinearMap.mem_ker, hC', ← hy, ← hD', hmL y, map_zero])

/-- **Weight-1 Scalar Reduction.** If `ψ = k • id` on `K` satisfies `HasPowerWeightAnnihilation`,
then `K` lies in `AddCommGrpCat.isKilledBySomePower (eigenweightDiscriminant k n).natAbs`. -/
theorem isKilledBySomePower_of_weightOne {K : Type u} [AddCommGroup K] [Module ℤ K] {k : ℤ} {n : ℕ}
    (h : HasPowerWeightAnnihilation (k • (LinearMap.id : Module.End ℤ K)) k n) :
    ∃ m : ℕ, (∀ x : K, ((eigenweightDiscriminant k n) ^ m) • x = 0) ∧
      AddCommGrpCat.isKilledBySomePower (eigenweightDiscriminant k n).natAbs
        (AddCommGrpCat.of K) := by
  obtain rfl := Subsingleton.elim ‹Module ℤ K› (AddCommGroup.toIntModule K)
  obtain ⟨m, hm⟩ := h
  have hkill : ∀ x : K, ((eigenweightDiscriminant k n) ^ m) • x = 0 := fun x ↦ by
    have h1 := hm x
    rwa [← map_pow, aeval_zsmul_id, Polynomial.eval_pow, eval_higherWeightPoly] at h1
  refine ⟨m, hkill, (AddCommGrpCat.prop_isKilledBySomePower_iff _ _).mpr ⟨m, fun x ↦ ?_⟩⟩
  rcases Int.natAbs_eq (eigenweightDiscriminant k n) with hpos | hneg
  · rw [← hpos]
    exact hkill x
  · rw [show ((eigenweightDiscriminant k n).natAbs : ℤ) = -eigenweightDiscriminant k n by omega,
      neg_pow, mul_smul, hkill x, smul_zero]

private theorem injective_baseChange_localization {R : Type*} [CommRing R] (S : Submonoid R)
    (L : Type*) [CommRing L] [Algebra R L] [IsLocalization S L]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : M →ₗ[R] N) {D : R} (hD : ∀ x ∈ LinearMap.ker h, D • x = 0)
    (hu : IsUnit (algebraMap R L D)) : Function.Injective (h.baseChange L) := by
  have : Module.Flat R L := IsLocalization.flat L S
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_baseChange_of_flat, eq_bot_iff]
  intro t ht
  rw [Submodule.mem_bot]
  obtain ⟨u, hu'⟩ := hu
  have hkill : (u : L) • t = 0 := by
    obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp ht
    rw [← map_smul, hu']
    have h1 : ∀ w : L ⊗[R] LinearMap.ker h, algebraMap R L D • w = 0 := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul s x =>
        rw [TensorProduct.smul_tmul', algebraMap_smul, TensorProduct.smul_tmul,
          show D • x = 0 from Subtype.ext (hD x.1 x.2), TensorProduct.tmul_zero]
      | add w₁ w₂ hw₁ hw₂ => rw [smul_add, hw₁, hw₂, add_zero]
    rw [h1 z, map_zero]
  rw [← one_smul L t, ← Units.inv_mul u, mul_smul, hkill, smul_zero]

/-- **Algebraic Kernel Coprime Annihilation and `ℤ_{(r)}`-Localized Injectivity.** For a `ℤ`-linear
map `h : M →ₗ[ℤ] N` and prime `r > n + 1`, if `ker h` satisfies weight-1 power-weight annihilation
for all `1 ≤ k < r`, then `ker h` is killed by an integer coprime to `r`, `h ⊗ ℤ_{(r)}` is
injective, and `h` is injective on `r`-power torsion. -/
theorem injective_baseChange_localized_of_powerWeight {M N : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (h : M →ₗ[ℤ] N) {r n : ℕ} [hr : Fact r.Prime] (hgt : n + 1 < r)
    (hfil : ∀ k : ℕ, 1 ≤ k → k < r →
      HasPowerWeightAnnihilation ((k : ℤ) • (LinearMap.id : Module.End ℤ (LinearMap.ker h))) k n) :
    (∃ D : ℤ, IsCoprime D (r : ℤ) ∧ ∀ x ∈ LinearMap.ker h, D • x = 0) ∧
      Function.Injective (h.baseChange (IntLocalizedAtPrime r)) ∧
      Set.InjOn h (TauCeti.pPowerTorsion r ℤ M) := by
  obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
  obtain ⟨k, hk1, hkr, hcop, _, hunit⟩ := exists_isCoprime_eigenweightDiscriminant (r := r) hgt
  obtain ⟨m, hkill, _⟩ := isKilledBySomePower_of_weightOne (hfil k hk1 hkr)
  have hDcop : IsCoprime ((eigenweightDiscriminant k n) ^ m) (r : ℤ) := hcop.pow_left
  have hDkill : ∀ x ∈ LinearMap.ker h, ((eigenweightDiscriminant k n) ^ m) • x = 0 := fun x hx ↦
    congrArg Subtype.val (hkill ⟨x, hx⟩)
  refine ⟨⟨(eigenweightDiscriminant k n) ^ m, hDcop, hDkill⟩,
    injective_baseChange_localization (intPrimeCompl r) (IntLocalizedAtPrime r) h hDkill
      (by
        rw [map_pow]
        exact hunit.pow m), ?_⟩
  intro x hx y hy hxy
  have hDm := hDkill (x - y) (by rw [LinearMap.mem_ker, map_sub, hxy, sub_self])
  obtain ⟨j, hj⟩ := TauCeti.mem_pPowerTorsion_iff.mp ((TauCeti.pPowerTorsion r ℤ M).sub_mem hx hy)
  obtain ⟨a, b, hab⟩ := hDcop.pow_right (n := j)
  have hj' : ((r : ℤ) ^ j) • (x - y) = 0 := by
    rw [← Nat.cast_pow, natCast_zsmul]
    exact hj
  refine sub_eq_zero.mp ?_
  rw [← one_smul ℤ (x - y), ← hab, add_smul, mul_smul, mul_smul, hDm, hj',
    smul_zero, smul_zero, add_zero]

/-- The weight-1 primitive eigenspace `{y ∈ ℚ ⊗[ℤ] N | (ψ₂ ⊗ ℚ)(y) = 2 • y}`. -/
def rationalWeightOneEigenspace {N : Type*} [AddCommGroup N] [Module ℤ N] (ψ₂ : Module.End ℤ N) :
    Submodule ℚ (ℚ ⊗[ℤ] N) :=
  LinearMap.ker (ψ₂.baseChange ℚ - (2 : ℚ) • LinearMap.id)

/-- Membership in `rationalWeightOneEigenspace ψ₂` means `(ψ₂ ⊗ ℚ) y = 2 • y`. -/
theorem mem_rationalWeightOneEigenspace_iff {N : Type*} [AddCommGroup N] [Module ℤ N]
    (ψ₂ : Module.End ℤ N) (y : ℚ ⊗[ℤ] N) :
    y ∈ rationalWeightOneEigenspace ψ₂ ↔ ψ₂.baseChange ℚ y = (2 : ℚ) • y := by
  simp [rationalWeightOneEigenspace, sub_eq_zero]

/-- **Algebraic Rational Base-Change Injectivity.** For a `ℤ`-linear map `h : M →ₗ[ℤ] N`, if
`ker h` satisfies weight-1 power-weight annihilation at `k = 2`, then `ker h` is torsion and
`h ⊗ ℚ : ℚ ⊗[ℤ] M →ₗ[ℚ] ℚ ⊗[ℤ] N` is injective. -/
theorem injective_baseChange_rat_of_powerWeight {M N : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (h : M →ₗ[ℤ] N) (n : ℕ)
    (hfil : HasPowerWeightAnnihilation ((2 : ℤ) • (LinearMap.id : Module.End ℤ (LinearMap.ker h)))
      2 n) : IsAddTorsion (LinearMap.ker h) ∧ Function.Injective (h.baseChange ℚ) := by
  obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
  obtain ⟨m, hkill, hpow⟩ := isKilledBySomePower_of_weightOne hfil
  have hne := eigenweightDiscriminant_two_ne_zero n
  have htor : IsAddTorsion (LinearMap.ker h) :=
    (AddCommGrpCat.prop_isTorsion_iff _).mp
      (AddCommGrpCat.isKilledBySomePower_le_isTorsion (Int.natAbs_ne_zero.mpr hne) _ hpow)
  have hunit : IsUnit (algebraMap ℤ ℚ ((eigenweightDiscriminant 2 n) ^ m)) :=
    isUnit_iff_ne_zero.mpr (by
      rw [map_pow]
      exact pow_ne_zero m (by simp [hne]))
  exact ⟨htor, injective_baseChange_localization (nonZeroDivisors ℤ) ℚ h
    (fun x hx ↦ congrArg Subtype.val (hkill ⟨x, hx⟩)) hunit⟩

/-- If `h : M →ₗ[ℤ] N` intertwines `2 • id` with `ψ₂`, `h ⊗ ℚ` lands in
`rationalWeightOneEigenspace ψ₂`. -/
theorem range_baseChange_rat_le_weightOneEigenspace {M N : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (h : M →ₗ[ℤ] N) (ψ₂ : Module.End ℤ N)
    (hcomm : ∀ x : M, ψ₂ (h x) = (2 : ℤ) • h x) :
    LinearMap.range (h.baseChange ℚ) ≤ rationalWeightOneEigenspace ψ₂ := by
  obtain rfl := Subsingleton.elim ‹Module ℤ N› (AddCommGroup.toIntModule N)
  rintro _ ⟨t, rfl⟩
  rw [mem_rationalWeightOneEigenspace_iff]
  induction t using TensorProduct.inductionOn with
  | tmul q x =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hcomm, ← TensorProduct.smul_tmul,
      show (2 : ℤ) • q = (2 : ℚ) • q by simp [zsmul_eq_mul], ← TensorProduct.smul_tmul']
  | add t₁ t₂ ht₁ ht₂ => simp only [map_add, ht₁, ht₂, smul_add]

/-- **Algebraic Rational Even Vanishing.** If `h ⊗ ℚ` is injective and `rationalWeightOneEigenspace
ψ₂ = ⊥`, then `M` is torsion. -/
theorem isAddTorsion_of_rationalWeightOneEigenspace_eq_bot {M N : Type*} [AddCommGroup M]
    [Module ℤ M] [AddCommGroup N] [Module ℤ N] (h : M →ₗ[ℤ] N) (ψ₂ : Module.End ℤ N)
    (hinj : Function.Injective (h.baseChange ℚ))
    (hcomm : ∀ x : M, ψ₂ (h x) = (2 : ℤ) • h x)
    (hzero : rationalWeightOneEigenspace ψ₂ = ⊥) : IsAddTorsion M := by
  obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
  rw [TauCeti.isAddTorsion_iff_subsingleton_rat_tensorProduct]
  have hmem : ∀ c : ℚ ⊗[ℤ] M, h.baseChange ℚ c = 0 := fun c ↦ by
    have hm := range_baseChange_rat_le_weightOneEigenspace h ψ₂ hcomm ⟨c, rfl⟩
    rwa [hzero, Submodule.mem_bot] at hm
  exact ⟨fun a b ↦ hinj (by rw [hmem a, hmem b])⟩

/-- Under the same vanishing hypothesis, `AddGroup.FG M` implies `Finite M`. -/
theorem finite_of_fg_of_rationalWeightOneEigenspace_eq_bot {M N : Type*} [AddCommGroup M]
    [Module ℤ M] [AddCommGroup N] [Module ℤ N] [AddGroup.FG M] (h : M →ₗ[ℤ] N)
    (ψ₂ : Module.End ℤ N) (hinj : Function.Injective (h.baseChange ℚ))
    (hcomm : ∀ x : M, ψ₂ (h x) = (2 : ℤ) • h x)
    (hzero : rationalWeightOneEigenspace ψ₂ = ⊥) : Finite M := by
  obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
  have : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.mpr inferInstance
  exact Module.finite_of_fg_torsion M (isAddTorsion_iff_isTorsion_int.mp
    (isAddTorsion_of_rationalWeightOneEigenspace_eq_bot h ψ₂ hinj hcomm hzero))

/-! ### 3. Prime-Cut Splitting of Finite Abelian Groups -/

/-- Elements of `A` annihilated by a positive integer whose prime factors all satisfy `P`. -/
def primePredTorsionSubgroup (A : Type*) [AddCommGroup A] (P : ℕ → Prop) : AddSubgroup A where
  carrier := {x : A | ∃ m : ℕ, 0 < m ∧ (∀ p : ℕ, p.Prime → p ∣ m → P p) ∧ m • x = 0}
  zero_mem' := ⟨1, Nat.one_pos, fun _ hp h1 ↦ absurd h1 hp.not_dvd_one, smul_zero 1⟩
  add_mem' := by
    rintro x y ⟨m₁, hm₁, hp₁, hx⟩ ⟨m₂, hm₂, hp₂, hy⟩
    refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, fun p hp hd ↦
      (hp.dvd_mul.mp hd).elim (hp₁ p hp) (hp₂ p hp), ?_⟩
    rw [smul_add, mul_comm m₁ m₂, mul_smul, hx, smul_zero, zero_add,
      mul_comm m₂ m₁, mul_smul, hy, smul_zero]
  neg_mem' := by
    rintro x ⟨m, hm, hp, hx⟩
    exact ⟨m, hm, hp, by rw [smul_neg, hx, neg_zero]⟩

/-- The `≤ N`-smooth torsion subgroup of `A`. -/
abbrev smoothTorsionSubgroup (A : Type*) [AddCommGroup A] (N : ℕ) : AddSubgroup A :=
  primePredTorsionSubgroup A (· ≤ N)

/-- The `> N`-primary torsion subgroup of `A`. -/
abbrev largePrimeTorsionSubgroup (A : Type*) [AddCommGroup A] (N : ℕ) : AddSubgroup A :=
  primePredTorsionSubgroup A (N < ·)

private theorem exists_smooth_rough_factorization (N : ℕ) :
    ∀ k : ℕ, 0 < k → ∃ S L : ℕ, k = S * L ∧ 0 < S ∧ 0 < L ∧
      (∀ p : ℕ, p.Prime → p ∣ S → p ≤ N) ∧ (∀ p : ℕ, p.Prime → p ∣ L → N < p) := by
  intro k
  induction k using Nat.strong_induction_on with | ind k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1
      exact ⟨1, 1, rfl, Nat.one_pos, Nat.one_pos,
        fun _ hp h1 ↦ absurd h1 hp.not_dvd_one, fun _ hp h1 ↦ absurd h1 hp.not_dvd_one⟩
    · set p₀ := k.minFac
      have hp : p₀.Prime := Nat.minFac_prime hk1
      obtain ⟨q, hq⟩ := Nat.minFac_dvd k
      have hqpos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by
        simp [h0] at hq
        omega
      obtain ⟨S, L, hSL, hSpos, hLpos, hSp, hLp⟩ := ih q (by
        have := hp.one_lt
        nlinarith) hqpos
      by_cases hle : p₀ ≤ N
      · exact ⟨p₀ * S, L, by rw [hq, hSL, mul_assoc], Nat.mul_pos hp.pos hSpos, hLpos,
          fun p hpp hdp ↦ (hpp.dvd_mul.mp hdp).elim
            (fun h ↦ (Nat.prime_dvd_prime_iff_eq hpp hp).mp h ▸ hle) (hSp p hpp), hLp⟩
      · exact ⟨S, p₀ * L, by
          rw [hq, hSL]
          ring, hSpos, Nat.mul_pos hp.pos hLpos, hSp,
          fun p hpp hdp ↦ (hpp.dvd_mul.mp hdp).elim
            (fun h ↦ by
              have := (Nat.prime_dvd_prime_iff_eq hpp hp).mp h
              omega) (hLp p hpp)⟩

/-- For finite `A`, `largePrimeTorsionSubgroup A N ≃+ A ⧸ smoothTorsionSubgroup A N`. -/
def largePrimeQuotientEquiv (A : Type*) [AddCommGroup A] [Finite A] (N : ℕ) :
    largePrimeTorsionSubgroup A N ≃+ A ⧸ smoothTorsionSubgroup A N := by
  refine AddEquiv.ofBijective ((QuotientAddGroup.mk' (smoothTorsionSubgroup A N)).comp
    (largePrimeTorsionSubgroup A N).subtype) ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    have hsub : (QuotientAddGroup.mk (x.1 - y.1) : A ⧸ smoothTorsionSubgroup A N) = 0 := by
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      exact hxy
    obtain ⟨m₁, _, hp₁, h1⟩ := (QuotientAddGroup.eq_zero_iff (x.1 - y.1)).mp hsub
    obtain ⟨m₂, _, hp₂, h2⟩ := (largePrimeTorsionSubgroup A N).sub_mem x.2 y.2
    have hcop : Nat.Coprime m₁ m₂ := Nat.coprime_of_dvd fun p hp hd₁ hd₂ ↦ by
      have := hp₁ p hp hd₁
      have := hp₂ p hp hd₂
      omega
    exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
      (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero h2)))
  · intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (smoothTorsionSubgroup A N) q
    obtain ⟨S, L, hcard, hSpos, hLpos, hSp, hLp⟩ :=
      exists_smooth_rough_factorization N (Nat.card A) Nat.card_pos
    have hcop : Nat.Coprime S L := Nat.coprime_of_dvd fun p hp hdS hdL ↦ by
      have := hSp p hp hdS
      have := hLp p hp hdL
      omega
    have hbez : (1 : ℤ) = (S : ℤ) * Nat.gcdA S L + (L : ℤ) * Nat.gcdB S L := by
      simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab S L
    have hSL : (S * L) • a = 0 :=
      hcard ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard a)
    let aL : A := ((S : ℤ) * Nat.gcdA S L) • a
    let aS : A := ((L : ℤ) * Nat.gcdB S L) • a
    have hkill : ∀ (u v : ℕ) (c : ℤ), (u * v) • a = 0 → v • (((u : ℤ) * c) • a) = 0 :=
      fun u v c huv ↦ by
        rw [← natCast_zsmul, smul_smul, show (v : ℤ) * ((u : ℤ) * c) = c * ((u * v : ℕ) : ℤ) by
          push_cast
          ring, mul_smul, natCast_zsmul, huv, smul_zero]
    have haS0 : (QuotientAddGroup.mk aS : A ⧸ smoothTorsionSubgroup A N) = 0 :=
      (QuotientAddGroup.eq_zero_iff aS).mpr ⟨S, hSpos, hSp, hkill L S _ (mul_comm S L ▸ hSL)⟩
    refine ⟨⟨aL, ⟨L, hLpos, hLp, hkill S L _ hSL⟩⟩, ?_⟩
    change (QuotientAddGroup.mk aL : A ⧸ smoothTorsionSubgroup A N) = QuotientAddGroup.mk a
    rw [show a = aL + aS by rw [← one_smul ℤ a, hbez, add_smul],
      QuotientAddGroup.mk_add, haS0, add_zero]

/-- Maps `largePrimeTorsionSubgroup A N` into `AddCommGroup.torsion B` along `h : A →+ B`. -/
def largePrimeEmbeddingOfCoprimeKer {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (h : A →+ B) (N : ℕ) : largePrimeTorsionSubgroup A N →+ AddCommGroup.torsion B where
  toFun x := ⟨h x.1, by
    obtain ⟨m, hm, _, hmx⟩ := x.2
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, by rw [← map_nsmul, hmx, map_zero]⟩⟩
  map_zero' := Subtype.ext (map_zero h)
  map_add' x y := Subtype.ext (map_add h x.1 y.1)

/-- Injectivity of `largePrimeEmbeddingOfCoprimeKer` under coprime kernel annihilation for primes
`r > N`. -/
theorem largePrimeEmbeddingOfCoprimeKer_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (h : A →+ B) (N : ℕ)
    (hker : ∀ r : ℕ, r.Prime → N < r → ∃ D : ℤ, IsCoprime D (r : ℤ) ∧ ∀ x ∈ h.ker, D • x = 0) :
    Function.Injective (largePrimeEmbeddingOfCoprimeKer h N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext
  have hxker : x.1 ∈ h.ker := congrArg Subtype.val hx
  obtain ⟨m, _, hmp, hmx⟩ := x.2
  by_contra hne
  have hrp : (addOrderOf x.1).minFac.Prime :=
    Nat.minFac_prime fun h1 ↦ hne (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  have hrdvd : (addOrderOf x.1).minFac ∣ addOrderOf x.1 := Nat.minFac_dvd _
  obtain ⟨D, hDcop, hDkill⟩ :=
    hker _ hrp (hmp _ hrp (dvd_trans hrdvd (addOrderOf_dvd_of_nsmul_eq_zero hmx)))
  have hDabs : D.natAbs • x.1 = 0 := by
    have hz := hDkill x.1 hxker
    rcases Int.natAbs_eq D with hpos | hneg
    · rw [← natCast_zsmul, ← hpos]
      exact hz
    · rw [← natCast_zsmul, show (D.natAbs : ℤ) = -D by omega, neg_smul, hz, neg_zero]
  exact (Nat.prime_iff_prime_int.mp hrp).not_isUnit (hDcop.isUnit_of_dvd'
    (Int.natCast_dvd.mpr (dvd_trans hrdvd (addOrderOf_dvd_of_nsmul_eq_zero hDabs))) (dvd_refl _))

/-! ### 4. Homotopy-Commutative H-Spaces and `nConnectedCover` Factorization -/

/-- A **homotopy-commutative H-space** structure on `X`: a continuous binary multiplication
`μ : X × X → X` with strict two-sided unit `basepoint` and `μ ∘ prodSwap ≃ μ`.
The power-map lemmas in this file use only the unital H-space structure. -/
structure HomotopyCommHSpace (X : TopCat.{u}) where
  /-- The basepoint / strict two-sided unit. -/
  basepoint : X
  /-- Continuous H-space multiplication `μ : X × X → X`. -/
  mul : C(X × X, X)
  /-- Left unit law `μ(e, x) = x`. -/
  mul_basepoint_left : ∀ x : X, mul (basepoint, x) = x
  /-- Right unit law `μ(x, e) = x`. -/
  mul_basepoint_right : ∀ x : X, mul (x, basepoint) = x
  /-- Homotopy commutativity `μ ∘ prodSwap ≃ μ`. -/
  homotopy_comm : ContinuousMap.Homotopic (mul.comp ContinuousMap.prodSwap) mul

namespace HomotopyCommHSpace

/-- Every commutative topological monoid canonically defines a `HomotopyCommHSpace`. -/
def ofCommMonoid (X : Type u) [TopologicalSpace X] [CommMonoid X] [ContinuousMul X] :
    HomotopyCommHSpace (TopCat.of X) where
  basepoint := 1
  mul := ⟨fun p ↦ p.1 * p.2, continuous_mul⟩
  mul_basepoint_left := one_mul
  mul_basepoint_right := mul_one
  homotopy_comm := by
    rw [show (⟨fun p : X × X ↦ p.1 * p.2, continuous_mul⟩ : C(X × X, X)).comp
      ContinuousMap.prodSwap = ⟨fun p : X × X ↦ p.1 * p.2, continuous_mul⟩ by
        ext ⟨a, b⟩
        exact mul_comm b a]

/-- The `k`-th power map `[k] : X ⟶ X`, defined by `[0](x) = e` and `[k + 1](x) = μ(x, [k](x))`. -/
def powerMap {X : TopCat.{u}} (H : HomotopyCommHSpace X) : ℕ → (X ⟶ X)
  | 0 => TopCat.ofHom (ContinuousMap.const X H.basepoint)
  | k + 1 => TopCat.ofHom (H.mul.comp ((ContinuousMap.id X).prodMk (H.powerMap k).hom))

/-- Every power map preserves the H-space basepoint. -/
@[simp]
theorem powerMap_basepoint {X : TopCat.{u}} (H : HomotopyCommHSpace X) (k : ℕ) :
    H.powerMap k H.basepoint = H.basepoint := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change H.mul (H.basepoint, H.powerMap k H.basepoint) = H.basepoint
    rw [ih, H.mul_basepoint_left]

/-- Pointwise H-space product multiplies induced maps on positive homotopy groups. -/
theorem homotopyGroupMap_mul_prodMk {X : TopCat.{u}} (H : HomotopyCommHSpace X) {Y N : Type*}
    [TopologicalSpace Y] [DecidableEq N] [Nonempty N] {y : Y} (f g : C(Y, X))
    (hf : f y = H.basepoint) (hg : g y = H.basepoint) (a : HomotopyGroup N Y y) :
    HomotopyGroup.map (H.mul.comp (f.prodMk g)) (by simp [hf, hg, H.mul_basepoint_left]) a =
      HomotopyGroup.map f hf a * HomotopyGroup.map g hg a := by
  let μfg : C(Y × Y, X) := H.mul.comp ((f.comp ContinuousMap.fst).prodMk (g.comp ContinuousMap.snd))
  have hμfg : μfg (y, y) = H.basepoint := by simp [μfg, hf, hg, H.mul_basepoint_left]
  have hleft : HomotopyGroup.map μfg hμfg (HomotopyGroup.prod 1 a) = HomotopyGroup.map g hg a := by
    induction a using Quotient.inductionOn with | h q =>
      rw [← HomotopyGroup.mk_const_eq_one, HomotopyGroup.prod_mk, HomotopyGroup.map_mk,
        HomotopyGroup.map_mk]
      exact congrArg _ (GenLoop.ext _ _ fun t ↦ by
        simp [μfg, GenLoop.map_apply, hf, H.mul_basepoint_left])
  have hright : HomotopyGroup.map μfg hμfg (HomotopyGroup.prod a 1) = HomotopyGroup.map f hf a := by
    induction a using Quotient.inductionOn with | h p =>
      rw [← HomotopyGroup.mk_const_eq_one, HomotopyGroup.prod_mk, HomotopyGroup.map_mk,
        HomotopyGroup.map_mk]
      exact congrArg _ (GenLoop.ext _ _ fun t ↦ by
        simp [μfg, GenLoop.map_apply, hg, H.mul_basepoint_right])
  let diag : C(Y, Y × Y) := (ContinuousMap.id Y).prodMk (ContinuousMap.id Y)
  have hdiag0 : diag y = (y, y) := rfl
  have hdiag : HomotopyGroup.map diag hdiag0 a = HomotopyGroup.prod a a := by
    induction a using Quotient.inductionOn with | h p =>
      rw [HomotopyGroup.map_mk, HomotopyGroup.prod_mk]
      exact congrArg _ (GenLoop.ext _ _ fun t ↦
        (GenLoop.map_apply diag hdiag0 p t).trans (GenLoop.prod_apply p p t).symm)
  calc HomotopyGroup.map (H.mul.comp (f.prodMk g)) (by simp [hf, hg, H.mul_basepoint_left]) a
      = HomotopyGroup.map (μfg.comp diag) (by simpa [diag] using hμfg) a :=
        HomotopyGroup.map_congr (by
          ext z
          rfl) _ _ a
    _ = HomotopyGroup.map μfg hμfg (HomotopyGroup.map diag hdiag0 a) :=
        (HomotopyGroup.map_comp_apply μfg hμfg diag hdiag0 a).symm
    _ = HomotopyGroup.map f hf a * HomotopyGroup.map g hg a := by
        rw [hdiag, ← hright, ← hleft, ← HomotopyGroup.map_mul, ← HomotopyGroup.prod_mul,
          mul_one, one_mul]

/-- **Power-Map Action on Homotopy Groups.** For `m ≥ 1`, `(H.powerMap k)_* a = a ^ k`. -/
theorem homotopyGroupMap_powerMap {X : TopCat.{u}} (H : HomotopyCommHSpace X) {m : ℕ} [NeZero m]
    (k : ℕ) (a : π_ m X H.basepoint) :
    HomotopyGroup.map (H.powerMap k).hom (H.powerMap_basepoint k) a = a ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    induction a using Quotient.inductionOn with | h p =>
      rw [HomotopyGroup.map_mk, ← HomotopyGroup.mk_const_eq_one]
      exact congrArg _ (GenLoop.ext _ _ fun t ↦ by
        rw [GenLoop.map_apply]
        rfl)
  | succ k ih =>
    calc HomotopyGroup.map (H.powerMap (k + 1)).hom (H.powerMap_basepoint (k + 1)) a
        = HomotopyGroup.map (H.mul.comp ((ContinuousMap.id X).prodMk (H.powerMap k).hom))
            (by simp [H.powerMap_basepoint, H.mul_basepoint_left]) a :=
            HomotopyGroup.map_congr rfl _ _ a
      _ = HomotopyGroup.map (ContinuousMap.id X) (y := H.basepoint) rfl a *
            HomotopyGroup.map (H.powerMap k).hom (H.powerMap_basepoint k) a :=
            H.homotopyGroupMap_mul_prodMk (ContinuousMap.id X) (H.powerMap k).hom
              rfl (H.powerMap_basepoint k) a
      _ = a * a ^ k := congrArg₂ (· * ·) (HomotopyGroup.map_id_apply a) ih
      _ = a ^ (k + 1) := (pow_succ' a k).symm

end HomotopyCommHSpace

/-! #### Singular Homology and Whitehead-Cover Factorization -/

/-- Integral singular homology `Hₙ(X; ℤ)` as a `ModuleCat ℤ` object. -/
abbrev singularHomologyInt (n : ℕ) (X : TopCat.{0}) : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X

/-- The `ℤ`-linear map `Hₙ(f; ℤ) : Hₙ(X; ℤ) →ₗ[ℤ] Hₙ(Y; ℤ)` induced by `f : X ⟶ Y`. -/
@[expose] def singularHomologyIntMap (n : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    singularHomologyInt n X →ₗ[ℤ] singularHomologyInt n Y :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f).hom

/-- The integral Hurewicz homomorphism `π_{m+2}(X, x) →ₗ[ℤ] H_{m+2}(X; ℤ)` as a `ℤ`-linear map. -/
def hurewiczIntLinearMap (X : TopCat.{0}) (x : X) (m : ℕ) :
    Additive (π_ (m + 2) X x) →ₗ[ℤ] singularHomologyInt (m + 2) X where
  toFun := HomotopyGroup.hurewiczIntHom X x (m + 1)
  map_add' := map_add _
  map_smul' c a := by
    rw [RingHom.id_apply, map_zsmul]
    simpa only [Int.cast_id] using
      (Int.cast_smul_eq_zsmul ℤ c (HomotopyGroup.hurewiczIntHom X x (m + 1) a)).symm

/-- **Unconditional H-Space Power-Map Intertwining.** `(H.powerMap k)_*` acts as `k • -` on the
image of `hurewiczIntHom`. -/
theorem singularHomologyIntMap_powerMap_hurewiczIntHom {X : TopCat.{0}} (H : HomotopyCommHSpace X)
    (m k : ℕ) (a : Additive (π_ (m + 2) X H.basepoint)) :
    singularHomologyIntMap (m + 2) (H.powerMap k)
        (HomotopyGroup.hurewiczIntHom X H.basepoint (m + 1) a) =
      (k : ℤ) • HomotopyGroup.hurewiczIntHom X H.basepoint (m + 1) a := by
  induction a using Additive.rec with | ofMul a =>
    have h1 : singularHomologyIntMap (m + 2) (H.powerMap k)
        (HomotopyGroup.hurewiczIntHom X H.basepoint (m + 1) (Additive.ofMul a)) =
        HomotopyGroup.hurewiczIntHom X H.basepoint (m + 1)
          (Additive.ofMul (HomotopyGroup.map (H.powerMap k).hom (H.powerMap_basepoint k) a)) :=
      (HomotopyGroup.hurewiczIntHom_map (H.powerMap k).hom (H.powerMap_basepoint k)
        (n := m + 1) a).symm
    rw [h1, H.homotopyGroupMap_powerMap k a,
      show Additive.ofMul (a ^ k) = (k : ℤ) • Additive.ofMul a by
        rw [natCast_zsmul]
        rfl]
    simp

/-- **Whitehead-Cover Hurewicz Equivalence.** `π_{m+2}(X, x) ≃+ H_{m+2}(X⟨m + 1⟩; ℤ)`. -/
def whiteheadHurewiczEquiv (X : TopCat.{0}) [T2Space X] [PathConnectedSpace X] (x : X) (m : ℕ) :
    Additive (π_ (m + 2) X x) ≃+
      singularHomologyInt (m + 2) (TauCeti.nConnectedCover (m + 1) X x) :=
  (TauCeti.nConnectedCoverHomotopyGroupMulEquiv (m + 1) X x (m + 2)
    (by omega)).symm.toAdditive.trans
    (HomotopyGroup.hurewiczAddEquiv fun k hk ↦
      TauCeti.subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace
        (m + 1) X x _ (by omega))

/-- **Whitehead-Cover Factorization of the Integral Hurewicz Map.** `hurewiczIntHom` factors
identically as `H_{m+2}(nConnectedCoverProj) ∘ whiteheadHurewiczEquiv`. -/
theorem hurewiczIntHom_eq_nConnectedCoverProj_comp_whiteheadHurewiczEquiv
    (X : TopCat.{0}) [T2Space X] [PathConnectedSpace X] (x : X) (m : ℕ)
    (a : Additive (π_ (m + 2) X x)) :
    HomotopyGroup.hurewiczIntHom X x (m + 1) a =
      singularHomologyIntMap (m + 2) (TauCeti.nConnectedCoverProj (m + 1) X x)
        (whiteheadHurewiczEquiv X x m a) := by
  let eπ := TauCeti.nConnectedCoverHomotopyGroupMulEquiv (m + 1) X x (m + 2) (by omega)
  let b := eπ.symm a.toMul
  have ha : Additive.ofMul (HomotopyGroup.map (TauCeti.nConnectedCoverProj (m + 1) X x).hom
      (TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint (m + 1) X x) b) = a := by
    rw [← TauCeti.nConnectedCoverHomotopyGroupMulEquiv_apply (m + 1) X x (m + 2) (by omega) b,
      show eπ b = a.toMul from eπ.apply_symm_apply a.toMul]
    rfl
  exact (congrArg _ ha.symm).trans <| (HomotopyGroup.hurewiczIntHom_map _ _ b).trans <|
    congrArg _ (HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom _ _).symm

/-- **Kernel Identification.** `ker(h_{m+2}) ≃ₗ[ℤ] ker(H_{m+2}(nConnectedCoverProj))`. -/
def kerHurewiczEquivKerCoverProj (X : TopCat.{0}) [T2Space X] [PathConnectedSpace X] (x : X)
    (m : ℕ) :
    LinearMap.ker (hurewiczIntLinearMap X x m) ≃ₗ[ℤ]
      LinearMap.ker (singularHomologyIntMap (m + 2) (TauCeti.nConnectedCoverProj (m + 1) X x)) where
  toFun a := ⟨whiteheadHurewiczEquiv X x m a.1, by
    rw [LinearMap.mem_ker, ← hurewiczIntHom_eq_nConnectedCoverProj_comp_whiteheadHurewiczEquiv]
    exact a.2⟩
  invFun b := ⟨(whiteheadHurewiczEquiv X x m).symm b.1, by
    change HomotopyGroup.hurewiczIntHom X x (m + 1) ((whiteheadHurewiczEquiv X x m).symm b.1) = 0
    rw [hurewiczIntHom_eq_nConnectedCoverProj_comp_whiteheadHurewiczEquiv,
      AddEquiv.apply_symm_apply]
    exact b.2⟩
  left_inv a := Subtype.ext ((whiteheadHurewiczEquiv X x m).symm_apply_apply a.1)
  right_inv b := Subtype.ext ((whiteheadHurewiczEquiv X x m).apply_symm_apply b.1)
  map_add' a₁ a₂ := Subtype.ext (map_add _ a₁.1 a₂.1)
  map_smul' c a := Subtype.ext (by simp)

/-- The additive homomorphism from the `> (m + 3)`-primary quotient of `π_{m+2}(X)` into
`AddCommGroup.torsion (H_{m+2}(X; ℤ))` induced by the integral Hurewicz homomorphism. -/
def largePrimeHurewiczEmbedding {X : TopCat.{0}} (H : HomotopyCommHSpace X) (m : ℕ)
    [Finite (π_ (m + 2) X H.basepoint)] :
    Additive (π_ (m + 2) X H.basepoint) ⧸
        smoothTorsionSubgroup (Additive (π_ (m + 2) X H.basepoint)) (m + 3) →+
      AddCommGroup.torsion (singularHomologyInt (m + 2) X) :=
  have : Finite (Additive (π_ (m + 2) X H.basepoint)) :=
    Finite.of_equiv (π_ (m + 2) X H.basepoint) Additive.ofMul
  (largePrimeEmbeddingOfCoprimeKer
    (HomotopyGroup.hurewiczIntHom X H.basepoint (m + 1)) (m + 3)).comp
    (largePrimeQuotientEquiv (Additive (π_ (m + 2) X H.basepoint)) (m + 3)).symm.toAddMonoidHom

/-! ### 5. Concrete Non-Vacuous Ground Witnesses and Sharpness Counterexamples -/

/-- **Ground Arithmetic Witness (`r = 7, n = 4, k = 3`).** -/
theorem eigenweightDiscriminant_ground_seven_four :
    eigenweightDiscriminant 3 4 = 2695680 ∧
      IsUnit ((eigenweightDiscriminant 3 4 : ℤ) : ZMod 7) ∧
      IsCoprime (eigenweightDiscriminant 3 4) (7 : ℤ) ∧
      eigenweightDiscriminant 2 4 = 5040 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_def_lt'.mpr ⟨by omega, fun m hm2 hmlt ⟨k, hk⟩ ↦ by
    have hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega⟩⟩
  have h34 : eigenweightDiscriminant 3 4 = 2695680 := by
    simp [eigenweightDiscriminant, Finset.prod_Icc_succ_top]
  have hu : IsUnit ((eigenweightDiscriminant 3 4 : ℤ) : ZMod 7) := by
    have hmod : ((2695680 : ℤ) : ZMod 7) = 1 := by
      rw [show (2695680 : ℤ) = (7 : ℤ) * 385097 + 1 by norm_num, Int.cast_add, Int.cast_mul,
        Int.cast_one, show ((7 : ℤ) : ZMod 7) = 0 from rfl, zero_mul, zero_add]
    rw [h34, hmod]
    exact isUnit_one
  exact ⟨h34, hu, isCoprime_of_isUnit_zmod hu,
    by simp [eigenweightDiscriminant, Finset.prod_Icc_succ_top]⟩

/-- **Sharpness Counterexamples (`r = 2, n = 3` and `r = 3, n = 4`).** -/
theorem eigenweightDiscriminant_sharpness_small_primes (k : ℤ) :
    ((2 : ℤ) ∣ eigenweightDiscriminant k 3 ∧ ¬ IsUnit ((eigenweightDiscriminant k 3 : ℤ) : ZMod 2))
      ∧ ((3 : ℤ) ∣ eigenweightDiscriminant k 4 ∧
        ¬ IsUnit ((eigenweightDiscriminant k 4 : ℤ) : ZMod 3)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨⟨dvd_eigenweightDiscriminant_of_le (r := 2) (n := 3) (by omega) k,
      not_isUnit_eigenweightDiscriminant_zmod_of_le (r := 2) (n := 3) (by omega) k⟩,
    ⟨dvd_eigenweightDiscriminant_of_le (r := 3) (n := 4) (by omega) k,
      not_isUnit_eigenweightDiscriminant_zmod_of_le (r := 3) (n := 4) (by omega) k⟩⟩

/-- **Algebraic Filtration Sharpness (`r ≤ n + 1`).** `0 : ZMod r →ₗ[ℤ] PUnit` satisfies
power-weight annihilation for every `k : ℤ` while failing `r`-torsion injectivity. -/
theorem sharpness_zero_map_zmod_of_le {r n : ℕ} [hr : Fact r.Prime] (hle : r ≤ n + 1) :
    (∀ k : ℤ, HasPowerWeightAnnihilation
        (k • (LinearMap.id : Module.End ℤ (LinearMap.ker (0 : ZMod r →ₗ[ℤ] PUnit)))) k n) ∧
      ¬ Set.InjOn (0 : ZMod r →ₗ[ℤ] PUnit) (TauCeti.pPowerTorsion r ℤ (ZMod r)) := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  refine ⟨fun k ↦ ⟨1, fun x ↦ Subtype.ext ?_⟩, fun hinj ↦ ?_⟩
  · obtain ⟨q, hq⟩ := dvd_eigenweightDiscriminant_of_le hle k
    rw [pow_one]
    change (Polynomial.aeval (k • LinearMap.id) (higherWeightPoly k n) x).1 = 0
    rw [aeval_zsmul_id, eval_higherWeightPoly, Submodule.coe_smul, hq, mul_comm, mul_smul]
    simp [zsmul_eq_mul]
  · have : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr hr.out.ne_one
    exact one_ne_zero (hinj (TauCeti.mem_pPowerTorsion_iff.mpr ⟨1, by simp⟩)
      (TauCeti.mem_pPowerTorsion_iff.mpr ⟨1, by simp⟩) rfl)

/-- **Non-Vacuous Prime-Cut Embedding Witness (`r = 7, n = 4`, nontrivial kernel `ℤ/2`).** -/
theorem ground_primeCut_embedding_zmod_seven_two :
    let h : ZMod 7 × ZMod 2 →ₗ[ℤ] ZMod 7 := LinearMap.fst ℤ (ZMod 7) (ZMod 2)
    Nontrivial (LinearMap.ker h) ∧
      (∀ hr : Fact (Nat.Prime 7), Function.Injective (h.baseChange (@IntLocalizedAtPrime 7 hr))) ∧
      Function.Injective
        ((largePrimeEmbeddingOfCoprimeKer h.toAddMonoidHom 5).comp
          (largePrimeQuotientEquiv (ZMod 7 × ZMod 2) 5).symm.toAddMonoidHom) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let h : ZMod 7 × ZMod 2 →ₗ[ℤ] ZMod 7 := LinearMap.fst ℤ (ZMod 7) (ZMod 2)
  have hfil : ∀ k : ℕ,
      HasPowerWeightAnnihilation ((k : ℤ) • (LinearMap.id : Module.End ℤ (LinearMap.ker h))) k 4 :=
    fun k ↦ ⟨1, fun x ↦ Subtype.ext <| by
      rw [pow_one]
      change (Polynomial.aeval ((k : ℤ) • LinearMap.id) (higherWeightPoly k 4) x).1 = 0
      rw [aeval_zsmul_id, eval_higherWeightPoly, Submodule.coe_smul]
      refine Prod.ext (by simp [show x.1.1 = 0 from x.2]) ?_
      obtain ⟨q, hq⟩ := dvd_eigenweightDiscriminant_of_le (r := 2) (n := 4) (by omega) k
      change (eigenweightDiscriminant k 4) • x.1.2 = 0
      rw [hq, mul_comm, mul_smul]
      simp [zsmul_eq_mul, show (2 : ZMod 2) = 0 from rfl]⟩
  refine ⟨⟨⟨⟨(0, 1), rfl⟩, ⟨(0, 0), rfl⟩, fun heq ↦ one_ne_zero (congrArg (fun z ↦ z.1.2) heq)⟩⟩,
    fun hr ↦ (injective_baseChange_localized_of_powerWeight h (r := 7) (n := 4)
      (by omega) (fun k _ _ ↦ hfil k)).2.1,
    (largePrimeEmbeddingOfCoprimeKer_injective h.toAddMonoidHom 5 fun r hr hgt ↦ by
      have : Fact r.Prime := ⟨hr⟩
      exact (injective_baseChange_localized_of_powerWeight h (r := r) (n := 4) hgt
        (fun k _ _ ↦ hfil k)).1).comp
      (largePrimeQuotientEquiv (ZMod 7 × ZMod 2) 5).symm.injective⟩

/-- **Non-Vacuous Rational Even Vanishing Witness (`N ⊗ ℚ ≠ 0`, weight-1 eigenspace `⊥`).** -/
theorem ground_rational_even_vanishing_weight_two :
    let ψ₂ : Module.End ℤ (ZMod 7 × ℤ) :=
      ((2 : ℤ) • LinearMap.id).prodMap ((4 : ℤ) • LinearMap.id)
    Nontrivial (ℚ ⊗[ℤ] (ZMod 7 × ℤ)) ∧
      rationalWeightOneEigenspace ψ₂ = ⊥ ∧ IsAddTorsion (ZMod 7) ∧ Finite (ZMod 7) := by
  let h : ZMod 7 →ₗ[ℤ] ZMod 7 × ℤ := LinearMap.inl ℤ (ZMod 7) ℤ
  let ψ₂ : Module.End ℤ (ZMod 7 × ℤ) :=
    ((2 : ℤ) • LinearMap.id).prodMap ((4 : ℤ) • LinearMap.id)
  have hnt : Nontrivial (ℚ ⊗[ℤ] (ZMod 7 × ℤ)) := ⟨⟨(1 : ℚ) ⊗ₜ[ℤ] (0, 1), 0, fun heq ↦ by
    have h1 : (TensorProduct.rid ℤ ℚ)
        (((LinearMap.snd ℤ (ZMod 7) ℤ).baseChange ℚ) ((1 : ℚ) ⊗ₜ[ℤ] (0, 1))) = 0 := by
      rw [heq, map_zero, map_zero]
    rw [LinearMap.baseChange_tmul] at h1
    simp at h1⟩⟩
  have hfour : ∀ t : ℚ ⊗[ℤ] (ZMod 7 × ℤ), ψ₂.baseChange ℚ t = (4 : ℚ) • t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul q p =>
      rcases p with ⟨a, b⟩
      have htor : ∀ c : ZMod 7, q ⊗ₜ[ℤ] ((c, (0 : ℤ)) : ZMod 7 × ℤ) = 0 := fun c ↦
        TauCeti.tmul_eq_zero_of_isOfFinAddOrder q (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨7, by omega, Prod.ext (by simp [show (7 : ZMod 7) = 0 from rfl]) (by simp)⟩)
      have hψab : ψ₂ (a, b) = ((2 : ℤ) • a, (0 : ℤ)) + (4 : ℤ) • ((0 : ZMod 7), b) :=
        Prod.ext (by simp [ψ₂]) (by simp [ψ₂])
      have hab : ((a, b) : ZMod 7 × ℤ) = (a, (0 : ℤ)) + ((0 : ZMod 7), b) :=
        Prod.ext (by simp) (by simp)
      rw [LinearMap.baseChange_tmul, hψab, TensorProduct.tmul_add, htor _, zero_add,
        TensorProduct.tmul_smul, hab, TensorProduct.tmul_add, htor _, zero_add,
        ← Int.cast_smul_eq_zsmul ℚ (4 : ℤ)]
      norm_num
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add, ht₁, ht₂, smul_add]
  have hzero : rationalWeightOneEigenspace ψ₂ = ⊥ := eq_bot_iff.mpr fun t ht ↦ by
    have hsub : ((4 : ℚ) - 2) • t = 0 := by
      rw [sub_smul, ← hfour t, ← (mem_rationalWeightOneEigenspace_iff ψ₂ t).mp ht, sub_self]
    norm_num at hsub
    exact hsub
  exact ⟨hnt, hzero, isAddTorsion_of_rationalWeightOneEigenspace_eq_bot h ψ₂
    (injective_baseChange_rat_of_powerWeight h 4 ⟨0, fun x ↦ Subtype.ext (by
      have hx : x.1 = 0 := congrArg Prod.fst x.2
      simp [hx])⟩).2
    (fun x ↦ Prod.ext (by simp [h, ψ₂]) (by simp [h, ψ₂])) hzero, inferInstance⟩

/-- **Topological Sphere Ground Witness (`Sⁿ⁺²`, e.g. `S⁴`).** -/
theorem ground_sphere_hurewicz_bijective (n : ℕ) :
    let S := TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)
    let x : S := TauCeti.sphereNorthPole (n + 2)
    Nontrivial (π_ (n + 2) S x) ∧
      Function.Bijective (HomotopyGroup.hurewiczIntHom S x (n + 1)) := by
  let S := TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)
  let x : S := TauCeti.sphereNorthPole (n + 2)
  have hconn : ∀ k < n + 2, Subsingleton (π_ k S x) := fun k hk ↦
    TauCeti.subsingleton_homotopyGroup_sphere_of_lt
      (E := EuclideanSpace ℝ (Fin (n + 3))) (n := n + 2) (by simp) (by simpa using hk) x
  refine ⟨TauCeti.nontrivial_homotopyGroup_sphere (E := EuclideanSpace ℝ (Fin (n + 3))) (by simp) x,
    by
      convert (HomotopyGroup.hurewiczAddEquiv hconn).bijective using 1
      ext a
      exact (HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom hconn a).symm⟩

/-- **Topological Eilenberg–MacLane Ground Witness (`K(A, n + 2)`, e.g. `K(ℤ/7, 4)`).** -/
theorem ground_eilenbergMacLane_hurewicz_bijective (A : Type) [AddCommGroup A] (n : ℕ) :
    ∃ (X : TopCat.{0}) (_ : T2Space X) (x : X),
      TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (n + 2) X x ∧
      Nonempty (Additive (π_ (n + 2) X x) ≃+ A) ∧
      Function.Bijective (HomotopyGroup.hurewiczIntHom X x (n + 1)) := by
  obtain ⟨X, _, x, hT2, hK⟩ := TauCeti.exists_isEilenbergMacLaneSpace A n
  let XT : TopCat.{0} := TopCat.of X
  have hconn : ∀ k < n + 2, Subsingleton (π_ k XT x) := fun k hk ↦
    hK.subsingleton_homotopyGroup (by omega)
  obtain ⟨e⟩ := hK.nonempty_homotopyGroupMulEquiv
  refine ⟨XT, hT2, x, hK, ⟨AddEquiv.mk (Equiv.mk (fun a ↦ Multiplicative.toAdd (e a.toMul))
    (fun a ↦ Additive.ofMul (e.symm (Multiplicative.ofAdd a))) (fun _ ↦ by simp) (fun _ ↦ by simp))
    (fun a b ↦ by
      change Multiplicative.toAdd (e (a.toMul * b.toMul)) = _
      simp)⟩,
    by
      convert (HomotopyGroup.hurewiczAddEquiv hconn).bijective using 1
      ext a
      exact (HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom hconn a).symm⟩

/-- **Non-Vacuous Topological H-Space Witness (`Circle` = `S¹`).** -/
theorem ground_circle_homotopyCommHSpace (k : ℕ)
    (a : π_ 1 (TopCat.of Circle) (HomotopyCommHSpace.ofCommMonoid Circle).basepoint) :
    let H := HomotopyCommHSpace.ofCommMonoid Circle
    HomotopyGroup.map (H.powerMap k).hom (H.powerMap_basepoint k) a = a ^ k :=
  (HomotopyCommHSpace.ofCommMonoid Circle).homotopyGroupMap_powerMap k a

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerMapHurewicz

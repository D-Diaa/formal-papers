/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CharacteristicPolyhedron
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurveLocal
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.AdicCompletion.Flat.Basic
public import TauCeti.RingTheory.AdicCompletion.LocalRing

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Adic Completion Derivations, Functoriality, and Formal Curve Descent

This module provides the local completion and derivation infrastructure connecting
`BlowupChart3D`, `SpaceCurveGlobal`, `DimTwoChain`, and `CompleteChainStop`:

1. **Derivation Extension to `AdicCompletion`**:
   - `derivation_pow_le`: a `ℤ`-derivation maps `I ^ (n + 1)` into `I ^ n`.
   - `derivationAdicCompletion_of`: evaluation of `derivationAdicCompletion I E` (reused from
     `CharacteristicPolyhedron`) on `AdicCompletion.of I R r`.
2. **Local Ring `AdicCompletion` Functoriality and `ordMax` Preservation**:
   - `mem_maximalIdeal_pow_adicCompletion_iff`, `ordMax_adicCompletion_of`.
   - `adicCompletionMap`, `adicCompletionMap_of`, `isLocalHom_adicCompletionMap`,
     `adicCompletionMap_comp`, `residueFieldAdicCompletionEquiv`.
3. **No Formal Prime `m`-th Power and No Formal Height-2 Equimultiple Curve**:
   - `not_prime_pow_dvd_adicCompletion`: characteristic-free derivation obstruction to
     `w ^ m ∣ of f` in `AdicCompletion (maximalIdeal S) S`.
   - `isReduced_adicCompletion_of_isN1_dim_one`: reducedness of the completion of a 1D
     Noetherian local N-1 domain via its Dedekind normalization.
   - `exists_heightTwo_equimultiple_of_formal_mem_pow`: descent of a formal height-2
     equimultiple prime `q` of `S^∧` to an algebraic height-2 equimultiple prime `p` of `S`.
-/

universe u

namespace AlgebraicGeometry

open IsLocalRing

public section

/-! ### 1. Derivation Extension to `AdicCompletion` -/

/-- A `ℤ`-derivation on a commutative ring maps `I ^ (n + 1)` into `I ^ n`. -/
theorem derivation_pow_le {R : Type*} [CommRing R] (E : Derivation ℤ R R) (I : Ideal R)
    (n : ℕ) {x : R} (hx : x ∈ I ^ (n + 1)) : E x ∈ I ^ n := by
  simpa [Ideal.smul_top_eq_map] using E.apply_mem_pow_smul_top_of_mem_pow_succ hx

@[simp]
theorem derivationAdicCompletion_of {R : Type u} [CommRing R] (I : Ideal R)
    (E : Derivation ℤ R R) (r : R) :
    derivationAdicCompletion I E (AdicCompletion.of I R r) = AdicCompletion.of I R (E r) :=
  derivationAdicCompletion_algebraMap I E r

/-! ### 2. Local Ring `AdicCompletion` Functoriality and `ordMax` Preservation -/

theorem mem_maximalIdeal_pow_adicCompletion_iff {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (n : ℕ) (x : R) :
    AdicCompletion.of (maximalIdeal R) R x ∈
      maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ n ↔ x ∈ maximalIdeal R ^ n := by
  change algebraMap R (AdicCompletion (maximalIdeal R) R) x ∈
    maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ n ↔ x ∈ maximalIdeal R ^ n
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow,
    AdicCompletion.algebraMap_mem_map_pow_iff]

theorem ordMax_adicCompletion_of {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {f : R} (hf : f ≠ 0) :
    ordMax (AdicCompletion.of (maximalIdeal R) R f) = ordMax f :=
  ordMax_adicCompletion hf

private lemma maximalIdeal_le_comap_of_isLocalHom {R S : Type u} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] :
    maximalIdeal R ≤ (maximalIdeal S).comap (RingHom.toIntAlgHom φ) := fun x hx ↦
  (mem_maximalIdeal (φ x)).mpr fun hu ↦ (mem_maximalIdeal x).mp hx (isUnit_of_map_unit φ x hu)

/-- Functorial ring homomorphism between `𝔪`-adic completions induced by a local homomorphism. -/
noncomputable def adicCompletionMap {R S : Type u} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] :
    AdicCompletion (maximalIdeal R) R →+* AdicCompletion (maximalIdeal S) S :=
  (AdicCompletion.mapₐ (R := ℤ) (I := maximalIdeal R) (I' := maximalIdeal S)
    (RingHom.toIntAlgHom φ) (maximalIdeal_le_comap_of_isLocalHom φ)).toRingHom

@[simp]
theorem adicCompletionMap_of {R S : Type u} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] (r : R) :
    adicCompletionMap φ (AdicCompletion.of (maximalIdeal R) R r) =
      AdicCompletion.of (maximalIdeal S) S (φ r) :=
  AdicCompletion.mapₐ_of (RingHom.toIntAlgHom φ) (maximalIdeal_le_comap_of_isLocalHom φ) r

/-- Construct an element of `AdicCompletion I R` from a compatible family in `R ⧸ I ^ n`. -/
private def mkAdicCompletion {R : Type u} [CommRing R] (I : Ideal R)
    (f : ∀ n : ℕ, R ⧸ I ^ n)
    (hf : ∀ {m n : ℕ} (hle : m ≤ n),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (f n) = f m) :
    AdicCompletion I R :=
  ⟨fun n ↦ Ideal.Quotient.factor (le_of_eq (Ideal.mul_top (I ^ n)).symm) (f n), by
    intro m n hle
    have h1 : (Ideal.Quotient.factor (le_of_eq (Ideal.mul_top (I ^ m)).symm)) (f m) =
        Ideal.Quotient.factor (le_of_eq (Ideal.mul_top (I ^ m)).symm)
          (Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (f n)) := by
      rw [hf hle]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f n)
    dsimp only
    rw [h1, ← hr]
    rfl⟩

private lemma evalₐ_mkAdicCompletion {R : Type u} [CommRing R] (I : Ideal R)
    (f : ∀ n : ℕ, R ⧸ I ^ n)
    (hf : ∀ {m n : ℕ} (hle : m ≤ n),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (f n) = f m)
    (n : ℕ) :
    AdicCompletion.evalₐ I n (mkAdicCompletion I f hf) = f n := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f n)
  change Ideal.quotientEquivAlgOfEq R (Ideal.mul_top (I ^ n))
      (Ideal.Quotient.factor (le_of_eq (Ideal.mul_top (I ^ n)).symm) (f n)) = f n
  rw [← hr]
  rfl

/-- The completion map induced by a local homomorphism between local rings is local. -/
instance isLocalHom_adicCompletionMap {R S : Type u} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] :
    IsLocalHom (adicCompletionMap φ) := by
  constructor
  intro x hx
  have hx1_S : IsUnit (AdicCompletion.evalₐ (maximalIdeal S) 1 (adicCompletionMap φ x)) :=
    hx.map (AdicCompletion.evalₐ (maximalIdeal S) 1)
  have hunit_n : ∀ n : ℕ, IsUnit (AdicCompletion.evalₐ (maximalIdeal R) n x) := fun n ↦ by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [← hr]
      have h10 : (1 : R ⧸ maximalIdeal R ^ 0) = 0 := by
        change Ideal.Quotient.mk (maximalIdeal R ^ 0) (1 : R) = 0
        rw [pow_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.one_eq_top]
        trivial
      exact ⟨⟨_, 0, by simp [h10], by simp [h10]⟩, rfl⟩
    · have h1 : AdicCompletion.evalₐ (maximalIdeal R) 1 x =
          Ideal.Quotient.mk (maximalIdeal R ^ 1) r := by
        rw [← AdicCompletion.factor_evalₐ hn x, ← hr, Ideal.Quotient.factor_mk]
      have hφr_unit : IsUnit (Ideal.Quotient.mk (maximalIdeal S ^ 1) (φ r)) := by
        have hev := AdicCompletion.evalₐ_mapₐ (RingHom.toIntAlgHom φ)
          (maximalIdeal_le_comap_of_isLocalHom φ) 1 x
        change AdicCompletion.evalₐ (maximalIdeal S) 1 (adicCompletionMap φ x) = _ at hev
        rw [hev, h1, Ideal.quotientMap_mk] at hx1_S
        exact hx1_S
      have hr_unit : IsUnit r := by
        by_contra hnu
        have hmem : φ r ∈ maximalIdeal S ^ 1 := by
          rw [pow_one]
          exact maximalIdeal_le_comap_of_isLocalHom φ ((mem_maximalIdeal r).mpr hnu)
        have hzero : Ideal.Quotient.mk (maximalIdeal S ^ 1) (φ r) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        rw [hzero, isUnit_zero_iff] at hφr_unit
        have h1mem : (1 : S) ∈ maximalIdeal S ^ 1 :=
          Ideal.Quotient.eq_zero_iff_mem.mp hφr_unit.symm
        rw [pow_one] at h1mem
        exact (maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
      rw [← hr]
      exact hr_unit.map (Ideal.Quotient.mk (maximalIdeal R ^ n))
  let inv_n (n : ℕ) : R ⧸ maximalIdeal R ^ n := ↑(hunit_n n).unit⁻¹
  have hmul_n : ∀ n : ℕ, AdicCompletion.evalₐ (maximalIdeal R) n x * inv_n n = 1 := fun n ↦ by
    dsimp only [inv_n]
    have hs : ((hunit_n n).unit : R ⧸ maximalIdeal R ^ n) =
        AdicCompletion.evalₐ (maximalIdeal R) n x := (hunit_n n).unit_spec
    calc AdicCompletion.evalₐ (maximalIdeal R) n x * ↑(hunit_n n).unit⁻¹
        = ↑(hunit_n n).unit * ↑(hunit_n n).unit⁻¹ := by rw [hs]
      _ = 1 := Units.mul_inv _
  have hcompat : ∀ {m n : ℕ} (hle : m ≤ n),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (inv_n n) = inv_n m := by
    intro m n hle
    have hmul : AdicCompletion.evalₐ (maximalIdeal R) m x *
        Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (inv_n n) = 1 := by
      rw [← AdicCompletion.factor_evalₐ hle x, ← map_mul, hmul_n n, map_one]
    have hlmul : inv_n m * AdicCompletion.evalₐ (maximalIdeal R) m x = 1 := by
      rw [mul_comm]; exact hmul_n m
    calc Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (inv_n n)
        = (inv_n m * AdicCompletion.evalₐ (maximalIdeal R) m x) *
            Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (inv_n n) := by rw [hlmul, one_mul]
      _ = inv_n m * (AdicCompletion.evalₐ (maximalIdeal R) m x *
            Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (inv_n n)) := by rw [mul_assoc]
      _ = inv_n m := by rw [hmul, mul_one]
  let y : AdicCompletion (maximalIdeal R) R := mkAdicCompletion (maximalIdeal R) inv_n hcompat
  refine isUnit_iff_exists_inv.mpr ⟨y, AdicCompletion.ext_evalₐ fun n ↦ ?_⟩
  rw [map_mul, map_one, evalₐ_mkAdicCompletion]
  exact hmul_n n

theorem adicCompletionMap_comp {R S T : Type u} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [CommRing T] [IsLocalRing T]
    (ψ : S →+* T) [IsLocalHom ψ] (φ : R →+* S) [IsLocalHom φ] :
    adicCompletionMap (ψ.comp φ) = (adicCompletionMap ψ).comp (adicCompletionMap φ) :=
  RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ (I := maximalIdeal T) fun n ↦ by
    change AdicCompletion.evalₐ (maximalIdeal T) n
        (AdicCompletion.mapₐ (R := ℤ) (I := maximalIdeal R) (I' := maximalIdeal T)
          (RingHom.toIntAlgHom (ψ.comp φ)) _ x) =
      AdicCompletion.evalₐ (maximalIdeal T) n
        ((AdicCompletion.mapₐ (R := ℤ) (I := maximalIdeal S) (I' := maximalIdeal T)
          (RingHom.toIntAlgHom ψ) _).comp
          (AdicCompletion.mapₐ (R := ℤ) (I := maximalIdeal R) (I' := maximalIdeal S)
            (RingHom.toIntAlgHom φ) _) x)
    rw [AdicCompletion.mapₐ_comp]
    rfl

/-- Canonical ring isomorphism between the residue field of a Noetherian local ring and the
residue field of its `𝔪`-adic completion. -/
noncomputable def residueFieldAdicCompletionEquiv {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ResidueField R ≃+* ResidueField (AdicCompletion (maximalIdeal R) R) :=
  RingEquiv.ofBijective
    (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R)))
    (AdicCompletion.residueField_map_bijective R)

/-! ### 3. No Formal Prime `m`-th Power & No Formal Height-2 Equimultiple Curve -/

/-- **Characteristic-free derivation obstruction**: if `(S, 𝔪)` is a Noetherian local ring,
`f ∈ S` is prime with `E f ∉ Ideal.span {f}` for a `ℤ`-derivation `E`, `2 ≤ m`, and
`f ∉ 𝔪 ^ (m + 1)`, then no prime `w` of `S^∧` satisfies `w ^ m ∣ of f`. -/
theorem not_prime_pow_dvd_adicCompletion {S : Type u} [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S]
    {f : S} (hf_prime : Prime f) {E : Derivation ℤ S S} (hEf : E f ∉ Ideal.span {f})
    {m : ℕ} (hm : 2 ≤ m) (hf_not : f ∉ maximalIdeal S ^ (m + 1))
    (w : AdicCompletion (maximalIdeal S) S) (hw : Prime w) :
    ¬ w ^ m ∣ AdicCompletion.of (maximalIdeal S) S f := by
  rintro ⟨c, hcw⟩
  let S_hat := AdicCompletion (maximalIdeal S) S
  have hw_m : w ∈ maximalIdeal S_hat := (mem_maximalIdeal w).mpr hw.not_isUnit
  have hc_unit : IsUnit c := by
    by_contra hc_nu
    have hc_m : c ∈ maximalIdeal S_hat := (mem_maximalIdeal c).mpr hc_nu
    have hmem : AdicCompletion.of (maximalIdeal S) S f ∈ maximalIdeal S_hat ^ (m + 1) := by
      rw [hcw, pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hw_m m) hc_m
    exact hf_not ((mem_maximalIdeal_pow_adicCompletion_iff (m + 1) f).mp hmem)
  let E_hat := derivationAdicCompletion (maximalIdeal S) E
  have hderiv : AdicCompletion.of (maximalIdeal S) S (E f) =
      w ^ (m - 1) * (w * E_hat c + c * ((m : S_hat) * E_hat w)) := by
    have h1 := congrArg E_hat hcw
    rw [derivationAdicCompletion_of, E_hat.leibniz, E_hat.leibniz_pow] at h1
    simp only [smul_eq_mul, nsmul_eq_mul] at h1
    have hwm : w ^ m = w ^ (m - 1) * w := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [h1, hwm]; ring
  have hdvd_pow : w ^ ((m - 1) * m) ∣ AdicCompletion.of (maximalIdeal S) S (E f ^ m) := by
    change w ^ ((m - 1) * m) ∣ algebraMap S S_hat (E f ^ m)
    rw [map_pow]
    change w ^ ((m - 1) * m) ∣ (AdicCompletion.of (maximalIdeal S) S (E f)) ^ m
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd ⟨_, hderiv⟩ m
  have hm_le : m ≤ (m - 1) * m := by
    have h1 : 1 ≤ m - 1 := by omega
    simpa using Nat.mul_le_mul_right m h1
  have hwm_dvd : w ^ m ∣ AdicCompletion.of (maximalIdeal S) S (E f ^ m) :=
    (pow_dvd_pow w hm_le).trans hdvd_pow
  have hf_dvd : AdicCompletion.of (maximalIdeal S) S f ∣
      AdicCompletion.of (maximalIdeal S) S (E f ^ m) := by
    obtain ⟨q, hq⟩ := hwm_dvd
    obtain ⟨c', hc'⟩ := isUnit_iff_exists_inv.mp hc_unit
    refine ⟨c' * q, ?_⟩
    rw [hcw, mul_assoc, ← mul_assoc c c' q, hc', one_mul, ← hq]
  have hmem_map : algebraMap S S_hat (E f ^ m) ∈
      (Ideal.span {f}).map (algebraMap S S_hat) := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact hf_dvd
  have hmem_S : E f ^ m ∈ Ideal.span {f} := by
    have hcomap := Ideal.comap_map_eq_self_of_faithfullyFlat (A := S) (B := S_hat) (Ideal.span {f})
    rw [← hcomap]
    exact hmem_map
  have hprime_span : (Ideal.span {f}).IsPrime :=
    (Ideal.span_singleton_prime hf_prime.ne_zero).mpr hf_prime
  exact hEf (hprime_span.mem_of_pow_mem m hmem_S)

/-- Local-to-global ideal membership: `r ∈ J` iff its image lies in `J · A_M` for every maximal
ideal `M` of `A`. -/
private lemma mem_ideal_of_forall_maximal_localization {A : Type u} [CommRing A]
    {J : Ideal A} {r : A}
    (h : ∀ (M : Ideal A) (_ : M.IsMaximal),
      algebraMap A (Localization.AtPrime M) r ∈ J.map (algebraMap A (Localization.AtPrime M))) :
    r ∈ J := by
  let C : Ideal A := J.colon {r}
  have hC_top : C = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hCM⟩ := Ideal.exists_le_maximal C hne
    have _ : M.IsMaximal := hM
    have hrM := h M hM
    rw [IsLocalization.mem_map_algebraMap_iff M.primeCompl (Localization.AtPrime M)] at hrM
    obtain ⟨x, hx⟩ := hrM
    have h1 : algebraMap A (Localization.AtPrime M) (x.2.1 * r) =
        algebraMap A (Localization.AtPrime M) x.1.1 := by
      rw [map_mul, mul_comm]; exact hx
    rw [IsLocalization.eq_iff_exists M.primeCompl (Localization.AtPrime M)] at h1
    obtain ⟨t, ht⟩ := h1
    have hts_mem : t.1 * x.2.1 ∈ C := by
      dsimp only [C]
      rw [Submodule.mem_colon_singleton]
      have heq : (t.1 * x.2.1) • r = t.1 * x.1.1 := by
        rw [smul_eq_mul, mul_assoc]; exact ht
      rw [heq]
      exact J.mul_mem_left t.1 x.1.2
    exact hM.isPrime.mul_notMem t.2 x.2.2 (hCM hts_mem)
  have h1 : (1 : A) ∈ C := hC_top ▸ Submodule.mem_top
  dsimp only [C] at h1
  rw [Submodule.mem_colon_singleton, one_smul] at h1
  exact h1

/-- Every discrete valuation ring is a regular local ring. -/
private lemma isRegularLocalRing_of_isDiscreteValuationRing {V : Type u} [CommRing V]
    [IsDomain V] [IsDiscreteValuationRing V] : IsRegularLocalRing V := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hϖ_nzd : ϖ ∈ nonZeroDivisors V := mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero
  have hmax : maximalIdeal V = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  exact TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton hϖ_nzd hmax

/-- The completion of a discrete valuation ring is reduced (in fact a regular local domain). -/
private lemma isReduced_adicCompletion_of_dvr {V : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] :
    _root_.IsReduced (AdicCompletion (maximalIdeal V) V) := by
  have _ : IsRegularLocalRing V := isRegularLocalRing_of_isDiscreteValuationRing
  have _ : IsRegularLocalRing (AdicCompletion (maximalIdeal V) V) := inferInstance
  exact ⟨fun x ⟨_, hn⟩ ↦ eq_zero_of_pow_eq_zero hn⟩

/-- Helper: `evalₐ` on an `AdicCompletion.mapₐ` over `ℤ`. -/
private lemma evalₐ_mapₐ_int {A B : Type u} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (f : A →+* B) (hf : I ≤ J.comap (RingHom.toIntAlgHom f))
    (n : ℕ) (x : AdicCompletion I A) :
    AdicCompletion.evalₐ J n (AdicCompletion.mapₐ (R := ℤ) (I := I) (I' := J)
      (RingHom.toIntAlgHom f) hf x) =
      Ideal.quotientMap (J ^ n) f
        ((Ideal.pow_right_mono hf n).trans (Ideal.le_comap_pow _ n))
        (AdicCompletion.evalₐ I n x) :=
  AdicCompletion.evalₐ_mapₐ (R := ℤ) (RingHom.toIntAlgHom f) hf n x

/-- For a Noetherian local ring `D` and a finite `D`-algebra `B` with injective structure map,
the induced map `AdicCompletion (maximalIdeal D) D → AdicCompletion ((maximalIdeal D).map _) B`
is injective. -/
private lemma mapₐ_injective_of_finite_injective {D B : Type u} [CommRing D] [IsLocalRing D]
    [IsNoetherianRing D] [CommRing B] [Algebra D B] [Module.Finite D B]
    (hinj : Function.Injective (algebraMap D B)) :
    Function.Injective (AdicCompletion.mapₐ (R := ℤ) (I := maximalIdeal D)
      (I' := (maximalIdeal D).map (algebraMap D B))
      (RingHom.toIntAlgHom (algebraMap D B))
      (fun _ hx ↦ Ideal.mem_map_of_mem _ hx)) := by
  let I := maximalIdeal D
  let I' := I.map (algebraMap D B)
  let hle : I ≤ I'.comap (RingHom.toIntAlgHom (algebraMap D B)) :=
    fun _ hx ↦ Ideal.mem_map_of_mem _ hx
  let D_hat := AdicCompletion I D
  let f : D →ₗ[D] B := Algebra.linearMap D B
  have hlin_inj : Function.Injective (AdicCompletion.map I f) := by
    have h1 := AdicCompletion.ofTensorProduct_naturality I f
    have hbijD := AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I D
    have hbijB := AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I B
    have hlT_inj : Function.Injective (f.lTensor D_hat) :=
      Module.Flat.lTensor_preserves_injective_linearMap f hinj
    intro x y hxy
    obtain ⟨tx, rfl⟩ := hbijD.2 x
    obtain ⟨ty, rfl⟩ := hbijD.2 y
    have hcomp : AdicCompletion.ofTensorProduct I B (f.lTensor D_hat tx) =
        AdicCompletion.ofTensorProduct I B (f.lTensor D_hat ty) := by
      have hx := LinearMap.congr_fun h1 tx
      have hy := LinearMap.congr_fun h1 ty
      simp only [LinearMap.comp_apply] at hx hy
      exact hx.symm.trans (hxy.trans hy)
    exact congrArg (AdicCompletion.ofTensorProduct I D) (hlT_inj (hbijB.1 hcomp))
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply hlin_inj
  rw [map_zero]
  refine AdicCompletion.ext fun n ↦ ?_
  have hev : AdicCompletion.evalₐ I' n
      (AdicCompletion.mapₐ (R := ℤ) (I := I) (I' := I')
        (RingHom.toIntAlgHom (algebraMap D B)) hle x) = 0 := by
    rw [hx, map_zero]
  rw [evalₐ_mapₐ_int] at hev
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← hr, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hev
  have hsmul : ((I ^ n • (⊤ : Submodule D B) : Submodule D B) : Set B) =
      ((I' ^ n : Ideal B) : Set B) := by
    ext b
    change b ∈ I ^ n • (⊤ : Submodule D B) ↔ b ∈ I' ^ n
    rw [show I' ^ n = (I ^ n).map (algebraMap D B) from (Ideal.map_pow _ _ _).symm,
      Ideal.smul_top_eq_map]
    rfl
  have hmem_smul : algebraMap D B r ∈ I ^ n • (⊤ : Submodule D B) := by
    change algebraMap D B r ∈ ((I ^ n • (⊤ : Submodule D B) : Submodule D B) : Set B)
    rw [hsmul]
    exact hev
  have hxval : x.val n = Submodule.Quotient.mk r := by
    have hq : Ideal.Quotient.factor (le_of_eq (Ideal.mul_top (I ^ n)).symm)
        (AdicCompletion.evalₐ I n x) = x.val n :=
      AdicCompletion.factor_evalₐ_eq_eval (I := I) (n := n) x
        (le_of_eq (Ideal.mul_top (I ^ n)).symm)
    rw [← hq, ← hr]
    rfl
  change ((AdicCompletion.map I f) x).val n = 0
  rw [AdicCompletion.map_val_apply, hxval]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hmem_smul

/-- Completion of a 1D Dedekind domain at a nonzero ideal contained in every maximal ideal is
reduced. -/
private lemma isReduced_adicCompletion_of_dedekind {A : Type u} [CommRing A]
    [IsDedekindDomain A] (hdim : ringKrullDim A = 1) {I₀ : Ideal A} (hI₀_ne_bot : I₀ ≠ ⊥)
    (hI₀_le : ∀ (M : Ideal A), M.IsMaximal → I₀ ≤ M) :
    _root_.IsReduced (AdicCompletion I₀ A) := by
  have hI₀_le_v : ∀ v : IsDedekindDomain.HeightOneSpectrum A,
      I₀ ≤ (maximalIdeal (Localization.AtPrime v.asIdeal)).comap
        (Algebra.ofId A (Localization.AtPrime v.asIdeal)) := fun v x hx ↦ by
    rw [Ideal.mem_comap, ← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal]
    exact Ideal.mem_map_of_mem _ (hI₀_le v.asIdeal v.isMaximal hx)
  let ψ (v : IsDedekindDomain.HeightOneSpectrum A) :
      AdicCompletion I₀ A →ₐ[A]
        AdicCompletion (maximalIdeal (Localization.AtPrime v.asIdeal))
          (Localization.AtPrime v.asIdeal) :=
    AdicCompletion.mapₐ (R := A) (I := I₀)
      (I' := maximalIdeal (Localization.AtPrime v.asIdeal))
      (Algebra.ofId A (Localization.AtPrime v.asIdeal))
      (hI₀_le_v v)
  refine ⟨fun x ⟨m, hm⟩ ↦ ?_⟩
  have hψ_zero : ∀ v : IsDedekindDomain.HeightOneSpectrum A, ψ v x = 0 := fun v ↦ by
    have _ : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A v.ne_bot _
    have _ : _root_.IsReduced (AdicCompletion (maximalIdeal (Localization.AtPrime v.asIdeal))
        (Localization.AtPrime v.asIdeal)) := isReduced_adicCompletion_of_dvr
    exact _root_.IsReduced.eq_zero (ψ v x) ⟨m, by rw [← map_pow, hm, map_zero]⟩
  refine AdicCompletion.ext_evalₐ fun k ↦ ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I₀ k x)
  rw [← hr, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  refine mem_ideal_of_forall_maximal_localization fun M hM ↦ ?_
  have _ : M.IsMaximal := hM
  have hM_ne_bot : M ≠ ⊥ := maximal_ne_bot_of_dim_one hdim hM
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨M, hM.isPrime, hM_ne_bot⟩
  have _ : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A v.ne_bot _
  let Jv : Ideal (Localization.AtPrime v.asIdeal) :=
    (I₀ ^ k).map (algebraMap A (Localization.AtPrime v.asIdeal))
  have hJv_ne_bot : Jv ≠ ⊥ := fun hbot ↦ by
    have hI₀k_ne : I₀ ^ k ≠ ⊥ := pow_ne_zero k hI₀_ne_bot
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI₀k_ne
    have h0 : algebraMap A (Localization.AtPrime v.asIdeal) y = 0 :=
      Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem _ hy)
    exact hy0 (IsLocalization.injective (Localization.AtPrime v.asIdeal)
      v.asIdeal.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime v.asIdeal)
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJv_ne_bot hϖ
  have hmax_v : maximalIdeal (Localization.AtPrime v.asIdeal) = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hpow_le : maximalIdeal (Localization.AtPrime v.asIdeal) ^ max k e ≤ Jv := by
    rw [hmax_v, he, ← Ideal.span_singleton_pow]
    exact Ideal.pow_le_pow_right (le_max_right k e)
  let n := max k e
  obtain ⟨rn, hrn⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I₀ n x)
  have hdiff_mem : r - rn ∈ I₀ ^ k := by
    have hfac := AdicCompletion.factor_evalₐ (le_max_left k e) x
    rw [← hrn, ← hr, Ideal.Quotient.factor_mk] at hfac
    exact Ideal.Quotient.eq.mp hfac.symm
  have hev_n : AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime v.asIdeal)) n (ψ v x) =
      0 := by
    rw [hψ_zero v, map_zero]
  dsimp only [ψ] at hev_n
  rw [AdicCompletion.evalₐ_mapₐ, ← hrn, Ideal.quotientMap_mk,
    Ideal.Quotient.eq_zero_iff_mem] at hev_n
  have hrn_mem : algebraMap A (Localization.AtPrime v.asIdeal) rn ∈ Jv := hpow_le hev_n
  have hdiff_Jv : algebraMap A (Localization.AtPrime v.asIdeal) (r - rn) ∈ Jv :=
    Ideal.mem_map_of_mem _ hdiff_mem
  have hr_eq : algebraMap A (Localization.AtPrime v.asIdeal) r =
      algebraMap A (Localization.AtPrime v.asIdeal) (r - rn) +
        algebraMap A (Localization.AtPrime v.asIdeal) rn := by
    rw [map_sub, sub_add_cancel]
  rw [hr_eq]
  exact Jv.add_mem hdiff_Jv hrn_mem

/-- **Reduced completion of 1D N-1 local domains**: if `D` is a 1-dimensional Noetherian local
N-1 integral domain, then `AdicCompletion (maximalIdeal D) D` is reduced. -/
theorem isReduced_adicCompletion_of_isN1_dim_one {D : Type u} [CommRing D] [IsDomain D]
    [IsLocalRing D] [IsNoetherianRing D] [TauCeti.Ring.IsN1 D] (hdim : ringKrullDim D = 1) :
    _root_.IsReduced (AdicCompletion (maximalIdeal D) D) := by
  let K := FractionRing D
  let D_ic := integralClosure D K
  obtain ⟨hfin, hnoeth, _, hint, hfaith, hdim_ic, hded, _⟩ :=
    integralClosure_dedekind_and_finite_max hdim
  have _ : Module.Finite D D_ic := hfin
  have _ : IsNoetherianRing D_ic := hnoeth
  have _ : Algebra.IsIntegral D D_ic := hint
  have _ : FaithfulSMul D D_ic := hfaith
  have _ : IsDedekindDomain D_ic := hded
  let I₀ : Ideal D_ic := (maximalIdeal D).map (algebraMap D D_ic)
  have hinj_D : Function.Injective (algebraMap D D_ic) :=
    (faithfulSMul_iff_algebraMap_injective D D_ic).mp hfaith
  have hI₀_ne_bot : I₀ ≠ ⊥ := fun hbot ↦ by
    obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (maximal_ne_bot_of_dim_one hdim (maximalIdeal.isMaximal D))
    have h0 : algebraMap D D_ic m = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem _ hm)
    exact hm0 (hinj_D (h0.trans (map_zero _).symm))
  have hI₀_le : ∀ (M : Ideal D_ic), M.IsMaximal → I₀ ≤ M := fun M hM ↦ by
    have _ : M.IsMaximal := hM
    have hcomap : M.comap (algebraMap D D_ic) = maximalIdeal D :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
        (algebraMap D D_ic) (Algebra.IsIntegral.isIntegral (R := D)) M)
    exact Ideal.map_le_iff_le_comap.mpr hcomap.ge
  have hred_ic : _root_.IsReduced (AdicCompletion I₀ D_ic) :=
    isReduced_adicCompletion_of_dedekind hdim_ic hI₀_ne_bot hI₀_le
  have hmap_inj := mapₐ_injective_of_finite_injective (D := D) (B := D_ic) hinj_D
  exact isReduced_of_injective _ hmap_inj

/-- The quotient map `S →+* S ⧸ p` of a local ring by a proper ideal is a local homomorphism. -/
private lemma isLocalHom_quotient_mk {S : Type u} [CommRing S] [IsLocalRing S]
    (p : Ideal S) (hp : p ≠ ⊤) : IsLocalHom (Ideal.Quotient.mk p) := by
  have _ : Nontrivial (S ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp
  have _ : IsLocalRing (S ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  refine ⟨fun a ha ↦ ?_⟩
  by_contra hnu
  have ham : a ∈ maximalIdeal S := (mem_maximalIdeal a).mpr hnu
  have hmk_m : Ideal.Quotient.mk p a ∈ maximalIdeal (S ⧸ p) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ ham
  exact (mem_maximalIdeal (Ideal.Quotient.mk p a)).mp hmk_m ha

/-- For a Noetherian local ring `S` and a proper ideal `p`, the kernel of
`adicCompletionMap (Ideal.Quotient.mk p)` is `p.map (algebraMap S S^∧)`. -/
private lemma ker_adicCompletionMap_mk_eq_map {S : Type u} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] (p : Ideal S) (hp : p ≠ ⊤) :
    have _ : Nontrivial (S ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp
    have _ : IsLocalRing (S ⧸ p) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
    have _ : IsLocalHom (Ideal.Quotient.mk p) := isLocalHom_quotient_mk p hp
    RingHom.ker (adicCompletionMap (Ideal.Quotient.mk p)) =
      p.map (algebraMap S (AdicCompletion (maximalIdeal S) S)) := by
  have _ : Nontrivial (S ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp
  have _ : IsLocalRing (S ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have _ : IsLocalHom (Ideal.Quotient.mk p) := isLocalHom_quotient_mk p hp
  let I := maximalIdeal S
  let S_hat := AdicCompletion I S
  let π : S →+* S ⧸ p := Ideal.Quotient.mk p
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hmap_zero : AdicCompletion.map I (Submodule.mkQ p) x = 0 := by
      refine AdicCompletion.ext fun n ↦ ?_
      have hev : AdicCompletion.evalₐ (maximalIdeal (S ⧸ p)) n (adicCompletionMap π x) = 0 := by
        rw [hx, map_zero]
      have hev_eq := evalₐ_mapₐ_int π (maximalIdeal_le_comap_of_isLocalHom π) n x
      change AdicCompletion.evalₐ (maximalIdeal (S ⧸ p)) n (adicCompletionMap π x) = _ at hev_eq
      rw [hev_eq] at hev
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
      rw [← hr, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hev
      have hmax_q : maximalIdeal (S ⧸ p) = I.map π :=
        (IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective).symm
      rw [hmax_q, ← Ideal.map_pow] at hev
      have hmem_smul : Submodule.mkQ p r ∈ I ^ n • (⊤ : Submodule S (S ⧸ p)) := by
        have hsmul : ((I ^ n • (⊤ : Submodule S (S ⧸ p)) : Submodule S (S ⧸ p)) : Set (S ⧸ p)) =
            ((I ^ n).map π : Set (S ⧸ p)) := by
          ext y
          change y ∈ I ^ n • (⊤ : Submodule S (S ⧸ p)) ↔ y ∈ (I ^ n).map π
          rw [Ideal.smul_top_eq_map]
          rfl
        change π r ∈ ((I ^ n • (⊤ : Submodule S (S ⧸ p)) : Submodule S (S ⧸ p)) : Set (S ⧸ p))
        rw [hsmul]
        exact hev
      have hxval : x.val n = Submodule.Quotient.mk r := by
        have hq : Ideal.Quotient.factor (le_of_eq (Ideal.mul_top (I ^ n)).symm)
            (AdicCompletion.evalₐ I n x) = x.val n :=
          AdicCompletion.factor_evalₐ_eq_eval (I := I) (n := n) x
            (le_of_eq (Ideal.mul_top (I ^ n)).symm)
        rw [← hq, ← hr]
        rfl
      change ((AdicCompletion.map I (Submodule.mkQ p)) x).val n = 0
      rw [AdicCompletion.map_val_apply, hxval]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hmem_smul
    have hnat := AdicCompletion.ofTensorProduct_naturality I (Submodule.mkQ p)
    have hbijQ := AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I (S ⧸ p)
    have htmul_zero : (Submodule.mkQ p).lTensor S_hat (x ⊗ₜ[S] (1 : S)) = 0 := by
      apply hbijQ.1
      rw [map_zero]
      have h1 := LinearMap.congr_fun hnat (x ⊗ₜ[S] (1 : S))
      simp only [LinearMap.comp_apply, AdicCompletion.ofTensorProduct_tmul] at h1
      have h2 : AdicCompletion.map I (Submodule.mkQ p) (x • AdicCompletion.of I S 1) = 0 := by
        have hof1 : AdicCompletion.of I S (1 : S) = 1 := rfl
        rw [hof1, smul_eq_mul, mul_one]
        exact hmap_zero
      exact h1.symm.trans h2
    have hexact := lTensor_exact S_hat (LinearMap.exact_subtype_mkQ p) (Submodule.mkQ_surjective p)
    obtain ⟨t, ht⟩ := (hexact _).mp htmul_zero
    have hrid : TensorProduct.rid S S_hat (x ⊗ₜ[S] (1 : S)) = x := by simp
    rw [← hrid, ← ht]
    refine TensorProduct.inductionOn (motive := fun z ↦
      TensorProduct.rid S S_hat (p.subtype.lTensor S_hat z) ∈ p.map (algebraMap S S_hat)) t
      (fun y a ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ by
        rw [map_add, map_add]; exact Ideal.add_mem _ h₁ h₂)
    simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, TensorProduct.rid_tmul]
    rw [Algebra.smul_def, mul_comm]
    exact Ideal.mul_mem_left _ y (Ideal.mem_map_of_mem _ a.2)
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change adicCompletionMap π (AdicCompletion.of I S a) = 0
    rw [adicCompletionMap_of, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

/-- Localization preserves radical ideals. -/
private lemma isRadical_map_localization {A : Type u} [CommRing A] {q J : Ideal A} [q.IsPrime]
    (hJ : J.IsRadical) : (J.map (algebraMap A (Localization.AtPrime q))).IsRadical := by
  intro x ⟨n, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [pow_zero] at hn
    rw [Ideal.eq_top_of_isUnit_mem _ hn isUnit_one]
    trivial
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj q.primeCompl x
  have hx_eq : x = IsLocalization.mk' (Localization.AtPrime q) a s :=
    IsLocalization.eq_mk'_iff_mul_eq.mpr hs
  rw [hx_eq] at hn ⊢
  have hpow : (IsLocalization.mk' (Localization.AtPrime q) a s) ^ n ∈
      J.map (algebraMap A (Localization.AtPrime q)) := hn
  rw [← IsLocalization.mk'_pow,
    IsLocalization.mem_map_algebraMap_iff q.primeCompl (Localization.AtPrime q)] at hpow
  obtain ⟨⟨⟨j, hj⟩, t⟩, hjt⟩ := hpow
  have h1 : algebraMap A (Localization.AtPrime q) (t.1 * a ^ n) =
      algebraMap A (Localization.AtPrime q) (s.1 ^ n * j) := by
    have h2 := congrArg
      (fun z ↦ algebraMap A (Localization.AtPrime q) ((s ^ n : q.primeCompl) : A) * z) hjt
    simp only [← mul_assoc] at h2
    rw [IsLocalization.mk'_spec' (Localization.AtPrime q) (a ^ n) (s ^ n)] at h2
    have h2' : algebraMap A (Localization.AtPrime q) (a ^ n) *
        algebraMap A (Localization.AtPrime q) t.1 =
        algebraMap A (Localization.AtPrime q) (s.1 ^ n) *
          algebraMap A (Localization.AtPrime q) j := by
      simpa only [SubmonoidClass.coe_pow] using h2
    rw [map_mul, map_mul, mul_comm (algebraMap A _ t.1)]
    exact h2'
  rw [IsLocalization.eq_iff_exists q.primeCompl (Localization.AtPrime q)] at h1
  obtain ⟨u, hu⟩ := h1
  have hmem_pow : (u.1 * t.1 * a) ^ n ∈ J := by
    have heq : (u.1 * t.1 * a) ^ n = (u.1 * t.1) ^ (n - 1) * (u.1 * (t.1 * a ^ n)) := by
      cases n with
      | zero => omega
      | succ k => rw [Nat.add_sub_cancel]; ring
    rw [heq, hu]
    exact J.mul_mem_left _ (J.mul_mem_left _ (J.mul_mem_left _ hj))
  have hmem : u.1 * t.1 * a ∈ J := hJ ⟨n, hmem_pow⟩
  have hmk_eq : IsLocalization.mk' (Localization.AtPrime q) a s =
      IsLocalization.mk' (Localization.AtPrime q) (u.1 * t.1 * a) (u * t * s) := by
    rw [IsLocalization.mk'_eq_iff_eq]
    simp only [Submonoid.coe_mul, map_mul]
    ring
  rw [hmk_eq, IsLocalization.mk'_eq_mul_mk'_one]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hmem)

/-- **Descent of a formal height-2 equimultiple curve**: on a 3D regular local ring `S`,
if `f` is prime with `E f ∉ Ideal.span {f}`, `2 ≤ m`, every 1D quotient `S ⧸ p` is N-1,
and `of f ∈ q ^ m` for a height-2 prime `q` of `S^∧`, then `p := q.comap of` has
`ringKrullDim (S ⧸ p) = 1` and `algebraMap S S_p f ∈ (p · S_p) ^ m`. -/
theorem exists_heightTwo_equimultiple_of_formal_mem_pow {S : Type u} [CommRing S]
    [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {f : S} (hf_prime : Prime f) {E : Derivation ℤ S S} (hEf : E f ∉ Ideal.span {f})
    {m : ℕ} (hm : 2 ≤ m)
    (hN1 : ∀ (p : Ideal S) [p.IsPrime], ringKrullDim (S ⧸ p) = 1 → TauCeti.Ring.IsN1 (S ⧸ p))
    {q : Ideal (AdicCompletion (maximalIdeal S) S)} [q.IsPrime]
    (hq_ht : q.height = 2)
    (hfq : AdicCompletion.of (maximalIdeal S) S f ∈ q ^ m) :
    ∃ (p : Ideal S) (_ : p.IsPrime), ringKrullDim (S ⧸ p) = 1 ∧
      algebraMap S (Localization.AtPrime p) f ∈
        (p.map (algebraMap S (Localization.AtPrime p))) ^ m := by
  let S_hat := AdicCompletion (maximalIdeal S) S
  let ι : S →+* S_hat := algebraMap S S_hat
  let p : Ideal S := q.comap ι
  have hp_prime : p.IsPrime := Ideal.IsPrime.comap ι
  have _ : p.IsPrime := hp_prime
  have hfq2 : ι f ∈ q ^ 2 := Ideal.pow_le_pow_right hm hfq
  have hp_ht : p.height = 2 :=
    height_comap_eq_two_of_mem_sq_adicCompletion hf_prime E hEf q hq_ht hfq2
  have hdim_q : ringKrullDim (S ⧸ p) = 1 := by
    have hcm : Module.IsCohenMacaulay S S := TauCeti.IsRegularLocalRing.isCohenMacaulay
    have hadd := hcm.height_add_ringKrullDim_quotient p
    rw [hp_ht, hdim] at hadd
    have _ : Nontrivial (S ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp_prime.ne_top
    cases hd : ringKrullDim (S ⧸ p) with
    | bot =>
      have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ p) := ringKrullDim_nonneg_of_nontrivial
      rw [hd] at h0
      simp at h0
    | coe d =>
      rw [hd] at hadd
      have hd_eq : d = 1 := by
        have h' : (2 : ℕ∞) + d = 3 := WithBot.coe_inj.mp hadd
        cases d with
        | top => simp at h'
        | coe k =>
          have hk : 2 + k = 3 := Nat.cast_injective (R := ℕ∞) (by simpa using h')
          exact congrArg Nat.cast (by omega : k = 1)
      rw [hd_eq]; rfl
  have _ : TauCeti.Ring.IsN1 (S ⧸ p) := hN1 p hdim_q
  have _ : Nontrivial (S ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp_prime.ne_top
  have _ : IsLocalRing (S ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have _ : IsLocalHom (Ideal.Quotient.mk p) := isLocalHom_quotient_mk p hp_prime.ne_top
  have hred_hat : _root_.IsReduced (AdicCompletion (maximalIdeal (S ⧸ p)) (S ⧸ p)) :=
    isReduced_adicCompletion_of_isN1_dim_one hdim_q
  have hker := ker_adicCompletionMap_mk_eq_map p hp_prime.ne_top
  have hp_rad : (p.map ι).IsRadical := by
    have hred_quot : _root_.IsReduced (S_hat ⧸ p.map ι) := by
      let φ_lift : S_hat ⧸ p.map ι →+* AdicCompletion (maximalIdeal (S ⧸ p)) (S ⧸ p) :=
        Ideal.Quotient.lift (p.map ι) (adicCompletionMap (Ideal.Quotient.mk p))
          fun a ha ↦ RingHom.mem_ker.mp (hker ▸ ha)
      have hinj : Function.Injective φ_lift := by
        rw [injective_iff_map_eq_zero]
        intro a ha
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker ▸ RingHom.mem_ker.mpr ha)
      exact isReduced_of_injective φ_lift hinj
    rwa [← Ideal.isRadical_iff_quotient_reduced] at hred_quot
  have _ : q.LiesOver p := ⟨rfl⟩
  let S_p := Localization.AtPrime p
  let S_hat_q := Localization.AtPrime q
  have hmap_pq_eq : (p.map ι).map (algebraMap S_hat S_hat_q) = maximalIdeal S_hat_q := by
    have hJq_rad : ((p.map ι).map (algebraMap S_hat S_hat_q)).IsRadical :=
      isRadical_map_localization hp_rad
    have hJq_le : (p.map ι).map (algebraMap S_hat S_hat_q) ≤ maximalIdeal S_hat_q := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q S_hat_q]
      exact Ideal.map_mono Ideal.map_comap_le
    rw [← hJq_rad.radical, Ideal.radical_eq_sInf]
    refine le_antisymm ?_ (le_sInf fun Q ⟨hJqQ, hQprime⟩ ↦ ?_)
    · exact sInf_le ⟨hJq_le, (maximalIdeal.isMaximal S_hat_q).isPrime⟩
    · have _ : Q.IsPrime := hQprime
      let q' : Ideal S_hat := Q.comap (algebraMap S_hat S_hat_q)
      have _ : q'.IsPrime := Ideal.IsPrime.comap _
      have hq'_le : q' ≤ q := by
        intro x hx
        by_contra hx_not
        have hu : IsUnit (algebraMap S_hat S_hat_q x) :=
          IsLocalization.map_units S_hat_q (⟨x, hx_not⟩ : q.primeCompl)
        exact hQprime.ne_top (Ideal.eq_top_of_isUnit_mem Q hx hu)
      have hp_le_q' : p ≤ q'.comap ι := by
        intro a ha
        exact hJqQ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha))
      have _ : Algebra.HasGoingDown S S_hat := Algebra.HasGoingDown.of_flat
      have hq'_ht_ge : (2 : ℕ∞) ≤ q'.height := by
        have hgd : (q'.comap ι).height ≤ q'.height := by
          rw [PrimeSpectrum.height_eq_orderHeight ⟨q'.comap ι, inferInstance⟩,
            PrimeSpectrum.height_eq_orderHeight ⟨q', inferInstance⟩, Order.height_eq_iSup_last_eq]
          refine iSup₂_le fun l hl ↦ ?_
          have : q'.LiesOver l.last.asIdeal := ⟨by rw [hl]⟩
          obtain ⟨L, hlen, hlast, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown l q'
          rw [← hlen]; exact Order.length_le_height (by rw [hlast])
        calc (2 : ℕ∞) = p.height := hp_ht.symm
          _ ≤ (q'.comap ι).height := Ideal.height_mono hp_le_q'
          _ ≤ q'.height := hgd
      have hq'_eq : q' = q := by
        by_contra hne
        have hlt : q' < q := lt_of_le_of_ne hq'_le hne
        have h3 : (3 : ℕ∞) ≤ q.height :=
          (add_le_add_left hq'_ht_ge 1).trans (by
            simpa [add_comm] using Ideal.height_add_one_le_of_lt_of_isPrime hlt)
        rw [hq_ht] at h3; exact absurd h3 (by decide)
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q S_hat_q, Ideal.map_le_iff_le_comap]
      exact hq'_eq.ge
  let _ : Algebra S_p S_hat_q := (Localization.localRingHom p q ι rfl).toAlgebra
  have _ : IsScalarTower S S_p S_hat_q := IsScalarTower.of_algebraMap_eq fun s ↦ by
    change algebraMap S_hat S_hat_q (ι s) =
      Localization.localRingHom p q ι rfl (algebraMap S S_p s)
    exact (Localization.localRingHom_to_map p q ι rfl s).symm
  have _ : Module.FaithfullyFlat S_p S_hat_q := inferInstance
  have hmem_q : algebraMap S_p S_hat_q (algebraMap S S_p f) ∈
      ((p.map (algebraMap S S_p)) ^ m).map (algebraMap S_p S_hat_q) := by
    rw [Ideal.map_pow, Ideal.map_map, ← IsScalarTower.algebraMap_eq S S_p S_hat_q,
      IsScalarTower.algebraMap_eq S S_hat S_hat_q, ← Ideal.map_map, hmap_pq_eq,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal q S_hat_q, ← Ideal.map_pow]
    rw [← IsScalarTower.algebraMap_apply S S_p S_hat_q,
      IsScalarTower.algebraMap_apply S S_hat S_hat_q]
    exact Ideal.mem_map_of_mem _ hfq
  have hmem_p : algebraMap S S_p f ∈ (p.map (algebraMap S S_p)) ^ m := by
    have hcomap := Ideal.comap_map_eq_self_of_faithfullyFlat (A := S_p) (B := S_hat_q)
      ((p.map (algebraMap S S_p)) ^ m)
    rw [← hcomap]
    exact hmem_q
  exact ⟨p, hp_prime, hdim_q, hmem_p⟩

/-! ### Section 4: Regular Parameters and Formal Limits in 2D Regular Local Rings -/

/-- In a 2D regular local ring with `Ideal.span {x, z} = maximalIdeal R`, `x` is prime and
`z ∉ Ideal.span {x}`. -/
theorem prime_and_notMem_of_span_pair_dim2 {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (hdim : ringKrullDim R = 2) {x z : R}
    (hspan : Ideal.span {x, z} = maximalIdeal R) :
    Prime x ∧ z ∉ Ideal.span {x} := by
  have hx_m : x ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp)
  have hz_m : z ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp)
  have h2 : (maximalIdeal R).spanFinrank = 2 := by
    have hreg : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
      _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hdim] at hreg
    exact_mod_cast hreg
  have hnot_span : ∀ t : R, Ideal.span {t} ≠ maximalIdeal R := fun t ht ↦ by
    have hrank : (maximalIdeal R).spanFinrank ≤ 1 := by
      rw [← ht]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton t)).trans
        (by simp)
    omega
  have hx_not_sq : x ∉ maximalIdeal R ^ 2 := fun hx2 ↦ by
    have hle : maximalIdeal R ≤ Ideal.span {z} ⊔ maximalIdeal R • maximalIdeal R := by
      have hspan_le : Ideal.span {x, z} ≤ Ideal.span {z} ⊔ maximalIdeal R • maximalIdeal R := by
        refine Ideal.span_le.mpr ?_
        rintro y (rfl | rfl)
        · exact Ideal.mem_sup_right (by simpa [sq, smul_eq_mul] using hx2)
        · exact Ideal.mem_sup_left (Ideal.subset_span rfl)
      rwa [hspan] at hspan_le
    have heq : Ideal.span {z} = maximalIdeal R :=
      le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr hz_m)
        (Submodule.le_of_le_smul_of_le_jacobson ((maximalIdeal R).fg_of_isNoetherianRing)
          (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge hle)
    exact hnot_span z heq
  have hx_prime : Prime x := by
    have _ : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
      TauCeti.IsRegularLocalRing.quotient_span_singleton hx_m hx_not_sq
    have _ : (Ideal.span {x}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime (Ideal.span {x})).mp inferInstance
    have hx0 : x ≠ 0 := fun h0 ↦ hx_not_sq (h0 ▸ Ideal.zero_mem _)
    exact (Ideal.span_singleton_prime hx0).mp inferInstance
  refine ⟨hx_prime, fun hz_in ↦ hnot_span x (le_antisymm ?_ ?_)⟩
  · exact (Ideal.span_singleton_le_iff_mem _).mpr hx_m
  · rw [← hspan, Ideal.span_le]
    rintro y (rfl | rfl)
    · exact Ideal.subset_span rfl
    · exact hz_in

/-- Formal limit along a Cauchy sequence of complementary regular parameters in a 2D regular local
ring: produces a regular parameter `w ∈ R^∧` with `Prime w` and `w ^ m ∣ of f₀`. -/
theorem dim2_blowup_formal_limit {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 2) {x₀ f₀ : R} (hx₀_m : x₀ ∈ maximalIdeal R) {m : ℕ} (hm : 2 ≤ m)
    (wseq : ℕ → R)
    (hspan_w : ∀ n, Ideal.span {x₀, wseq n} = maximalIdeal R)
    (hdiff : ∀ n, ∃ c : R, wseq (n + 1) = wseq n - c * x₀ ^ (n + 1))
    (hf_in : ∀ n, 1 ≤ n → f₀ ∈ Ideal.span {wseq n ^ m} ⊔ Ideal.span {x₀ ^ n}) :
    ∃ w : AdicCompletion (maximalIdeal R) R,
      Prime w ∧ w ^ m ∣ AdicCompletion.of (maximalIdeal R) R f₀ := by
  have hdiff_pow : ∀ {k l : ℕ}, k ≤ l → wseq l - wseq k ∈ maximalIdeal R ^ (k + 1) := by
    intro k l hkl
    induction hkl with
    | refl => rw [sub_self]; exact Ideal.zero_mem _
    | @step l hkl ih =>
      obtain ⟨c, hc⟩ := hdiff l
      have heq : wseq (l + 1) - wseq k = (wseq l - wseq k) - c * x₀ ^ (l + 1) := by rw [hc]; ring
      rw [heq]
      refine Ideal.sub_mem _ ih (Ideal.mul_mem_left _ c ?_)
      exact Ideal.pow_le_pow_right (Nat.add_le_add_right hkl 1) (Ideal.pow_mem_pow hx₀_m (l + 1))
  obtain ⟨w, hw_approx⟩ :
      ∃ w : AdicCompletion (maximalIdeal R) R,
        ∀ n : ℕ, w - AdicCompletion.of (maximalIdeal R) R (wseq n) ∈
          maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ (n + 1) := by
    refine ⟨mkAdicCompletion (maximalIdeal R)
      (fun n ↦ Ideal.Quotient.mk (maximalIdeal R ^ n) (wseq n))
      (fun {k l} hkl ↦ by
        rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
        exact Ideal.pow_le_pow_right (Nat.le_succ k) (hdiff_pow hkl)), fun n ↦ ?_⟩
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow,
      ← AdicCompletion.ker_evalₐ_eq_map_pow (maximalIdeal R).fg_of_isNoetherianRing (n + 1),
      RingHom.mem_ker, map_sub, sub_eq_zero, evalₐ_mkAdicCompletion]
    exact Ideal.Quotient.eq.mpr (hdiff_pow (Nat.le_succ n))
  have hof_m : ∀ r ∈ maximalIdeal R,
      AdicCompletion.of (maximalIdeal R) R r ∈ maximalIdeal (AdicCompletion (maximalIdeal R) R) :=
    fun r hr ↦ by
      rw [AdicCompletion.maximalIdeal_eq_map]
      exact Ideal.mem_map_of_mem _ hr
  have hdim_hat : ringKrullDim (AdicCompletion (maximalIdeal R) R) = 2 := by
    rw [TauCeti.AdicCompletion.ringKrullDim_eq, hdim]
  have hw_span_hat :
      Ideal.span {AdicCompletion.of (maximalIdeal R) R x₀, w} =
        maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
    have hw_m : w ∈ maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
      have h0 : w - AdicCompletion.of (maximalIdeal R) R (wseq 0) ∈
          maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
        simpa only [zero_add, pow_one] using hw_approx 0
      have hw0_m : wseq 0 ∈ maximalIdeal R :=
        hspan_w 0 ▸ Ideal.subset_span (Set.mem_insert_of_mem x₀ (Set.mem_singleton _))
      have heq : w = (w - AdicCompletion.of (maximalIdeal R) R (wseq 0)) +
          AdicCompletion.of (maximalIdeal R) R (wseq 0) := by ring
      rw [heq]; exact Ideal.add_mem _ h0 (hof_m _ hw0_m)
    refine le_antisymm (Ideal.span_le.mpr (by
      rintro t (rfl | rfl)
      · exact hof_m _ hx₀_m
      · exact hw_m)) ?_
    have hle : maximalIdeal (AdicCompletion (maximalIdeal R) R) ≤
        Ideal.span {AdicCompletion.of (maximalIdeal R) R x₀, w} ⊔
          maximalIdeal (AdicCompletion (maximalIdeal R) R) •
            maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
      rw [AdicCompletion.maximalIdeal_eq_map]
      refine Ideal.map_le_iff_le_comap.mpr ?_
      refine (hspan_w 1).symm.le.trans (Ideal.span_le.mpr ?_)
      rintro t (ht | ht)
      · rw [ht, SetLike.mem_coe, Ideal.mem_comap]
        exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))
      · rw [ht, SetLike.mem_coe, Ideal.mem_comap]
        have h1 : w - AdicCompletion.of (maximalIdeal R) R (wseq 1) ∈
            maximalIdeal (AdicCompletion (maximalIdeal R) R) •
              maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
          simpa only [show (1 : ℕ) + 1 = 2 from rfl, sq, smul_eq_mul] using hw_approx 1
        have h1' : w - AdicCompletion.of (maximalIdeal R) R (wseq 1) ∈
            Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R) •
              Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R) := by
          rwa [← AdicCompletion.maximalIdeal_eq_map]
        have heq : AdicCompletion.of (maximalIdeal R) R (wseq 1) =
            w - (w - AdicCompletion.of (maximalIdeal R) R (wseq 1)) := by ring
        change AdicCompletion.of (maximalIdeal R) R (wseq 1) ∈ _
        rw [heq]
        exact Ideal.sub_mem _
          (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
          (Ideal.mem_sup_right h1')
    exact Submodule.le_of_le_smul_of_le_jacobson
      ((maximalIdeal (AdicCompletion (maximalIdeal R) R)).fg_of_isNoetherianRing)
      (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge hle
  have hw_prime : Prime w := by
    have hspan_swap :
        Ideal.span {w, AdicCompletion.of (maximalIdeal R) R x₀} =
          maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
      rw [← hw_span_hat]
      congr 1; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact or_comm
    exact (prime_and_notMem_of_span_pair_dim2 hdim_hat hspan_swap).1
  refine ⟨w, hw_prime, ?_⟩
  have hmem_add : ∀ n : ℕ, 1 ≤ n →
      AdicCompletion.of (maximalIdeal R) R f₀ ∈
        Ideal.span {w ^ m} ⊔ maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ n := fun n hn ↦ by
    have hf0_hat : AdicCompletion.of (maximalIdeal R) R f₀ ∈
        Ideal.span {AdicCompletion.of (maximalIdeal R) R (wseq n) ^ m} ⊔
          Ideal.span {AdicCompletion.of (maximalIdeal R) R x₀ ^ n} := by
      have hmap := Ideal.mem_map_of_mem (algebraMap R (AdicCompletion (maximalIdeal R) R))
        (hf_in n hn)
      rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
        map_pow, map_pow] at hmap
      exact hmap
    have hwn_diff : AdicCompletion.of (maximalIdeal R) R (wseq n) ^ m - w ^ m ∈
        maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ n := by
      have hsub : AdicCompletion.of (maximalIdeal R) R (wseq n) - w ∈
          maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ n := by
        have h1 := Ideal.pow_le_pow_right (Nat.le_succ n) (hw_approx n)
        simpa using Submodule.neg_mem _ h1
      obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (AdicCompletion.of (maximalIdeal R) R (wseq n)) w m
      rw [hq]
      exact Ideal.mul_mem_right q _ hsub
    have hle_left : Ideal.span {AdicCompletion.of (maximalIdeal R) R (wseq n) ^ m} ≤
        Ideal.span {w ^ m} ⊔ maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ n := by
      rw [Ideal.span_singleton_le_iff_mem]
      have heq : AdicCompletion.of (maximalIdeal R) R (wseq n) ^ m =
          w ^ m + (AdicCompletion.of (maximalIdeal R) R (wseq n) ^ m - w ^ m) := by ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
        (Ideal.mem_sup_right hwn_diff)
    have hle_right : Ideal.span {AdicCompletion.of (maximalIdeal R) R x₀ ^ n} ≤
        Ideal.span {w ^ m} ⊔ maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ n := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_sup_right (Ideal.pow_mem_pow (hof_m _ hx₀_m) n)
    exact (sup_le hle_left hle_right) hf0_hat
  have hwm_ne_top : Ideal.span {w ^ m} ≠ (⊤ : Ideal (AdicCompletion (maximalIdeal R) R)) := by
    intro htop
    have hwm_m : w ^ m ∈ maximalIdeal (AdicCompletion (maximalIdeal R) R) :=
      Ideal.pow_le_self (by omega)
        (Ideal.pow_mem_pow ((mem_maximalIdeal w).mpr hw_prime.not_isUnit) m)
    exact (maximalIdeal.isMaximal _).ne_top
      (top_le_iff.mp (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr hwm_m))
  let Q := AdicCompletion (maximalIdeal R) R ⧸ Ideal.span {w ^ m}
  have _ : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hwm_ne_top
  have _ : IsLocalRing Q :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hkrull := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := Q) (M := Q)
    (maximalIdeal Q) (maximalIdeal.isMaximal Q).ne_top
  have hzero_Q :
      Ideal.Quotient.mk (Ideal.span {w ^ m}) (AdicCompletion.of (maximalIdeal R) R f₀) = 0 := by
    have hmem_inf : Ideal.Quotient.mk (Ideal.span {w ^ m})
        (AdicCompletion.of (maximalIdeal R) R f₀) ∈
        ⨅ n : ℕ, (maximalIdeal Q ^ n • ⊤ : Submodule Q Q) := by
      rw [Submodule.mem_iInf]
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [smul_eq_mul, Ideal.mul_top]
        have hmap := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {w ^ m}))
          (hmem_add n hn)
        rw [Ideal.map_sup, Ideal.map_pow,
          IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at hmap
        have hbot : (Ideal.span {w ^ m}).map (Ideal.Quotient.mk (Ideal.span {w ^ m})) = ⊥ := by
          rw [Ideal.map_span, Set.image_singleton, Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span rfl), Ideal.span_singleton_eq_bot]
        rwa [hbot, bot_sup_eq] at hmap
    rw [hkrull] at hmem_inf
    exact hmem_inf
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero_Q)

end

end AlgebraicGeometry

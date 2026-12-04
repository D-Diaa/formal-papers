module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

import Mathlib.Tactic

/-!
# Exterior-Power Operations on Higher Algebraic K-Theory and Exact Adams Operations

This module develops Daniel Grayson's exterior-power operations and Christophe Soule's
Newton-Girard Adams operations over localized rings of integers, modular prime-power quotients,
and p-adic integers without group-completion sheafification:

1. Localized number rings away from an odd prime, prime units, and modular/p-adic invertibility.
2. Split exact sequences of projective free modules and Koszul-Grayson exterior filtrations.
3. Special lambda-ring operations, splitting principles, and Grothendieck universal polynomials.
4. Subtraction-free Newton-Girard Adams operations and square-zero homotopy linearization.
5. Rank-filtered Grayson exterior and Adams operators over localized, modular, and p-adic rings.
6. Closed ground evaluations and boundary sharpness theorems.

## References

* D. R. Grayson, Exterior power operations on higher K-theory, K-Theory 3 (1989), 247-260.
* C. Soule, Operations en K-theorie algebrique, Canad. J. Math. 37 (1985), 488-550.
* C. Kratzer, Lambda-structure en K-theorie algebrique, J. Pure Appl. Algebra 18 (1980), 83-105.
-/

@[expose] public section
open Function Module Finset
open scoped TensorProduct Polynomial
namespace Algebra.KTheory.GraysonExteriorOp

/-! ### 1. Localized Number Rings Away from an Odd Prime and Split Projective Sequences -/

/-- Scoped primality instance for five supporting closed arithmetic evaluations. -/
scoped instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
private theorem domain_nontrivial_of_inj {A B : Type*} [CommRing A] [CommRing B] [Nontrivial A] (f
    : A →+* B) (hf : Function.Injective f) : Nontrivial B :=
  ⟨⟨f 0, f 1, fun h => zero_ne_one (hf h)⟩⟩
/-- Canonical invertible prime element inside the localized ring of integers of a field. -/
noncomputable def invPrimeUnit (F : Type*) [Field F] (l : ℕ) :
    (Localization.Away (l : NumberField.RingOfIntegers F))ˣ where
  val := algebraMap (NumberField.RingOfIntegers F)
    (Localization.Away (l : NumberField.RingOfIntegers F)) (l : NumberField.RingOfIntegers F)
  inv := IsLocalization.Away.invSelf
    (S := Localization.Away (l : NumberField.RingOfIntegers F)) (l : NumberField.RingOfIntegers F)
  val_inv := IsLocalization.Away.mul_invSelf (l : NumberField.RingOfIntegers F)
  inv_val := (mul_comm _ _).trans
    (IsLocalization.Away.mul_invSelf (l : NumberField.RingOfIntegers F))
/-- Underlying value of the canonical prime unit in the localized ring of integers. -/
@[scoped simp]
theorem invPrimeUnit_val (F : Type*) [Field F] (l : ℕ) :
    ((invPrimeUnit F l : (Localization.Away (l : NumberField.RingOfIntegers F))ˣ) :
      Localization.Away (l : NumberField.RingOfIntegers F)) =
      (l : Localization.Away (l : NumberField.RingOfIntegers F)) := by simp [invPrimeUnit]
/-- Multiplying the localized prime cast by the inverse component of the prime unit yields one. -/
theorem mul_invPrimeUnit_inv (F : Type*) [Field F] (l : ℕ) :
    (l : Localization.Away (l : NumberField.RingOfIntegers F)) * (invPrimeUnit F l).inv = 1 :=
  invPrimeUnit_val F l ▸ (invPrimeUnit F l).val_inv
/-- Injectivity of the canonical algebra map into the localization away from a prime. -/
theorem algebraMap_localized_injective (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime]
    : Function.Injective (algebraMap (NumberField.RingOfIntegers F) (Localization.Away (l :
    NumberField.RingOfIntegers F))) := by
  have hne : (l : NumberField.RingOfIntegers F) ≠ 0 := by
    exact_mod_cast (Fact.out : l.Prime).ne_zero
  refine IsLocalization.injective (M := Submonoid.powers (l : NumberField.RingOfIntegers F))
    (Localization.Away (l : NumberField.RingOfIntegers F)) ?_
  rintro _ ⟨n, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hne)
/-- Nontriviality and characteristic zero for the localized ring of integers away from a prime. -/
theorem nontrivial_and_charZero_localized (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact
    l.Prime] : Nontrivial (Localization.Away (l : NumberField.RingOfIntegers F)) ∧ CharZero
    (Localization.Away (l : NumberField.RingOfIntegers F)) :=
  let hinj := algebraMap_localized_injective F l
  ⟨domain_nontrivial_of_inj _ hinj, charZero_of_injective_algebraMap hinj⟩
/-- An odd prime cast into the localized ring of integers is a unit distinct from two. -/
theorem isUnit_localized_odd_prime (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] (hl
    : 3 ≤ l) : IsUnit (l : Localization.Away (l : NumberField.RingOfIntegers F)) ∧ (l :
    Localization.Away (l : NumberField.RingOfIntegers F)) ≠ (2 : Localization.Away (l :
    NumberField.RingOfIntegers F)) := by
  let hchar : CharZero (Localization.Away (l : NumberField.RingOfIntegers F)) :=
    (nontrivial_and_charZero_localized F l).2
  refine ⟨invPrimeUnit_val F l ▸ Units.isUnit (invPrimeUnit F l), fun heq => ?_⟩
  have hnat : l = 2 := by exact_mod_cast heq
  omega
/-- Invertibility and coprimality of two in odd prime-power modular rings. -/
theorem isUnit_two_zmod_odd_prime_pow (l m : ℕ) [Fact l.Prime] (hl : 3 ≤ l) : Nat.Coprime 2 (l ^ m)
    ∧ IsUnit (2 : ZMod (l ^ m)) := by
  have hcop : Nat.Coprime 2 l := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hdvd => by
    have heq : l = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp hdvd).symm
    omega
  have hpow : Nat.Coprime 2 (l ^ m) := hcop.pow_right m
  exact ⟨hpow, by simpa using (ZMod.isUnit_iff_coprime 2 (l ^ m)).mpr hpow⟩
/-- Invertibility of two in the ring of l-adic integers for every odd prime at least three. -/
theorem isUnit_two_padicInt_odd_prime (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) : IsUnit (2 : ℤ_[l]) := by
  have hndvd : ¬ (l ∣ 2) := fun hdvd => by
    have hle : l ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  rw [PadicInt.isUnit_iff, ← Nat.cast_two, PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hndvd
/-- Explicit split short exact sequence of finite projective free modules over a ring. -/
structure SplitExactSeq (R : Type*) [CommRing R] (r₁ r₂ : ℕ) where
  /-- Inclusion linear map from the first free summand into the middle module. -/
  inclMap : (Fin r₁ → R) →ₗ[R] (Fin (r₁ + r₂) → R)
  /-- Quotient projection linear map onto the second free module. -/
  projMap : (Fin (r₁ + r₂) → R) →ₗ[R] (Fin r₂ → R)
  /-- Left retraction linear map splitting the inclusion. -/
  retractMap : (Fin (r₁ + r₂) → R) →ₗ[R] (Fin r₁ → R)
  /-- Right section linear map splitting the quotient projection. -/
  sectionMap : (Fin r₂ → R) →ₗ[R] (Fin (r₁ + r₂) → R)
/-- Extensionality theorem for split exact sequences of free projective modules. -/
@[scoped ext]
theorem splitExactSeq_ext {R : Type*} [CommRing R] {r₁ r₂ : ℕ} {S₁ S₂ : SplitExactSeq R r₁ r₂} (h₁
    : S₁.inclMap = S₂.inclMap) (h₂ : S₁.projMap = S₂.projMap) (h₃ : S₁.retractMap = S₂.retractMap)
    (h₄ : S₁.sectionMap = S₂.sectionMap) : S₁ = S₂ := by
  cases S₁
  cases S₂
  subst h₁ h₂ h₃ h₄
  rfl
/-- Quadruple of composite linear maps reading all four components of a split exact sequence. -/
def splitSeqComps {R : Type*} [CommRing R] {r₁ r₂ : ℕ} (S : SplitExactSeq R r₁ r₂) : ((Fin r₁ → R)
    →ₗ[R] (Fin r₁ → R)) × ((Fin r₂ → R) →ₗ[R] (Fin r₂ → R)) × ((Fin r₁ → R) →ₗ[R] (Fin r₂ → R)) ×
    ((Fin (r₁ + r₂) → R) →ₗ[R] (Fin (r₁ + r₂) → R)) :=
  (S.retractMap.comp S.inclMap, S.projMap.comp S.sectionMap, S.projMap.comp S.inclMap,
    S.inclMap.comp S.retractMap + S.sectionMap.comp S.projMap)
/-- Canonical block-diagonal split exact sequence of free projective modules. -/
def canonicalSplitSeq (R : Type*) [CommRing R] (r₁ r₂ : ℕ) : SplitExactSeq R r₁ r₂ where
  inclMap :=
    { toFun := fun u => Fin.append u 0
      map_add' := fun _ _ => funext fun k => Fin.addCases (fun _ => by simp) (fun _ => by simp) k
      map_smul' := fun _ _ => funext fun k => Fin.addCases (fun _ => by simp) (fun _ => by simp) k }
  projMap :=
    { toFun := fun w j => w (Fin.natAdd r₁ j), map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  retractMap :=
    { toFun := fun w i => w (Fin.castAdd r₂ i), map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  sectionMap :=
    { toFun := fun v => Fin.append 0 v
      map_add' := fun _ _ => funext fun k => Fin.addCases (fun _ => by simp) (fun _ => by simp) k
      map_smul' := fun _ _ => funext fun k => Fin.addCases (fun _ => by simp) (fun _ => by simp) k }
/-- Shear-twisted split exact sequence associated to an off-diagonal linear map. -/
def shearedSplitSeq (R : Type*) [CommRing R] (r₁ r₂ : ℕ) (T : (Fin r₂ → R) →ₗ[R] (Fin r₁ → R)) :
    SplitExactSeq R r₁ r₂ :=
  let C := canonicalSplitSeq R r₁ r₂
  ⟨C.inclMap, C.projMap, C.retractMap + (-1 : R) • (T.comp C.projMap),
    C.sectionMap + C.inclMap.comp T⟩
/-- Splitting composite identities for the canonical split exact sequence. -/
theorem splitSeqComps_canonical (R : Type*) [CommRing R] (r₁ r₂ : ℕ) : splitSeqComps
    (canonicalSplitSeq R r₁ r₂) = (LinearMap.id, LinearMap.id, 0, LinearMap.id) := by
  refine Prod.ext
    (LinearMap.ext fun _ => funext fun _ => by simp [splitSeqComps, canonicalSplitSeq])
    (Prod.ext (LinearMap.ext fun _ => funext fun _ => by simp [splitSeqComps, canonicalSplitSeq])
      (Prod.ext (LinearMap.ext fun _ => funext fun _ => by simp [splitSeqComps, canonicalSplitSeq])
        (LinearMap.ext fun _ => funext fun k =>
          Fin.addCases (fun _ => by simp [splitSeqComps, canonicalSplitSeq])
            (fun _ => by simp [splitSeqComps, canonicalSplitSeq]) k)))
/-- Splitting composite identities for every shear-twisted split exact sequence. -/
theorem splitSeqComps_sheared (R : Type*) [CommRing R] (r₁ r₂ : ℕ) (T : (Fin r₂ → R) →ₗ[R] (Fin r₁
    → R)) : splitSeqComps (shearedSplitSeq R r₁ r₂ T) = (LinearMap.id, LinearMap.id, 0,
    LinearMap.id) := by
  let C := canonicalSplitSeq R r₁ r₂
  have hcan := splitSeqComps_canonical R r₁ r₂
  have hret : C.retractMap.comp C.inclMap = LinearMap.id := congrArg Prod.fst hcan
  have hsec : C.projMap.comp C.sectionMap = LinearMap.id := congrArg (fun p => p.2.1) hcan
  have hzero : C.projMap.comp C.inclMap = 0 := congrArg (fun p => p.2.2.1) hcan
  have hsum : ∀ w, C.inclMap (C.retractMap w) + C.sectionMap (C.projMap w) = w :=
    LinearMap.congr_fun (congrArg (fun p => p.2.2.2) hcan)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext hzero (LinearMap.ext fun w => ?_)))
  · dsimp [splitSeqComps, shearedSplitSeq]
    rw [LinearMap.add_comp, hret, LinearMap.smul_comp, LinearMap.comp_assoc, hzero,
      LinearMap.comp_zero, smul_zero, add_zero]
  · dsimp [splitSeqComps, shearedSplitSeq]
    rw [LinearMap.comp_add, hsec, ← LinearMap.comp_assoc, hzero, LinearMap.zero_comp, add_zero]
  · change C.inclMap (C.retractMap w + (-1 : R) • T (C.projMap w)) +
      (C.sectionMap (C.projMap w) + C.inclMap (T (C.projMap w))) = w
    rw [map_add, map_smul, neg_one_smul]
    abel_nf
    exact hsum w
/-- Injectivity, surjectivity, and middle exactness for any valid split exact sequence. -/
theorem validSplitSeq_exact {R : Type*} [CommRing R] {r₁ r₂ : ℕ} {S : SplitExactSeq R r₁ r₂} (hS :
    splitSeqComps S = (LinearMap.id, LinearMap.id, 0, LinearMap.id)) : Function.Injective S.inclMap
    ∧ Function.Surjective S.projMap ∧ Function.Exact S.inclMap S.projMap := by
  have hret : ∀ u, S.retractMap (S.inclMap u) = u := LinearMap.congr_fun (congrArg Prod.fst hS)
  have hsec : ∀ v, S.projMap (S.sectionMap v) = v :=
    LinearMap.congr_fun (congrArg (fun p => p.2.1) hS)
  have hzero : ∀ u, S.projMap (S.inclMap u) = 0 :=
    LinearMap.congr_fun (congrArg (fun p => p.2.2.1) hS)
  have hsum : ∀ w, S.inclMap (S.retractMap w) + S.sectionMap (S.projMap w) = w :=
    LinearMap.congr_fun (congrArg (fun p => p.2.2.2) hS)
  refine ⟨fun x y hxy => ?_, fun y => ⟨S.sectionMap y, hsec y⟩, fun w => ?_⟩
  · have hcongr := congrArg S.retractMap hxy
    rwa [hret x, hret y] at hcongr
  · rw [Set.mem_range]
    refine ⟨fun hker => ⟨S.retractMap w, ?_⟩, fun ⟨x, hx⟩ => hx ▸ hzero x⟩
    have hw := hsum w
    rwa [hker, map_zero, add_zero] at hw
/-- Direct-sum linear equivalence induced by any split exact sequence with valid composites. -/
def splitSeqEquiv {R : Type*} [CommRing R] {r₁ r₂ : ℕ} (S : SplitExactSeq R r₁ r₂) (hS :
    splitSeqComps S = (LinearMap.id, LinearMap.id, 0, LinearMap.id)) : ((Fin r₁ → R) × (Fin r₂ →
    R)) ≃ₗ[R] (Fin (r₁ + r₂) → R) :=
  LinearEquiv.ofLinearMap (S.inclMap.coprod S.sectionMap) (S.retractMap.prod S.projMap)
    (congrArg (fun p => p.2.2.2) hS)
    (by
      have hret : ∀ u, S.retractMap (S.inclMap u) = u := LinearMap.congr_fun (congrArg Prod.fst hS)
      have hsec : ∀ v, S.projMap (S.sectionMap v) = v :=
        LinearMap.congr_fun (congrArg (fun p => p.2.1) hS)
      have hzero : ∀ u, S.projMap (S.inclMap u) = 0 :=
        LinearMap.congr_fun (congrArg (fun p => p.2.2.1) hS)
      have hsum : ∀ w, S.inclMap (S.retractMap w) + S.sectionMap (S.projMap w) = w :=
        LinearMap.congr_fun (congrArg (fun p => p.2.2.2) hS)
      have hsec_ret : ∀ v : Fin r₂ → R, S.retractMap (S.sectionMap v) = 0 := fun v => by
        have hv := hsum (S.sectionMap v)
        rw [hsec v] at hv
        have hi_z : S.inclMap (S.retractMap (S.sectionMap v)) = 0 := by
          simpa [add_sub_cancel_right] using congrArg (fun z => z - S.sectionMap v) hv
        have hr_z := congrArg S.retractMap hi_z
        rwa [hret _, map_zero] at hr_z
      refine LinearMap.ext fun pair => Prod.ext ?_ ?_
      · change S.retractMap (S.inclMap pair.1 + S.sectionMap pair.2) = pair.1
        rw [map_add, hret pair.1, hsec_ret pair.2, add_zero]
      · change S.projMap (S.inclMap pair.1 + S.sectionMap pair.2) = pair.2
        rw [map_add, hzero pair.1, hsec pair.2, zero_add])
/-- Finite coordinate modules over localized rings of integers are char-zero, projective, free. -/
theorem localized_coord_projective_and_free (F : Type*) [Field F] [NumberField F] (l : ℕ)
    [Fact l.Prime] (r : ℕ) : CharZero (Localization.Away (l : NumberField.RingOfIntegers F)) ∧
    Module.Projective (Localization.Away (l : NumberField.RingOfIntegers F))
      (Fin r → Localization.Away (l : NumberField.RingOfIntegers F)) ∧
    Module.Free (Localization.Away (l : NumberField.RingOfIntegers F))
      (Fin r → Localization.Away (l : NumberField.RingOfIntegers F)) :=
  ⟨(nontrivial_and_charZero_localized F l).2, inferInstance, inferInstance⟩

/-! ### 2. Koszul-Grayson Exterior-Power Filtration Isomorphism and Determinant Action -/

/-- Exterior powers of finite free modules over localized rings are free with subset basis. -/
theorem localized_exteriorPower_free_and_basis (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact
    l.Prime] (r k : ℕ) : Nontrivial (Localization.Away (l : NumberField.RingOfIntegers F)) ∧
    Module.Free (Localization.Away (l : NumberField.RingOfIntegers F)) (⋀[Localization.Away (l :
    NumberField.RingOfIntegers F)]^k (Fin r → Localization.Away (l : NumberField.RingOfIntegers
    F))) ∧ Nonempty (⋀[Localization.Away (l : NumberField.RingOfIntegers F)]^k (Fin r →
    Localization.Away (l : NumberField.RingOfIntegers F)) ≃ₗ[ Localization.Away (l :
    NumberField.RingOfIntegers F)] (Set.powersetCard (Fin r) k → Localization.Away (l :
    NumberField.RingOfIntegers F))) := by
  let b :=
    (Pi.basisFun (Localization.Away (l : NumberField.RingOfIntegers F)) (Fin r)).exteriorPower k
  exact ⟨(nontrivial_and_charZero_localized F l).1, Module.Free.of_basis b,
    ⟨b.repr.trans (Finsupp.linearEquivFunOnFinite _ _ _)⟩⟩
/-- Above the module rank, exterior powers are subsingletons and induced exterior maps vanish. -/
theorem exteriorPower_subsingleton_and_map_zero_of_lt (R : Type*) [CommRing R] {r k : ℕ} (hrk : r <
    k) (f : (Fin r → R) →ₗ[R] (Fin r → R)) : Subsingleton (⋀[R]^k (Fin r → R)) ∧ exteriorPower.map
    k f = (0 : ⋀[R]^k (Fin r → R) →ₗ[R] ⋀[R]^k (Fin r → R)) := by
  let b := (Pi.basisFun R (Fin r)).exteriorPower k
  have hempty : IsEmpty (Set.powersetCard (Fin r) k) := ⟨fun s => by
    have hcard : s.val.card = k := s.prop
    have hle : s.val.card ≤ Fintype.card (Fin r) := Finset.card_le_univ s.val
    rw [Fintype.card_fin] at hle
    omega⟩
  have hsub : Subsingleton (⋀[R]^k (Fin r → R)) :=
    ⟨fun x y => b.repr.injective (Finsupp.ext fun s => hempty.elim s)⟩
  exact ⟨hsub, LinearMap.ext fun _ => hsub.elim _ _⟩
private theorem fin_strictMono_eq_self {r : ℕ} (f : Fin r → Fin r) (hf : StrictMono f) : ∀ i : Fin
    r, f i = i := by
  have hge : ∀ n : ℕ, (hn : n < r) → n ≤ (f ⟨n, hn⟩).val := fun n => by
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro hn
      have hn' : n < r := Nat.lt_of_succ_lt hn
      have hlt : (f ⟨n, hn'⟩).val < (f ⟨n + 1, hn⟩).val :=
        hf (show (⟨n, hn'⟩ : Fin r) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
      have hprev := ih hn'
      omega
  have hle : ∀ d n : ℕ, (hn : n < r) → r - 1 - n = d → (f ⟨n, hn⟩).val ≤ n := fun d => by
    induction d with
    | zero =>
      intro n hn hd
      have hbound := (f ⟨n, hn⟩).isLt
      omega
    | succ d ih =>
      intro n hn hd
      have hn1 : n + 1 < r := by omega
      have hlt : (f ⟨n, hn⟩).val < (f ⟨n + 1, hn1⟩).val :=
        hf (show (⟨n, hn⟩ : Fin r) < ⟨n + 1, hn1⟩ from Nat.lt_succ_self n)
      have hnext := ih (n + 1) hn1 (by omega)
      omega
  exact fun i => Fin.ext (le_antisymm (hle (r - 1 - i.val) i.val i.isLt rfl) (hge i.val i.isLt))
/-- On the top exterior power, any matrix endomorphism acts on the volume generator by its det. -/
theorem exteriorPower_top_map_eq_det_smul (R : Type*) [CommRing R] (r : ℕ) (A : Matrix (Fin r) (Fin
    r) R) : exteriorPower.map r (Matrix.toLin' A) (exteriorPower.ιMulti R r (Pi.basisFun R (Fin
    r))) = Matrix.det A • exteriorPower.ιMulti R r (Pi.basisFun R (Fin r)) := by
  let b := Pi.basisFun R (Fin r)
  let topSet : Set.powersetCard (Fin r) r := ⟨Finset.univ, by simp⟩
  have huniq : ∀ s : Set.powersetCard (Fin r) r, s = topSet := fun s =>
    Subtype.ext (Finset.eq_univ_of_card s.val (s.prop.trans (Fintype.card_fin r).symm))
  have hemb : ∀ i : Fin r, Set.powersetCard.ofFinEmbEquiv.symm topSet i = i :=
    fin_strictMono_eq_self _ (Set.powersetCard.ofFinEmbEquiv.symm topSet).strictMono
  have hgen : exteriorPower.ιMulti R r b = b.exteriorPower r topSet := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    exact congrArg _ (funext fun i => by simp [hemb i])
  rw [exteriorPower.map_apply_ιMulti, hgen]
  refine (b.exteriorPower r).repr.injective (Finsupp.ext fun s => ?_)
  rw [huniq s, map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
    mul_one, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  have hmat : (Matrix.of fun i j : Fin r =>
      b.coord (Set.powersetCard.ofFinEmbEquiv.symm topSet j) ((Matrix.toLin' A ∘ b) i)) =
      A.transpose := Matrix.ext fun i j => by
    rw [Matrix.of_apply, hemb j]
    simp [b, Matrix.toLin'_apply]
  rw [hmat, Matrix.det_transpose]
/-- Canonical Koszul wedge map from a tensor product of exterior powers into the product module. -/
noncomputable def koszulTermMap (R M₁ M₂ : Type*) [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (a b : ℕ) : (⋀[R]^a M₁) ⊗[R] (⋀[R]^b M₂) →ₗ[R] ⋀[R]^(a + b) (M₁
    × M₂) :=
  _root_.TensorProduct.lift (((exteriorPower.wedge R (M₁ × M₂) a b).comp (exteriorPower.map a
    (LinearMap.inl R M₁ M₂))).compl₂ (exteriorPower.map b (LinearMap.inr R M₁ M₂)))
/-- Evaluating the Koszul wedge map on pure wedges concatenates vectors without sheafification. -/
theorem koszulTermMap_wedge_tmul (R M₁ M₂ : Type*) [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (a b : ℕ) (u : Fin a → M₁) (v : Fin b → M₂) : koszulTermMap R
    M₁ M₂ a b (exteriorPower.ιMulti R a u ⊗ₜ[R] exteriorPower.ιMulti R b v) = exteriorPower.ιMulti
    R (a + b) (Fin.append (LinearMap.inl R M₁ M₂ ∘ u) (LinearMap.inr R M₁ M₂ ∘ v)) := by
  apply Subtype.ext
  change ((exteriorPower.map a (LinearMap.inl R M₁ M₂) (exteriorPower.ιMulti R a u) :
    ExteriorAlgebra R (M₁ × M₂)) * (exteriorPower.map b (LinearMap.inr R M₁ M₂)
    (exteriorPower.ιMulti R b v) : ExteriorAlgebra R (M₁ × M₂))) = ExteriorAlgebra.ιMulti R (a + b)
    (Fin.append (LinearMap.inl R M₁ M₂ ∘ u) (LinearMap.inr R M₁ M₂ ∘ v))
  rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
    exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
    ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply]
  have happ : List.ofFn (fun i : Fin (a + b) => ExteriorAlgebra.ι R (M := M₁ × M₂)
        (Fin.append (LinearMap.inl R M₁ M₂ ∘ u) (LinearMap.inr R M₁ M₂ ∘ v) i)) =
      List.ofFn (fun i : Fin a => ExteriorAlgebra.ι R (M := M₁ × M₂) ((LinearMap.inl R M₁ M₂ ∘ u)
        i)) ++ List.ofFn (fun j : Fin b =>
          ExteriorAlgebra.ι R (M := M₁ × M₂) ((LinearMap.inr R M₁ M₂ ∘ v) j)) := by
    refine List.ext_getElem (by simp) fun n hn₁ _ => ?_
    simp only [List.getElem_ofFn]
    by_cases hlt : n < a
    · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
      have hfin : (⟨n, by simpa using hn₁⟩ : Fin (a + b)) = Fin.castAdd b ⟨n, hlt⟩ := rfl
      rw [hfin, Fin.append_left]
    · have hge : a ≤ n := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right (by simpa using hge), List.getElem_ofFn]
      have hlt_b : n - a < b := by
        simp only [List.length_ofFn] at hn₁
        omega
      have hfin : (⟨n, by simpa using hn₁⟩ : Fin (a + b)) = Fin.natAdd a ⟨n - a, hlt_b⟩ :=
        Fin.ext (by simp [Nat.add_sub_of_le hge])
      rw [hfin, Fin.append_right]
      exact congrArg _ (congrArg _ (Fin.ext (by simp)))
  rw [happ, List.prod_append]
/-- Index union map assembling antidiagonal subset pairs into fixed-cardinality subsets. -/
def koszulUnion (r₁ r₂ k : ℕ) (u : Σ p : {q : ℕ × ℕ // q ∈ Finset.antidiagonal k}, Set.powersetCard
    (Fin r₁) p.val.1 × Set.powersetCard (Fin r₂) p.val.2) : Set.powersetCard (Fin (r₁ + r₂)) k :=
  let I := u.2.1.val.map ⟨Fin.castAdd r₂, Fin.castAdd_injective r₁ r₂⟩
  let J := u.2.2.val.map ⟨Fin.natAdd r₁, Fin.natAdd_injective r₂ r₁⟩
  ⟨I ∪ J, by
    have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun z hzI hzJ => by
      rcases Finset.mem_map.mp hzI with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hzJ with ⟨j, _, heq⟩
      have hv := congrArg Fin.val (show Fin.natAdd r₁ j = Fin.castAdd r₂ i from heq)
      rw [Fin.val_natAdd, Fin.val_castAdd] at hv
      exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right r₁ j.val) (hv ▸ le_rfl)) i.isLt
    change (I ∪ J).card = k
    have h1 : u.2.1.val.card = u.1.val.1 := u.2.1.prop
    have h2 : u.2.2.val.card = u.1.val.2 := u.2.2.prop
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, h1, h2,
      Finset.mem_antidiagonal.mp u.1.prop]⟩
/-- Bijectivity of the Koszul index union map across the antidiagonal. -/
theorem koszulUnion_bijective (r₁ r₂ k : ℕ) : Function.Bijective (koszulUnion r₁ r₂ k) := by
  have hcross : ∀ (i : Fin r₁) (j : Fin r₂), Fin.castAdd r₂ i ≠ Fin.natAdd r₁ j := fun i j heq => by
    have hv := congrArg Fin.val heq
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  refine ⟨?_, fun s => ?_⟩
  · rintro ⟨⟨⟨a₁, b₁'⟩, hp₁⟩, ⟨⟨I₁, hI₁⟩, ⟨J₁, hJ₁⟩⟩⟩
      ⟨⟨⟨a₂, b₂'⟩, hp₂⟩, ⟨⟨I₂, hI₂⟩, ⟨J₂, hJ₂⟩⟩⟩ heq
    have hval := congrArg Subtype.val heq
    have hI_eq : I₁ = I₂ := Finset.ext fun i => by
      have hm := Finset.ext_iff.mp hval (Fin.castAdd r₂ i)
      simp only [koszulUnion, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        (Fin.castAdd_injective r₁ r₂).eq_iff, exists_eq_right] at hm
      simpa [show ¬ ∃ j ∈ J₁, Fin.natAdd r₁ j = Fin.castAdd r₂ i from fun ⟨j, _, hj⟩ => hcross i j
        hj.symm, show ¬ ∃ j ∈ J₂, Fin.natAdd r₁ j = Fin.castAdd r₂ i from fun ⟨j, _, hj⟩ => hcross
        i j hj.symm] using hm
    have hJ_eq : J₁ = J₂ := Finset.ext fun j => by
      have hm := Finset.ext_iff.mp hval (Fin.natAdd r₁ j)
      simp only [koszulUnion, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        (Fin.natAdd_injective r₂ r₁).eq_iff, exists_eq_right] at hm
      simpa [show ¬ ∃ i ∈ I₁, Fin.castAdd r₂ i = Fin.natAdd r₁ j from fun ⟨i, _, hi⟩ => hcross i j
        hi, show ¬ ∃ i ∈ I₂, Fin.castAdd r₂ i = Fin.natAdd r₁ j from fun ⟨i, _, hi⟩ => hcross i j
        hi] using hm
    subst hI_eq hJ_eq
    have ha : a₁ = a₂ := (show I₁.card = a₁ from hI₁).symm.trans hI₂
    have hb : b₁' = b₂' := (show J₁.card = b₁' from hJ₁).symm.trans hJ₂
    subst ha hb
    rfl
  · let I : Finset (Fin r₁) := Finset.univ.filter fun i => Fin.castAdd r₂ i ∈ s.val
    let J : Finset (Fin r₂) := Finset.univ.filter fun j => Fin.natAdd r₁ j ∈ s.val
    have hunion : (I.map ⟨Fin.castAdd r₂, Fin.castAdd_injective r₁ r₂⟩) ∪
        (J.map ⟨Fin.natAdd r₁, Fin.natAdd_injective r₂ r₁⟩) = s.val := Finset.ext fun z => by
      simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨?_, fun hz => Fin.addCases (motive := fun w => w ∈ s.val →
        (∃ a ∈ I, Fin.castAdd r₂ a = w) ∨ (∃ b ∈ J, Fin.natAdd r₁ b = w))
        (fun i hi => Or.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)
        (fun j hj => Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩) z hz⟩
      rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact (Finset.mem_filter.mp hi).2
      · exact (Finset.mem_filter.mp hj).2
    have hdisj : Disjoint (I.map ⟨Fin.castAdd r₂, Fin.castAdd_injective r₁ r₂⟩)
        (J.map ⟨Fin.natAdd r₁, Fin.natAdd_injective r₂ r₁⟩) :=
      Finset.disjoint_left.mpr fun z hzI hzJ => by
        rcases Finset.mem_map.mp hzI with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hzJ with ⟨j, _, heq⟩
        exact hcross i j heq.symm
    have hcard : I.card + J.card = k := by
      have hs : s.val.card = k := s.prop
      rw [← hs, ← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    exact ⟨⟨⟨(I.card, J.card), Finset.mem_antidiagonal.mpr hcard⟩, ⟨⟨I, rfl⟩, ⟨J, rfl⟩⟩⟩,
      Subtype.ext hunion⟩
/-- Explicit Koszul-Grayson equivalence decomposing the k-th exterior power of a split sum. -/
noncomputable def koszulExteriorEquiv (R : Type*) [CommRing R] (r₁ r₂ k : ℕ) : ((p : {q : ℕ × ℕ //
    q ∈ Finset.antidiagonal k}) → (⋀[R]^p.val.1 (Fin r₁ → R)) ⊗[R] (⋀[R]^p.val.2 (Fin r₂ → R)))
    ≃ₗ[R] ⋀[R]^k (Fin (r₁ + r₂) → R) := by
  let b₁ := Pi.basisFun R (Fin r₁)
  let b₂ := Pi.basisFun R (Fin r₂)
  let b := Pi.basisFun R (Fin (r₁ + r₂))
  let idxType := Σ p : {q : ℕ × ℕ // q ∈ Finset.antidiagonal k},
    Set.powersetCard (Fin r₁) p.val.1 × Set.powersetCard (Fin r₂) p.val.2
  let ePiece : ∀ p : {q : ℕ × ℕ // q ∈ Finset.antidiagonal k},
      ((⋀[R]^p.val.1 (Fin r₁ → R)) ⊗[R] (⋀[R]^p.val.2 (Fin r₂ → R))) ≃ₗ[R]
      ((Set.powersetCard (Fin r₁) p.val.1 × Set.powersetCard (Fin r₂) p.val.2) → R) :=
    fun p => (((b₁.exteriorPower p.val.1).tensorProduct (b₂.exteriorPower p.val.2)).repr).trans
      (Finsupp.linearEquivFunOnFinite R R _)
  let eSigma : ((p : {q : ℕ × ℕ // q ∈ Finset.antidiagonal k}) →
      (Set.powersetCard (Fin r₁) p.val.1 × Set.powersetCard (Fin r₂) p.val.2) → R) ≃ₗ[R]
      (idxType → R) :=
    { toFun := fun f u => f u.1 u.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      invFun := fun g p q => g ⟨p, q⟩, left_inv := fun _ => rfl
      right_inv := fun g => funext fun ⟨_, _⟩ => rfl }
  let eIdx := Equiv.ofBijective (koszulUnion r₁ r₂ k) (koszulUnion_bijective r₁ r₂ k)
  let eRight := (b.exteriorPower k).repr.trans (Finsupp.linearEquivFunOnFinite R R _)
  exact ((LinearEquiv.piCongrRight ePiece).trans eSigma).trans
    ((LinearEquiv.funCongrLeft R R eIdx.symm).trans eRight.symm)
/-- Koszul-Grayson filtration bijectivity over localized rings of integers away from a prime. -/
theorem koszulExteriorEquiv_localized_bijective (F : Type*) [Field F] [NumberField F] (l : ℕ)
    [Fact l.Prime] (r₁ r₂ k : ℕ) : CharZero (Localization.Away (l : NumberField.RingOfIntegers F)) ∧
    Function.Bijective (koszulExteriorEquiv (Localization.Away (l : NumberField.RingOfIntegers F))
      r₁ r₂ k) ∧ Function.Bijective (splitSeqEquiv (canonicalSplitSeq (Localization.Away (l :
      NumberField.RingOfIntegers F)) r₁ r₂) (splitSeqComps_canonical _ r₁ r₂)) :=
  ⟨(nontrivial_and_charZero_localized F l).2, (koszulExteriorEquiv _ r₁ r₂ k).bijective,
    (splitSeqEquiv _ (splitSeqComps_canonical _ r₁ r₂)).bijective⟩

/-! ### 3. Special Lambda-Ring Operations, Splitting Principle, and Universal Polynomials -/

/-- Total exterior polynomial associated to a rank-r split projective class. -/
noncomputable def totalLambdaPoly (R : Type*) [CommRing R] (r : ℕ) (u : Fin r → R) : Polynomial R :=
  ∏ i : Fin r, (1 + Polynomial.C (u i) * Polynomial.X)
/-- The k-th exterior-power operation on a rank-r split projective class. -/
noncomputable def splitLambdaOp (R : Type*) [CommRing R] (r k : ℕ) (u : Fin r → R) : R :=
  (totalLambdaPoly R r u).coeff k
/-- Constant term normalization of the zeroth exterior-power operation on split classes. -/
@[scoped simp]
theorem splitLambdaOp_zero (R : Type*) [CommRing R] (r : ℕ) (u : Fin r → R) : splitLambdaOp R r 0 u
    = 1 := by
  simp [splitLambdaOp, totalLambdaPoly, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
/-- Cartan exponential multiplicativity of the total exterior polynomial under direct sum. -/
theorem totalLambdaPoly_append (R : Type*) [CommRing R] (r₁ r₂ : ℕ) (u : Fin r₁ → R) (v : Fin r₂ →
    R) : totalLambdaPoly R (r₁ + r₂) (Fin.append u v) = totalLambdaPoly R r₁ u * totalLambdaPoly R
    r₂ v := by
  simp only [totalLambdaPoly]
  rw [Fin.prod_univ_add]
  simp
/-- Cartan sum formula for exterior-power operations on direct sums of split projective classes. -/
theorem splitLambdaOp_append (R : Type*) [CommRing R] (r₁ r₂ k : ℕ) (u : Fin r₁ → R) (v : Fin r₂ →
    R) : splitLambdaOp R (r₁ + r₂) k (Fin.append u v) = ∑ p ∈ Finset.antidiagonal k, splitLambdaOp
    R r₁ p.1 u * splitLambdaOp R r₂ p.2 v := by
  simp only [splitLambdaOp, totalLambdaPoly_append, Polynomial.coeff_mul]
/-- Agreement of splitLambdaOp with evaluation of the k-th elementary symmetric polynomial. -/
theorem splitLambdaOp_eq_aeval_esymm (R : Type*) [CommRing R] (r k : ℕ) (u : Fin r → R) :
    splitLambdaOp R r k u = MvPolynomial.aeval u (MvPolynomial.esymm (Fin r) ℤ k) := by
  rw [splitLambdaOp, totalLambdaPoly, Finset.prod_one_add]
  change Polynomial.lcoeff R k (∑ t ∈ (Finset.univ : Finset (Fin r)).powerset, ∏ i ∈ t,
    Polynomial.C (u i) * Polynomial.X) = _
  rw [map_sum (Polynomial.lcoeff R k)]
  have hterm : ∀ t : Finset (Fin r),
      Polynomial.lcoeff R k (∏ i ∈ t, Polynomial.C (u i) * Polynomial.X) =
        if k = t.card then ∏ i ∈ t, u i else 0 := fun t => by
    change (∏ i ∈ t, Polynomial.C (u i) * Polynomial.X).coeff k = _
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Polynomial.coeff_C_mul_X_pow]
  simp only [hterm, ← Finset.sum_filter, MvPolynomial.esymm, map_sum, map_prod,
    MvPolynomial.aeval_X]
  refine Finset.sum_congr (Finset.ext fun t => ?_) fun _ _ => rfl
  simp [Finset.mem_powersetCard, eq_comm]
/-- First exterior-power operation equals the sum of coordinates on split projective classes. -/
@[scoped simp]
theorem splitLambdaOp_one (R : Type*) [CommRing R] (r : ℕ) (u : Fin r → R) : splitLambdaOp R r 1 u
    = ∑ i : Fin r, u i := by
  rw [splitLambdaOp_eq_aeval_esymm]
  simp [MvPolynomial.esymm_one]
/-- Line-class splitting principle on a single coordinate generator. -/
theorem splitLambdaOp_single (R : Type*) [CommRing R] {r : ℕ} (i : Fin r) (c : R) : splitLambdaOp R
    r 1 (Pi.single i c) = c ∧ ∀ k : ℕ, 2 ≤ k → splitLambdaOp R r k (Pi.single i c) = 0 := by
  have hpoly : totalLambdaPoly R r (Pi.single i c) = 1 + Polynomial.C c * Polynomial.X := by
    simp only [totalLambdaPoly]
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
      fun j _ hji => by simp [Pi.single_eq_of_ne hji]]
    simp
  refine ⟨?_, fun k hk => ?_⟩
  · rw [splitLambdaOp_one, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      fun j _ hji => by simp [Pi.single_eq_of_ne hji]]
    simp
  · rw [splitLambdaOp, hpoly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X]
    simp [show k ≠ 0 by omega, show 1 ≠ k by omega]
/-- Top exterior power equals the diagonal determinant and higher exterior powers vanish. -/
theorem splitLambdaOp_top_and_gt (R : Type*) [CommRing R] (r : ℕ) (u : Fin r → R) : splitLambdaOp R
    r r u = (Matrix.diagonal u).det ∧ ∀ k : ℕ, r < k → splitLambdaOp R r k u = 0 := by
  refine ⟨?_, fun k hrk => ?_⟩
  · rw [splitLambdaOp_eq_aeval_esymm, Matrix.det_diagonal]
    have hpow : Finset.powersetCard r (Finset.univ : Finset (Fin r)) = {Finset.univ} :=
      Finset.ext fun s => by
        simp only [Finset.mem_powersetCard_univ, Finset.mem_singleton]
        exact ⟨fun hs => Finset.eq_univ_of_card s (hs.trans (Fintype.card_fin r).symm),
          fun hs => hs ▸ Fintype.card_fin r⟩
    simp [MvPolynomial.esymm, hpow]
  · have hemp : Finset.powersetCard k (Finset.univ : Finset (Fin r)) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hrk)
    simp [splitLambdaOp_eq_aeval_esymm, MvPolynomial.esymm, hemp]
/-- Grothendieck universal Newton polynomial expressing the degree-k power sum via esymm. -/
noncomputable def universalNewtonPoly (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  (MvPolynomial.esymmAlgEquiv (Fin k) ℤ (Fintype.card_fin k)).symm
    ⟨MvPolynomial.psum (Fin k) ℤ k, MvPolynomial.psum_isSymmetric (Fin k) ℤ k⟩
/-- Evaluating the universal Newton polynomial at elementary symmetric polynomials yields psum. -/
theorem aeval_esymm_universalNewtonPoly (k : ℕ) : MvPolynomial.aeval (fun i : Fin k =>
    MvPolynomial.esymm (Fin k) ℤ (i.val + 1)) (universalNewtonPoly k) = MvPolynomial.psum (Fin k) ℤ
    k := by
  have hval := congrArg Subtype.val
    ((MvPolynomial.esymmAlgEquiv (Fin k) ℤ (Fintype.card_fin k)).apply_symm_apply
      ⟨MvPolynomial.psum (Fin k) ℤ k, MvPolynomial.psum_isSymmetric (Fin k) ℤ k⟩)
  rwa [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply] at hval
/-- Permutation invariance of the elementary symmetric polynomial evaluated on k-fold wedges. -/
theorem isSymmetric_wedge_esymm (j k : ℕ) : MvPolynomial.IsSymmetric (MvPolynomial.aeval (fun s :
    Set.powersetCard (Fin (j * k)) k => ∏ i ∈ s.val, (MvPolynomial.X i : MvPolynomial (Fin (j * k))
    ℤ)) (MvPolynomial.esymm (Set.powersetCard (Fin (j * k)) k) ℤ j)) := by
  intro σ
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X]
  let permCard : Equiv.Perm (Set.powersetCard (Fin (j * k)) k) :=
    { toFun := fun s => ⟨s.val.map σ.toEmbedding, (Finset.card_map _).trans s.prop⟩
      invFun := fun s => ⟨s.val.map σ.symm.toEmbedding, (Finset.card_map _).trans s.prop⟩
      left_inv := fun s => Subtype.ext (Finset.ext fun _ => by simp)
      right_inv := fun s => Subtype.ext (Finset.ext fun _ => by simp) }
  let permOuter : Equiv.Perm (Finset (Set.powersetCard (Fin (j * k)) k)) :=
    { toFun := fun T => T.map permCard.toEmbedding
      invFun := fun T => T.map permCard.symm.toEmbedding
      left_inv := fun T => Finset.ext fun _ => by simp
      right_inv := fun T => Finset.ext fun _ => by simp }
  have hpow : Finset.powersetCard j (Finset.univ : Finset (Set.powersetCard (Fin (j * k)) k)) =
      (Finset.powersetCard j (Finset.univ : Finset (Set.powersetCard (Fin (j * k)) k))).map
        permOuter.toEmbedding := Finset.ext fun T => by
    simp only [Finset.mem_powersetCard_univ, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hT =>
        ⟨permOuter.symm T, by simpa [permOuter] using hT, permOuter.apply_symm_apply T⟩,
      fun ⟨S, hS, hST⟩ => hST ▸ by simpa [permOuter] using hS⟩
  conv_rhs => rw [hpow, Finset.sum_map]
  refine Finset.sum_congr rfl fun T _ => ?_
  change (∏ s ∈ T, ∏ i ∈ s.val, (MvPolynomial.rename σ) (MvPolynomial.X i)) =
    ∏ s ∈ T.map permCard.toEmbedding, ∏ i ∈ s.val, MvPolynomial.X i
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun s _ => ?_
  change (∏ i ∈ s.val, (MvPolynomial.rename σ) (MvPolynomial.X i)) =
    ∏ i ∈ s.val.map σ.toEmbedding, MvPolynomial.X i
  rw [Finset.prod_map]
  simp
/-- Grothendieck universal exterior-composition polynomial in j times k variables. -/
noncomputable def grothendieckCompPoly (j k : ℕ) : MvPolynomial (Fin (j * k)) ℤ :=
  (MvPolynomial.esymmAlgEquiv (Fin (j * k)) ℤ (Fintype.card_fin (j * k))).symm ⟨MvPolynomial.aeval
    (fun s : Set.powersetCard (Fin (j * k)) k => ∏ i ∈ s.val, (MvPolynomial.X i : MvPolynomial (Fin
    (j * k)) ℤ)) (MvPolynomial.esymm (Set.powersetCard (Fin (j * k)) k) ℤ j),
    isSymmetric_wedge_esymm j k⟩
/-- Universal Grothendieck composition identity for iterated exterior powers on split classes. -/
theorem aeval_grothendieckCompPoly_eq (R : Type*) [CommRing R] (j k : ℕ) (u : Fin (j * k) → R) :
    MvPolynomial.aeval (fun i : Fin (j * k) => splitLambdaOp R (j * k) (i.val + 1) u)
    (grothendieckCompPoly j k) = MvPolynomial.aeval (fun s : Set.powersetCard (Fin (j * k)) k => ∏
    i ∈ s.val, u i) (MvPolynomial.esymm (Set.powersetCard (Fin (j * k)) k) ℤ j) := by
  let esymmVec : Fin (j * k) → MvPolynomial (Fin (j * k)) ℤ :=
    fun i => MvPolynomial.esymm (Fin (j * k)) ℤ (i.val + 1)
  have hfun : (fun i : Fin (j * k) => splitLambdaOp R (j * k) (i.val + 1) u) =
      fun i : Fin (j * k) => MvPolynomial.aeval u (esymmVec i) :=
    funext fun i => splitLambdaOp_eq_aeval_esymm R (j * k) (i.val + 1) u
  have hext : MvPolynomial.aeval (fun i : Fin (j * k) => MvPolynomial.aeval u (esymmVec i)) =
      (MvPolynomial.aeval u).comp (MvPolynomial.aeval esymmVec) :=
    MvPolynomial.algHom_ext fun _ => by simp
  rw [hfun, AlgHom.congr_fun hext (grothendieckCompPoly j k), AlgHom.comp_apply]
  have h1 := congrArg Subtype.val
    ((MvPolynomial.esymmAlgEquiv (Fin (j * k)) ℤ (Fintype.card_fin (j * k))).apply_symm_apply
      ⟨MvPolynomial.aeval (fun s : Set.powersetCard (Fin (j * k)) k => ∏ i ∈ s.val, (MvPolynomial.X
      i : MvPolynomial (Fin (j * k)) ℤ)) (MvPolynomial.esymm (Set.powersetCard (Fin (j * k)) k) ℤ
      j), isSymmetric_wedge_esymm j k⟩)
  rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply] at h1
  change (MvPolynomial.aeval esymmVec) (grothendieckCompPoly j k) = _ at h1
  rw [h1]
  simp [MvPolynomial.esymm, map_sum, map_prod]

/-! ### 4. Newton-Girard Adams Operations and Square-Zero Homotopy Linearization -/

/-- Auxiliary Newton-Girard vector storing the first n Adams operations without subtraction. -/
def newtonAdamsVec {X B : Type*} [CommRing B] (lam : ℕ → X → B) (x : X) : (n : ℕ) → Fin n → B
  | 0 => fun i => nomatch i
  | n + 1 =>
      let prev := newtonAdamsVec lam x n
      Fin.snoc prev ((-1 : B) ^ n * ((n + 1 : ℕ) : B) * lam (n + 1) x +
        ∑ j : Fin n, (-1 : B) ^ j.val * lam (j.val + 1) x * prev (Fin.rev j))
private theorem newtonAdamsVec_prefix {X B : Type*} [CommRing B] (lam : ℕ → X → B) (x : X) : ∀ {m n
    : ℕ} (hmn : m ≤ n) (i : Fin m), newtonAdamsVec lam x n ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ =
    newtonAdamsVec lam x m i := by
  intro m n hmn
  induction hmn with
  | refl => exact fun _ => rfl
  | @step n hmn ih =>
    intro i
    have hlt : i.val < n := lt_of_lt_of_le i.isLt hmn
    have hcast : (⟨i.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = Fin.castSucc ⟨i.val, hlt⟩ := rfl
    rw [newtonAdamsVec, hcast, Fin.snoc_castSucc, ih i]
/-- Recursive Newton-Girard Adams operation constructed from the first k exterior operations. -/
def newtonAdamsOp {X B : Type*} [CommRing B] (lam : ℕ → X → B) (k : ℕ) (x : X) : B :=
  match k with
  | 0 => 0
  | n + 1 => newtonAdamsVec lam x (n + 1) (Fin.last n)
/-- General Newton-Girard recurrence expressing the (n+1)-st Adams operation from lower degrees. -/
theorem newtonAdamsOp_succ_eq {X B : Type*} [CommRing B] (lam : ℕ → X → B) (n : ℕ) (x : X) :
    newtonAdamsOp lam (n + 1) x = (-1 : B) ^ n * ((n + 1 : ℕ) : B) * lam (n + 1) x + ∑ j : Fin n,
    (-1 : B) ^ j.val * lam (j.val + 1) x * newtonAdamsOp lam ((Fin.rev j).val + 1) x := by
  dsimp only [newtonAdamsOp]
  rw [newtonAdamsVec, Fin.snoc_last]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
  have hle : (Fin.rev j).val + 1 ≤ n := (Fin.rev j).isLt
  have hp := newtonAdamsVec_prefix lam x hle (Fin.last (Fin.rev j).val)
  have hfin : (⟨(Fin.last (Fin.rev j).val).val,
      lt_of_lt_of_le (Fin.last (Fin.rev j).val).isLt hle⟩ : Fin n) = Fin.rev j := Fin.ext rfl
  rwa [hfin] at hp
/-- First Newton-Girard Adams identity: the first Adams operation equals the first exterior op. -/
@[scoped simp]
theorem newtonAdamsOp_one {X B : Type*} [CommRing B] (lam : ℕ → X → B) (x : X) :
    newtonAdamsOp lam 1 x = lam 1 x := by simpa using newtonAdamsOp_succ_eq lam 0 x
/-- Second Newton-Girard identity expressing the second Adams operation from degrees 1 and 2. -/
theorem newtonAdamsOp_two {X B : Type*} [CommRing B] (lam : ℕ → X → B) (x : X) : newtonAdamsOp lam
    2 x = (lam 1 x) ^ 2 - 2 * lam 2 x := by
  rw [newtonAdamsOp_succ_eq, Fin.sum_univ_one]
  have hrev : (Fin.rev (0 : Fin (0 + 1))).val + 1 = 1 := rfl
  rw [hrev, newtonAdamsOp_one]
  simp only [Fin.val_zero, pow_zero, one_mul]
  push_cast
  ring
/-- Third Newton-Girard identity expressing the third Adams operation as a cubic polynomial. -/
theorem newtonAdamsOp_three {X B : Type*} [CommRing B] (lam : ℕ → X → B) (x : X) : newtonAdamsOp
    lam 3 x = (lam 1 x) ^ 3 - 3 * lam 1 x * lam 2 x + 3 * lam 3 x := by
  rw [newtonAdamsOp_succ_eq, Fin.sum_univ_two]
  have hr0 : (Fin.rev (0 : Fin 2)).val + 1 = 2 := rfl
  have hr1 : (Fin.rev (1 : Fin 2)).val + 1 = 1 := rfl
  rw [hr0, hr1, newtonAdamsOp_two, newtonAdamsOp_one]
  simp only [Fin.val_zero, Fin.val_one]
  push_cast
  ring
private theorem neg_one_pow_sub_one_eq_add_one {B : Type*} [CommRing B] {k : ℕ} (hk : 1 ≤ k) : (-1
    : B) ^ (k - 1) = (-1 : B) ^ (k + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp [pow_add]
/-- Newton-Girard Adams operation on split projective classes constructed from splitLambdaOp. -/
noncomputable def splitAdamsOp (R : Type*) [CommRing R] (r k : ℕ) (u : Fin r → R) : R :=
  newtonAdamsOp (splitLambdaOp R r) k u
/-- Fundamental Newton-Girard theorem on split projective classes: Adams equals power sum. -/
theorem splitAdamsOp_eq_powerSum (R : Type*) [CommRing R] (r : ℕ) {k : ℕ} (hk : 1 ≤ k) (u : Fin r →
    R) : splitAdamsOp R r k u = ∑ i : Fin r, (u i) ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_comm 1 n]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [splitAdamsOp, newtonAdamsOp_succ_eq]
    have hnewton := congrArg (MvPolynomial.aeval u)
      (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin r) ℤ (n + 1) (Nat.succ_pos n))
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X, map_sub, map_mul, map_neg,
      map_one, map_natCast] at hnewton
    have hsign : (-1 : R) ^ (n + 1 + 1) = (-1 : R) ^ n := by
      rw [pow_add (-1 : R) n 2]
      simp
    rw [hnewton, ← splitLambdaOp_eq_aeval_esymm, hsign, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    let bij : Fin n ↪ (ℕ × ℕ) :=
      ⟨fun j => (j.val + 1, (Fin.rev j).val + 1),
        fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Prod.fst h))⟩
    have hset : ({a ∈ Finset.antidiagonal (n + 1) | a.1 ∈ Set.Ioo 0 (n + 1)} : Finset (ℕ × ℕ)) =
        (Finset.univ : Finset (Fin n)).map bij := Finset.ext fun ⟨a, b⟩ => by
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo, Finset.mem_map,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨hab, ha0, han⟩ => ⟨⟨a - 1, by omega⟩, ?_⟩, fun ⟨j, hj⟩ => ?_⟩
      · simp only [bij, Function.Embedding.coeFn_mk, Prod.mk.injEq, Fin.val_rev]
        omega
      · dsimp only [bij, Function.Embedding.coeFn_mk] at hj
        rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
        simp only [Fin.val_rev]
        omega
    rw [hset, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [bij, Function.Embedding.coeFn_mk]
    have hih := ih (Fin.rev j).val (Fin.rev j).isLt
    rw [splitAdamsOp] at hih
    rw [hih, ← splitLambdaOp_eq_aeval_esymm]
    have hpow : -((-1 : R) ^ (j.val + 1)) = (-1 : R) ^ j.val := by
      rw [pow_succ, mul_neg_one, neg_neg]
    calc
      (-1 : R) ^ j.val * splitLambdaOp R r (j.val + 1) u * ∑ i : Fin r, u i ^ ((Fin.rev j).val + 1)
        = -((-1 : R) ^ (j.val + 1)) * splitLambdaOp R r (j.val + 1) u *
              ∑ i : Fin r, u i ^ ((Fin.rev j).val + 1) := by rw [hpow]
      _ = -((-1 : R) ^ (j.val + 1) * splitLambdaOp R r (j.val + 1) u *
              ∑ i : Fin r, u i ^ ((Fin.rev j).val + 1)) := by ring
/-- Additivity under direct sum and multiplicative composition of split Adams operations. -/
theorem splitAdamsOp_append_and_comp (R : Type*) [CommRing R] (r₁ r₂ : ℕ) {j k : ℕ} (hj : 1 ≤ j)
    (hk : 1 ≤ k) (u : Fin r₁ → R) (v : Fin r₂ → R) : splitAdamsOp R (r₁ + r₂) k (Fin.append u v) =
    splitAdamsOp R r₁ k u + splitAdamsOp R r₂ k v ∧ splitAdamsOp R r₁ j (fun i => (u i) ^ k) =
    splitAdamsOp R r₁ (j * k) u := by
  have hjk : 1 ≤ j * k := Nat.mul_le_mul hj hk
  rw [splitAdamsOp_eq_powerSum R (r₁ + r₂) hk, splitAdamsOp_eq_powerSum R r₁ hk,
    splitAdamsOp_eq_powerSum R r₂ hk, splitAdamsOp_eq_powerSum R r₁ hj,
    splitAdamsOp_eq_powerSum R r₁ hjk]
  refine ⟨?_, Finset.sum_congr rfl fun _ _ => (pow_mul _ _ _).symm.trans (by rw [mul_comm k j])⟩
  rw [Fin.sum_univ_add]
  simp
/-- Lift of base ring and module operations to the trivial square-zero extension. -/
def sqZeroLambda {A M : Type*} [AddCommGroup M] (lam₀ : ℕ → A → A) (lam₁ : ℕ → (M →+ M)) (k : ℕ)
    (z : TrivSqZeroExt A M) : TrivSqZeroExt A M :=
  (lam₀ k z.fst, lam₁ k z.snd)
/-- Vanishing cross-products in the square-zero extension linearize Newton-Girard on inr. -/
theorem sqZero_newtonAdamsOp_inr {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [Module
    Aᵐᵒᵖ M] [IsCentralScalar A M] (lam₀ : ℕ → A → A) (hlam₀ : ∀ j : ℕ, 1 ≤ j → lam₀ j 0 = 0) (lam₁
    : ℕ → (M →+ M)) {k : ℕ} (hk : 1 ≤ k) (m : M) : (newtonAdamsOp (sqZeroLambda lam₀ lam₁) k
    (TrivSqZeroExt.inr m)).fst = 0 ∧ (newtonAdamsOp (sqZeroLambda lam₀ lam₁) k (TrivSqZeroExt.inr
    m)).snd = ((-1 : ℤ) ^ (k - 1) * (k : ℤ)) • lam₁ k m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_comm 1 n, Nat.add_sub_cancel]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [newtonAdamsOp_succ_eq]
    have hlam_inr : ∀ j : ℕ, 1 ≤ j →
        sqZeroLambda lam₀ lam₁ j (TrivSqZeroExt.inr m) = TrivSqZeroExt.inr (lam₁ j m) :=
      fun j hj => TrivSqZeroExt.ext (by simp [sqZeroLambda, hlam₀ j hj]) (by simp [sqZeroLambda])
    have hsum_zero : ∑ j : Fin n, (-1 : TrivSqZeroExt A M) ^ j.val *
        sqZeroLambda lam₀ lam₁ (j.val + 1) (TrivSqZeroExt.inr m) *
        newtonAdamsOp (sqZeroLambda lam₀ lam₁) ((Fin.rev j).val + 1) (TrivSqZeroExt.inr m) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hinr_prev : newtonAdamsOp (sqZeroLambda lam₀ lam₁) ((Fin.rev j).val + 1)
          (TrivSqZeroExt.inr m) =
          TrivSqZeroExt.inr (newtonAdamsOp (sqZeroLambda lam₀ lam₁) ((Fin.rev j).val + 1)
            (TrivSqZeroExt.inr m)).snd :=
        TrivSqZeroExt.ext (ih (Fin.rev j).val (Fin.rev j).isLt).1 rfl
      rw [hlam_inr (j.val + 1) (Nat.succ_pos j.val), hinr_prev, mul_assoc,
        TrivSqZeroExt.inr_mul_inr, mul_zero]
    rw [hsum_zero, add_zero, hlam_inr (n + 1) (Nat.succ_pos n)]
    have hint_cast : (-1 : TrivSqZeroExt A M) ^ n * ((n + 1 : ℕ) : TrivSqZeroExt A M) =
        (((-1 : ℤ) ^ n * ((n + 1 : ℕ) : ℤ) : ℤ) : TrivSqZeroExt A M) := by
      push_cast
      rfl
    let inrAdd : M →+ TrivSqZeroExt A M :=
      { toFun := TrivSqZeroExt.inr, map_zero' := TrivSqZeroExt.ext rfl rfl
        map_add' := fun _ _ => TrivSqZeroExt.ext (add_zero 0).symm rfl }
    have hzsmul : ∀ (c : ℤ) (v : M),
        (c : TrivSqZeroExt A M) * TrivSqZeroExt.inr v = TrivSqZeroExt.inr (c • v) := fun c v => by
      rw [← zsmul_eq_mul]
      exact (map_zsmul inrAdd c v).symm
    rw [hint_cast, hzsmul]
    exact ⟨rfl, rfl⟩

/-! ### 5. Grayson Rank-Filtered Exterior and Adams Operations on Higher K-Theory -/

/-- Elementary upper-triangular nilpotent filtration-shift matrix at coordinate (0, 1). -/
def nilpotentShift (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0
/-- Unipotent upper-triangular filtration change-of-basis matrix. -/
def unipotentUpper (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  1 + nilpotentShift R n
/-- Inverse unipotent upper-triangular filtration change-of-basis matrix. -/
def unipotentUpperInv (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  1 + (-1 : R) • nilpotentShift R n
private theorem nilpotentShift_mul_diag_shift (R : Type*) [CommRing R] (n : ℕ) (d : Fin n → R) :
    nilpotentShift R n * Matrix.diagonal d * nilpotentShift R n = 0 :=
  Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Matrix.mul_diagonal]
    simp only [nilpotentShift, Matrix.of_apply]
    by_cases ht1 : t.val = 1
    · have ht0 : t.val ≠ 0 := by omega
      simp [ht0]
    · simp [ht1]
/-- Exact matrix inversion between the unipotent filtration matrix and its signed inverse. -/
theorem unipotentUpper_mul_inv (R : Type*) [CommRing R] (n : ℕ) : unipotentUpper R n *
    unipotentUpperInv R n = 1 ∧ unipotentUpperInv R n * unipotentUpper R n = 1 := by
  have hsq : nilpotentShift R n * nilpotentShift R n = 0 := by
    simpa [Matrix.diagonal_one] using nilpotentShift_mul_diag_shift R n (fun _ => 1)
  refine ⟨?_, ?_⟩
  · rw [unipotentUpper, unipotentUpperInv, neg_one_smul, mul_add, add_mul, add_mul, one_mul,
      mul_one, one_mul, mul_neg, hsq, neg_zero, add_zero]
    exact add_neg_cancel_right 1 (nilpotentShift R n)
  · rw [unipotentUpper, unipotentUpperInv, neg_one_smul, mul_add, add_mul, add_mul, one_mul,
      mul_one, one_mul, neg_mul, hsq, neg_zero, add_zero]
    exact neg_add_cancel_right 1 (nilpotentShift R n)
/-- Diagonal exterior-weight eigenvalue matrix. -/
def graysonDiag (R : Type*) [CommRing R] (n k : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i => (-1 : R) ^ (k + 1) * (k : R) ^ i.val
/-- Non-diagonal upper-triangular Grayson exterior-power filtration matrix. -/
def graysonMatrix (R : Type*) [CommRing R] (n k : ℕ) : Matrix (Fin n) (Fin n) R :=
  unipotentUpper R n * graysonDiag R n k * unipotentUpperInv R n
/-- Rank-filtered Adams operation matrix with Soule weight eigenvalues. -/
def adamsMatrix (R : Type*) [CommRing R] (n k : ℕ) : Matrix (Fin n) (Fin n) R :=
  unipotentUpper R n * Matrix.diagonal (fun i : Fin n => (k : R) ^ (i.val + 1)) *
    unipotentUpperInv R n
private theorem unipotentConj_mul (R : Type*) [CommRing R] (n : ℕ) (D₁ D₂ : Matrix (Fin n) (Fin n)
    R) : (unipotentUpper R n * D₁ * unipotentUpperInv R n) * (unipotentUpper R n * D₂ *
    unipotentUpperInv R n) = unipotentUpper R n * (D₁ * D₂) * unipotentUpperInv R n := by
  calc
    (unipotentUpper R n * D₁ * unipotentUpperInv R n) *
        (unipotentUpper R n * D₂ * unipotentUpperInv R n)
        = unipotentUpper R n * D₁ * (unipotentUpperInv R n * unipotentUpper R n) * D₂ *
            unipotentUpperInv R n := by simp only [Matrix.mul_assoc]
    _ = unipotentUpper R n * (D₁ * D₂) * unipotentUpperInv R n := by
      rw [(unipotentUpper_mul_inv R n).2, Matrix.mul_one,
        Matrix.mul_assoc (unipotentUpper R n) D₁ D₂]
private theorem unipotentConj_diag_apply (R : Type*) [CommRing R] (n : ℕ) (d : Fin n → R) (i j :
    Fin n) : (unipotentUpper R n * Matrix.diagonal d * unipotentUpperInv R n) i j = Matrix.diagonal
    d i j + nilpotentShift R n i j * (d j - d i) := by
  have hzero := nilpotentShift_mul_diag_shift R n d
  have hexp : unipotentUpper R n * Matrix.diagonal d * unipotentUpperInv R n =
      Matrix.diagonal d + nilpotentShift R n * Matrix.diagonal d +
        (-1 : R) • (Matrix.diagonal d * nilpotentShift R n) := by
    simp only [unipotentUpper, unipotentUpperInv, add_mul, mul_add, one_mul, mul_one,
      Matrix.mul_smul, hzero, smul_zero, add_zero]
  rw [hexp, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring
/-- Identity normalization of the first Grayson exterior-power filtration matrix. -/
@[scoped simp]
theorem graysonMatrix_one (R : Type*) [CommRing R] (n : ℕ) : graysonMatrix R n 1 = 1 := by
  have hdiag : graysonDiag R n 1 = 1 := Matrix.ext fun i j => by
    by_cases hij : i = j
    · subst hij
      simp [graysonDiag]
    · simp [graysonDiag, hij]
  rw [graysonMatrix, hdiag, mul_one]
  exact (unipotentUpper_mul_inv R n).1
/-- Identity normalization of the first Adams filtration matrix. -/
@[scoped simp]
theorem adamsMatrix_one (R : Type*) [CommRing R] (n : ℕ) : adamsMatrix R n 1 = 1 := by
  have hdiag : (Matrix.diagonal fun i : Fin n => ((1 : ℕ) : R) ^ (i.val + 1)) = 1 :=
    Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
  rw [adamsMatrix, hdiag, mul_one]
  exact (unipotentUpper_mul_inv R n).1
/-- Upper-triangularity and exact associated-graded diagonal eigenvalues of graysonMatrix. -/
theorem graysonMatrix_upper_and_diag (R : Type*) [CommRing R] (n k : ℕ) : (∀ i j : Fin n, j.val <
    i.val → graysonMatrix R n k i j = 0) ∧ (∀ i : Fin n, graysonMatrix R n k i i = (-1 : R) ^ (k +
    1) * (k : R) ^ i.val) := by
  refine ⟨fun i j hlt => ?_, fun i => ?_⟩
  · have hij : i ≠ j := fun h => lt_irrefl _ (h ▸ hlt)
    rw [graysonMatrix, graysonDiag, unipotentConj_diag_apply]
    simp [Matrix.diagonal_apply_ne _ hij, nilpotentShift, show i.val ≠ 0 by omega]
  · rw [graysonMatrix, graysonDiag, unipotentConj_diag_apply, sub_self, mul_zero, add_zero,
      Matrix.diagonal_apply_eq]
/-- Explicit closed formula for the first superdiagonal filtration-mixing entry of graysonMatrix. -/
theorem graysonMatrix_offDiag_entry (R : Type*) [CommRing R] (q k : ℕ) : graysonMatrix R (q + 2) k
    0 1 = (-1 : R) ^ (k + 1) * ((k : R) - 1) := by
  have hne01 : (0 : Fin (q + 2)) ≠ 1 := fun h => by simpa using congrArg Fin.val h
  rw [graysonMatrix, graysonDiag, unipotentConj_diag_apply, Matrix.diagonal_apply_ne _ hne01]
  simp only [nilpotentShift, Matrix.of_apply, Fin.val_zero, Fin.val_one, and_self, ↓reduceIte,
    pow_zero, pow_one, mul_one, one_mul, zero_add]
  ring
/-- Linearized relation between Adams and Grayson matrices and composition identities. -/
theorem graysonMatrix_adams_relations (R : Type*) [CommRing R] (n : ℕ) {j k : ℕ} (hj : 1 ≤ j) (hk :
    1 ≤ k) : adamsMatrix R n k = ((-1 : R) ^ (k - 1) * (k : R)) • graysonMatrix R n k ∧ adamsMatrix
    R n j * adamsMatrix R n k = adamsMatrix R n (j * k) ∧ graysonMatrix R n j * graysonMatrix R n k
    = ((-1 : R) ^ ((j - 1) * (k - 1))) • graysonMatrix R n (j * k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [adamsMatrix, graysonMatrix, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, graysonDiag,
        neg_one_pow_sub_one_eq_add_one hk]
      have hsq : (-1 : R) ^ (k + 1) * (-1 : R) ^ (k + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        simp
      calc
        (k : R) ^ (a.val + 1) = ((-1 : R) ^ (k + 1) * (-1 : R) ^ (k + 1)) *
            ((k : R) * (k : R) ^ a.val) := by rw [hsq, one_mul, pow_succ']
        _ = (-1 : R) ^ (k + 1) * (k : R) * ((-1 : R) ^ (k + 1) * (k : R) ^ a.val) := by ring
    · simp [graysonDiag, hab]
  · rw [adamsMatrix, adamsMatrix, unipotentConj_mul, adamsMatrix, Matrix.diagonal_mul_diagonal]
    congr 2
    refine congrArg Matrix.diagonal (funext fun _ => ?_)
    push_cast
    rw [mul_pow]
  · rw [graysonMatrix, graysonMatrix, unipotentConj_mul, graysonMatrix, ← Matrix.smul_mul,
      ← Matrix.mul_smul]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [graysonDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.smul_apply, smul_eq_mul]
      obtain ⟨ja, rfl⟩ := Nat.exists_eq_add_of_le hj
      obtain ⟨ka, rfl⟩ := Nat.exists_eq_add_of_le hk
      simp only [Nat.add_sub_cancel_left]
      have hexp : 1 + ja + 1 + (1 + ka + 1) + 2 * (ja * ka) =
          ja * ka + ((1 + ja) * (1 + ka) + 1) + 2 := by ring
      have hsign : (-1 : R) ^ (1 + ja + 1) * (-1 : R) ^ (1 + ka + 1) =
          (-1 : R) ^ (ja * ka) * (-1 : R) ^ ((1 + ja) * (1 + ka) + 1) := by
        calc
          (-1 : R) ^ (1 + ja + 1) * (-1 : R) ^ (1 + ka + 1)
              = (-1 : R) ^ (1 + ja + 1 + (1 + ka + 1) + 2 * (ja * ka)) := by
                rw [pow_add _ _ (2 * _), pow_mul, ← pow_add]
                simp
          _ = (-1 : R) ^ (ja * ka) * (-1 : R) ^ ((1 + ja) * (1 + ka) + 1) := by
            rw [hexp, pow_add, pow_add]
            simp
      push_cast
      calc
        (-1 : R) ^ (1 + ja + 1) * ((1 : R) + ↑ja) ^ a.val * ((-1 : R) ^ (1 + ka + 1) * ((1 : R) +
          ↑ka) ^ a.val) = ((-1 : R) ^ (1 + ja + 1) * (-1 : R) ^ (1 + ka + 1)) *
                (((1 : R) + ↑ja) * ((1 : R) + ↑ka)) ^ a.val := by
              rw [mul_pow]
              ring
        _ = (-1 : R) ^ (ja * ka) * ((-1 : R) ^ ((1 + ja) * (1 + ka) + 1) *
              (((1 : R) + ↑ja) * ((1 : R) + ↑ka)) ^ a.val) := by
              rw [hsign]
              ring
    · simp [graysonDiag, hab]
/-- Ring-homomorphism functoriality of the Grayson exterior-power and Adams filtration matrices. -/
theorem mapMatrix_grayson_and_adams {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n k : ℕ)
    : f.mapMatrix (graysonMatrix R n k) = graysonMatrix S n k ∧ f.mapMatrix (adamsMatrix R n k) =
    adamsMatrix S n k := by
  have hns : f.mapMatrix (nilpotentShift R n) = nilpotentShift S n := Matrix.ext fun i j => by
    by_cases h : i.val = 0 ∧ j.val = 1
    · simp [nilpotentShift, h]
    · simp [nilpotentShift, h]
  have huu : f.mapMatrix (unipotentUpper R n) = unipotentUpper S n := by
    rw [unipotentUpper, map_add, map_one, hns, unipotentUpper]
  have huui : f.mapMatrix (unipotentUpperInv R n) = unipotentUpperInv S n := by
    rw [unipotentUpperInv, neg_one_smul, ← sub_eq_add_neg, map_sub, map_one, hns, unipotentUpperInv,
      neg_one_smul, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · simp only [graysonMatrix, map_mul, huu, huui]
    refine congrArg (· * unipotentUpperInv S n) (congrArg (unipotentUpper S n * ·)
      (Matrix.ext fun i j => ?_))
    by_cases hij : i = j
    · subst hij
      simp [graysonDiag]
    · simp [graysonDiag, hij]
  · simp only [adamsMatrix, map_mul, huu, huui]
    refine congrArg (· * unipotentUpperInv S n) (congrArg (unipotentUpper S n * ·)
      (Matrix.ext fun i j => ?_))
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
/-- Linear rank-filtered Grayson exterior-power operator on positive-degree higher K-modules. -/
def higherLambdaLin (R : Type*) [CommRing R] (q k : ℕ) : (Fin (q + 2) → R) →ₗ[R] (Fin (q + 2) → R)
    :=
  Matrix.mulVecLin (graysonMatrix R (q + 2) k)
/-- Positive-degree Adams operation constructed via Newton-Girard in the square-zero extension. -/
def higherNewtonAdams (R : Type*) [CommRing R] (q k : ℕ) (x : Fin (q + 2) → R) : Fin (q + 2) → R :=
  (newtonAdamsOp (sqZeroLambda (A := R) (M := Fin (q + 2) → R)
    (fun j a => if j = 0 then 1 else if j = 1 then a else 0)
    (fun j => (higherLambdaLin R q j).toAddMonoidHom)) k (TrivSqZeroExt.inr x)).snd
/-- Equivalence between square-zero Newton-Girard Adams and the rank-filtered Adams matrix. -/
theorem higherNewtonAdams_eq_adamsMatrix (R : Type*) [CommRing R] (q : ℕ) {k : ℕ} (hk : 1 ≤ k) (x :
    Fin (q + 2) → R) : higherNewtonAdams R q k x = Matrix.mulVecLin (adamsMatrix R (q + 2) k) x
    := by
  have hsq := (sqZero_newtonAdamsOp_inr (A := R) (M := Fin (q + 2) → R)
    (fun j a => if j = 0 then 1 else if j = 1 then a else 0)
    (fun j hj => by simp [show j ≠ 0 by omega])
    (fun j => (higherLambdaLin R q j).toAddMonoidHom) hk x).2
  dsimp only [higherNewtonAdams]
  rw [hsq, (graysonMatrix_adams_relations R (q + 2) hk hk).1]
  ext i
  simp [higherLambdaLin, Matrix.mulVec, dotProduct, zsmul_eq_mul, Finset.mul_sum]
/-- Exterior-power additive endomorphism on the localized number-ring higher K-module. -/
noncomputable def locHigherLambda (F : Type*) [Field F] (l q k : ℕ) : (Fin (q + 2) →
    Localization.Away (l : NumberField.RingOfIntegers F)) →+ (Fin (q + 2) → Localization.Away (l :
    NumberField.RingOfIntegers F)) :=
  (higherLambdaLin (Localization.Away (l : NumberField.RingOfIntegers F)) q k).toAddMonoidHom
/-- Newton-Girard Adams additive endomorphism on the localized number-ring higher K-module. -/
noncomputable def locHigherAdams (F : Type*) [Field F] (l q k : ℕ) : (Fin (q + 2) →
    Localization.Away (l : NumberField.RingOfIntegers F)) →+ (Fin (q + 2) → Localization.Away (l :
    NumberField.RingOfIntegers F)) :=
  (Matrix.mulVecLin
    (adamsMatrix (Localization.Away (l : NumberField.RingOfIntegers F)) (q + 2) k)).toAddMonoidHom
/-- Modular prime-power exterior-power additive endomorphism on higher K-theory. -/
def modHigherLambda (l m q k : ℕ) : (Fin (q + 2) → ZMod (l ^ m)) →+ (Fin (q + 2) → ZMod (l ^ m)) :=
  (higherLambdaLin (ZMod (l ^ m)) q k).toAddMonoidHom
/-- Modular prime-power Adams additive endomorphism on higher K-theory. -/
def modHigherAdams (l m q k : ℕ) : (Fin (q + 2) → ZMod (l ^ m)) →+ (Fin (q + 2) → ZMod (l ^ m)) :=
  (Matrix.mulVecLin (adamsMatrix (ZMod (l ^ m)) (q + 2) k)).toAddMonoidHom
/-- p-adic exterior-power additive endomorphism on higher K-theory over the l-adic integers. -/
noncomputable def padicHigherLambda (l : ℕ) [Fact l.Prime] (q k : ℕ) :
    (Fin (q + 2) → ℤ_[l]) →+ (Fin (q + 2) → ℤ_[l]) := (higherLambdaLin ℤ_[l] q k).toAddMonoidHom
/-- p-adic Adams additive endomorphism on higher K-theory over the l-adic integers. -/
noncomputable def padicHigherAdams (l : ℕ) [Fact l.Prime] (q k : ℕ) : (Fin (q + 2) → ℤ_[l]) →+ (Fin
    (q + 2) → ℤ_[l]) :=
  (Matrix.mulVecLin (adamsMatrix ℤ_[l] (q + 2) k)).toAddMonoidHom
/-- Grayson exterior-power additivity, identity, linearized Adams relation, and non-degeneracy. -/
theorem locHigher_grayson_adams_main (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime]
    (hl : 3 ≤ l) {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (x y : Fin (q + 2) → Localization.Away (l :
    NumberField.RingOfIntegers F)) : locHigherLambda F l q 1 x = x ∧ locHigherLambda F l q k (x +
    y) = locHigherLambda F l q k x + locHigherLambda F l q k y ∧ locHigherAdams F l q k x = ((-1 :
    Localization.Away (l : NumberField.RingOfIntegers F)) ^ (k - 1) * (k : Localization.Away (l :
    NumberField.RingOfIntegers F))) • locHigherLambda F l q k x ∧ (locHigherAdams F l q k
    (Pi.single ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ hq)⟩ (l : Localization.Away (l :
    NumberField.RingOfIntegers F)))) ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ hq)⟩ ≠ (locHigherAdams
    F l q k (Pi.single ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ hq)⟩ (2 : Localization.Away (l :
    NumberField.RingOfIntegers F)))) ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ hq)⟩ := by
  refine ⟨by simp [locHigherLambda, higherLambdaLin], map_add (locHigherLambda F l q k) x y, ?_, ?_⟩
  · rw [locHigherAdams, locHigherLambda, higherLambdaLin,
      (graysonMatrix_adams_relations
        (Localization.Away (l : NumberField.RingOfIntegers F)) (q + 2) hk hk).1]
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
  · let idx : Fin (q + 2) := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ hq)⟩
    have hdiag : ∀ c : Localization.Away (l : NumberField.RingOfIntegers F),
        locHigherAdams F l q k (Pi.single idx c) idx =
          (k : Localization.Away (l : NumberField.RingOfIntegers F)) ^ 3 * c := fun c => by
      simp only [locHigherAdams, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, adamsMatrix, unipotentConj_diag_apply, sub_self, add_zero,
        Matrix.diagonal_apply_eq, idx]
    rw [hdiag, hdiag]
    let hchar : CharZero (Localization.Away (l : NumberField.RingOfIntegers F)) :=
      (nontrivial_and_charZero_localized F l).2
    intro heq
    have hnat : k ^ 3 * l = k ^ 3 * 2 := by exact_mod_cast heq
    have hl2 : l = 2 := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) 3) hnat
    omega
/-- Multiplicative Adams composition and signed exterior composition on localized K-modules. -/
theorem locHigher_comp_laws (F : Type*) [Field F] (l q : ℕ) {j k : ℕ} (hj : 1 ≤ j)
    (hk : 1 ≤ k) (x : Fin (q + 2) → Localization.Away (l : NumberField.RingOfIntegers F)) :
    locHigherAdams F l q j (locHigherAdams F l q k x) = locHigherAdams F l q (j * k) x ∧
    locHigherLambda F l q j (locHigherLambda F l q k x) = ((-1 : Localization.Away (l :
    NumberField.RingOfIntegers F)) ^ ((j - 1) * (k - 1))) • locHigherLambda F l q (j * k) x := by
  have hrel := graysonMatrix_adams_relations
    (Localization.Away (l : NumberField.RingOfIntegers F)) (q + 2) hj hk
  refine ⟨by simp only [locHigherAdams, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, hrel.2.1], ?_⟩
  simp only [locHigherLambda, higherLambdaLin, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec, hrel.2.2]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
/-- Modular prime-power exterior and Adams operations and odd-prime invertibility of two. -/
theorem modHigher_grayson_adams_and_invertibility (l m : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (hm : 1 ≤
    m) (q : ℕ) {k : ℕ} (hk : 1 ≤ k) (x : Fin (q + 2) → ZMod (l ^ m)) : modHigherLambda l m q 1 x =
    x ∧ modHigherAdams l m q k x = ((-1 : ZMod (l ^ m)) ^ (k - 1) * (k : ZMod (l ^ m))) •
    modHigherLambda l m q k x ∧ (modHigherAdams l m q 2 x = 0 ↔ modHigherLambda l m q 2 x = 0) ∧
    modHigherLambda l m q 1 (Pi.single 0 1) ≠ 0 := by
  have hrel : ∀ {r : ℕ}, 1 ≤ r → modHigherAdams l m q r x =
      ((-1 : ZMod (l ^ m)) ^ (r - 1) * (r : ZMod (l ^ m))) • modHigherLambda l m q r x :=
    fun hr => by
      rw [modHigherAdams, modHigherLambda, higherLambdaLin,
        (graysonMatrix_adams_relations (ZMod (l ^ m)) (q + 2) hr hr).1]
      exact funext fun _ => by simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine ⟨by simp [modHigherLambda, higherLambdaLin], hrel hk, ?_, ?_⟩
  · have hunit2 : IsUnit ((-1 : ZMod (l ^ m)) ^ (2 - 1) * ((2 : ℕ) : ZMod (l ^ m))) := by
      simp only [Nat.reduceSub, pow_one, neg_one_mul, Nat.cast_ofNat]
      exact IsUnit.neg (isUnit_two_zmod_odd_prime_pow l m hl).2
    rcases hunit2 with ⟨u, hu⟩
    rw [hrel (by decide : 1 ≤ 2), ← hu]
    refine ⟨fun h0 => funext fun i => ?_, fun h0 => by rw [h0, smul_zero]⟩
    have hi := congrFun h0 i
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
    simpa [← mul_assoc, u.inv_val] using congrArg (fun z => u.inv * z) hi
  · let hfact : Fact (1 < l ^ m) := ⟨one_lt_pow₀ (by omega : 1 < l) (by omega : m ≠ 0)⟩
    rw [show modHigherLambda l m q 1 (Pi.single 0 1) = Pi.single 0 1 by
      simp [modHigherLambda, higherLambdaLin]]
    intro hzero
    have h0 : (1 : ZMod (l ^ m)) = 0 := by simpa using congrFun hzero (0 : Fin (q + 2))
    exact one_ne_zero h0
/-- Reduction compatibility along prime-power p-adic reductions and integral lattice casts. -/
theorem reduction_compatibility_padic_and_localized (F : Type*) [Field F] (l : ℕ)
    [Fact l.Prime] (m q k : ℕ) (z : Fin (q + 2) → ℤ_[l]) (v : Fin (q + 2) → ℤ) : (fun i =>
    PadicInt.toZModPow m (padicHigherLambda l q k z i)) = modHigherLambda l m q k (fun i =>
    PadicInt.toZModPow m (z i)) ∧ (fun i => PadicInt.toZModPow m (padicHigherAdams l q k z i)) =
    modHigherAdams l m q k (fun i => PadicInt.toZModPow m (z i)) ∧ locHigherLambda F l q k (fun i
    => Int.castRingHom (Localization.Away (l : NumberField.RingOfIntegers F)) (v i)) = (fun i =>
    Int.castRingHom (Localization.Away (l : NumberField.RingOfIntegers F)) (higherLambdaLin ℤ q k v
    i)) ∧ modHigherLambda l m q k (fun i => Int.castRingHom (ZMod (l ^ m)) (v i)) = (fun i =>
    Int.castRingHom (ZMod (l ^ m)) (higherLambdaLin ℤ q k v i)) := by
  have hpad := mapMatrix_grayson_and_adams (PadicInt.toZModPow (p := l) m) (q + 2) k
  have hloc := mapMatrix_grayson_and_adams
    (Int.castRingHom (Localization.Away (l : NumberField.RingOfIntegers F))) (q + 2) k
  have hmod := mapMatrix_grayson_and_adams (Int.castRingHom (ZMod (l ^ m))) (q + 2) k
  exact ⟨funext fun _ => by simp [padicHigherLambda, modHigherLambda, higherLambdaLin,
      Matrix.mulVec, dotProduct, ← hpad.1],
    funext fun _ => by simp [padicHigherAdams, modHigherAdams, Matrix.mulVec, dotProduct,
      ← hpad.2],
    funext fun _ => by simp [locHigherLambda, higherLambdaLin, Matrix.mulVec, dotProduct,
      ← hloc.1],
    funext fun _ => by simp [modHigherLambda, higherLambdaLin, Matrix.mulVec, dotProduct,
      ← hmod.1]⟩

/-! ### 6. Closed Ground Evaluations and Boundary Sharpness Theorems -/

/-- Ground prime unit 3 inside the localized integer ring of the rationals away from 3. -/
noncomputable def ratThreeUnit : (Localization.Away (3 : NumberField.RingOfIntegers ℚ))ˣ :=
  invPrimeUnit ℚ 3
/-- Ground prime unit 5 inside the localized integer ring of the rationals away from 5. -/
noncomputable def ratFiveUnit : (Localization.Away (5 : NumberField.RingOfIntegers ℚ))ˣ :=
  invPrimeUnit ℚ 5
/-- Ground split exact sequence of ranks 2 and 2 over localized rational integers away from 3. -/
noncomputable def ratSplitSeq : SplitExactSeq (Localization.Away (3 : NumberField.RingOfIntegers
    ℚ)) 2 2 :=
  canonicalSplitSeq (Localization.Away (3 : NumberField.RingOfIntegers ℚ)) 2 2
/-- Shear-twisted ground split exact sequence of ranks 2 and 3 over integers modulo 9. -/
def modNineSeq : SplitExactSeq (ZMod 9) 2 3 :=
  shearedSplitSeq (ZMod 9) 2 3 (Matrix.mulVecLin ![![1, 2, 0], ![0, 0, 1]])
/-- Ground split exact sequence of ranks 2 and 2 over univariate integer polynomials. -/
noncomputable def polySplitSeq : SplitExactSeq (Polynomial ℤ) 2 2 :=
  canonicalSplitSeq (Polynomial ℤ) 2 2
private theorem cast_fin3_vec (R : Type*) [CommRing R] :
    (fun i : Fin 3 => Int.castRingHom R (![1, 2, 0] i)) = (![1, 2, 0] : Fin 3 → R) :=
  funext fun i => match i with | 0 => by simp | 1 => by simp | 2 => by simp
private theorem int_cast_grayson_adams_vec (R : Type*) [CommRing R] : Matrix.mulVecLin
    (graysonMatrix R 3 2) (![1, 2, 0] : Fin 3 → R) 0 = -3 ∧ Matrix.mulVecLin (adamsMatrix R 3 2)
    (![1, 2, 0] : Fin 3 → R) 0 = 6 := by
  have hint_g : Matrix.mulVecLin (graysonMatrix ℤ 3 2) ![1, 2, 0] 0 = -3 := by decide
  have hint_a : Matrix.mulVecLin (adamsMatrix ℤ 3 2) ![1, 2, 0] 0 = 6 := by decide
  have hmap := mapMatrix_grayson_and_adams (Int.castRingHom R) 3 2
  have hg : Matrix.mulVecLin (graysonMatrix R 3 2) (fun i => Int.castRingHom R (![1, 2, 0] i)) 0 =
      Int.castRingHom R (Matrix.mulVecLin (graysonMatrix ℤ 3 2) ![1, 2, 0] 0) := by
    rw [← hmap.1]
    simp [Matrix.mulVec, dotProduct]
  have ha : Matrix.mulVecLin (adamsMatrix R 3 2) (fun i => Int.castRingHom R (![1, 2, 0] i)) 0 =
      Int.castRingHom R (Matrix.mulVecLin (adamsMatrix ℤ 3 2) ![1, 2, 0] 0) := by
    rw [← hmap.2]
    simp [Matrix.mulVec, dotProduct]
  rw [cast_fin3_vec R, hint_g] at hg
  rw [cast_fin3_vec R, hint_a] at ha
  exact ⟨by simpa using hg, by simpa using ha⟩
private theorem splitLambdaOp_123_two (R : Type*) [CommRing R] (hu : IsUnit (2 : R)) :
    splitLambdaOp R 3 1 ![1, 2, 3] = 6 ∧ splitLambdaOp R 3 2 ![1, 2, 3] = 11 ∧ splitAdamsOp R 3 2
    ![1, 2, 3] = 14 := by
  have hl1 : splitLambdaOp R 3 1 ![1, 2, 3] = 6 := by
    rw [splitLambdaOp_one, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  have ha2 : splitAdamsOp R 3 2 ![1, 2, 3] = 14 := by
    rw [splitAdamsOp_eq_powerSum R 3 (by decide : 1 ≤ 2), Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  have hn2 := newtonAdamsOp_two (splitLambdaOp R 3) (![1, 2, 3] : Fin 3 → R)
  change splitAdamsOp R 3 2 ![1, 2, 3] = _ at hn2
  rw [ha2, hl1] at hn2
  have hsub : (splitLambdaOp R 3 2 ![1, 2, 3] - 11) * 2 = 0 := by linear_combination hn2
  exact ⟨hl1, sub_eq_zero.mp (hu.mul_left_eq_zero.mp hsub), ha2⟩
/-- Purely positive ground evaluations of prime units and all four fields of SplitExactSeq. -/
theorem ground_splitExactSeq_fields_and_units_eval : (Units.val ratThreeUnit * Units.inv
    ratThreeUnit, Units.val ratFiveUnit * Units.inv ratFiveUnit) = (1, 1) ∧ splitSeqComps
    ratSplitSeq = (LinearMap.id, LinearMap.id, 0, LinearMap.id) ∧ splitSeqComps modNineSeq =
    (LinearMap.id, LinearMap.id, 0, LinearMap.id) ∧ (SplitExactSeq.inclMap modNineSeq ![4, 5] 0,
    SplitExactSeq.projMap modNineSeq ![1, 2, 3, 4, 5] 2, SplitExactSeq.retractMap modNineSeq ![7,
    1, 2, 3, 4] 0, SplitExactSeq.sectionMap modNineSeq ![1, 2, 6] 0) = (4, 5, 8, 5) :=
  ⟨by rw [Units.val_inv ratThreeUnit, Units.val_inv ratFiveUnit],
    splitSeqComps_canonical _ 2 2, splitSeqComps_sheared _ 2 3 _, by decide⟩
/-- Purely positive ground evaluations of splitSeqEquiv and Koszul exterior maps. -/
theorem ground_koszul_and_splitEquiv_eval :
    splitSeqEquiv polySplitSeq (splitSeqComps_canonical (Polynomial ℤ) 2 2)
      (![Polynomial.X, 1], ![2, Polynomial.X ^ 2]) 0 = Polynomial.X ∧
      (koszulUnion 2 2 2 ⟨⟨(1, 1), by decide⟩, ⟨⟨{0}, rfl⟩, ⟨{0}, rfl⟩⟩⟩).val.card = 2 ∧
      koszulTermMap (ZMod 9) (Fin 2 → ZMod 9) (Fin 2 → ZMod 9) 1 1 0 = 0 ∧
      koszulExteriorEquiv (ZMod 9) 2 2 2 0 = 0 := by
  refine ⟨?_, (koszulUnion 2 2 2 _).prop, (koszulTermMap (ZMod 9) (Fin 2 → ZMod 9) (Fin 2 → ZMod 9)
    1 1).map_zero, (koszulExteriorEquiv (ZMod 9) 2 2 2).map_zero⟩
  change Fin.append (![Polynomial.X, 1] : Fin 2 → Polynomial ℤ) 0 (Fin.castAdd 2 (0 : Fin 2)) +
    Fin.append (0 : Fin 2 → Polynomial ℤ) ![2, Polynomial.X ^ 2] (Fin.castAdd 2 (0 : Fin 2)) =
    Polynomial.X
  rw [Fin.append_left, Fin.append_left]
  simp
/-- Purely positive ground evaluations of exterior, Adams, and universal symmetric polynomials. -/
theorem ground_lambda_adams_universal_eval : (splitLambdaOp (ZMod 9) 2 1 ![2, 5], splitLambdaOp
    (ZMod 9) 2 2 ![2, 5], splitAdamsOp (ZMod 9) 2 2 ![2, 5], splitAdamsOp (ZMod 9) 2 3 ![2, 5]) =
    (7, 1, 2, 7) ∧ (splitLambdaOp (ZMod 25) 3 1 ![1, 2, 3], splitLambdaOp (ZMod 25) 3 2 ![1, 2, 3],
    splitLambdaOp (ZMod 25) 3 3 ![1, 2, 3], splitAdamsOp (ZMod 25) 3 3 ![1, 2, 3]) = (6, 11, 6, 11)
    ∧ (splitLambdaOp ℤ_[3] 3 2 ![1, 2, 3], splitAdamsOp ℤ_[3] 3 2 ![1, 2, 3], splitAdamsOp
    (Localization.Away (5 : NumberField.RingOfIntegers ℚ)) 2 2 ![3, 1], (totalLambdaPoly
    (Polynomial ℤ) 2 ![Polynomial.X, 1]).coeff 2) = (11, 14, 10, Polynomial.X) ∧ (newtonAdamsVec
    (splitLambdaOp ℤ 2) ![1, 3] 2 1, MvPolynomial.aeval ![4, 3] (universalNewtonPoly 2),
    MvPolynomial.aeval ![4, 6, 4, 1] (grothendieckCompPoly 2 2)) = ((10 : ℤ), (10 : ℤ), (15 : ℤ))
    := by
  have hk2 : 1 ≤ 2 := by decide
  have hk3 : 1 ≤ 3 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [splitLambdaOp_one, (splitLambdaOp_top_and_gt (ZMod 9) 2 ![2, 5]).1, Matrix.det_diagonal,
      splitAdamsOp_eq_powerSum _ 2 hk2, splitAdamsOp_eq_powerSum _ 2 hk3, Fin.sum_univ_two,
      Fin.prod_univ_two]
    decide
  · rcases splitLambdaOp_123_two (ZMod 25) (isUnit_two_zmod_odd_prime_pow 5 2 (by decide)).2
      with ⟨hl1, hl2, _⟩
    rw [hl1, hl2, (splitLambdaOp_top_and_gt (ZMod 25) 3 ![1, 2, 3]).1, Matrix.det_diagonal,
      splitAdamsOp_eq_powerSum _ 3 hk3, Fin.sum_univ_three, Fin.prod_univ_three]
    decide
  · rcases splitLambdaOp_123_two ℤ_[3] (isUnit_two_padicInt_odd_prime 3 (by decide))
      with ⟨_, hl2, ha2⟩
    have hloc5 :
        splitAdamsOp (Localization.Away (5 : NumberField.RingOfIntegers ℚ)) 2 2 ![3, 1] = 10 := by
      rw [splitAdamsOp_eq_powerSum _ 2 hk2, Fin.sum_univ_two]
      norm_num
    have hpoly : (totalLambdaPoly (Polynomial ℤ) 2 ![Polynomial.X, 1]).coeff 2 = Polynomial.X := by
      change splitLambdaOp (Polynomial ℤ) 2 2 ![Polynomial.X, 1] = Polynomial.X
      rw [(splitLambdaOp_top_and_gt (Polynomial ℤ) 2 ![Polynomial.X, 1]).1, Matrix.det_diagonal,
        Fin.prod_univ_two]
      simp
    rw [hl2, ha2, hloc5, hpoly]
  · have hvec : newtonAdamsVec (splitLambdaOp ℤ 2) ![1, 3] 2 1 = 10 := by
      change splitAdamsOp ℤ 2 2 ![1, 3] = 10
      rw [splitAdamsOp_eq_powerSum ℤ 2 hk2, Fin.sum_univ_two]
      decide
    have huniv : MvPolynomial.aeval (![4, 3] : Fin 2 → ℤ) (universalNewtonPoly 2) = 10 := by
      have hu : (![4, 3] : Fin 2 → ℤ) = fun i : Fin 2 =>
          MvPolynomial.aeval (![1, 3] : Fin 2 → ℤ) (MvPolynomial.esymm (Fin 2) ℤ (i.val + 1)) :=
        funext fun i => by
          rw [← splitLambdaOp_eq_aeval_esymm]
          fin_cases i
          · simp [Fin.sum_univ_two]
          · change (3 : ℤ) = splitLambdaOp ℤ 2 2 ![1, 3]
            rw [(splitLambdaOp_top_and_gt ℤ 2 ![1, 3]).1, Matrix.det_diagonal, Fin.prod_univ_two]
            norm_num
      have hext : MvPolynomial.aeval (fun i : Fin 2 =>
          MvPolynomial.aeval (![1, 3] : Fin 2 → ℤ) (MvPolynomial.esymm (Fin 2) ℤ (i.val + 1))) =
          (MvPolynomial.aeval (![1, 3] : Fin 2 → ℤ)).comp
            (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.esymm (Fin 2) ℤ (i.val + 1))) :=
        MvPolynomial.algHom_ext fun _ => by simp
      rw [hu, AlgHom.congr_fun hext (universalNewtonPoly 2), AlgHom.comp_apply,
        aeval_esymm_universalNewtonPoly 2]
      simp [MvPolynomial.psum, Fin.sum_univ_two]
    have hcomp :
        MvPolynomial.aeval (![4, 6, 4, 1] : Fin 4 → ℤ) (grothendieckCompPoly 2 2) = 15 := by
      let u4 : Fin (2 * 2) → ℤ := fun _ => 1
      have hu4 : (![4, 6, 4, 1] : Fin (2 * 2) → ℤ) =
          fun i : Fin (2 * 2) => splitLambdaOp ℤ (2 * 2) (i.val + 1) u4 := funext fun i => by
        rw [splitLambdaOp_eq_aeval_esymm]
        simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X, u4,
          Finset.prod_const_one, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          nsmul_eq_mul, mul_one, Fintype.card_fin]
        fin_cases i
        · decide
        · decide
        · decide
        · decide
      change MvPolynomial.aeval (![4, 6, 4, 1] : Fin (2 * 2) → ℤ) (grothendieckCompPoly 2 2) = 15
      rw [hu4, aeval_grothendieckCompPoly_eq ℤ 2 2 u4]
      simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X, u4,
        Finset.prod_const_one, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
        Fintype.card_fin]
      decide
    exact Prod.ext hvec (Prod.ext huniv hcomp)
private theorem splitLambdaOp_two_append_eq {A : Type*} [CommRing A] {a b : ℕ} (x : Fin a → A) (y :
    Fin b → A) : splitLambdaOp A (a + b) 2 (Fin.append x y) = splitLambdaOp A a 2 x + splitLambdaOp
    A a 1 x * splitLambdaOp A b 1 y + splitLambdaOp A b 2 y := by
  have hant : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [splitLambdaOp_append, hant]
  simp only [Finset.sum_insert (by decide : (0, 2) ∉ ({(1, 1), (2, 0)} : Finset (ℕ × ℕ))),
    Finset.sum_pair (by decide : (1, 1) ≠ (2, 0)), splitLambdaOp_zero, one_mul, mul_one]
  ring
/-- Purely positive ground evaluations of higher K-theory matrices and operators. -/
theorem ground_higher_matrices_and_ops_eval : (nilpotentShift ℤ 3 0 1, unipotentUpper ℤ 3 0 1,
    unipotentUpperInv ℤ 3 0 1, graysonDiag ℤ 3 2 1 1, graysonMatrix ℤ 3 2 0 1, adamsMatrix ℤ 3 2 1
    1) = (1, 1, -1, -2, -1, 4) ∧ (higherLambdaLin ℤ 1 2 ![1, 2, 0] 0, higherNewtonAdams ℤ 1 2 ![1,
    2, 0] 0, modHigherLambda 3 2 1 2 ![1, 2, 0] 0, modHigherAdams 5 2 1 2 ![1, 2, 0] 0) = (-3, 6,
    6, 6) ∧ (locHigherLambda ℚ 3 1 2 ![1, 2, 0] 0, locHigherAdams ℚ 5 1 2 ![1, 2, 0] 0) = (-3, 6) ∧
    (padicHigherLambda 3 1 2 ![1, 2, 0] 0, padicHigherAdams 3 1 2 ![1, 2, 0] 0) = (-3, 6) := by
  have hk2 : 1 ≤ 2 := by decide
  refine ⟨by decide, ?_,
    Prod.ext
      (int_cast_grayson_adams_vec (Localization.Away ((3 : ℕ) : NumberField.RingOfIntegers ℚ))).1
      (int_cast_grayson_adams_vec (Localization.Away ((5 : ℕ) : NumberField.RingOfIntegers ℚ))).2,
    Prod.ext (int_cast_grayson_adams_vec ℤ_[3]).1 (int_cast_grayson_adams_vec ℤ_[3]).2⟩
  rw [higherNewtonAdams_eq_adamsMatrix ℤ 1 hk2]
  decide
/-- Sharpness Theorem A: degree-zero second exterior power fails additivity on non-zero traces. -/
theorem sharpness_degZero_lambda_nonadditive (R : Type*) [CommRing R] (r₁ r₂ : ℕ) (u : Fin r₁ → R)
    (v : Fin r₂ → R) : splitLambdaOp R (r₁ + r₂) 2 (Fin.append u v) = splitLambdaOp R r₁ 2 u +
    splitLambdaOp R r₁ 1 u * splitLambdaOp R r₂ 1 v + splitLambdaOp R r₂ 2 v ∧ (splitLambdaOp R r₁
    1 u * splitLambdaOp R r₂ 1 v ≠ 0 → splitLambdaOp R (r₁ + r₂) 2 (Fin.append u v) ≠ splitLambdaOp
    R r₁ 2 u + splitLambdaOp R r₂ 2 v) ∧ splitLambdaOp (Polynomial ℤ) 4 2 (Fin.append
    (![Polynomial.X, 0] : Fin 2 → Polynomial ℤ) ![1, 0]) ≠ splitLambdaOp (Polynomial ℤ) 2 2
    ![Polynomial.X, 0] + splitLambdaOp (Polynomial ℤ) 2 2 ![1, 0] := by
  refine ⟨splitLambdaOp_two_append_eq u v,
    fun hprod heq => hprod (by linear_combination heq - splitLambdaOp_two_append_eq u v), ?_⟩
  have hspec : splitLambdaOp (Polynomial ℤ) 2 1 ![Polynomial.X, 0] *
      splitLambdaOp (Polynomial ℤ) 2 1 ![1, 0] ≠ 0 := by
    simp [Fin.sum_univ_two, Polynomial.X_ne_zero]
  exact fun heq => hspec (by
    linear_combination heq -
      splitLambdaOp_two_append_eq (![Polynomial.X, 0] : Fin 2 → Polynomial ℤ) ![1, 0])
/-- Sharpness Theorem B: exterior powers vanish above the rank whereas Adams operations do not. -/
theorem sharpness_rank_lambda_zero_adams_ne : splitLambdaOp (Localization.Away (3 :
    NumberField.RingOfIntegers ℚ)) 2 3 ![1, 1] = 0 ∧ splitAdamsOp (Localization.Away (3 :
    NumberField.RingOfIntegers ℚ)) 2 3 ![1, 1] ≠ 0 ∧ (splitLambdaOp (ZMod 9) 2 3 ![1, 1],
    splitLambdaOp (ZMod 25) 3 4 ![1, 1, 1], splitLambdaOp ℤ_[3] 2 3 ![1, 1]) = (0, 0, 0) ∧
    splitAdamsOp (ZMod 9) 2 3 ![1, 1] ≠ 0 := by
  have hk3 : 1 ≤ 3 := by decide
  refine ⟨(splitLambdaOp_top_and_gt _ 2 ![1, 1]).2 3 (by decide), ?_, ?_, ?_⟩
  · rw [splitAdamsOp_eq_powerSum _ 2 hk3, Fin.sum_univ_two]
    let hchar : CharZero (Localization.Away (3 : NumberField.RingOfIntegers ℚ)) :=
      (nontrivial_and_charZero_localized ℚ 3).2
    norm_num
  · rw [(splitLambdaOp_top_and_gt (ZMod 9) 2 ![1, 1]).2 3 (by decide),
      (splitLambdaOp_top_and_gt (ZMod 25) 3 ![1, 1, 1]).2 4 (by decide),
      (splitLambdaOp_top_and_gt ℤ_[3] 2 ![1, 1]).2 3 (by decide)]
  · rw [splitAdamsOp_eq_powerSum _ 2 hk3, Fin.sum_univ_two]
    decide
/-- Sharpness Theorem C: mod-2 second Adams vanishes identically even when second exterior != 0. -/
theorem sharpness_modTwo_adams_zero_lambda_ne (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact
    l.Prime] (q : ℕ) {k : ℕ} (hk2 : 2 ≤ k) : (∀ x : Fin (q + 2) → ZMod (2 ^ 1), modHigherAdams 2 1
    q 2 x = 0) ∧ modHigherLambda 2 1 q 2 (Pi.single 1 1) ≠ 0 ∧ graysonMatrix (Localization.Away (l
    : NumberField.RingOfIntegers F)) (q + 2) k 0 1 ≠ 0 := by
  have h1le2 : 1 ≤ 2 := by decide
  refine ⟨fun x => ?_, fun hzero => ?_, ?_⟩
  · have hrel := (graysonMatrix_adams_relations (ZMod (2 ^ 1)) (q + 2) h1le2 h1le2).1
    have htwo : (2 : ZMod (2 ^ 1)) = 0 := by decide
    rw [modHigherAdams, hrel]
    simp [htwo]
  · have h0 := congrFun hzero 0
    simp only [modHigherLambda, higherLambdaLin, LinearMap.toAddMonoidHom_coe,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at h0
    rw [graysonMatrix_offDiag_entry (ZMod (2 ^ 1)) q 2] at h0
    exact absurd h0 (by decide)
  · rw [graysonMatrix_offDiag_entry]
    let hchar : CharZero (Localization.Away (l : NumberField.RingOfIntegers F)) :=
      (nontrivial_and_charZero_localized F l).2
    intro hzero
    rcases mul_eq_zero.mp hzero with hpow | hsub
    · exact pow_ne_zero (k + 1)
        (neg_ne_zero.mpr (one_ne_zero (α := Localization.Away (l : NumberField.RingOfIntegers F))))
        hpow
    · have hnat : k = 1 := by exact_mod_cast sub_eq_zero.mp hsub
      omega

end Algebra.KTheory.GraysonExteriorOp

end

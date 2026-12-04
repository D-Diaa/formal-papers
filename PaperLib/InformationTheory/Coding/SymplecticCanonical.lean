module

public import PaperLib.InformationTheory.Coding.SymplecticStabilizer
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Symplectic Stabilizer Form, Gottesman Reduction, and Rotor Codes

This module develops the systematic canonical form `[I_r X₂ | Z₁ Z₂]` for symplectic stabilizer
codes over arbitrary commutative rings, proves Gottesman's canonical-form reduction theorem over
fields via local symplectic equivalences, establishes `FractionRing` stabilizer saturation over
arbitrary commutative rings, and defines quantum rotor stabilizer codes together with the open
rotor LDPC conjecture:

1. **Canonical symplectic stabilizer data (`SystematicSymplecticCode`)**:
   `[I_r X₂ | Z₁ Z₂]` satisfying `Z₁ - Z₁ᵀ = X₂ Z₂ᵀ - Z₂ X₂ᵀ`, explicit conjugate logical operators
   `logicalX` and `logicalZ`, exact free-module decomposition `normalizerDecompositionEquiv` and
   `logicalQuotientEquiv` over every commutative ring `R`, finite-ring cardinalities, and
   `FractionRing` stabilizer saturation `mem_stabilizerSubmodule_fractionRing_iff` over arbitrary
   commutative rings.
2. **Gottesman's canonical form theorem over fields**:
   `SymplecticStabilizerCode.exists_systematicSymplecticCode` proving that every symplectic
   stabilizer code `C` over a field `F` satisfies `finrank F C.stabilizerSubmodule ≤ card ι` and is
   locally symplectically equivalent to a `SystematicSymplecticCode` code preserving rank, minimum
   distance, and non-degeneracy.
3. **Quantum rotor stabilizer codes and open LDPC conjecture**:
   `RotorPhaseSpace`, `rotorNormalizerSubgroup`, `rotorStabilizerSubgroup`, `rotorMinDistance`, and
   the open conjecture `LdiQubitRotorLdpcConjecture` (Gunderman, *Quantum* 8, 1249 (2024)).

## Main declarations

* `InformationTheory.Coding.SystematicSymplecticCode`,
  `InformationTheory.Coding.SystematicSymplecticCode.toCode`,
  `InformationTheory.Coding.SystematicSymplecticCode.logicalX`,
  `InformationTheory.Coding.SystematicSymplecticCode.logicalZ`,
  `InformationTheory.Coding.SystematicSymplecticCode.normalizerDecompositionEquiv`,
  `InformationTheory.Coding.SystematicSymplecticCode.logicalQuotientEquiv`,
  `InformationTheory.Coding.SystematicSymplecticCode.mem_stabilizerSubmodule_fractionRing_iff`.
* `InformationTheory.Coding.SymplecticStabilizerCode.finrank_stabilizerSubmodule_le_card`,
  `InformationTheory.Coding.SymplecticStabilizerCode.exists_systematicSymplecticCode`.
* `InformationTheory.Coding.RotorPhaseSpace`,
  `InformationTheory.Coding.rotorNormalizerSubgroup`,
  `InformationTheory.Coding.rotorStabilizerSubgroup`,
  `InformationTheory.Coding.rotorStabilizerSubgroup_le_rotorNormalizerSubgroup`,
  `InformationTheory.Coding.rotorMinDistance`,
  `InformationTheory.Coding.LdiQubitRotorLdpcConjecture`.
-/

public section

open scoped Matrix

namespace InformationTheory.Coding

/-! ### 1. Canonical form `[I_r X₂ | Z₁ Z₂]` and free-module logical decomposition -/

/-- Systematic canonical-form blocks `(x2, z1, z2)` for an `r`-generator symplectic stabilizer code
on `Fin r ⊕ Fin k` registers (`[1 x2 | z1 z2]`), satisfying `z1 - z1ᵀ = x2 * z2ᵀ - z2 * x2ᵀ`. -/
@[ext]
structure SystematicSymplecticCode (R : Type*) [CommRing R] (r k : ℕ) where
  /-- Right `r × k` block of the `X`-matrix. -/
  x2 : Matrix (Fin r) (Fin k) R
  /-- Left `r × r` block of the `Z`-matrix. -/
  z1 : Matrix (Fin r) (Fin r) R
  /-- Right `r × k` block of the `Z`-matrix. -/
  z2 : Matrix (Fin r) (Fin k) R
  /-- Symplectic isotropy identity `z1 - z1ᵀ = x2 * z2ᵀ - z2 * x2ᵀ`. -/
  symplectic_cond : z1 - z1ᵀ = x2 * z2ᵀ - z2 * x2ᵀ

namespace SystematicSymplecticCode

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S] {r k : ℕ}

/-- Base change of `SystematicSymplecticCode` along a ring homomorphism `f : R →+* S`. -/
def mapRingHom (D : SystematicSymplecticCode R r k) (f : R →+* S) :
    SystematicSymplecticCode S r k where
  x2 := D.x2.map f
  z1 := D.z1.map f
  z2 := D.z2.map f
  symplectic_cond := by
    ext i j
    have h := congr_fun (congr_fun D.symplectic_cond i) j
    simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply] at h
    simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply,
      ← map_mul, ← map_sum, ← map_sub, h]

@[simp]
theorem mapRingHom_x2 (D : SystematicSymplecticCode R r k) (f : R →+* S) :
    (D.mapRingHom f).x2 = D.x2.map f := by rfl

@[simp]
theorem mapRingHom_z1 (D : SystematicSymplecticCode R r k) (f : R →+* S) :
    (D.mapRingHom f).z1 = D.z1.map f := by rfl

@[simp]
theorem mapRingHom_z2 (D : SystematicSymplecticCode R r k) (f : R →+* S) :
    (D.mapRingHom f).z2 = D.z2.map f := by rfl

/-- Associated `SymplecticStabilizerCode` `[1 x2 | z1 z2]` on `Fin r ⊕ Fin k`. -/
def toCode (D : SystematicSymplecticCode R r k) :
    SymplecticStabilizerCode R (Fin r) (Fin r ⊕ Fin k) where
  xMat := Matrix.fromCols (1 : Matrix (Fin r) (Fin r) R) D.x2
  zMat := Matrix.fromCols D.z1 D.z2
  isotropic := by
    ext i j
    have h := congr_fun (congr_fun D.symplectic_cond i) j
    simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply] at h
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    linear_combination -h

@[simp]
theorem toCode_xMat_inl (D : SystematicSymplecticCode R r k) (i j : Fin r) :
    D.toCode.xMat i (Sum.inl j) = if i = j then 1 else 0 := by
  simp [toCode, Matrix.one_apply]

@[simp]
theorem toCode_xMat_inr (D : SystematicSymplecticCode R r k) (i : Fin r) (j : Fin k) :
    D.toCode.xMat i (Sum.inr j) = D.x2 i j := by rfl

@[simp]
theorem toCode_zMat_inl (D : SystematicSymplecticCode R r k) (i j : Fin r) :
    D.toCode.zMat i (Sum.inl j) = D.z1 i j := by rfl

@[simp]
theorem toCode_zMat_inr (D : SystematicSymplecticCode R r k) (i : Fin r) (j : Fin k) :
    D.toCode.zMat i (Sum.inr j) = D.z2 i j := by rfl

theorem toCode_mapRingHom (D : SystematicSymplecticCode R r k) (f : R →+* S) :
    (D.mapRingHom f).toCode = D.toCode.mapRingHom f := by
  ext i j <;> cases j <;> simp [toCode, mapRingHom, Matrix.one_apply, apply_ite f]

/-- Logical `X` generator `j : Fin k`, given by `([0 I_k] j, [z2ᵀ 0] j)`. -/
def logicalX (D : SystematicSymplecticCode R r k) (j : Fin k) :
    (Fin r ⊕ Fin k → R) × (Fin r ⊕ Fin k → R) :=
  (Sum.elim 0 (fun t ↦ if j = t then 1 else 0), Sum.elim (fun i ↦ D.z2 i j) 0)

/-- Logical `Z` generator `j : Fin k`, given by `(0, [-x2ᵀ I_k] j)`. -/
def logicalZ (D : SystematicSymplecticCode R r k) (j : Fin k) :
    (Fin r ⊕ Fin k → R) × (Fin r ⊕ Fin k → R) :=
  (0, Sum.elim (fun i ↦ -D.x2 i j) (fun t ↦ if j = t then 1 else 0))

/-- Every `logicalX` generator lies in `D.toCode.normalizerSubmodule`. -/
theorem logicalX_mem_normalizer (D : SystematicSymplecticCode R r k) (j : Fin k) :
    D.logicalX j ∈ D.toCode.normalizerSubmodule := by
  rw [SymplecticStabilizerCode.mem_normalizerSubmodule_iff]
  intro i
  simp [SymplecticStabilizerCode.row_def, logicalX, symplecticPairing_def, dotProduct,
    Fintype.sum_sum_type]

/-- Every `logicalZ` generator lies in `D.toCode.normalizerSubmodule`. -/
theorem logicalZ_mem_normalizer (D : SystematicSymplecticCode R r k) (j : Fin k) :
    D.logicalZ j ∈ D.toCode.normalizerSubmodule := by
  rw [SymplecticStabilizerCode.mem_normalizerSubmodule_iff]
  intro i
  simp [SymplecticStabilizerCode.row_def, logicalZ, symplecticPairing_def, dotProduct,
    Fintype.sum_sum_type]

/-- Canonical conjugate pairing `symplecticPairing (logicalX j₁) (logicalZ j₂) = δ_{j₁, j₂}`. -/
theorem symplecticPairing_logicalX_logicalZ (D : SystematicSymplecticCode R r k) (j₁ j₂ : Fin k) :
    symplecticPairing (D.logicalX j₁) (D.logicalZ j₂) = if j₁ = j₂ then 1 else 0 := by
  simp [logicalX, logicalZ, symplecticPairing_def, dotProduct, Fintype.sum_sum_type]

private def combineTriple (D : SystematicSymplecticCode R r k)
    (p : (Fin r → R) × (Fin k → R) × (Fin k → R)) :
    (Fin r ⊕ Fin k → R) × (Fin r ⊕ Fin k → R) :=
  D.toCode.rowSpanMap p.1 + ∑ j : Fin k, p.2.1 j • D.logicalX j +
    ∑ j : Fin k, p.2.2 j • D.logicalZ j

private theorem combineTriple_mem_normalizer (D : SystematicSymplecticCode R r k)
    (p : (Fin r → R) × (Fin k → R) × (Fin k → R)) :
    D.combineTriple p ∈ D.toCode.normalizerSubmodule := by
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact D.toCode.stabilizerSubmodule_le_normalizerSubmodule
      (D.toCode.mem_stabilizerSubmodule_iff.mpr ⟨p.1, by simp⟩)
  · exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (D.logicalX_mem_normalizer j)
  · exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (D.logicalZ_mem_normalizer j)

/-- Exact `R`-linear isomorphism `normalizerSubmodule ≃ₗ[R] (Fin r → R) × (Fin k → R) × (Fin k → R)`
decomposing every commuting operator uniquely into stabilizer, logical-`X`, and logical-`Z`
coordinates over any commutative ring `R`. -/
def normalizerDecompositionEquiv (D : SystematicSymplecticCode R r k) :
    D.toCode.normalizerSubmodule ≃ₗ[R] (Fin r → R) × (Fin k → R) × (Fin k → R) where
  toFun u :=
    let c : Fin r → R := fun i ↦ u.1.1 (Sum.inl i)
    let lx : Fin k → R := fun j ↦ u.1.1 (Sum.inr j) - (c ᵥ* D.x2) j
    let lz : Fin k → R := fun j ↦ u.1.2 (Sum.inr j) - (c ᵥ* D.z2) j
    (c, lx, lz)
  invFun p := ⟨D.combineTriple p, D.combineTriple_mem_normalizer p⟩
  map_add' u v := by
    ext i <;> simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib] <;> ring
  map_smul' r₀ u := by
    ext i <;> simp [Matrix.vecMul, dotProduct, mul_assoc, ← Finset.mul_sum, mul_sub]
  left_inv u := by
    rcases u with ⟨u, hu⟩
    apply Subtype.ext
    set c : Fin r → R := fun i ↦ u.1 (Sum.inl i)
    set lx : Fin k → R := fun j ↦ u.1 (Sum.inr j) - (c ᵥ* D.x2) j
    set lz : Fin k → R := fun j ↦ u.2 (Sum.inr j) - (c ᵥ* D.z2) j
    set w := D.combineTriple (c, lx, lz)
    have hw_mem : w ∈ D.toCode.normalizerSubmodule := D.combineTriple_mem_normalizer (c, lx, lz)
    have hx_inl : ∀ i : Fin r, w.1 (Sum.inl i) = u.1 (Sum.inl i) := fun i ↦ by
      simp [w, combineTriple, logicalX, logicalZ, Prod.fst_sum, Finset.sum_apply,
        Matrix.vecMul, dotProduct, c]
    have hx_inr : ∀ j : Fin k, w.1 (Sum.inr j) = u.1 (Sum.inr j) := fun j ↦ by
      simp [w, combineTriple, logicalX, logicalZ, Prod.fst_sum, Finset.sum_apply,
        Matrix.vecMul, dotProduct, lx]
    have hz_inr : ∀ j : Fin k, w.2 (Sum.inr j) = u.2 (Sum.inr j) := fun j ↦ by
      simp [w, combineTriple, logicalX, logicalZ, Prod.snd_sum, Finset.sum_apply,
        Matrix.vecMul, dotProduct, lz]
    have hdiff_mem : w - u ∈ D.toCode.normalizerSubmodule :=
      D.toCode.normalizerSubmodule.sub_mem hw_mem hu
    rw [SymplecticStabilizerCode.mem_normalizerSubmodule_iff] at hdiff_mem
    have hx_eq : w.1 = u.1 := by
      ext t; cases t with
      | inl i => exact hx_inl i
      | inr j => exact hx_inr j
    have hz_inl : ∀ i : Fin r, w.2 (Sum.inl i) = u.2 (Sum.inl i) := fun i ↦ by
      have hi := hdiff_mem i
      simp only [SymplecticStabilizerCode.row_def, symplecticPairing_def, Prod.fst_sub,
        Prod.snd_sub, hx_eq, sub_self, sub_zero, dotProduct,
        Fintype.sum_sum_type, toCode_xMat_inl, toCode_xMat_inr, Pi.sub_apply, hz_inr,
        mul_zero, Finset.sum_const_zero, add_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
      exact sub_eq_zero.mp hi
    ext t
    · exact congr_fun hx_eq t
    · cases t with
      | inl i => exact hz_inl i
      | inr j => exact hz_inr j
  right_inv p := by
    rcases p with ⟨c, lx, lz⟩
    have hc : ∀ i : Fin r, (D.combineTriple (c, lx, lz)).1 (Sum.inl i) = c i := fun i ↦ by
      simp [combineTriple, logicalX, logicalZ, Prod.fst_sum, Finset.sum_apply,
        Matrix.vecMul, dotProduct]
    have hlx : ∀ j : Fin k, (D.combineTriple (c, lx, lz)).1 (Sum.inr j) =
        (c ᵥ* D.x2) j + lx j := fun j ↦ by
      simp [combineTriple, logicalX, logicalZ, Prod.fst_sum, Finset.sum_apply,
        Matrix.vecMul, dotProduct]
    have hlz : ∀ j : Fin k, (D.combineTriple (c, lx, lz)).2 (Sum.inr j) =
        (c ᵥ* D.z2) j + lz j := fun j ↦ by
      simp [combineTriple, logicalX, logicalZ, Prod.snd_sum, Finset.sum_apply,
        Matrix.vecMul, dotProduct]
    ext t
    · exact hc t
    · simp [hc, hlx]
    · simp [hc, hlz]

/-- Membership in `D.toCode.stabilizerSubmodule` is determined by the first `Fin r` `X`-entries. -/
theorem mem_stabilizerSubmodule_iff_eq_vecMul (D : SystematicSymplecticCode R r k)
    (u : (Fin r ⊕ Fin k → R) × (Fin r ⊕ Fin k → R)) :
    u ∈ D.toCode.stabilizerSubmodule ↔
      ((fun i ↦ u.1 (Sum.inl i)) ᵥ* D.toCode.xMat,
       (fun i ↦ u.1 (Sum.inl i)) ᵥ* D.toCode.zMat) = u := by
  rw [SymplecticStabilizerCode.mem_stabilizerSubmodule_iff]
  refine ⟨?_, fun h ↦ ⟨fun i ↦ u.1 (Sum.inl i), h⟩⟩
  rintro ⟨c, rfl⟩
  have hc : (fun i ↦ (c ᵥ* D.toCode.xMat) (Sum.inl i)) = c := by
    ext i; simp [Matrix.vecMul, dotProduct]
  rw [hc]

/-- Over any commutative ring `R`, the `r` generator rows of `D.toCode` are `R`-linearly
independent. -/
theorem linearIndependent_row (D : SystematicSymplecticCode R r k) :
    LinearIndependent R D.toCode.row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hfst := congr_fun (congr_arg Prod.fst hc) (Sum.inl i)
  simpa [Prod.fst_sum, Finset.sum_apply, SymplecticStabilizerCode.row_def] using hfst

/-- The logical quotient `normalizerSubmodule ⧸ stabilizerSubmodule` is `R`-linearly isomorphic to
`(Fin k → R) × (Fin k → R)`. -/
noncomputable def logicalQuotientEquiv (D : SystematicSymplecticCode R r k) :
    (D.toCode.normalizerSubmodule ⧸
      D.toCode.stabilizerSubmodule.comap D.toCode.normalizerSubmodule.subtype) ≃ₗ[R]
        (Fin k → R) × (Fin k → R) := by
  let proj : ((Fin r → R) × (Fin k → R) × (Fin k → R)) →ₗ[R] (Fin k → R) × (Fin k → R) :=
    LinearMap.snd R (Fin r → R) ((Fin k → R) × (Fin k → R))
  let f : D.toCode.normalizerSubmodule →ₗ[R] (Fin k → R) × (Fin k → R) :=
    proj.comp D.normalizerDecompositionEquiv.toLinearMap
  have hker : LinearMap.ker f =
      D.toCode.stabilizerSubmodule.comap D.toCode.normalizerSubmodule.subtype := by
    ext ⟨u, hu⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
      SymplecticStabilizerCode.mem_stabilizerSubmodule_iff]
    constructor
    · intro hf
      have heq := D.normalizerDecompositionEquiv.symm_apply_apply ⟨u, hu⟩
      have h0 : D.normalizerDecompositionEquiv ⟨u, hu⟩ = (fun i ↦ u.1 (Sum.inl i), 0, 0) := by
        ext t
        · rfl
        · exact congr_fun (congr_arg Prod.fst hf) t
        · exact congr_fun (congr_arg Prod.snd hf) t
      rw [h0] at heq
      have hval : D.combineTriple (fun i ↦ u.1 (Sum.inl i), 0, 0) = u := congr_arg Subtype.val heq
      simp only [combineTriple, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero,
        SymplecticStabilizerCode.rowSpanMap_apply] at hval
      exact ⟨fun i ↦ u.1 (Sum.inl i), hval⟩
    · rintro ⟨c, rfl⟩
      have hc : (fun i ↦ (c ᵥ* D.toCode.xMat) (Sum.inl i)) = c := by
        ext i; simp [Matrix.vecMul, dotProduct]
      have hx : ∀ j : Fin k, (c ᵥ* D.toCode.xMat) (Sum.inr j) = (c ᵥ* D.x2) j := fun j ↦ by
        simp [Matrix.vecMul, dotProduct]
      have hz : ∀ j : Fin k, (c ᵥ* D.toCode.zMat) (Sum.inr j) = (c ᵥ* D.z2) j := fun j ↦ by
        simp [Matrix.vecMul, dotProduct]
      ext j <;> simp [f, proj, normalizerDecompositionEquiv, hc, hx, hz]
  have hsurj : Function.Surjective f :=
    (Prod.snd_surjective (α := Fin r → R)).comp D.normalizerDecompositionEquiv.surjective
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)

/-- Over a finite commutative ring `R`, `D.toCode.stabilizerSubmodule` has cardinality `|R| ^ r`. -/
theorem natCard_stabilizerSubmodule [Finite R] (D : SystematicSymplecticCode R r k) :
    Nat.card D.toCode.stabilizerSubmodule = Nat.card R ^ r := by
  have hinj : Function.Injective D.toCode.rowSpanMap := fun c₁ c₂ h ↦ by
    ext i
    have hi := congr_fun (Prod.mk.inj h).1 (Sum.inl i)
    simpa [Matrix.vecMul, dotProduct] using hi
  have heq := LinearEquiv.ofInjective D.toCode.rowSpanMap hinj
  rw [SymplecticStabilizerCode.stabilizerSubmodule_def, ← Nat.card_congr heq.toEquiv]
  cases nonempty_fintype R
  simp [Nat.card_eq_fintype_card]

/-- Over a finite commutative ring `R`, the logical quotient has cardinality `|R| ^ (2 * k)`. -/
theorem natCard_logicalQuotient [Finite R] (D : SystematicSymplecticCode R r k) :
    Nat.card (D.toCode.normalizerSubmodule ⧸
      D.toCode.stabilizerSubmodule.comap D.toCode.normalizerSubmodule.subtype) =
        Nat.card R ^ (2 * k) := by
  rw [Nat.card_congr D.logicalQuotientEquiv.toEquiv]
  cases nonempty_fintype R
  simp [Nat.card_eq_fintype_card, two_mul, pow_add]

/-- When `R` is nontrivial and `0 < k`, `D.toCode.undetectableSet` is nonempty. -/
theorem undetectableSet_nonempty [Nontrivial R] (D : SystematicSymplecticCode R r k)
    (hk : 0 < k) :
    D.toCode.undetectableSet.Nonempty := by
  let j₀ : Fin k := ⟨0, hk⟩
  refine ⟨D.logicalX j₀, ?_⟩
  rw [SymplecticStabilizerCode.mem_undetectableSet_iff]
  refine ⟨D.logicalX_mem_normalizer j₀, ?_⟩
  rw [D.mem_stabilizerSubmodule_iff_eq_vecMul]
  intro heq
  have hj := congr_fun (Prod.mk.inj heq).1 (Sum.inr j₀)
  simp [logicalX, Matrix.vecMul, dotProduct] at hj

/-- **Stabilizer saturation over `FractionRing R`**: for any commutative ring `R` with total
fraction ring `FractionRing R`, an `R`-vector `u` lies in `D.toCode.stabilizerSubmodule` iff its
image over `FractionRing R` lies in the `FractionRing R` stabilizer submodule. -/
theorem mem_stabilizerSubmodule_fractionRing_iff
    (D : SystematicSymplecticCode R r k)
    (u : (Fin r ⊕ Fin k → R) × (Fin r ⊕ Fin k → R)) :
    ((algebraMap R (FractionRing R) ∘ u.1, algebraMap R (FractionRing R) ∘ u.2) ∈
      (D.mapRingHom (algebraMap R (FractionRing R))).toCode.stabilizerSubmodule) ↔
        u ∈ D.toCode.stabilizerSubmodule := by
  let φ := algebraMap R (FractionRing R)
  have hinj : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  rw [(D.mapRingHom φ).mem_stabilizerSubmodule_iff_eq_vecMul,
    D.mem_stabilizerSubmodule_iff_eq_vecMul]
  have hx : ((fun i ↦ (φ ∘ u.1) (Sum.inl i)) ᵥ* (D.mapRingHom φ).toCode.xMat) =
      φ ∘ ((fun i ↦ u.1 (Sum.inl i)) ᵥ* D.toCode.xMat) := by
    ext t; simp [D.toCode_mapRingHom φ, Matrix.vecMul, dotProduct, map_sum, Function.comp_apply]
  have hz : ((fun i ↦ (φ ∘ u.1) (Sum.inl i)) ᵥ* (D.mapRingHom φ).toCode.zMat) =
      φ ∘ ((fun i ↦ u.1 (Sum.inl i)) ᵥ* D.toCode.zMat) := by
    ext t; simp [D.toCode_mapRingHom φ, Matrix.vecMul, dotProduct, map_sum, Function.comp_apply]
  rw [hx, hz]
  constructor
  · intro h
    ext t
    · exact hinj (congr_fun (Prod.mk.inj h).1 t)
    · exact hinj (congr_fun (Prod.mk.inj h).2 t)
  · intro hu
    rw [Prod.mk.injEq] at hu ⊢
    exact ⟨congr_arg (φ ∘ ·) hu.1, congr_arg (φ ∘ ·) hu.2⟩

end CommRing

end SystematicSymplecticCode

/-! ### 2. Gottesman's symplectic canonical form theorem over a field -/

namespace SymplecticStabilizerCode

section Field

variable {F : Type*} [Field F]

private theorem exists_canonical_of_basis :
    ∀ (r n : ℕ) (b : Fin r → (Fin n → F) × (Fin n → F)),
      LinearIndependent F b →
      (∀ i j : Fin r, symplecticPairing (b i) (b j) = 0) →
      ∃ (_hr : r ≤ n) (σ : Fin n ≃ Fin r ⊕ Fin (n - r)) (S : Set (Fin r ⊕ Fin (n - r)))
        (_hS : S ⊆ Set.range Sum.inl) (D : SystematicSymplecticCode F r (n - r)),
        (Submodule.span F (Set.range b)).map
          ((symplecticFourierSet F S).toLinearMap.comp (symplecticReindex F σ).toLinearMap) =
            D.toCode.stabilizerSubmodule
  | 0, n, b, _, _ => by
      let σ : Fin n ≃ Fin 0 ⊕ Fin (n - 0) :=
        (finCongr (Nat.sub_zero n).symm).trans (Equiv.emptySum (Fin 0) (Fin (n - 0))).symm
      let D : SystematicSymplecticCode F 0 (n - 0) :=
        { x2 := 0, z1 := 0, z2 := 0, symplectic_cond := by ext i; exact Fin.elim0 i }
      refine ⟨Nat.zero_le n, σ, ∅, Set.empty_subset _, D, ?_⟩
      have hb : Set.range b = ∅ := by ext x; simp
      have hD : D.toCode.stabilizerSubmodule = ⊥ := by
        rw [eq_bot_iff]
        intro u hu
        rcases (D.toCode.mem_stabilizerSubmodule_iff).mp hu with ⟨c, rfl⟩
        ext t <;> simp [Matrix.vecMul, dotProduct]
      rw [hb, Submodule.span_empty, Submodule.map_bot, hD]
  | r + 1, n, b, hli, hiso => by
      classical
      let b₀ : Fin r → (Fin n → F) × (Fin n → F) := b ∘ Fin.castSucc
      have hli₀ : LinearIndependent F b₀ := hli.comp Fin.castSucc (Fin.castSucc_injective r)
      have hiso₀ : ∀ i j : Fin r, symplecticPairing (b₀ i) (b₀ j) = 0 := fun i j ↦
        hiso i.castSucc j.castSucc
      obtain ⟨hr, σ₀, S₀, hS₀, D₀, hspan₀⟩ := exists_canonical_of_basis r n b₀ hli₀ hiso₀
      let Ψ₀ := (symplecticFourierSet F S₀).toLinearMap.comp (symplecticReindex F σ₀).toLinearMap
      have hΨ₀_bij : Function.Bijective Ψ₀ :=
        (symplecticFourierSet F S₀).bijective.comp (symplecticReindex F σ₀).bijective
      have hΨ₀_pair : ∀ u v, symplecticPairing (Ψ₀ u) (Ψ₀ v) = symplecticPairing u v := fun u v ↦ by
        change symplecticPairing (symplecticFourierSet F S₀ (symplecticReindex F σ₀ u))
            (symplecticFourierSet F S₀ (symplecticReindex F σ₀ v)) = symplecticPairing u v
        rw [symplecticPairing_symplecticFourierSet, symplecticPairing_symplecticReindex]
      let w_raw := Ψ₀ (b (Fin.last r))
      let w := w_raw - ∑ i : Fin r, w_raw.1 (Sum.inl i) • D₀.toCode.row i
      have hw_not_mem : w_raw ∉ D₀.toCode.stabilizerSubmodule := by
        rw [← hspan₀]
        rintro ⟨u, hu, heq⟩
        have hueq : u = b (Fin.last r) := hΨ₀_bij.1 heq
        rw [hueq] at hu
        rcases Submodule.mem_span_range_iff_exists_fun F |>.mp hu with ⟨c, hc⟩
        let c' : Fin (r + 1) → F := Fin.snoc (α := fun _ ↦ F) c (-1)
        have hcomb : ∑ i : Fin (r + 1), c' i • b i = 0 := by
          rw [Fin.sum_univ_castSucc]
          simp only [c', Fin.snoc_castSucc, Fin.snoc_last, neg_one_smul]
          change (∑ i : Fin r, c i • b₀ i) + -b (Fin.last r) = 0
          rw [hc, add_neg_cancel]
        have hlast := Fintype.linearIndependent_iff.mp hli c' hcomb (Fin.last r)
        simp [c'] at hlast
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hw_not_mem
        rw [sub_eq_zero.mp hw0]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (D₀.toCode.row_mem_stabilizerSubmodule i)
      have hw_inl : ∀ j : Fin r, w.1 (Sum.inl j) = 0 := fun j ↦ by
        simp [w, Prod.fst_sum, Finset.sum_apply, SymplecticStabilizerCode.row_def]
      have hw_ortho : ∀ j : Fin r, symplecticPairing (D₀.toCode.row j) w = 0 := fun j ↦ by
        have hj_mem : D₀.toCode.row j ∈ D₀.toCode.stabilizerSubmodule :=
          D₀.toCode.row_mem_stabilizerSubmodule j
        rw [← hspan₀] at hj_mem
        rcases hj_mem with ⟨u, hu, hju⟩
        have hraw : symplecticPairing (D₀.toCode.row j) w_raw = 0 := by
          rw [← hju, hΨ₀_pair]
          have hspan_iso : ∀ x ∈ Submodule.span F (Set.range b₀),
              symplecticPairing x (b (Fin.last r)) = 0 := by
            intro x hx
            refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
              (fun y₁ y₂ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c y _ hy ↦ by simp [hy]) hx
            rcases hy with ⟨i, rfl⟩
            exact hiso i.castSucc (Fin.last r)
          exact hspan_iso u hu
        simp only [w, symplecticPairing_sub_right, hraw, zero_sub, neg_eq_zero]
        exact D₀.toCode.symplecticPairing_eq_zero_of_mem_stabilizer_of_mem_normalizer
          (D₀.toCode.row_mem_stabilizerSubmodule j)
          (D₀.toCode.stabilizerSubmodule_le_normalizerSubmodule
            (Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ _ (D₀.toCode.row_mem_stabilizerSubmodule i)))
      have hex_inr : ∃ k₀ : Fin (n - r), w.1 (Sum.inr k₀) ≠ 0 ∨ w.2 (Sum.inr k₀) ≠ 0 := by
        by_contra! hall
        apply hw_ne
        have hw1 : w.1 = 0 := by
          ext t; cases t with
          | inl j => exact hw_inl j
          | inr k => exact (hall k).1
        have hw2_inl : ∀ j : Fin r, w.2 (Sum.inl j) = 0 := fun j ↦ by
          simpa [SymplecticStabilizerCode.row_def, symplecticPairing_def, hw1, dotProduct,
            Fintype.sum_sum_type, (fun k ↦ (hall k).2)] using hw_ortho j
        ext t
        · exact congr_fun hw1 t
        · cases t with
          | inl j => exact hw2_inl j
          | inr k => exact (hall k).2
      rcases hex_inr with ⟨k₀, hk₀⟩
      have hr1 : r + 1 ≤ n := by have := k₀.isLt; omega
      let T₁ : Set (Fin r ⊕ Fin (n - r)) :=
        if w.1 (Sum.inr k₀) = 0 then {Sum.inr k₀} else ∅
      have hdisj : Disjoint S₀ T₁ := by
        rw [Set.disjoint_left]
        intro x hxS hxT
        rcases hS₀ hxS with ⟨i, rfl⟩
        by_cases hz : w.1 (Sum.inr k₀) = 0 <;> simp [T₁, hz] at hxT
      let wF := symplecticFourierSet F T₁ w
      have hwF_piv : wF.1 (Sum.inr k₀) ≠ 0 := by
        by_cases hz : w.1 (Sum.inr k₀) = 0
        · have hmem : Sum.inr k₀ ∈ T₁ := by simp [T₁, hz]
          rw [symplecticFourierSet_fst_of_mem hmem]
          exact hk₀.resolve_left (not_not.mpr hz)
        · have hnmem : Sum.inr k₀ ∉ T₁ := by simp [T₁, hz]
          rwa [symplecticFourierSet_fst_of_notMem hnmem]
      have hwF_inl : ∀ j : Fin r, wF.1 (Sum.inl j) = 0 := fun j ↦ by
        have hnmem : Sum.inl j ∉ T₁ := by
          by_cases hz : w.1 (Sum.inr k₀) = 0 <;> simp [T₁, hz]
        rw [symplecticFourierSet_fst_of_notMem hnmem, hw_inl]
      have hrowF_inl : ∀ i j : Fin r,
          (symplecticFourierSet F T₁ (D₀.toCode.row i)).1 (Sum.inl j) =
            if i = j then 1 else 0 := fun i j ↦ by
        have hnmem : Sum.inl j ∉ T₁ := by
          by_cases hz : w.1 (Sum.inr k₀) = 0 <;> simp [T₁, hz]
        rw [symplecticFourierSet_fst_of_notMem hnmem, SymplecticStabilizerCode.row_fst]
        exact D₀.toCode_xMat_inl i j
      have hsub : n - r = (n - (r + 1)) + 1 := by omega
      let k₀' : Fin ((n - (r + 1)) + 1) := k₀.cast hsub
      let eSub : Fin (n - r) ≃ Fin ((n - (r + 1)) + 1) :=
        (finCongr hsub).trans (Equiv.swap k₀' (Fin.last (n - (r + 1))))
      let τ : Fin r ⊕ Fin (n - r) ≃ Fin (r + 1) ⊕ Fin (n - (r + 1)) :=
        { toFun := fun x ↦ match x with
            | Sum.inl i => Sum.inl i.castSucc
            | Sum.inr k =>
                let t := eSub k
                if ht : t = Fin.last (n - (r + 1)) then Sum.inl (Fin.last r)
                else Sum.inr (t.castPred ht)
          invFun := fun y ↦ match y with
            | Sum.inl j =>
                if hj : j = Fin.last r then Sum.inr (eSub.symm (Fin.last (n - (r + 1))))
                else Sum.inl (j.castPred hj)
            | Sum.inr l => Sum.inr (eSub.symm l.castSucc)
          left_inv := fun x ↦ by
            cases x with
            | inl i => simp [Fin.castSucc_ne_last]
            | inr k =>
                dsimp only
                by_cases ht : eSub k = Fin.last (n - (r + 1))
                · simp only [ht, ↓reduceDIte]
                  congr 1
                  exact eSub.symm_apply_eq.mpr ht.symm
                · simp [ht]
          right_inv := fun y ↦ by
            cases y with
            | inl j =>
                dsimp only
                by_cases hj : j = Fin.last r
                · subst hj; simp
                · simp [hj]
            | inr l =>
                dsimp only
                simp [Fin.castSucc_ne_last] }
      have hτ_k0 : τ (Sum.inr k₀) = Sum.inl (Fin.last r) := by
        have he : eSub k₀ = Fin.last (n - (r + 1)) := by simp [eSub, k₀']
        simp [τ, he]
      let S₁ : Set (Fin (r + 1) ⊕ Fin (n - (r + 1))) := τ '' (S₀ ∪ T₁)
      have hS₁ : S₁ ⊆ Set.range Sum.inl := by
        rintro _ ⟨x, hx, rfl⟩
        rcases hx with hxS | hxT
        · rcases hS₀ hxS with ⟨i, rfl⟩
          exact ⟨i.castSucc, rfl⟩
        · have hxk0 : x = Sum.inr k₀ := by
            by_cases hz : w.1 (Sum.inr k₀) = 0
            · simpa [T₁, hz] using hxT
            · simp [T₁, hz] at hxT
          rw [hxk0, hτ_k0]
          exact ⟨Fin.last r, rfl⟩
      let σ₁ : Fin n ≃ Fin (r + 1) ⊕ Fin (n - (r + 1)) := σ₀.trans τ
      let Φτ := symplecticReindex F τ
      let g_last := (wF.1 (Sum.inr k₀))⁻¹ • Φτ wF
      let g_prev : Fin r → (Fin (r + 1) ⊕ Fin (n - (r + 1)) → F) × _ := fun i ↦
        let ri := Φτ (symplecticFourierSet F T₁ (D₀.toCode.row i))
        ri - ri.1 (Sum.inl (Fin.last r)) • g_last
      let g : Fin (r + 1) → (Fin (r + 1) ⊕ Fin (n - (r + 1)) → F) × _ :=
        Fin.snoc g_prev g_last
      have hg_last_inl : ∀ j : Fin (r + 1),
          g_last.1 (Sum.inl j) = if j = Fin.last r then 1 else 0 := fun j ↦ by
        by_cases hj : j = Fin.last r
        · subst hj
          have hsym : τ.symm (Sum.inl (Fin.last r)) = Sum.inr k₀ :=
            τ.symm_apply_eq.mpr hτ_k0.symm
          simp [g_last, Φτ, hsym, inv_mul_cancel₀ hwF_piv]
        · have hsym : τ.symm (Sum.inl j) = Sum.inl (j.castPred hj) := by simp [τ, hj]
          simp [g_last, Φτ, hsym, hwF_inl, hj]
      have hg_prev_inl : ∀ (i : Fin r) (j : Fin (r + 1)),
          (g_prev i).1 (Sum.inl j) = if i.castSucc = j then 1 else 0 := fun i j ↦ by
        by_cases hj : j = Fin.last r
        · subst hj
          simp [g_prev, hg_last_inl, Fin.castSucc_ne_last]
        · have hsym : τ.symm (Sum.inl j) = Sum.inl (j.castPred hj) := by simp [τ, hj]
          have hij : (i = j.castPred hj) ↔ (i.castSucc = j) :=
            ⟨fun h ↦ by rw [h, Fin.castSucc_castPred],
             fun h ↦ Fin.castSucc_injective _ (by rw [h, Fin.castSucc_castPred])⟩
          simp [g_prev, Φτ, hsym, hrowF_inl, hg_last_inl, hj, hij]
      have hg_inl : ∀ i j : Fin (r + 1),
          (g i).1 (Sum.inl j) = if i = j then 1 else 0 := fun i j ↦ by
        refine Fin.lastCases ?_ ?_ i
        · simp [g, hg_last_inl, eq_comm]
        · intro i₀
          simpa [g] using hg_prev_inl i₀ j
      let Ψ₁ := (symplecticFourierSet F S₁).toLinearMap.comp (symplecticReindex F σ₁).toLinearMap
      have hΨ₁_eq : Ψ₁ = Φτ.toLinearMap.comp
          ((symplecticFourierSet F T₁).toLinearMap.comp Ψ₀) := by
        have hmem_iff : ∀ y, y ∈ S₁ ↔ τ.symm y ∈ S₀ ∪ T₁ := fun y ↦ by
          simp only [S₁, Set.mem_image]
          exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz,
            fun hz ↦ ⟨τ.symm y, hz, τ.apply_symm_apply y⟩⟩
        apply LinearMap.ext
        intro u
        ext y
        · simp only [Ψ₁, Ψ₀, Φτ, σ₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          by_cases hy : y ∈ S₁
          · rcases (hmem_iff y).mp hy with hzS | hzT
            · have hznotT : τ.symm y ∉ T₁ := Set.disjoint_left.mp hdisj hzS
              rw [symplecticFourierSet_fst_of_mem hy]
              simp only [symplecticReindex_apply, Function.comp_apply, Equiv.symm_trans_apply]
              rw [symplecticFourierSet_fst_of_notMem hznotT,
                symplecticFourierSet_fst_of_mem hzS]
              simp
            · have hznotS : τ.symm y ∉ S₀ := Set.disjoint_right.mp hdisj hzT
              rw [symplecticFourierSet_fst_of_mem hy]
              simp only [symplecticReindex_apply, Function.comp_apply, Equiv.symm_trans_apply]
              rw [symplecticFourierSet_fst_of_mem hzT,
                symplecticFourierSet_snd_of_notMem hznotS]
              simp
          · have hzy := mt (hmem_iff y).mpr hy
            simp only [Set.mem_union, not_or] at hzy
            rw [symplecticFourierSet_fst_of_notMem hy]
            simp only [symplecticReindex_apply, Function.comp_apply, Equiv.symm_trans_apply]
            rw [symplecticFourierSet_fst_of_notMem hzy.2,
              symplecticFourierSet_fst_of_notMem hzy.1]
            simp
        · simp only [Ψ₁, Ψ₀, Φτ, σ₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          by_cases hy : y ∈ S₁
          · rcases (hmem_iff y).mp hy with hzS | hzT
            · have hznotT : τ.symm y ∉ T₁ := Set.disjoint_left.mp hdisj hzS
              rw [symplecticFourierSet_snd_of_mem hy]
              simp only [symplecticReindex_apply, Function.comp_apply, Equiv.symm_trans_apply]
              rw [symplecticFourierSet_snd_of_notMem hznotT,
                symplecticFourierSet_snd_of_mem hzS]
              simp
            · have hznotS : τ.symm y ∉ S₀ := Set.disjoint_right.mp hdisj hzT
              rw [symplecticFourierSet_snd_of_mem hy]
              simp only [symplecticReindex_apply, Function.comp_apply, Equiv.symm_trans_apply]
              rw [symplecticFourierSet_snd_of_mem hzT,
                symplecticFourierSet_fst_of_notMem hznotS]
              simp
          · have hzy := mt (hmem_iff y).mpr hy
            simp only [Set.mem_union, not_or] at hzy
            rw [symplecticFourierSet_snd_of_notMem hy]
            simp only [symplecticReindex_apply, Function.comp_apply, Equiv.symm_trans_apply]
            rw [symplecticFourierSet_snd_of_notMem hzy.2,
              symplecticFourierSet_snd_of_notMem hzy.1]
            simp
      let targetSub := (Submodule.span F (Set.range b)).map Ψ₁
      have htarget_iso : ∀ u ∈ targetSub, ∀ v ∈ targetSub, symplecticPairing u v = 0 := by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        change symplecticPairing (symplecticFourierSet F S₁ (symplecticReindex F σ₁ u))
            (symplecticFourierSet F S₁ (symplecticReindex F σ₁ v)) = 0
        rw [symplecticPairing_symplecticFourierSet, symplecticPairing_symplecticReindex]
        refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
          (fun x₁ x₂ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c x _ hx ↦ by simp [hx]) hu
        rcases hx with ⟨i, rfl⟩
        refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
          (fun y₁ y₂ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c y _ hy ↦ by simp [hy]) hv
        rcases hy with ⟨j, rfl⟩
        exact hiso i j
      let Λ := Φτ.toLinearMap.comp (symplecticFourierSet F T₁).toLinearMap
      have htarget_eq : targetSub = (D₀.toCode.stabilizerSubmodule ⊔
          Submodule.span F {w_raw}).map Λ := by
        have hrange : Set.range b = Set.range b₀ ∪ {b (Fin.last r)} := by
          ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, b₀,
            Function.comp_apply]
          constructor
          · rintro ⟨i, rfl⟩
            by_cases hi : i = Fin.last r
            · right; rw [hi]
            · left; exact ⟨i.castPred hi, by simp⟩
          · rintro (⟨j, rfl⟩ | rfl)
            · exact ⟨j.castSucc, rfl⟩
            · exact ⟨Fin.last r, rfl⟩
        dsimp only [targetSub]
        rw [hΨ₁_eq, ← LinearMap.comp_assoc]
        change (Submodule.span F (Set.range b)).map (Λ.comp Ψ₀) = _
        rw [Submodule.map_comp, hrange, Submodule.span_union,
          Submodule.map_sup, hspan₀, Submodule.map_span, Set.image_singleton]
      have hsup_w : D₀.toCode.stabilizerSubmodule ⊔ Submodule.span F {w_raw} =
          D₀.toCode.stabilizerSubmodule ⊔ Submodule.span F {w} := by
        have hsum_mem : ∑ i : Fin r, w_raw.1 (Sum.inl i) • D₀.toCode.row i ∈
            D₀.toCode.stabilizerSubmodule :=
          Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (D₀.toCode.row_mem_stabilizerSubmodule i)
        apply le_antisymm <;>
        · refine sup_le le_sup_left ?_
          rw [Submodule.span_le, Set.singleton_subset_iff]
          first
          | (have heq : w_raw = (∑ i : Fin r, w_raw.1 (Sum.inl i) • D₀.toCode.row i) + w := by
               simp [w]
             rw [heq]
             exact Submodule.add_mem _ (Submodule.mem_sup_left hsum_mem)
               (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)))
          | exact Submodule.sub_mem _
              (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w_raw))
              (Submodule.mem_sup_left hsum_mem)
      have hg_span : Submodule.span F (Set.range g) = targetSub := by
        rw [htarget_eq, hsup_w, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
        have hglast_mem : g_last ∈ Submodule.span F {Λ w} :=
          Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (Λ w))
        have hΛw_mem : Λ w ∈ Submodule.span F (Set.range g) := by
          have h1 : g_last ∈ Submodule.span F (Set.range g) :=
            Submodule.subset_span ⟨Fin.last r, by simp [g]⟩
          have h2 : wF.1 (Sum.inr k₀) • g_last = Λ w := by
            change wF.1 (Sum.inr k₀) • ((wF.1 (Sum.inr k₀))⁻¹ • Λ w) = Λ w
            rw [smul_smul, mul_inv_cancel₀ hwF_piv, one_smul]
          rw [← h2]
          exact Submodule.smul_mem _ _ h1
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          refine Fin.lastCases ?_ ?_ i
          · simp only [g, Fin.snoc_last]
            exact Submodule.mem_sup_right hglast_mem
          · intro i₀
            simp only [g, Fin.snoc_castSucc]
            refine Submodule.sub_mem _ ?_
              (Submodule.smul_mem _ _ (Submodule.mem_sup_right hglast_mem))
            exact Submodule.mem_sup_left
              ⟨D₀.toCode.row i₀, D₀.toCode.row_mem_stabilizerSubmodule i₀, rfl⟩
        · refine sup_le ?_ (by rwa [Submodule.span_le, Set.singleton_subset_iff])
          rintro _ ⟨u, hu, rfl⟩
          rcases (D₀.toCode.mem_stabilizerSubmodule_iff).mp hu with ⟨c, rfl⟩
          have hcsum : (c ᵥ* D₀.toCode.xMat, c ᵥ* D₀.toCode.zMat) =
              ∑ i₀ : Fin r, c i₀ • D₀.toCode.row i₀ := by
            ext t <;> simp [Matrix.vecMul, dotProduct, Prod.fst_sum, Prod.snd_sum,
              Finset.sum_apply, SymplecticStabilizerCode.row_def]
          rw [hcsum, map_sum]
          refine Submodule.sum_mem _ fun i₀ _ ↦ ?_
          rw [map_smul]
          refine Submodule.smul_mem _ _ ?_
          have hri : Λ (D₀.toCode.row i₀) = g (i₀.castSucc) +
              (Λ (D₀.toCode.row i₀)).1 (Sum.inl (Fin.last r)) • g (Fin.last r) := by
            simp [g, g_prev, Λ]
          rw [hri]
          exact Submodule.add_mem _ (Submodule.subset_span ⟨i₀.castSucc, rfl⟩)
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last r, rfl⟩))
      have hg_pair : ∀ i j : Fin (r + 1), symplecticPairing (g i) (g j) = 0 := fun i j ↦
        htarget_iso (g i) (hg_span ▸ Submodule.subset_span ⟨i, rfl⟩)
          (g j) (hg_span ▸ Submodule.subset_span ⟨j, rfl⟩)
      let x2_1 : Matrix (Fin (r + 1)) (Fin (n - (r + 1))) F :=
        Matrix.of fun i k ↦ (g i).1 (Sum.inr k)
      let z1_1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
        Matrix.of fun i j ↦ (g i).2 (Sum.inl j)
      let z2_1 : Matrix (Fin (r + 1)) (Fin (n - (r + 1))) F :=
        Matrix.of fun i k ↦ (g i).2 (Sum.inr k)
      let D₁ : SystematicSymplecticCode F (r + 1) (n - (r + 1)) :=
        { x2 := x2_1
          z1 := z1_1
          z2 := z2_1
          symplectic_cond := by
            ext i j
            have hp := hg_pair i j
            simp only [symplecticPairing_def, dotProduct, Fintype.sum_sum_type, hg_inl,
              ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte] at hp
            simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply, x2_1, z1_1, z2_1,
              Matrix.of_apply]
            linear_combination -hp }
      have hD₁_row : ∀ i : Fin (r + 1), D₁.toCode.row i = g i := fun i ↦ by
        ext t
        · cases t with
          | inl j => simp [D₁, hg_inl]
          | inr k => simp [D₁, x2_1]
        · cases t with
          | inl j => simp [D₁, z1_1]
          | inr k => simp [D₁, z2_1]
      have hD₁_span : D₁.toCode.stabilizerSubmodule = Submodule.span F (Set.range g) := by
        apply le_antisymm
        · intro u hu
          rcases (D₁.toCode.mem_stabilizerSubmodule_iff).mp hu with ⟨c, rfl⟩
          have hcsum : (c ᵥ* D₁.toCode.xMat, c ᵥ* D₁.toCode.zMat) =
              ∑ i : Fin (r + 1), c i • g i := by
            ext t <;> simp [Matrix.vecMul, dotProduct, Prod.fst_sum, Prod.snd_sum,
              Finset.sum_apply, ← hD₁_row, SymplecticStabilizerCode.row_def]
          rw [hcsum]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          rw [← hD₁_row i]
          exact D₁.toCode.row_mem_stabilizerSubmodule i
      exact ⟨hr1, σ₁, S₁, hS₁, D₁, hg_span.symm.trans hD₁_span.symm⟩

/-- For any symplectic stabilizer code `C` over a field `F`, the dimension of
`C.stabilizerSubmodule` is at most the number of registers `Fintype.card ι`. -/
theorem finrank_stabilizerSubmodule_le_card {m ι : Type*} [Fintype m] [Fintype ι]
    (C : SymplecticStabilizerCode F m ι) :
    Module.finrank F C.stabilizerSubmodule ≤ Fintype.card ι := by
  let n := Fintype.card ι
  let eι : ι ≃ Fin n := Fintype.equivFin ι
  let Φ := symplecticReindex F eι
  let V := C.stabilizerSubmodule.map Φ.toLinearMap
  let r := Module.finrank F V
  let bV : Module.Basis (Fin r) F V := Module.finBasis F V
  let b : Fin r → (Fin n → F) × (Fin n → F) := fun i ↦ (bV i).1
  have hli : LinearIndependent F b := bV.linearIndependent.map' V.subtype V.ker_subtype
  have hiso : ∀ i j : Fin r, symplecticPairing (b i) (b j) = 0 := by
    intro i j
    rcases (bV i).2 with ⟨u, hu, hbu⟩
    rcases (bV j).2 with ⟨v, hv, hbv⟩
    change symplecticPairing (bV i).1 (bV j).1 = 0
    rw [← hbu, ← hbv]
    change symplecticPairing (Φ u) (Φ v) = 0
    rw [symplecticPairing_symplecticReindex]
    exact C.symplecticPairing_eq_zero_of_mem_stabilizer_of_mem_normalizer hu
      (C.stabilizerSubmodule_le_normalizerSubmodule hv)
  obtain ⟨hr, _, _, _, _, _⟩ := exists_canonical_of_basis r n b hli hiso
  have hr_eq : Module.finrank F C.stabilizerSubmodule = r := by
    simpa [V, r] using (LinearEquiv.finrank_map_eq Φ C.stabilizerSubmodule).symm
  rwa [hr_eq]

/-- **Gottesman's Canonical Form Theorem**: every symplectic stabilizer code `C` over a field `F`
is locally symplectically equivalent to a systematic canonical code
`SystematicSymplecticCode F r (Fintype.card ι - r)` where
`r = Module.finrank F C.stabilizerSubmodule`. -/
theorem exists_systematicSymplecticCode {m ι : Type*} [Fintype m] [Fintype ι]
    (C : SymplecticStabilizerCode F m ι) :
    ∃ D : SystematicSymplecticCode F (Module.finrank F C.stabilizerSubmodule)
        (Fintype.card ι - Module.finrank F C.stabilizerSubmodule),
      IsLocalSymplecticEquiv C D.toCode := by
  let n := Fintype.card ι
  let eι : ι ≃ Fin n := Fintype.equivFin ι
  let Φ := symplecticReindex F eι
  let V := C.stabilizerSubmodule.map Φ.toLinearMap
  have hfin : Module.finrank F V = Module.finrank F C.stabilizerSubmodule :=
    LinearEquiv.finrank_map_eq Φ C.stabilizerSubmodule
  let bV : Module.Basis (Fin (Module.finrank F C.stabilizerSubmodule)) F V :=
    (Module.finBasis F V).reindex (finCongr hfin)
  let b : Fin (Module.finrank F C.stabilizerSubmodule) → (Fin n → F) × (Fin n → F) :=
    fun i ↦ (bV i).1
  have hli : LinearIndependent F b := bV.linearIndependent.map' V.subtype V.ker_subtype
  have hiso : ∀ i j, symplecticPairing (b i) (b j) = 0 := by
    intro i j
    rcases (bV i).2 with ⟨u, hu, hbu⟩
    rcases (bV j).2 with ⟨v, hv, hbv⟩
    change symplecticPairing (bV i).1 (bV j).1 = 0
    rw [← hbu, ← hbv]
    change symplecticPairing (Φ u) (Φ v) = 0
    rw [symplecticPairing_symplecticReindex]
    exact C.symplecticPairing_eq_zero_of_mem_stabilizer_of_mem_normalizer hu
      (C.stabilizerSubmodule_le_normalizerSubmodule hv)
  obtain ⟨_, σ, S, _, D, hspan⟩ :=
    exists_canonical_of_basis (Module.finrank F C.stabilizerSubmodule) n b hli hiso
  have hb_span : Submodule.span F (Set.range b) = V := by
    have htop := bV.span_eq
    have himg := congr_arg (Submodule.map V.subtype) htop
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at himg
    have hrng : (V.subtype '' Set.range bV) = Set.range b := by
      ext x; simp [b]
    rwa [hrng] at himg
  rw [hb_span] at hspan
  refine ⟨D, ?_⟩
  rw [isLocalSymplecticEquiv_def]
  refine ⟨eι.trans σ, S, ?_⟩
  rw [← hspan]
  dsimp only [V]
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  congr 1
  ext t <;> simp [Φ]

end Field

end SymplecticStabilizerCode

/-! ### 3. Quantum rotor stabilizer codes and open rotor LDPC conjecture -/

section RotorCodes

/-- Phase space `(ι → AddCircle (2 * Real.pi)) × (ι → ℤ)` for `ι`-mode quantum rotor registers. -/
abbrev RotorPhaseSpace (ι : Type*) :=
  (ι → AddCircle (2 * Real.pi)) × (ι → ℤ)

/-- Rotor symplectic syndrome pairing between an integer generator `(a, b) ∈ (ι → ℤ) × (ι → ℤ)` and
a rotor displacement `(φ, m) ∈ RotorPhaseSpace ι`, valued in `AddCircle (2 * Real.pi)`. -/
noncomputable def rotorSymplecticPairing {ι : Type*} [Fintype ι]
    (g : (ι → ℤ) × (ι → ℤ)) (e : RotorPhaseSpace ι) : AddCircle (2 * Real.pi) :=
  ∑ j : ι, (g.1 j • (((e.2 j : ℤ) : ℝ) : AddCircle (2 * Real.pi)) - g.2 j • e.1 j)

/-- Definitional expansion of `InformationTheory.Coding.rotorSymplecticPairing`. -/
theorem rotorSymplecticPairing_def {ι : Type*} [Fintype ι]
    (g : (ι → ℤ) × (ι → ℤ)) (e : RotorPhaseSpace ι) :
    rotorSymplecticPairing g e =
      ∑ j : ι, (g.1 j • (((e.2 j : ℤ) : ℝ) : AddCircle (2 * Real.pi)) - g.2 j • e.1 j) := by
  rfl

/-- Pure `ℤ`-momentum rotor displacements `(0, m)` have vanishing `rotorSymplecticPairing` with an
integer generator `g` iff `g.1 ⬝ᵥ m = 0` in `ℤ` (using `irrational_pi`). -/
theorem rotorSymplecticPairing_zero_fst_eq_zero_iff {ι : Type*} [Fintype ι]
    (g : (ι → ℤ) × (ι → ℤ)) (m : ι → ℤ) :
    rotorSymplecticPairing g (0, m) = 0 ↔ g.1 ⬝ᵥ m = 0 := by
  let d : ℤ := g.1 ⬝ᵥ m
  have hsum : rotorSymplecticPairing g (0, m) =
      (((d : ℤ) : ℝ) : AddCircle (2 * Real.pi)) := by
    simp only [rotorSymplecticPairing, Pi.zero_apply, smul_zero, sub_zero, d, dotProduct,
      Int.cast_sum, Int.cast_mul, QuotientAddGroup.mk_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  rw [hsum, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    by_cases hz0 : z = 0
    · simp [hz0] at hz
      exact_mod_cast hz.symm
    · exfalso
      rw [zsmul_eq_mul] at hz
      have hpi : Real.pi = (d : ℚ) / (2 * z : ℚ) := by
        have h2z : (2 * (z : ℝ)) ≠ 0 :=
          mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hz0)
        push_cast
        field_simp [h2z]
        linarith
      exact irrational_pi ⟨(d : ℚ) / (2 * z : ℚ), by simpa using hpi.symm⟩
  · intro h0
    exact ⟨0, by simp [d, h0]⟩

/-- Normalizer `AddSubgroup` of rotor displacements commuting with all rows of an integer LDI
code `C`. -/
noncomputable def rotorNormalizerSubgroup {m ι : Type*} [Fintype m] [Fintype ι]
    (C : SymplecticStabilizerCode ℤ m ι) : AddSubgroup (RotorPhaseSpace ι) where
  carrier := {e | ∀ i : m, rotorSymplecticPairing (C.row i) e = 0}
  zero_mem' := by simp [rotorSymplecticPairing]
  add_mem' {e₁ e₂} h₁ h₂ := by
    intro i
    have hpair : rotorSymplecticPairing (C.row i) (e₁ + e₂) =
        rotorSymplecticPairing (C.row i) e₁ + rotorSymplecticPairing (C.row i) e₂ := by
      simp only [rotorSymplecticPairing, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add,
        QuotientAddGroup.mk_add, smul_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      abel
    rw [hpair, h₁ i, h₂ i, add_zero]
  neg_mem' {e} h := by
    intro i
    have hpair : rotorSymplecticPairing (C.row i) (-e) = -rotorSymplecticPairing (C.row i) e := by
      simp only [rotorSymplecticPairing, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Int.cast_neg,
        QuotientAddGroup.mk_neg, smul_neg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      abel
    rw [hpair, h i, neg_zero]

/-- Membership characterization for `InformationTheory.Coding.rotorNormalizerSubgroup`. -/
theorem mem_rotorNormalizerSubgroup_iff {m ι : Type*} [Fintype m] [Fintype ι]
    (C : SymplecticStabilizerCode ℤ m ι) (e : RotorPhaseSpace ι) :
    e ∈ rotorNormalizerSubgroup C ↔ ∀ i : m, rotorSymplecticPairing (C.row i) e = 0 := by
  rfl

/-- Stabilizer `AddSubgroup` of a rotor code induced by an integer LDI code `C`, generated by the
embedded `stabilizerSubmodule` elements and continuous `AddCircle (2 * Real.pi)` multiples of
pure-`X` elements in `C.stabilizerSubmodule`. -/
noncomputable def rotorStabilizerSubgroup {m ι : Type*} [Fintype m] [Fintype ι]
    (C : SymplecticStabilizerCode ℤ m ι) : AddSubgroup (RotorPhaseSpace ι) :=
  AddSubgroup.closure
    ({e | ∃ u ∈ C.stabilizerSubmodule,
        e = (fun j ↦ ((u.1 j : ℝ) : AddCircle (2 * Real.pi)), u.2)} ∪
     {e | ∃ (u : (ι → ℤ) × (ι → ℤ)) (_ : u ∈ C.stabilizerSubmodule) (_ : u.2 = 0)
        (θ : AddCircle (2 * Real.pi)), e = (fun j ↦ u.1 j • θ, 0)})

/-- Definitional expansion of `InformationTheory.Coding.rotorStabilizerSubgroup`. -/
theorem rotorStabilizerSubgroup_def {m ι : Type*} [Fintype m] [Fintype ι]
    (C : SymplecticStabilizerCode ℤ m ι) :
    rotorStabilizerSubgroup C =
      AddSubgroup.closure
        ({e | ∃ u ∈ C.stabilizerSubmodule,
            e = (fun j ↦ ((u.1 j : ℝ) : AddCircle (2 * Real.pi)), u.2)} ∪
         {e | ∃ (u : (ι → ℤ) × (ι → ℤ)) (_ : u ∈ C.stabilizerSubmodule) (_ : u.2 = 0)
            (θ : AddCircle (2 * Real.pi)), e = (fun j ↦ u.1 j • θ, 0)}) := by
  rfl

/-- Embedded integer stabilizers belong to `rotorStabilizerSubgroup C`. -/
theorem intCast_mem_rotorStabilizerSubgroup {m ι : Type*} [Fintype m] [Fintype ι]
    {C : SymplecticStabilizerCode ℤ m ι} {u : (ι → ℤ) × (ι → ℤ)}
    (hu : u ∈ C.stabilizerSubmodule) :
    ((fun j ↦ ((u.1 j : ℝ) : AddCircle (2 * Real.pi)), u.2) : RotorPhaseSpace ι) ∈
      rotorStabilizerSubgroup C :=
  AddSubgroup.subset_closure (Or.inl ⟨u, hu, rfl⟩)

/-- Continuous `AddCircle (2 * Real.pi)` multiples of pure-`X` stabilizers belong to
`rotorStabilizerSubgroup C`. -/
theorem smul_pureX_mem_rotorStabilizerSubgroup {m ι : Type*} [Fintype m] [Fintype ι]
    {C : SymplecticStabilizerCode ℤ m ι} {u : (ι → ℤ) × (ι → ℤ)}
    (hu : u ∈ C.stabilizerSubmodule) (hu2 : u.2 = 0) (θ : AddCircle (2 * Real.pi)) :
    ((fun j ↦ u.1 j • θ, 0) : RotorPhaseSpace ι) ∈ rotorStabilizerSubgroup C :=
  AddSubgroup.subset_closure (Or.inr ⟨u, hu, hu2, θ, rfl⟩)

/-- Every element of `rotorStabilizerSubgroup C` commutes with all generators of `C`. -/
theorem rotorStabilizerSubgroup_le_rotorNormalizerSubgroup {m ι : Type*} [Fintype m] [Fintype ι]
    (C : SymplecticStabilizerCode ℤ m ι) :
    rotorStabilizerSubgroup C ≤ rotorNormalizerSubgroup C := by
  rw [rotorStabilizerSubgroup, AddSubgroup.closure_le]
  rintro e (⟨u, hu, rfl⟩ | ⟨u, hu, hu2, θ, rfl⟩) i
  · have hp : symplecticPairing (C.row i) u = 0 :=
      C.symplecticPairing_eq_zero_of_mem_stabilizer_of_mem_normalizer
        (C.row_mem_stabilizerSubmodule i) (C.stabilizerSubmodule_le_normalizerSubmodule hu)
    have hcast : rotorSymplecticPairing (C.row i)
        (fun j ↦ ((u.1 j : ℝ) : AddCircle (2 * Real.pi)), u.2) =
          (((symplecticPairing (C.row i) u : ℤ) : ℝ) : AddCircle (2 * Real.pi)) := by
      simp only [rotorSymplecticPairing, symplecticPairing_def, dotProduct, Int.cast_sub,
        Int.cast_sum, Int.cast_mul, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sum,
        Finset.sum_sub_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;>
        rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    rw [hcast, hp]
    simp
  · have hp : symplecticPairing (C.row i) u = 0 :=
      C.symplecticPairing_eq_zero_of_mem_stabilizer_of_mem_normalizer
        (C.row_mem_stabilizerSubmodule i) (C.stabilizerSubmodule_le_normalizerSubmodule hu)
    have hdot : (C.row i).2 ⬝ᵥ u.1 = 0 := by
      rw [symplecticPairing_def, hu2, dotProduct_zero, zero_sub, neg_eq_zero] at hp
      exact hp
    have hsum : rotorSymplecticPairing (C.row i) (fun j ↦ u.1 j • θ, 0) =
        -((C.row i).2 ⬝ᵥ u.1) • θ := by
      simp only [rotorSymplecticPairing, Pi.zero_apply, Int.cast_zero, QuotientAddGroup.mk_zero,
        smul_zero, zero_sub, ← Finset.sum_neg_distrib, dotProduct, neg_smul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_smul]
    rw [hsum, hdot, neg_zero, zero_smul]

/-- Minimum symplectic weight of an undetectable rotor error in
`rotorNormalizerSubgroup C \ rotorStabilizerSubgroup C`. -/
noncomputable def rotorMinDistance {m ι : Type*} [Fintype m] [Fintype ι]
    (C : SymplecticStabilizerCode ℤ m ι) : ℕ :=
  sInf (symplecticWeight '' ((rotorNormalizerSubgroup C : Set (RotorPhaseSpace ι)) \
    rotorStabilizerSubgroup C))

/-- Definitional expansion of `InformationTheory.Coding.rotorMinDistance`. -/
theorem rotorMinDistance_def {m ι : Type*} [Fintype m] [Fintype ι]
    (C : SymplecticStabilizerCode ℤ m ι) :
    rotorMinDistance C =
      sInf (symplecticWeight '' ((rotorNormalizerSubgroup C : Set (RotorPhaseSpace ι)) \
        rotorStabilizerSubgroup C)) := by
  rfl

/-- Predicate asserting that a sequence of canonical integer LDI codes
`D t : SystematicSymplecticCode ℤ (r t) (k t)` (`t : ℕ`) represents a good qubit LDPC family with
bounded row/column check weight `≤ w`, growing blocklength, constant rate `≥ R₀ > 0`, and relative
qubit distance `≥ δ₀ > 0`. -/
def IsGoodIntegerLdiLdpcFamily (r k : ℕ → ℕ)
    (D : ∀ t : ℕ, SystematicSymplecticCode ℤ (r t) (k t)) : Prop :=
  ∃ (w : ℕ) (R₀ δ₀ : ℝ), 0 < R₀ ∧ 0 < δ₀ ∧
    StrictMono (fun t ↦ r t + k t) ∧
    (∀ t : ℕ, ∀ i : Fin (r t), symplecticWeight ((D t).toCode.row i) ≤ w) ∧
    (∀ t : ℕ, ∀ j : Fin (r t) ⊕ Fin (k t),
      Set.ncard {i : Fin (r t) | (D t).toCode.xMat i j ≠ 0 ∨ (D t).toCode.zMat i j ≠ 0} ≤ w) ∧
    (∀ t : ℕ, R₀ * ((r t + k t : ℕ) : ℝ) ≤ (k t : ℝ)) ∧
    (∀ t : ℕ, δ₀ * ((r t + k t : ℕ) : ℝ) ≤
      (((D t).toCode.mapRingHom (Int.castRingHom (ZMod 2))).minDistance : ℝ))

/-- **Gunderman's Rotor LDPC Conjecture** (*Quantum* 8, 1249 (2024)): if a good qubit LDPC family in
canonical integer LDI form has prime-field distance-preservation cutoff strictly below `2 * π` (i.e.
no prime `p ≥ 7 > 2 * π` experiences distance drop below the binary distance), then the induced
quantum rotor code family has linear rotor minimum distance. -/
def LdiQubitRotorLdpcConjecture : Prop :=
  ∀ (r k : ℕ → ℕ) (D : ∀ t : ℕ, SystematicSymplecticCode ℤ (r t) (k t)),
    IsGoodIntegerLdiLdpcFamily r k D →
    (∃ pCutoff : ℝ, pCutoff < 2 * Real.pi ∧
      ∀ (t : ℕ) (p : ℕ), Nat.Prime p → pCutoff < (p : ℝ) →
        ((D t).toCode.mapRingHom (Int.castRingHom (ZMod 2))).minDistance ≤
          ((D t).toCode.mapRingHom (Int.castRingHom (ZMod p))).minDistance) →
    ∃ δRotor : ℝ, 0 < δRotor ∧
      ∀ t : ℕ, δRotor * ((r t + k t : ℕ) : ℝ) ≤ (rotorMinDistance (D t).toCode : ℝ)

/-- Unfolding equivalence for `InformationTheory.Coding.LdiQubitRotorLdpcConjecture`. -/
@[simp]
theorem ldiQubitRotorLdpcConjecture_iff :
    LdiQubitRotorLdpcConjecture ↔
      ∀ (r k : ℕ → ℕ) (D : ∀ t : ℕ, SystematicSymplecticCode ℤ (r t) (k t)),
        IsGoodIntegerLdiLdpcFamily r k D →
        (∃ pCutoff : ℝ, pCutoff < 2 * Real.pi ∧
          ∀ (t : ℕ) (p : ℕ), Nat.Prime p → pCutoff < (p : ℝ) →
            ((D t).toCode.mapRingHom (Int.castRingHom (ZMod 2))).minDistance ≤
              ((D t).toCode.mapRingHom (Int.castRingHom (ZMod p))).minDistance) →
        ∃ δRotor : ℝ, 0 < δRotor ∧
          ∀ t : ℕ, δRotor * ((r t + k t : ℕ) : ℝ) ≤ (rotorMinDistance (D t).toCode : ℝ) := by
  rfl

end RotorCodes

end InformationTheory.Coding

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Henselian

import PaperLib.RingTheory.Henselian.LocalAlgebra.Basic
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Panayi's Root-Finding Algorithm over Discrete Valuation Rings

Panayi's root-finding algorithm over discrete valuation rings and nonarchimedean local fields:
Gauss additive valuation and Gauss's lemma, uniformizer primitive parts, the Panayi shift-and-scale
operator and iterated digit sequences, soundness of the three local stopping criteria, finite
termination for separable polynomials via the sharp step dichotomy and an integral Bézout
cumulative valuation bound, nonarchimedean local field specializations, and `5`-adic witnesses
demonstrating termination and sharpness of the separability hypothesis.

## Main declarations

* `PaperLib.gaussAddVal PanayiRootFinding`, `PaperLib.gaussAddVal PanayiRootFinding_mul`,
  `PaperLib.gaussAddVal PanayiRootFinding_eq_zero_iff_map_residue_ne_zero`,
  `PaperLib.PanayiRootFinding.primitivePart`,
  `PaperLib.PanayiRootFinding.C_pow_gaussAddVal_mul_primitivePart`,
  `PaperLib.PanayiRootFinding.isRoot_primitivePart_iff`,
  `PaperLib.PanayiRootFinding.aeval_primitivePart_eq_zero_iff`.
* `PaperLib.PanayiRootFinding.panayiShift`, `PaperLib.PanayiRootFinding.panayiStep`,
  `PaperLib.PanayiRootFinding.isRoot_panayiStep_iff`,
  `PaperLib.PanayiRootFinding.isRoot_and_residue_eq_iff_exists_isRoot_panayiStep`,
  `PaperLib.PanayiRootFinding.panayiApprox`, `PaperLib.PanayiRootFinding.panayiIter`,
  `PaperLib.PanayiRootFinding.panayiCumVal`,
  `PaperLib.PanayiRootFinding.C_pow_panayiCumVal_mul_panayiIter`,
  `PaperLib.PanayiRootFinding.exists_C_pow_mul_panayiIter_eq`,
  `PaperLib.PanayiRootFinding.isRoot_panayiIter_iff`.
* `PaperLib.PanayiRootFinding.existsUnique_isRoot_of_natDegree_map_residue_eq_one`,
  `PaperLib.PanayiRootFinding.existsUnique_isRoot_panayiIter_of_natDegree_eq_one`,
  `PaperLib.PanayiRootFinding.existsUnique_isRoot_in_disk_of_panayiIter_natDegree_eq_one`,
  `PaperLib.PanayiRootFinding.not_isRoot_of_natDegree_map_residue_eq_zero`,
  `PaperLib.PanayiRootFinding.not_isRoot_in_disk_of_panayiIter_natDegree_eq_zero`,
  `PaperLib.PanayiRootFinding.not_isRoot_of_forall_not_isRoot_map_residue`,
  `PaperLib.PanayiRootFinding.not_isRoot_in_disk_of_forall_not_isRoot_panayiIter`.
* `PaperLib.PanayiRootFinding.IsPanayiBranch`,
  `PaperLib.PanayiRootFinding.one_le_gaussAddVal_panayiShift_of_isRoot_map_residue`,
  `PaperLib.PanayiRootFinding.natDegree_map_residue_panayiStep_le_one_or_two_le_gaussAddVal`,
  `PaperLib.PanayiRootFinding.panayiCumVal_le_length_add_addVal_of_bezout`,
  `PaperLib.PanayiRootFinding.exists_bezout_derivative_of_separable`,
  `PaperLib.PanayiRootFinding.exists_prefix_natDegree_map_residue_panayiIter_le_one_of_bezout`,
  `PaperLib.PanayiRootFinding.exists_panayi_terminates_of_separable`.
* `PaperLib.PanayiRootFinding.existsUnique_isRoot_localField_of_panayiIter_natDegree_eq_one`,
  `PaperLib.PanayiRootFinding.not_isRoot_localField_of_panayiIter_natDegree_eq_zero`,
  `PaperLib.PanayiRootFinding.not_isRoot_localField_of_forall_not_isRoot_panayiIter`,
  `PaperLib.PanayiRootFinding.exists_panayi_terminates_localField`,
  `PaperLib.PanayiRootFinding.panayiIter_X_sq_replicate_zero`,
  `PaperLib.PanayiRootFinding.panayiIter_X_sq_padicFive_nonterminating`,
  `PaperLib.PanayiRootFinding.not_panayi_terminates_X_sq_padicFive`.
-/

public section

open IsDiscreteValuationRing IsLocalRing ValuativeRel Polynomial

namespace PaperLib.PanayiRootFinding

/-! ### 1. Gauss Additive Valuation over a Discrete Valuation Ring -/

section GaussAddVal

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The Gauss additive valuation of `φ : R[X]` over a discrete valuation ring `R`, defined as
`φ.support.inf (fun i ↦ addVal R (φ.coeff i))` in `ℕ∞` (taking `0` to `⊤`). -/
noncomputable def gaussAddVal (φ : R[X]) : ℕ∞ :=
  φ.support.inf (fun i ↦ addVal R (φ.coeff i))

/-- Definitional expansion of `PaperLib.gaussAddVal PanayiRootFinding`. -/
theorem gaussAddVal_def (φ : R[X]) :
    gaussAddVal φ = φ.support.inf (fun i ↦ addVal R (φ.coeff i)) := by rfl

@[simp] theorem gaussAddVal_zero : gaussAddVal (0 : R[X]) = ⊤ := by simp [gaussAddVal]

/-- `gaussAddVal φ` lies below the additive valuation of every coefficient of `φ`. -/
theorem gaussAddVal_le_addVal_coeff (φ : R[X]) (i : ℕ) :
    gaussAddVal φ ≤ addVal R (φ.coeff i) := by
  by_cases hi : i ∈ φ.support
  · exact Finset.inf_le hi
  · rw [notMem_support_iff.mp hi, addVal_zero]; exact le_top

/-- `n ≤ gaussAddVal φ` iff `n` lies below the additive valuation of every coefficient of `φ`. -/
theorem le_gaussAddVal_iff {φ : R[X]} {n : ℕ∞} :
    n ≤ gaussAddVal φ ↔ ∀ i : ℕ, n ≤ addVal R (φ.coeff i) :=
  ⟨fun h i ↦ h.trans (gaussAddVal_le_addVal_coeff φ i),
    fun h ↦ (gaussAddVal_def φ ▸ Finset.le_inf_iff).mpr fun i _ ↦ h i⟩

/-- For any nonzero `φ : R[X]`, `gaussAddVal φ` is attained at some index in `φ.support`. -/
theorem exists_coeff_addVal_eq_gaussAddVal {φ : R[X]} (hφ : φ ≠ 0) :
    ∃ i ∈ φ.support, addVal R (φ.coeff i) = gaussAddVal φ := by
  obtain ⟨i, hi, heq⟩ :=
    Finset.exists_mem_eq_inf φ.support (support_nonempty.mpr hφ) (fun j ↦ addVal R (φ.coeff j))
  exact ⟨i, hi, heq.symm⟩

@[simp]
theorem gaussAddVal_eq_top_iff {φ : R[X]} : gaussAddVal φ = ⊤ ↔ φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ gaussAddVal_zero⟩
  by_contra hφ
  obtain ⟨i, hi, heq⟩ := exists_coeff_addVal_eq_gaussAddVal hφ
  exact mem_support_iff.mp hi (addVal_eq_top_iff.mp (heq.trans h))

/-- Every nonzero polynomial has finite Gauss additive valuation. -/
theorem gaussAddVal_ne_top {φ : R[X]} (hφ : φ ≠ 0) : gaussAddVal φ ≠ ⊤ :=
  mt gaussAddVal_eq_top_iff.mp hφ

@[simp]
theorem gaussAddVal_C (c : R) : gaussAddVal (C c) = addVal R c := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [gaussAddVal_def, support_C hc, Finset.inf_singleton, coeff_C_zero]

@[simp]
theorem gaussAddVal_C_mul (c : R) (φ : R[X]) :
    gaussAddVal (C c * φ) = addVal R c + gaussAddVal φ := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hφ : φ = 0
  · simp [hφ]
  refine le_antisymm ?_ (le_gaussAddVal_iff.mpr fun i ↦ by
    rw [coeff_C_mul, addVal_mul]
    exact add_le_add_right (gaussAddVal_le_addVal_coeff φ i) (addVal R c))
  obtain ⟨i, _, hi⟩ := exists_coeff_addVal_eq_gaussAddVal hφ
  exact (gaussAddVal_le_addVal_coeff (C c * φ) i).trans_eq (by rw [coeff_C_mul, addVal_mul, hi])

/-- Ultrametric inequality for `gaussAddVal`. -/
theorem gaussAddVal_add (φ ψ : R[X]) :
    min (gaussAddVal φ) (gaussAddVal ψ) ≤ gaussAddVal (φ + ψ) :=
  le_gaussAddVal_iff.mpr fun i ↦ (coeff_add φ ψ i).symm ▸
    (min_le_min (gaussAddVal_le_addVal_coeff φ i) (gaussAddVal_le_addVal_coeff ψ i)).trans
      addVal_add

@[simp]
theorem gaussAddVal_neg (φ : R[X]) : gaussAddVal (-φ) = gaussAddVal φ := by
  rw [show (-φ : R[X]) = C (-1 : R) * φ by simp, gaussAddVal_C_mul,
    addVal_eq_zero_iff.mpr isUnit_one.neg, zero_add]

/-- A polynomial over a DVR has Gauss additive valuation `0` iff its reduction to `ResidueField R`
is nonzero. -/
theorem gaussAddVal_eq_zero_iff_map_residue_ne_zero (φ : R[X]) :
    gaussAddVal φ = 0 ↔ φ.map (residue R) ≠ 0 := by
  constructor
  · intro h0 hmap
    have hφ : φ ≠ 0 := fun h ↦ ENat.top_ne_zero (by rwa [h, gaussAddVal_zero] at h0)
    obtain ⟨i, _, hi⟩ := exists_coeff_addVal_eq_gaussAddVal hφ
    have hc : residue R (φ.coeff i) = 0 := by
      simpa [coeff_map] using congrArg (fun p : (ResidueField R)[X] ↦ p.coeff i) hmap
    exact (residue_ne_zero_iff_isUnit (φ.coeff i)).mpr (addVal_eq_zero_iff.mp (hi.trans h0)) hc
  · intro hmap
    have ⟨i, hi⟩ : ∃ i : ℕ, (φ.map (residue R)).coeff i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hmap (by ext i; simpa using hall i)
    have hval0 : addVal R (φ.coeff i) = 0 := addVal_eq_zero_iff.mpr <|
      (residue_ne_zero_iff_isUnit (φ.coeff i)).mp (by rwa [coeff_map] at hi)
    exact le_antisymm ((gaussAddVal_le_addVal_coeff φ i).trans_eq hval0) zero_le

/-- If `n ≤ gaussAddVal φ`, then `ϖ ^ n` divides every coefficient of `φ`. -/
theorem pow_uniformizer_dvd_coeff_of_le_gaussAddVal {ϖ : R} (hϖ : Irreducible ϖ)
    {φ : R[X]} {n : ℕ} (hn : (n : ℕ∞) ≤ gaussAddVal φ) (i : ℕ) : ϖ ^ n ∣ φ.coeff i := by
  rw [← addVal_le_iff_dvd, hϖ.addVal_pow]
  exact hn.trans (gaussAddVal_le_addVal_coeff φ i)

/-- For nonzero `φ : R[X]`, `ϖ ^ (gaussAddVal φ).toNat` divides every coefficient of `φ`. -/
theorem pow_uniformizer_dvd_coeff_gaussAddVal {ϖ : R} (hϖ : Irreducible ϖ)
    {φ : R[X]} (hφ : φ ≠ 0) (i : ℕ) : ϖ ^ (gaussAddVal φ).toNat ∣ φ.coeff i :=
  pow_uniformizer_dvd_coeff_of_le_gaussAddVal hϖ
    (ENat.natCast_toNat (gaussAddVal_ne_top hφ)).le i

end GaussAddVal

/-! ### 2. Uniformizer Primitive Part and Gauss's Lemma -/

section PrimitivePart

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The `ϖ`-primitive part of `φ : R[X]`, dividing each coefficient by `ϖ ^ (gaussAddVal φ).toNat`
(and sending `0` to `0`). -/
noncomputable def primitivePart (ϖ : R) (φ : R[X]) : R[X] := by
  classical
  exact if φ = 0 then 0 else
    ∑ i ∈ φ.support,
      monomial i (if h : ϖ ^ (gaussAddVal φ).toNat ∣ φ.coeff i then h.choose else 0)

/-- Definitional expansion of `PaperLib.PanayiRootFinding.primitivePart`. -/
theorem primitivePart_def (ϖ : R) (φ : R[X]) :
    primitivePart ϖ φ =
      by
        classical
        exact if φ = 0 then 0 else
          ∑ i ∈ φ.support,
            monomial i (if h : ϖ ^ (gaussAddVal φ).toNat ∣ φ.coeff i then h.choose else 0) := by rfl

@[simp] theorem primitivePart_zero (ϖ : R) : primitivePart ϖ (0 : R[X]) = 0 := by
  classical simp [primitivePart]

/-- Factoring out `ϖ ^ (gaussAddVal φ).toNat` recovers `φ` from `primitivePart ϖ φ`. -/
theorem C_pow_gaussAddVal_mul_primitivePart {ϖ : R} (hϖ : Irreducible ϖ) (φ : R[X]) :
    C (ϖ ^ (gaussAddVal φ).toNat) * primitivePart ϖ φ = φ := by
  classical
  by_cases hφ : φ = 0
  · simp [hφ]
  ext j
  rw [coeff_C_mul, primitivePart, ite_eq_right_iff.mpr fun h ↦ (hφ h).elim, ← lcoeff_apply,
    map_sum]
  simp only [lcoeff_apply, coeff_monomial_apply, Finset.sum_ite_eq', mem_support_iff]
  by_cases hj : φ.coeff j = 0
  · simp [hj]
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
    have hdvd := pow_uniformizer_dvd_coeff_gaussAddVal hϖ hφ j
    simp only [hdvd, ↓reduceDIte]
    exact hdvd.choose_spec.symm

/-- Uniqueness characterization of `primitivePart`: if `gaussAddVal ψ = 0` and `C (ϖ ^ n) * ψ = φ`,
then `gaussAddVal φ = n` and `ψ = primitivePart ϖ φ`. -/
theorem eq_primitivePart_of_C_pow_mul {ϖ : R} (hϖ : Irreducible ϖ)
    {φ ψ : R[X]} {n : ℕ} (hψ : gaussAddVal ψ = 0) (heq : C (ϖ ^ n) * ψ = φ) :
    gaussAddVal φ = n ∧ ψ = primitivePart ϖ φ := by
  have hval : gaussAddVal φ = n := by
    rw [← heq, gaussAddVal_C_mul, hϖ.addVal_pow, hψ, add_zero]
  refine ⟨hval, mul_left_cancel₀ (mt C_eq_zero.mp (pow_ne_zero n hϖ.ne_zero)) ?_⟩
  rw [heq, show n = (gaussAddVal φ).toNat by rw [hval, ENat.toNat_natCast],
    C_pow_gaussAddVal_mul_primitivePart hϖ φ]

/-- `primitivePart ϖ φ` vanishes iff `φ` vanishes. -/
theorem primitivePart_eq_zero_iff {ϖ : R} (hϖ : Irreducible ϖ) {φ : R[X]} :
    primitivePart ϖ φ = 0 ↔ φ = 0 :=
  ⟨fun h ↦ by rw [← C_pow_gaussAddVal_mul_primitivePart hϖ φ, h, mul_zero],
    fun h ↦ h ▸ primitivePart_zero ϖ⟩

/-- The primitive part of a nonzero polynomial is nonzero. -/
theorem primitivePart_ne_zero {ϖ : R} (hϖ : Irreducible ϖ) {φ : R[X]} (hφ : φ ≠ 0) :
    primitivePart ϖ φ ≠ 0 :=
  mt (primitivePart_eq_zero_iff hϖ).mp hφ

/-- The primitive part of a nonzero polynomial has Gauss additive valuation `0`. -/
theorem gaussAddVal_primitivePart {ϖ : R} (hϖ : Irreducible ϖ) {φ : R[X]} (hφ : φ ≠ 0) :
    gaussAddVal (primitivePart ϖ φ) = 0 := by
  have h := congrArg gaussAddVal (C_pow_gaussAddVal_mul_primitivePart hϖ φ)
  rw [gaussAddVal_C_mul, hϖ.addVal_pow] at h
  have hfin := ENat.natCast_toNat (gaussAddVal_ne_top hφ)
  exact ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top (gaussAddVal φ).toNat)
    (by dsimp only; rw [add_zero]; exact h.trans hfin.symm)

/-- For `φ ≠ 0`, the reduction of `primitivePart ϖ φ` to `ResidueField R` is nonzero. -/
theorem map_residue_primitivePart_ne_zero {ϖ : R} (hϖ : Irreducible ϖ) {φ : R[X]} (hφ : φ ≠ 0) :
    (primitivePart ϖ φ).map (residue R) ≠ 0 :=
  (gaussAddVal_eq_zero_iff_map_residue_ne_zero _).mp (gaussAddVal_primitivePart hϖ hφ)

/-- A polynomial of Gauss additive valuation `0` equals its own primitive part. -/
theorem primitivePart_eq_self_of_gaussAddVal_eq_zero {ϖ : R} (hϖ : Irreducible ϖ)
    {φ : R[X]} (hφ : gaussAddVal φ = 0) : primitivePart ϖ φ = φ :=
  (eq_primitivePart_of_C_pow_mul hϖ hφ (n := 0) (by simp)).2.symm

/-- Taking the primitive part is idempotent. -/
theorem primitivePart_primitivePart {ϖ : R} (hϖ : Irreducible ϖ) (φ : R[X]) :
    primitivePart ϖ (primitivePart ϖ φ) = primitivePart ϖ φ := by
  by_cases hφ : φ = 0
  · simp [hφ]
  · exact primitivePart_eq_self_of_gaussAddVal_eq_zero hϖ (gaussAddVal_primitivePart hϖ hφ)

/-- Multiplying by a uniformizer power leaves `primitivePart` unchanged. -/
theorem primitivePart_C_pow_mul {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) (φ : R[X]) :
    primitivePart ϖ (C (ϖ ^ n) * φ) = primitivePart ϖ φ := by
  by_cases hφ : φ = 0
  · simp [hφ]
  · have heq : C (ϖ ^ (n + (gaussAddVal φ).toNat)) * primitivePart ϖ φ = C (ϖ ^ n) * φ := by
      rw [pow_add, map_mul, mul_assoc, C_pow_gaussAddVal_mul_primitivePart hϖ φ]
    exact (eq_primitivePart_of_C_pow_mul hϖ (gaussAddVal_primitivePart hϖ hφ) heq).2.symm

/-- `primitivePart` preserves `natDegree`. -/
theorem natDegree_primitivePart {ϖ : R} (hϖ : Irreducible ϖ) (φ : R[X]) :
    (primitivePart ϖ φ).natDegree = φ.natDegree := by
  by_cases hφ : φ = 0
  · simp [hφ]
  · rw [← C_pow_gaussAddVal_mul_primitivePart hϖ φ, natDegree_C_mul (pow_ne_zero _ hϖ.ne_zero),
      C_pow_gaussAddVal_mul_primitivePart hϖ φ]

/-- **Gauss's lemma over a discrete valuation ring**: `gaussAddVal` is additive on products. -/
theorem gaussAddVal_mul (φ ψ : R[X]) :
    gaussAddVal (φ * ψ) = gaussAddVal φ + gaussAddVal ψ := by
  by_cases hφ : φ = 0
  · simp [hφ]
  by_cases hψ : ψ = 0
  · simp [hψ]
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  have hprod : C (ϖ ^ ((gaussAddVal φ).toNat + (gaussAddVal ψ).toNat)) *
      (primitivePart ϖ φ * primitivePart ϖ ψ) = φ * ψ := by
    rw [pow_add, map_mul]
    calc
      C (ϖ ^ (gaussAddVal φ).toNat) * C (ϖ ^ (gaussAddVal ψ).toNat) *
          (primitivePart ϖ φ * primitivePart ϖ ψ) =
        (C (ϖ ^ (gaussAddVal φ).toNat) * primitivePart ϖ φ) *
          (C (ϖ ^ (gaussAddVal ψ).toNat) * primitivePart ϖ ψ) := by ring
      _ = φ * ψ := by
        rw [C_pow_gaussAddVal_mul_primitivePart hϖ φ, C_pow_gaussAddVal_mul_primitivePart hϖ ψ]
  have hprim : gaussAddVal (primitivePart ϖ φ * primitivePart ϖ ψ) = 0 := by
    rw [gaussAddVal_eq_zero_iff_map_residue_ne_zero, Polynomial.map_mul]
    exact mul_ne_zero (map_residue_primitivePart_ne_zero hϖ hφ)
      (map_residue_primitivePart_ne_zero hϖ hψ)
  rw [← hprod, gaussAddVal_C_mul, hϖ.addVal_pow, hprim, add_zero, Nat.cast_add,
    ENat.natCast_toNat (gaussAddVal_ne_top hφ), ENat.natCast_toNat (gaussAddVal_ne_top hψ)]

/-- Over a DVR `R`, `r : R` is a root of `primitivePart ϖ φ` iff it is a root of `φ`. -/
theorem isRoot_primitivePart_iff {ϖ : R} (hϖ : Irreducible ϖ) (φ : R[X]) (r : R) :
    (primitivePart ϖ φ).IsRoot r ↔ φ.IsRoot r := by
  rw [IsRoot, IsRoot, ← C_pow_gaussAddVal_mul_primitivePart hϖ φ, eval_mul, eval_C,
    C_pow_gaussAddVal_mul_primitivePart hϖ φ, mul_eq_zero]
  simp [pow_ne_zero _ hϖ.ne_zero]

/-- In any integral domain `R`-algebra `S` in which `algebraMap R S ϖ ≠ 0`, `primitivePart ϖ φ`
and `φ` have the same roots in `S`. -/
theorem aeval_primitivePart_eq_zero_iff {S : Type*} [CommRing S] [IsDomain S] [Algebra R S]
    {ϖ : R} (hϖ : Irreducible ϖ) (hϖS : algebraMap R S ϖ ≠ 0) (φ : R[X]) (x : S) :
    aeval x (primitivePart ϖ φ) = 0 ↔ aeval x φ = 0 := by
  have heval := congrArg (aeval x) (C_pow_gaussAddVal_mul_primitivePart hϖ φ)
  rw [map_mul, aeval_C, map_pow] at heval
  rw [← heval, mul_eq_zero]
  simp [pow_ne_zero _ hϖS]

end PrimitivePart

/-! ### 3. Panayi Shift-and-Scale Operator and Single-Step Invariants -/

section PanayiShiftBase

variable {R : Type*} [CommRing R]

/-- The Panayi shift-and-scale polynomial `φ(ϖ * X + a)`. -/
noncomputable def panayiShift (ϖ : R) (φ : R[X]) (a : R) : R[X] :=
  φ.comp (C ϖ * X + C a)

/-- Definitional expansion of `PaperLib.PanayiRootFinding.panayiShift`. -/
theorem panayiShift_def (ϖ : R) (φ : R[X]) (a : R) :
    panayiShift ϖ φ a = φ.comp (C ϖ * X + C a) := by rfl

@[simp] theorem panayiShift_zero (ϖ a : R) : panayiShift ϖ (0 : R[X]) a = 0 := by
  simp [panayiShift]

@[simp] theorem eval_panayiShift (ϖ : R) (φ : R[X]) (a y : R) :
    (panayiShift ϖ φ a).eval y = φ.eval (ϖ * y + a) := by simp [panayiShift, eval_comp]

/-- Evaluating `panayiShift ϖ φ a` in an `R`-algebra `S`. -/
theorem aeval_panayiShift {S : Type*} [CommRing S] [Algebra R S]
    (ϖ : R) (φ : R[X]) (a : R) (x : S) :
    aeval x (panayiShift ϖ φ a) = aeval (algebraMap R S ϖ * x + algebraMap R S a) φ := by
  simp [panayiShift, aeval_comp]

private theorem coeff_comp_C_mul_X (g : R[X]) (ϖ : R) (k : ℕ) :
    (g.comp (C ϖ * X)).coeff k = ϖ ^ k * g.coeff k := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial n c =>
    have hcomp : (monomial n c).comp (C ϖ * X) = monomial n (ϖ ^ n * c) := by
      rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow,
        ← mul_assoc, ← map_mul, mul_comm c (ϖ ^ n), C_mul_X_pow_eq_monomial]
    rw [hcomp, coeff_monomial_apply, coeff_monomial_apply]
    split_ifs with h
    · subst h; rfl
    · simp

/-- The `ϖ`-adic approximation `∑ j, a_j * ϖ ^ j` assembled recursively from a digit list. -/
def panayiApprox (ϖ : R) : List R → R
  | [] => 0
  | a :: ds => a + ϖ * panayiApprox ϖ ds

@[simp] theorem panayiApprox_nil (ϖ : R) : panayiApprox ϖ [] = 0 := by rfl

@[simp] theorem panayiApprox_cons (ϖ a : R) (ds : List R) :
    panayiApprox ϖ (a :: ds) = a + ϖ * panayiApprox ϖ ds := by rfl

/-- Appending a single digit `b` adds `ϖ ^ ds.length * b` to `panayiApprox`. -/
theorem panayiApprox_append_singleton (ϖ : R) (ds : List R) (b : R) :
    panayiApprox ϖ (ds ++ [b]) = panayiApprox ϖ ds + ϖ ^ ds.length * b := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    simp only [List.cons_append, panayiApprox_cons, ih, List.length_cons, pow_succ']; ring

end PanayiShiftBase

section PanayiStep

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- One normalized Panayi step: the `ϖ`-primitive part of `φ(ϖ * X + a)`. -/
noncomputable def panayiStep (ϖ : R) (φ : R[X]) (a : R) : R[X] :=
  primitivePart ϖ (panayiShift ϖ φ a)

/-- Definitional expansion of `PaperLib.PanayiRootFinding.panayiStep`. -/
theorem panayiStep_def (ϖ : R) (φ : R[X]) (a : R) :
    panayiStep ϖ φ a = primitivePart ϖ (panayiShift ϖ φ a) := by rfl

@[simp] theorem panayiStep_zero (ϖ a : R) : panayiStep ϖ (0 : R[X]) a = 0 := by simp [panayiStep]

private theorem natDegree_C_mul_X_add_C {ϖ : R} (hϖ : ϖ ≠ 0) (a : R) :
    (C ϖ * X + C a).natDegree = 1 := by
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · rw [natDegree_C_mul hϖ, natDegree_X]
  · rw [natDegree_C_mul hϖ, natDegree_X, natDegree_C]; exact Nat.zero_lt_one

/-- For nonzero `ϖ`, `panayiShift ϖ φ a` preserves `natDegree`. -/
theorem natDegree_panayiShift {ϖ : R} (hϖ : ϖ ≠ 0) (φ : R[X]) (a : R) :
    (panayiShift ϖ φ a).natDegree = φ.natDegree := by
  rw [panayiShift_def, natDegree_comp, natDegree_C_mul_X_add_C hϖ a, mul_one]

/-- For nonzero `ϖ`, `panayiShift ϖ φ a` is nonzero whenever `φ` is nonzero. -/
theorem panayiShift_ne_zero {ϖ : R} (hϖ : ϖ ≠ 0) {φ : R[X]} (hφ : φ ≠ 0) (a : R) :
    panayiShift ϖ φ a ≠ 0 := by
  by_cases hdeg : φ.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hdeg] at hφ ⊢; simpa [panayiShift_def] using hφ
  · intro h0; exact hdeg ((natDegree_panayiShift hϖ φ a).symm.trans (by rw [h0, natDegree_zero]))

/-- For an irreducible uniformizer `ϖ`, `panayiStep ϖ φ a` is nonzero whenever `φ ≠ 0`. -/
theorem panayiStep_ne_zero {ϖ : R} (hϖ : Irreducible ϖ) {φ : R[X]} (hφ : φ ≠ 0) (a : R) :
    panayiStep ϖ φ a ≠ 0 :=
  primitivePart_ne_zero hϖ (panayiShift_ne_zero hϖ.ne_zero hφ a)

/-- For an irreducible uniformizer `ϖ` and `φ ≠ 0`, `panayiStep ϖ φ a` has Gauss valuation `0`. -/
theorem gaussAddVal_panayiStep {ϖ : R} (hϖ : Irreducible ϖ) {φ : R[X]} (hφ : φ ≠ 0) (a : R) :
    gaussAddVal (panayiStep ϖ φ a) = 0 :=
  gaussAddVal_primitivePart hϖ (panayiShift_ne_zero hϖ.ne_zero hφ a)

/-- `panayiStep ϖ φ a` preserves `natDegree`. -/
theorem natDegree_panayiStep {ϖ : R} (hϖ : Irreducible ϖ) (φ : R[X]) (a : R) :
    (panayiStep ϖ φ a).natDegree = φ.natDegree := by
  rw [panayiStep_def, natDegree_primitivePart hϖ, natDegree_panayiShift hϖ.ne_zero]

private theorem panayiShift_eq_C_pow_mul_primitivePart {ϖ : R} (hϖ : Irreducible ϖ)
    (φ : R[X]) (a : R) :
    panayiShift ϖ φ a = C (ϖ ^ (gaussAddVal φ).toNat) * panayiShift ϖ (primitivePart ϖ φ) a := by
  rw [panayiShift_def, panayiShift_def, ← C_pow_gaussAddVal_mul_primitivePart hϖ φ, mul_comp,
    C_comp, C_pow_gaussAddVal_mul_primitivePart hϖ φ]

/-- Replacing `φ` by its primitive part does not change `panayiStep ϖ φ a`. -/
theorem panayiStep_primitivePart {ϖ : R} (hϖ : Irreducible ϖ) (φ : R[X]) (a : R) :
    panayiStep ϖ (primitivePart ϖ φ) a = panayiStep ϖ φ a := by
  rw [panayiStep_def, panayiStep_def, panayiShift_eq_C_pow_mul_primitivePart hϖ φ a,
    primitivePart_C_pow_mul hϖ]

/-- Root correspondence for a single Panayi step over `R`. -/
theorem isRoot_panayiStep_iff {ϖ : R} (hϖ : Irreducible ϖ) (φ : R[X]) (a y : R) :
    (panayiStep ϖ φ a).IsRoot y ↔ φ.IsRoot (ϖ * y + a) := by
  rw [panayiStep_def, isRoot_primitivePart_iff hϖ, IsRoot, eval_panayiShift, IsRoot]

/-- Root correspondence for a single Panayi step in any integral domain `R`-algebra `S` with
`algebraMap R S ϖ ≠ 0`. -/
theorem aeval_panayiStep_eq_zero_iff {S : Type*} [CommRing S] [IsDomain S] [Algebra R S]
    {ϖ : R} (hϖ : Irreducible ϖ) (hϖS : algebraMap R S ϖ ≠ 0) (φ : R[X]) (a : R) (x : S) :
    aeval x (panayiStep ϖ φ a) = 0 ↔ aeval (algebraMap R S ϖ * x + algebraMap R S a) φ = 0 := by
  rw [panayiStep_def, aeval_primitivePart_eq_zero_iff hϖ hϖS, aeval_panayiShift]

/-- Residue-disk root correspondence for a single Panayi step: roots of `φ` with residue
`residue R a` correspond via `y ↦ ϖ * y + a` to roots `y : R` of `panayiStep ϖ φ a`. -/
theorem isRoot_and_residue_eq_iff_exists_isRoot_panayiStep {ϖ : R} (hϖ : Irreducible ϖ)
    (φ : R[X]) (a r : R) :
    φ.IsRoot r ∧ residue R r = residue R a ↔
      ∃ y : R, r = ϖ * y + a ∧ (panayiStep ϖ φ a).IsRoot y := by
  constructor
  · rintro ⟨hr, hres⟩
    obtain ⟨y, hy⟩ := (hϖ.residue_eq_zero_iff_dvd (r - a)).mp (by rw [map_sub, hres, sub_self])
    have hr_eq : r = ϖ * y + a := by linear_combination hy
    exact ⟨y, hr_eq, (isRoot_panayiStep_iff hϖ φ a y).mpr (hr_eq ▸ hr)⟩
  · rintro ⟨y, rfl, hy⟩
    refine ⟨(isRoot_panayiStep_iff hϖ φ a y).mp hy, ?_⟩
    rw [map_add, map_mul, (hϖ.residue_eq_zero_iff_dvd ϖ).mpr dvd_rfl, zero_mul, zero_add]

end PanayiStep

/-! ### 4. Iterated Panayi Sequences and Cumulative Valuation Identity -/

section PanayiIter

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The iterated Panayi polynomial along a finite digit list `ds`, starting from
`primitivePart ϖ φ`. -/
noncomputable def panayiIter (ϖ : R) (φ : R[X]) : List R → R[X]
  | [] => primitivePart ϖ φ
  | a :: ds => panayiIter ϖ (panayiStep ϖ φ a) ds

@[simp] theorem panayiIter_nil (ϖ : R) (φ : R[X]) : panayiIter ϖ φ [] = primitivePart ϖ φ := by rfl

@[simp] theorem panayiIter_cons (ϖ : R) (φ : R[X]) (a : R) (ds : List R) :
    panayiIter ϖ φ (a :: ds) = panayiIter ϖ (panayiStep ϖ φ a) ds := by rfl

/-- Starting `panayiIter` from `primitivePart ϖ φ` yields the same iterate as starting from `φ`. -/
theorem panayiIter_primitivePart {ϖ : R} (hϖ : Irreducible ϖ) (φ : R[X]) (ds : List R) :
    panayiIter ϖ (primitivePart ϖ φ) ds = panayiIter ϖ φ ds := by
  cases ds with
  | nil => exact primitivePart_primitivePart hϖ φ
  | cons a ds => rw [panayiIter_cons, panayiIter_cons, panayiStep_primitivePart hϖ]

/-- Append composition law for `panayiIter`. -/
theorem panayiIter_append {ϖ : R} (hϖ : Irreducible ϖ) (φ : R[X]) (ds es : List R) :
    panayiIter ϖ φ (ds ++ es) = panayiIter ϖ (panayiIter ϖ φ ds) es := by
  induction ds generalizing φ with
  | nil => simp [panayiIter_primitivePart hϖ]
  | cons a ds ih => simp [ih]

/-- Appending a single digit `b` applies `panayiStep ϖ · b` to the current iterate. -/
theorem panayiIter_append_singleton {ϖ : R} (hϖ : Irreducible ϖ) (φ : R[X]) (ds : List R) (b : R) :
    panayiIter ϖ φ (ds ++ [b]) = panayiStep ϖ (panayiIter ϖ φ ds) b := by
  rw [panayiIter_append hϖ, panayiIter_cons, panayiIter_nil, panayiStep_def,
    primitivePart_primitivePart hϖ]

/-- Every Panayi iterate of a nonzero polynomial is nonzero. -/
theorem panayiIter_ne_zero {ϖ : R} (hϖ : Irreducible ϖ) {φ : R[X]} (hφ : φ ≠ 0) (ds : List R) :
    panayiIter ϖ φ ds ≠ 0 := by
  induction ds generalizing φ with
  | nil => exact primitivePart_ne_zero hϖ hφ
  | cons a ds ih => exact ih (panayiStep_ne_zero hϖ hφ a)

/-- Every Panayi iterate of a nonzero polynomial has Gauss additive valuation `0`. -/
theorem gaussAddVal_panayiIter_eq_zero {ϖ : R} (hϖ : Irreducible ϖ)
    {φ : R[X]} (hφ : φ ≠ 0) (ds : List R) : gaussAddVal (panayiIter ϖ φ ds) = 0 := by
  induction ds generalizing φ with
  | nil => exact gaussAddVal_primitivePart hϖ hφ
  | cons a ds ih => exact ih (panayiStep_ne_zero hϖ hφ a)

/-- The cumulative uniformizer exponent factored out along a digit list `ds`. -/
noncomputable def panayiCumVal (ϖ : R) (φ : R[X]) : List R → ℕ
  | [] => (gaussAddVal φ).toNat
  | a :: ds => (gaussAddVal (panayiShift ϖ φ a)).toNat + panayiCumVal ϖ (panayiStep ϖ φ a) ds

@[simp] theorem panayiCumVal_nil (ϖ : R) (φ : R[X]) :
    panayiCumVal ϖ φ [] = (gaussAddVal φ).toNat := by rfl

@[simp] theorem panayiCumVal_cons (ϖ : R) (φ : R[X]) (a : R) (ds : List R) :
    panayiCumVal ϖ φ (a :: ds) =
      (gaussAddVal (panayiShift ϖ φ a)).toNat + panayiCumVal ϖ (panayiStep ϖ φ a) ds := by rfl

/-- Appending a digit `b` adds `(gaussAddVal (panayiShift ϖ (panayiIter ϖ φ ds) b)).toNat` to
`panayiCumVal` (for `φ ≠ 0`). -/
theorem panayiCumVal_append_singleton {ϖ : R} (hϖ : Irreducible ϖ)
    {φ : R[X]} (hφ : φ ≠ 0) (ds : List R) (b : R) :
    panayiCumVal ϖ φ (ds ++ [b]) =
      panayiCumVal ϖ φ ds + (gaussAddVal (panayiShift ϖ (panayiIter ϖ φ ds) b)).toNat := by
  induction ds generalizing φ with
  | nil =>
    simp only [List.nil_append, panayiCumVal_cons, panayiCumVal_nil, panayiIter_nil]
    rw [gaussAddVal_panayiStep hϖ hφ b, ENat.toNat_zero, add_zero]
    have hval := congrArg gaussAddVal (panayiShift_eq_C_pow_mul_primitivePart hϖ φ b)
    rw [gaussAddVal_C_mul, hϖ.addVal_pow] at hval
    have hne := panayiShift_ne_zero hϖ.ne_zero (primitivePart_ne_zero hϖ hφ) b
    rw [hval, ENat.toNat_add (ENat.natCast_ne_top _) (gaussAddVal_ne_top hne), ENat.toNat_natCast]
  | cons a ds ih =>
    simp only [List.cons_append, panayiCumVal_cons, panayiIter_cons]
    rw [ih (panayiStep_ne_zero hϖ hφ a), add_assoc]

/-- **Cumulative valuation identity**: `C (ϖ ^ panayiCumVal ϖ φ ds) * panayiIter ϖ φ ds` equals
`φ.comp (C (ϖ ^ ds.length) * X + C (panayiApprox ϖ ds))`. -/
theorem C_pow_panayiCumVal_mul_panayiIter {ϖ : R} (hϖ : Irreducible ϖ)
    (φ : R[X]) (ds : List R) :
    C (ϖ ^ panayiCumVal ϖ φ ds) * panayiIter ϖ φ ds =
      φ.comp (C (ϖ ^ ds.length) * X + C (panayiApprox ϖ ds)) := by
  induction ds generalizing φ with
  | nil =>
    simp only [panayiCumVal_nil, panayiIter_nil, List.length_nil, pow_zero, map_one, one_mul,
      panayiApprox_nil, map_zero, add_zero, comp_X]
    exact C_pow_gaussAddVal_mul_primitivePart hϖ φ
  | cons a ds ih =>
    set q : R[X] := C (ϖ ^ ds.length) * X + C (panayiApprox ϖ ds)
    simp only [panayiCumVal_cons, panayiIter_cons, pow_add, map_mul, mul_assoc]
    rw [ih (panayiStep ϖ φ a)]
    have hmul : C (ϖ ^ (gaussAddVal (panayiShift ϖ φ a)).toNat) * (panayiStep ϖ φ a).comp q =
        (panayiShift ϖ φ a).comp q := by
      conv_rhs => rw [← C_pow_gaussAddVal_mul_primitivePart hϖ (panayiShift ϖ φ a)]
      rw [mul_comp, C_comp, ← panayiStep_def]
    rw [hmul, panayiShift_def, comp_assoc]
    congr 1
    simp only [q, add_comp, mul_comp, C_comp, X_comp, List.length_cons, panayiApprox_cons,
      pow_succ', map_add, map_mul]
    ring

/-- Existential form of the cumulative valuation identity for `panayiIter`. -/
theorem exists_C_pow_mul_panayiIter_eq {ϖ : R} (hϖ : Irreducible ϖ) (φ : R[X]) (ds : List R) :
    ∃ m : ℕ, C (ϖ ^ m) * panayiIter ϖ φ ds =
      φ.comp (C (ϖ ^ ds.length) * X + C (panayiApprox ϖ ds)) :=
  ⟨panayiCumVal ϖ φ ds, C_pow_panayiCumVal_mul_panayiIter hϖ φ ds⟩

/-- **Master root invariant for `panayiIter`**: `y : R` is a root of `panayiIter ϖ φ ds` iff
`panayiApprox ϖ ds + ϖ ^ ds.length * y` is a root of `φ`. -/
theorem isRoot_panayiIter_iff {ϖ : R} (hϖ : Irreducible ϖ) (φ : R[X]) (ds : List R) (y : R) :
    (panayiIter ϖ φ ds).IsRoot y ↔ φ.IsRoot (panayiApprox ϖ ds + ϖ ^ ds.length * y) := by
  have heval := congrArg (eval y) (C_pow_panayiCumVal_mul_panayiIter hϖ φ ds)
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X] at heval
  rw [add_comm (ϖ ^ ds.length * y) (panayiApprox ϖ ds)] at heval
  rw [IsRoot, IsRoot, ← heval, mul_eq_zero]
  simp [pow_ne_zero _ hϖ.ne_zero]

/-- Disk root correspondence for `panayiIter`: roots `r : R` of `φ` congruent to `panayiApprox ϖ ds`
modulo `(ϖ ^ ds.length)` correspond to roots `y : R` of `panayiIter ϖ φ ds`. -/
theorem isRoot_and_sub_panayiApprox_mem_span_iff {ϖ : R} (hϖ : Irreducible ϖ)
    (φ : R[X]) (ds : List R) (r : R) :
    φ.IsRoot r ∧ r - panayiApprox ϖ ds ∈ Ideal.span {ϖ ^ ds.length} ↔
      ∃ y : R, r = panayiApprox ϖ ds + ϖ ^ ds.length * y ∧ (panayiIter ϖ φ ds).IsRoot y := by
  constructor
  · rintro ⟨hr, hmem⟩
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
    have hr_eq : r = panayiApprox ϖ ds + ϖ ^ ds.length * y := by linear_combination hy
    exact ⟨y, hr_eq, (isRoot_panayiIter_iff hϖ φ ds y).mpr (hr_eq ▸ hr)⟩
  · rintro ⟨y, rfl, hy⟩
    exact ⟨(isRoot_panayiIter_iff hϖ φ ds y).mp hy, Ideal.mem_span_singleton.mpr ⟨y, by ring⟩⟩

end PanayiIter

/-! ### 5. Soundness of the Three Panayi Stopping Criteria -/

section StoppingCriteria

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private theorem eq_C_mul_X_add_C_of_natDegree_eq_one {K : Type*} [Semiring K]
    {g : K[X]} (hdeg : g.natDegree = 1) : g = C (g.coeff 1) * X + C (g.coeff 0) := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + 2)]

/-- **Panayi Stopping Criterion (Case 1, single step)**: over a Henselian DVR `R`, if the residual
polynomial of `primitivePart ϖ φ` has degree `1`, then `φ` admits a unique root in `R`. -/
theorem existsUnique_isRoot_of_natDegree_map_residue_eq_one [HenselianLocalRing R]
    {ϖ : R} (hϖ : Irreducible ϖ) {φ : R[X]}
    (hdeg : ((primitivePart ϖ φ).map (residue R)).natDegree = 1) : ∃! r : R, φ.IsRoot r := by
  set ψ : R[X] := primitivePart ϖ φ
  set g : (ResidueField R)[X] := ψ.map (residue R)
  have hg_ne : g ≠ 0 := fun h0 ↦ Nat.zero_ne_one (by rwa [h0, natDegree_zero] at hdeg)
  have hg_eq := eq_C_mul_X_add_C_of_natDegree_eq_one hdeg
  have hc1 : g.coeff 1 ≠ 0 := by
    have hlead := leadingCoeff_ne_zero.mpr hg_ne; rwa [leadingCoeff, hdeg] at hlead
  set β : ResidueField R := -(g.coeff 0) / g.coeff 1
  have hβ_root : g.IsRoot β := by
    rw [IsRoot, hg_eq]; simp only [eval_add, eval_mul, eval_C, eval_X, β]; field_simp [hc1]; ring
  have hβ_uniq : ∀ γ : ResidueField R, g.IsRoot γ → γ = β := fun γ hγ ↦ by
    rw [IsRoot, hg_eq] at hγ; simp only [eval_add, eval_mul, eval_C, eval_X] at hγ
    rw [eq_div_iff hc1, mul_comm]; exact eq_neg_of_add_eq_zero_left hγ
  obtain ⟨a₀, ha₀⟩ := residue_surjective (R := R) β
  have hmem : ψ.eval a₀ ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, ← eval_map_apply, ha₀]; exact hβ_root.eq_zero
  have hunit : IsUnit (ψ.derivative.eval a₀) := by
    rw [← residue_ne_zero_iff_isUnit, ← eval_map_apply, ← derivative_map, ha₀]
    change g.derivative.eval β ≠ 0
    rw [hg_eq]; simpa [derivative_add, derivative_C_mul, derivative_X, derivative_C] using hc1
  obtain ⟨r, ⟨hr_root, _⟩, huniq⟩ :=
    TauCeti.HenselianLocalRing.existsUnique_isRoot_residue_eq ψ hmem hunit
  refine ⟨r, (isRoot_primitivePart_iff hϖ φ r).mp hr_root, fun r' hr' ↦ ?_⟩
  have hψr' : ψ.IsRoot r' := (isRoot_primitivePart_iff hϖ φ r').mpr hr'
  exact huniq r' ⟨hψr', (hβ_uniq _ (by rw [IsRoot, eval_map_apply, hψr'.eq_zero, map_zero])).trans
    ha₀.symm⟩

/-- **Panayi Stopping Criterion (Case 1, iterated parameter form)**: over a Henselian DVR `R`,
residual degree `1` at `panayiIter ϖ φ ds` yields a unique `y : R` with
`φ.IsRoot (panayiApprox ϖ ds + ϖ ^ ds.length * y)`. -/
theorem existsUnique_isRoot_panayiIter_of_natDegree_eq_one [HenselianLocalRing R]
    {ϖ : R} (hϖ : Irreducible ϖ) {φ : R[X]} {ds : List R}
    (hdeg : ((panayiIter ϖ φ ds).map (residue R)).natDegree = 1) :
    ∃! y : R, φ.IsRoot (panayiApprox ϖ ds + ϖ ^ ds.length * y) := by
  have hmap_ne : (panayiIter ϖ φ ds).map (residue R) ≠ 0 :=
    fun h0 ↦ Nat.zero_ne_one (by rwa [h0, natDegree_zero] at hdeg)
  have hprim := primitivePart_eq_self_of_gaussAddVal_eq_zero hϖ
    ((gaussAddVal_eq_zero_iff_map_residue_ne_zero _).mpr hmap_ne)
  obtain ⟨y, hy, huniq⟩ := existsUnique_isRoot_of_natDegree_map_residue_eq_one hϖ
    (φ := panayiIter ϖ φ ds) (by rwa [hprim])
  exact ⟨y, (isRoot_panayiIter_iff hϖ φ ds y).mp hy,
    fun y' hy' ↦ huniq y' ((isRoot_panayiIter_iff hϖ φ ds y').mpr hy')⟩

/-- **Panayi Stopping Criterion (Case 1, iterated disk form)**: over a Henselian DVR `R`, residual
degree `1` at `panayiIter ϖ φ ds` yields a unique root `r : R` of `φ` with
`r - panayiApprox ϖ ds ∈ Ideal.span {ϖ ^ ds.length}`. -/
theorem existsUnique_isRoot_in_disk_of_panayiIter_natDegree_eq_one [HenselianLocalRing R]
    {ϖ : R} (hϖ : Irreducible ϖ) {φ : R[X]} {ds : List R}
    (hdeg : ((panayiIter ϖ φ ds).map (residue R)).natDegree = 1) :
    ∃! r : R, φ.IsRoot r ∧ r - panayiApprox ϖ ds ∈ Ideal.span {ϖ ^ ds.length} := by
  obtain ⟨y, hy, huniq⟩ := existsUnique_isRoot_panayiIter_of_natDegree_eq_one hϖ hdeg
  refine ⟨panayiApprox ϖ ds + ϖ ^ ds.length * y,
    ⟨hy, Ideal.mem_span_singleton.mpr ⟨y, by ring⟩⟩, fun r' ⟨hr', hmem'⟩ ↦ ?_⟩
  obtain ⟨y', rfl, hy'⟩ := (isRoot_and_sub_panayiApprox_mem_span_iff hϖ φ ds r').mp ⟨hr', hmem'⟩
  rw [huniq y' ((isRoot_panayiIter_iff hϖ φ ds y').mp hy')]

/-- **Panayi Stopping Criterion (Case 2, single step)**: if `φ ≠ 0` and the residual polynomial of
`primitivePart ϖ φ` has degree `0`, then `φ` has no root in `R`. -/
theorem not_isRoot_of_natDegree_map_residue_eq_zero {ϖ : R} (hϖ : Irreducible ϖ)
    {φ : R[X]} (hφ : φ ≠ 0) (hdeg : ((primitivePart ϖ φ).map (residue R)).natDegree = 0) (r : R) :
    ¬ φ.IsRoot r := by
  intro hr
  set g : (ResidueField R)[X] := (primitivePart ϖ φ).map (residue R)
  have hg_eq : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
  have hc0 : g.coeff 0 ≠ 0 := fun h0 ↦
    map_residue_primitivePart_ne_zero hϖ hφ (by rwa [h0, map_zero] at hg_eq)
  have heval : g.eval (residue R r) = 0 := by
    rw [eval_map_apply, ((isRoot_primitivePart_iff hϖ φ r).mpr hr).eq_zero, map_zero]
  rw [hg_eq, eval_C] at heval; exact hc0 heval

/-- **Panayi Stopping Criterion (Case 2, iterated disk form)**: if `φ ≠ 0` and the residual
polynomial of `panayiIter ϖ φ ds` has degree `0`, then `φ` has no root in the disk
`panayiApprox ϖ ds + Ideal.span {ϖ ^ ds.length}`. -/
theorem not_isRoot_in_disk_of_panayiIter_natDegree_eq_zero {ϖ : R} (hϖ : Irreducible ϖ)
    {φ : R[X]} (hφ : φ ≠ 0) {ds : List R}
    (hdeg : ((panayiIter ϖ φ ds).map (residue R)).natDegree = 0)
    {r : R} (hmem : r - panayiApprox ϖ ds ∈ Ideal.span {ϖ ^ ds.length}) : ¬ φ.IsRoot r := by
  intro hr
  obtain ⟨y, -, hy⟩ := (isRoot_and_sub_panayiApprox_mem_span_iff hϖ φ ds r).mp ⟨hr, hmem⟩
  have hprim := primitivePart_eq_self_of_gaussAddVal_eq_zero hϖ
    (gaussAddVal_panayiIter_eq_zero hϖ hφ ds)
  exact not_isRoot_of_natDegree_map_residue_eq_zero hϖ (panayiIter_ne_zero hϖ hφ ds)
    (by rwa [hprim]) y hy

/-- **Panayi Stopping Criterion (Case 3, single step)**: if the residual polynomial of
`primitivePart ϖ φ` has no root in `ResidueField R`, then `φ` has no root in `R`. -/
theorem not_isRoot_of_forall_not_isRoot_map_residue {ϖ : R} (hϖ : Irreducible ϖ) {φ : R[X]}
    (hno : ∀ β : ResidueField R, ¬ ((primitivePart ϖ φ).map (residue R)).IsRoot β) (r : R) :
    ¬ φ.IsRoot r := fun hr ↦
  hno (residue R r)
    (by rw [IsRoot, eval_map_apply, ((isRoot_primitivePart_iff hϖ φ r).mpr hr).eq_zero, map_zero])

/-- **Panayi Stopping Criterion (Case 3, iterated disk form)**: if the residual polynomial of
`panayiIter ϖ φ ds` has no root in `ResidueField R`, then `φ` has no root in the disk
`panayiApprox ϖ ds + Ideal.span {ϖ ^ ds.length}`. -/
theorem not_isRoot_in_disk_of_forall_not_isRoot_panayiIter {ϖ : R} (hϖ : Irreducible ϖ)
    {φ : R[X]} {ds : List R}
    (hno : ∀ β : ResidueField R, ¬ ((panayiIter ϖ φ ds).map (residue R)).IsRoot β)
    {r : R} (hmem : r - panayiApprox ϖ ds ∈ Ideal.span {ϖ ^ ds.length}) : ¬ φ.IsRoot r := by
  intro hr
  obtain ⟨y, -, hy⟩ := (isRoot_and_sub_panayiApprox_mem_span_iff hϖ φ ds r).mp ⟨hr, hmem⟩
  exact hno (residue R y) (by rw [IsRoot, eval_map_apply, hy.eq_zero, map_zero])

end StoppingCriteria

/-! ### 6. Step Dichotomy, Bézout Bound, and Finite Termination for Separable Polynomials -/

section Termination

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- A digit list `ds : List R` is a valid Panayi branch for `(ϖ, φ)` if each digit lifts a root
of the current residual polynomial. -/
def IsPanayiBranch (ϖ : R) (φ : R[X]) : List R → Prop
  | [] => True
  | a :: ds =>
      ((primitivePart ϖ φ).map (residue R)).IsRoot (residue R a) ∧
        IsPanayiBranch ϖ (panayiStep ϖ φ a) ds

@[simp] theorem isPanayiBranch_nil (ϖ : R) (φ : R[X]) : IsPanayiBranch ϖ φ [] := trivial

@[simp] theorem isPanayiBranch_cons (ϖ : R) (φ : R[X]) (a : R) (ds : List R) :
    IsPanayiBranch ϖ φ (a :: ds) ↔
      ((primitivePart ϖ φ).map (residue R)).IsRoot (residue R a) ∧
        IsPanayiBranch ϖ (panayiStep ϖ φ a) ds := by rfl

/-- Appending `b` extends a valid Panayi branch iff `residue R b` is a root of the current
residual polynomial `(panayiIter ϖ φ ds).map (residue R)`. -/
theorem isPanayiBranch_append_singleton (ϖ : R) (φ : R[X]) (ds : List R) (b : R) :
    IsPanayiBranch ϖ φ (ds ++ [b]) ↔
      IsPanayiBranch ϖ φ ds ∧ ((panayiIter ϖ φ ds).map (residue R)).IsRoot (residue R b) := by
  induction ds generalizing φ with
  | nil => simp
  | cons a ds ih => simp only [List.cons_append, isPanayiBranch_cons, panayiIter_cons, ih]; tauto

/-- Every prefix of a valid Panayi branch is a valid Panayi branch. -/
theorem isPanayiBranch_take {ϖ : R} {φ : R[X]} {ds : List R}
    (hbr : IsPanayiBranch ϖ φ ds) (k : ℕ) : IsPanayiBranch ϖ φ (ds.take k) := by
  induction ds generalizing φ k with
  | nil => simp
  | cons a ds ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, isPanayiBranch_cons] at hbr ⊢
      exact ⟨hbr.1, ih hbr.2 k⟩

/-- If `residue R a` is a root of `φ.map (residue R)`, then `panayiShift ϖ φ a` has Gauss additive
valuation at least `1`. -/
theorem one_le_gaussAddVal_panayiShift_of_isRoot_map_residue {ϖ : R} (hϖ : Irreducible ϖ)
    {φ : R[X]} {a : R} (ha : (φ.map (residue R)).IsRoot (residue R a)) :
    (1 : ℕ∞) ≤ gaussAddVal (panayiShift ϖ φ a) := by
  have hmap : (panayiShift ϖ φ a).map (residue R) = 0 := by
    rw [panayiShift_def, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul, map_C, map_C,
      map_X, (hϖ.residue_eq_zero_iff_dvd ϖ).mpr dvd_rfl, map_zero, zero_mul, zero_add, comp_C,
      ha.eq_zero, map_zero]
  exact Order.one_le_iff_pos.mpr <| pos_iff_ne_zero.mpr fun h0 ↦
    (gaussAddVal_eq_zero_iff_map_residue_ne_zero _).mp h0 hmap

/-- **Sharp Panayi step dichotomy**: if `gaussAddVal φ = 0` and `residue R a` is a root of
`φ.map (residue R)`, then either `((panayiStep ϖ φ a).map (residue R)).natDegree ≤ 1` or
`2 ≤ gaussAddVal (panayiShift ϖ φ a)`. -/
theorem natDegree_map_residue_panayiStep_le_one_or_two_le_gaussAddVal {ϖ : R} (hϖ : Irreducible ϖ)
    {φ : R[X]} (hφ : gaussAddVal φ = 0) {a : R}
    (ha : (φ.map (residue R)).IsRoot (residue R a)) :
    ((panayiStep ϖ φ a).map (residue R)).natDegree ≤ 1 ∨
      (2 : ℕ∞) ≤ gaussAddVal (panayiShift ϖ φ a) := by
  by_cases h2 : (2 : ℕ∞) ≤ gaussAddVal (panayiShift ϖ φ a)
  · exact Or.inr h2
  left
  have h1 := one_le_gaussAddVal_panayiShift_of_isRoot_map_residue hϖ ha
  have hφ_ne : φ ≠ 0 := fun h0 ↦ ENat.top_ne_zero (by rwa [h0, gaussAddVal_zero] at hφ)
  have hv_fin := ENat.natCast_toNat (gaussAddVal_ne_top (panayiShift_ne_zero hϖ.ne_zero hφ_ne a))
  have htoNat_eq : (gaussAddVal (panayiShift ϖ φ a)).toNat = 1 := by
    have hv_lt : gaussAddVal (panayiShift ϖ φ a) < (2 : ℕ∞) := lt_of_not_ge h2
    rw [← hv_fin] at h1 hv_lt
    have h1' : 1 ≤ (gaussAddVal (panayiShift ϖ φ a)).toNat := by exact_mod_cast h1
    have h2' : (gaussAddVal (panayiShift ϖ φ a)).toNat < 2 := by exact_mod_cast hv_lt
    omega
  have hmul : C ϖ * panayiStep ϖ φ a = panayiShift ϖ φ a := by
    simpa [htoNat_eq, panayiStep_def] using
      C_pow_gaussAddVal_mul_primitivePart hϖ (panayiShift ϖ φ a)
  set g : R[X] := φ.comp (X + C a)
  have hshift_eq : panayiShift ϖ φ a = g.comp (C ϖ * X) := by
    rw [panayiShift_def, show g = φ.comp (X + C a) from rfl, comp_assoc]
    simp [add_comp, X_comp, C_comp]
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff (m + 2)) hmul
  rw [coeff_C_mul, hshift_eq, coeff_comp_C_mul_X, pow_succ', mul_assoc] at hcoeff
  rw [coeff_map, mul_left_cancel₀ hϖ.ne_zero hcoeff, map_mul, map_pow,
    (hϖ.residue_eq_zero_iff_dvd ϖ).mpr dvd_rfl, zero_pow (Nat.succ_ne_zero m), zero_mul]

/-- **Bézout valuation excess bound (general form)**: if `U * φ + V * φ.derivative = C β` with
`β ≠ 0` and `C (ϖ ^ m) * ψ = φ.comp (C (ϖ ^ k) * X + C δ)`, then `m ≤ k + (addVal R β).toNat`. -/
theorem le_length_add_addVal_of_C_pow_mul_eq_comp {ϖ : R} (hϖ : Irreducible ϖ)
    {φ U V ψ : R[X]} {β δ : R} (hβ : β ≠ 0) (hbez : U * φ + V * φ.derivative = C β)
    {k m : ℕ} (hcomp : C (ϖ ^ m) * ψ = φ.comp (C (ϖ ^ k) * X + C δ)) :
    m ≤ k + (addVal R β).toNat := by
  set q : R[X] := C (ϖ ^ k) * X + C δ
  have hq_deriv : q.derivative = C (ϖ ^ k) := by
    dsimp only [q]
    rw [derivative_add, derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero]
  have hderiv : C (ϖ ^ m) * ψ.derivative = C (ϖ ^ k) * φ.derivative.comp q := by
    have hd := congrArg derivative hcomp
    rwa [derivative_C_mul, derivative_comp, hq_deriv] at hd
  have hbez_comp := congrArg (fun p : R[X] ↦ p.comp q) hbez
  simp only [add_comp, mul_comp, C_comp] at hbez_comp
  have hfactor :
      C (ϖ ^ m) * (C (ϖ ^ k) * U.comp q * ψ + V.comp q * ψ.derivative) = C (ϖ ^ k * β) := by
    calc
      C (ϖ ^ m) * (C (ϖ ^ k) * U.comp q * ψ + V.comp q * ψ.derivative) =
          C (ϖ ^ k) * U.comp q * (C (ϖ ^ m) * ψ) + V.comp q * (C (ϖ ^ m) * ψ.derivative) := by ring
      _ = C (ϖ ^ k) * (U.comp q * φ.comp q + V.comp q * φ.derivative.comp q) := by
          rw [hcomp, hderiv]; ring
      _ = C (ϖ ^ k * β) := by rw [hbez_comp, map_mul]
  have heval := congrArg (eval 0) hfactor
  simp only [eval_mul, eval_C] at heval
  have hval := addVal_le_iff_dvd.mpr ⟨_, heval.symm⟩
  rw [hϖ.addVal_pow, addVal_mul, hϖ.addVal_pow,
    ← ENat.natCast_toNat (mt addVal_eq_top_iff.mp hβ), ← Nat.cast_add] at hval
  exact_mod_cast hval

/-- **Bézout cumulative valuation bound for `panayiCumVal`**: under `U * φ + V * φ.derivative = C β`
with `β ≠ 0`, `panayiCumVal ϖ φ ds ≤ ds.length + (addVal R β).toNat` for every digit list `ds`. -/
theorem panayiCumVal_le_length_add_addVal_of_bezout {ϖ : R} (hϖ : Irreducible ϖ)
    {φ U V : R[X]} {β : R} (hβ : β ≠ 0) (hbez : U * φ + V * φ.derivative = C β) (ds : List R) :
    panayiCumVal ϖ φ ds ≤ ds.length + (addVal R β).toNat :=
  le_length_add_addVal_of_C_pow_mul_eq_comp hϖ hβ hbez
    (C_pow_panayiCumVal_mul_panayiIter hϖ φ ds)

/-- Clearing denominators from separability over any fraction field `K` of `R` yields an integral
Bézout identity `U * φ + V * φ.derivative = C β` in `R[X]` with `β ≠ 0`. -/
theorem exists_bezout_derivative_of_separable {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {φ : R[X]} (hsep : (φ.map (algebraMap R K)).Separable) :
    ∃ (U V : R[X]) (β : R), β ≠ 0 ∧ U * φ + V * φ.derivative = C β := by
  obtain ⟨A, B, hAB⟩ := (separable_def' _).mp hsep
  set U₀ : R[X] := IsLocalization.integerNormalization (nonZeroDivisors R) A
  set V₀ : R[X] := IsLocalization.integerNormalization (nonZeroDivisors R) B
  obtain ⟨a, ha, hU₀⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) A
  obtain ⟨b, hb, hV₀⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) B
  refine ⟨C b * U₀, C a * V₀, a * b,
    mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp ha) (mem_nonZeroDivisors_iff_ne_zero.mp hb), ?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  have hU₀' : U₀.map (algebraMap R K) = C (algebraMap R K a) * A := by
    rw [hU₀, ← algebraMap_smul K a A, smul_eq_C_mul]
  have hV₀' : V₀.map (algebraMap R K) = C (algebraMap R K b) * B := by
    rw [hV₀, ← algebraMap_smul K b B, smul_eq_C_mul]
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hU₀', hV₀', ← derivative_map]
  calc
    C (algebraMap R K b) * (C (algebraMap R K a) * A) * φ.map (algebraMap R K) +
        C (algebraMap R K a) * (C (algebraMap R K b) * B) * (φ.map (algebraMap R K)).derivative =
      C (algebraMap R K a * algebraMap R K b) *
        (A * φ.map (algebraMap R K) + B * (φ.map (algebraMap R K)).derivative) := by
      rw [map_mul]; ring
    _ = C (algebraMap R K (a * b)) := by rw [hAB, mul_one, ← map_mul]

/-- **Effective termination from an integral Bézout identity**: if `U * φ + V * φ.derivative = C β`
with `β ≠ 0`, then every valid Panayi branch `ds` of length greater than `(addVal R β).toNat` has a
prefix `ds.take k` (`k ≤ ds.length`) whose residual polynomial has degree at most `1`. -/
theorem exists_prefix_natDegree_map_residue_panayiIter_le_one_of_bezout {ϖ : R}
    (hϖ : Irreducible ϖ) {φ U V : R[X]} {β : R} (hβ : β ≠ 0)
    (hbez : U * φ + V * φ.derivative = C β) {ds : List R}
    (hbr : IsPanayiBranch ϖ φ ds) (hlen : (addVal R β).toNat < ds.length) :
    ∃ k ≤ ds.length, ((panayiIter ϖ φ (ds.take k)).map (residue R)).natDegree ≤ 1 := by
  have hφ : φ ≠ 0 := fun h0 ↦ hβ (C_eq_zero.mp (by simpa [h0, derivative_zero] using hbez.symm))
  by_contra hno
  push Not at hno
  have hcum_lb : ∀ k ≤ ds.length, 2 * k ≤ panayiCumVal ϖ φ (ds.take k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have htake_eq : ds.take (k + 1) = ds.take k ++ [ds[k]] :=
        List.take_succ_eq_append_getElem (by omega)
      have hroot := ((isPanayiBranch_append_singleton ϖ φ (ds.take k) ds[k]).mp
        (htake_eq ▸ isPanayiBranch_take hbr (k + 1))).2
      have hdich := natDegree_map_residue_panayiStep_le_one_or_two_le_gaussAddVal hϖ
        (gaussAddVal_panayiIter_eq_zero hϖ hφ (ds.take k)) hroot
      have hdeg_gt : 1 < ((panayiStep ϖ (panayiIter ϖ φ (ds.take k)) ds[k]).map
          (residue R)).natDegree := by
        rw [← panayiIter_append_singleton hϖ, ← htake_eq]; exact hno (k + 1) hk
      have h2_le := hdich.resolve_left (not_le_of_gt hdeg_gt)
      have hshift_ne := panayiShift_ne_zero hϖ.ne_zero (panayiIter_ne_zero hϖ hφ (ds.take k)) ds[k]
      have h2_toNat :
          2 ≤ (gaussAddVal (panayiShift ϖ (panayiIter ϖ φ (ds.take k)) ds[k])).toNat := by
        rw [← ENat.natCast_toNat (gaussAddVal_ne_top hshift_ne)] at h2_le; exact_mod_cast h2_le
      rw [htake_eq, panayiCumVal_append_singleton hϖ hφ]
      have hih := ih (Nat.le_of_succ_le hk); omega
  have hlb : 2 * ds.length ≤ panayiCumVal ϖ φ ds := by
    simpa [List.take_length] using hcum_lb ds.length le_rfl
  have hub := panayiCumVal_le_length_add_addVal_of_bezout hϖ hβ hbez ds
  omega

/-- **Finite termination of Panayi's algorithm for separable polynomials**: if
`φ.map (algebraMap R (FractionRing R))` is separable, there exists `N : ℕ` such that every valid
Panayi branch `ds` of length `> N` has a prefix `ds.take k` (`k ≤ ds.length`) whose residual
polynomial has degree at most `1`. -/
theorem exists_panayi_terminates_of_separable {ϖ : R} (hϖ : Irreducible ϖ)
    {φ : R[X]} (hsep : (φ.map (algebraMap R (FractionRing R))).Separable) :
    ∃ N : ℕ, ∀ ds : List R, IsPanayiBranch ϖ φ ds → N < ds.length →
      ∃ k ≤ ds.length, ((panayiIter ϖ φ (ds.take k)).map (residue R)).natDegree ≤ 1 := by
  obtain ⟨U, V, β, hβ, hbez⟩ := exists_bezout_derivative_of_separable hsep
  exact ⟨(addVal R β).toNat, fun _ hbr hlen ↦
    exists_prefix_natDegree_map_residue_panayiIter_le_one_of_bezout hϖ hβ hbez hbr hlen⟩

end Termination

/-! ### 7. Nonarchimedean Local Field Specializations -/

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Over `𝒪[K]` of a nonarchimedean local field `K`, residual degree `1` at `panayiIter ϖ φ ds`
certifies a unique root of `φ` in the disk `panayiApprox ϖ ds + Ideal.span {ϖ ^ ds.length}`. -/
theorem existsUnique_isRoot_localField_of_panayiIter_natDegree_eq_one
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {φ : (𝒪[K])[X]} {ds : List 𝒪[K]}
    (hdeg : ((panayiIter ϖ φ ds).map (residue 𝒪[K])).natDegree = 1) :
    ∃! r : 𝒪[K], φ.IsRoot r ∧ r - panayiApprox ϖ ds ∈ Ideal.span {ϖ ^ ds.length} :=
  existsUnique_isRoot_in_disk_of_panayiIter_natDegree_eq_one hϖ hdeg

/-- Over `𝒪[K]` of a nonarchimedean local field `K`, residual degree `0` at `panayiIter ϖ φ ds`
(for `φ ≠ 0`) certifies that the disk contains no root of `φ`. -/
theorem not_isRoot_localField_of_panayiIter_natDegree_eq_zero
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {φ : (𝒪[K])[X]} (hφ : φ ≠ 0) {ds : List 𝒪[K]}
    (hdeg : ((panayiIter ϖ φ ds).map (residue 𝒪[K])).natDegree = 0)
    {r : 𝒪[K]} (hmem : r - panayiApprox ϖ ds ∈ Ideal.span {ϖ ^ ds.length}) : ¬ φ.IsRoot r :=
  not_isRoot_in_disk_of_panayiIter_natDegree_eq_zero hϖ hφ hdeg hmem

/-- Over `𝒪[K]` of a nonarchimedean local field `K`, absence of residual roots at
`panayiIter ϖ φ ds` certifies that the disk contains no root of `φ`. -/
theorem not_isRoot_localField_of_forall_not_isRoot_panayiIter
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {φ : (𝒪[K])[X]} {ds : List 𝒪[K]}
    (hno : ∀ β : ResidueField 𝒪[K], ¬ ((panayiIter ϖ φ ds).map (residue 𝒪[K])).IsRoot β)
    {r : 𝒪[K]} (hmem : r - panayiApprox ϖ ds ∈ Ideal.span {ϖ ^ ds.length}) : ¬ φ.IsRoot r :=
  not_isRoot_in_disk_of_forall_not_isRoot_panayiIter hϖ hno hmem

/-- **Finite termination over nonarchimedean local fields**: for any `φ : (𝒪[K])[X]` whose image in
`K[X]` is separable, every sufficiently long valid Panayi branch has a prefix of residual degree at
most `1`. -/
theorem exists_panayi_terminates_localField {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    {φ : (𝒪[K])[X]} (hsep : (φ.map (algebraMap 𝒪[K] K)).Separable) :
    ∃ N : ℕ, ∀ ds : List 𝒪[K], IsPanayiBranch ϖ φ ds → N < ds.length →
      ∃ k ≤ ds.length, ((panayiIter ϖ φ (ds.take k)).map (residue 𝒪[K])).natDegree ≤ 1 := by
  obtain ⟨U, V, β, hβ, hbez⟩ := exists_bezout_derivative_of_separable hsep
  exact ⟨(addVal 𝒪[K] β).toNat, fun _ hbr hlen ↦
    exists_prefix_natDegree_map_residue_panayiIter_le_one_of_bezout hϖ hβ hbez hbr hlen⟩

end LocalField

/-! ### 8. Concrete `5`-adic Witnesses and Separability Sharpness -/

section PadicWitnesses

/-- **General non-termination witness for `X ^ 2`**: over any DVR `R` with uniformizer `ϖ`, the
inseparable polynomial `X ^ 2` stays fixed at `X ^ 2` along `List.replicate k 0` for every `k : ℕ`,
keeping residual degree `2`. -/
theorem panayiIter_X_sq_replicate_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) (k : ℕ) :
    IsPanayiBranch ϖ (X ^ 2 : R[X]) (List.replicate k 0) ∧
      panayiIter ϖ (X ^ 2 : R[X]) (List.replicate k 0) = X ^ 2 ∧
      ((panayiIter ϖ (X ^ 2 : R[X]) (List.replicate k 0)).map (residue R)).natDegree = 2 := by
  have hval : gaussAddVal (X ^ 2 : R[X]) = 0 :=
    le_antisymm ((gaussAddVal_le_addVal_coeff (X ^ 2) 2).trans_eq (by simp)) zero_le
  have hprim := primitivePart_eq_self_of_gaussAddVal_eq_zero hϖ hval
  have hstep : panayiStep ϖ (X ^ 2 : R[X]) 0 = X ^ 2 := by
    have heq : C (ϖ ^ 2) * (X ^ 2 : R[X]) = panayiShift ϖ (X ^ 2) 0 := by
      rw [panayiShift_def, pow_comp, X_comp]; simp [mul_pow, map_pow]
    rw [panayiStep_def]; exact (eq_primitivePart_of_C_pow_mul hϖ hval heq).2.symm
  have hind : ∀ n : ℕ, IsPanayiBranch ϖ (X ^ 2 : R[X]) (List.replicate n 0) ∧
      panayiIter ϖ (X ^ 2 : R[X]) (List.replicate n 0) = X ^ 2 := fun n ↦ by
    induction n with
    | zero => simp [hprim]
    | succ n ih =>
      rw [List.replicate_succ, isPanayiBranch_cons, panayiIter_cons, hstep, hprim]
      exact ⟨⟨by simp [IsRoot], ih.1⟩, ih.2⟩
  obtain ⟨hbr, hiter⟩ := hind k
  exact ⟨hbr, hiter, by rw [hiter, Polynomial.map_pow, map_X, natDegree_X_pow]⟩

private theorem panayiIter_quad_witness {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianLocalRing R] {ϖ : R} (hϖ : Irreducible ϖ)
    (hu2 : IsUnit (-2 : R)) :
    let φ : R[X] := (X - C 1) * (X - C (1 + 2 * ϖ))
    IsPanayiBranch ϖ φ [1, 0] ∧
      ((panayiIter ϖ φ [1, 0]).map (residue R)).natDegree = 1 ∧
      panayiApprox ϖ [1, 0] = 1 ∧
      (∃! r : R, φ.IsRoot r ∧ r - panayiApprox ϖ [1, 0] ∈ Ideal.span {ϖ ^ 2}) ∧
      φ.IsRoot 1 := by
  intro φ
  have hmonic_val : ∀ p : R[X], p.Monic → gaussAddVal p = 0 := fun p hp ↦
    le_antisymm
      ((gaussAddVal_le_addVal_coeff p p.natDegree).trans_eq
        (by rw [← leadingCoeff, hp, addVal_one])) zero_le
  have hφ_val := hmonic_val φ ((monic_X_sub_C (1 : R)).mul (monic_X_sub_C (1 + 2 * ϖ)))
  set φ₁ : R[X] := X * (X - C 2)
  have hφ₁_val := hmonic_val φ₁ (monic_X.mul (monic_X_sub_C (2 : R)))
  have hstep1 : panayiStep ϖ φ 1 = φ₁ := by
    have heq : C (ϖ ^ 2) * φ₁ = panayiShift ϖ φ 1 := by
      dsimp only [φ, φ₁]
      rw [panayiShift_def, mul_comp, sub_comp, sub_comp, X_comp, C_comp, C_comp, map_pow, map_add,
        map_mul]; ring
    rw [panayiStep_def]; exact (eq_primitivePart_of_C_pow_mul hϖ hφ₁_val heq).2.symm
  set φ₂ : R[X] := X * (C ϖ * X - C 2)
  have hφ₂_val : gaussAddVal φ₂ = 0 := by
    have hc1 : φ₂.coeff 1 = -2 := by
      rw [show φ₂ = C ϖ * X ^ 2 + C (-2) * X by dsimp only [φ₂]; rw [map_neg]; ring]
      simp [coeff_X_pow]
    exact le_antisymm
      ((gaussAddVal_le_addVal_coeff φ₂ 1).trans_eq
        (by rw [hc1, addVal_eq_zero_iff.mpr hu2])) zero_le
  have hstep2 : panayiStep ϖ φ₁ 0 = φ₂ := by
    have heq : C (ϖ ^ 1) * φ₂ = panayiShift ϖ φ₁ 0 := by
      dsimp only [φ₁, φ₂]
      rw [panayiShift_def, mul_comp, sub_comp, X_comp, C_comp, pow_one, map_zero, add_zero]; ring
    rw [panayiStep_def]; exact (eq_primitivePart_of_C_pow_mul hϖ hφ₂_val heq).2.symm
  have hiter : panayiIter ϖ φ [1, 0] = φ₂ := by
    rw [panayiIter_cons, hstep1, panayiIter_cons, hstep2, panayiIter_nil,
      primitivePart_eq_self_of_gaussAddVal_eq_zero hϖ hφ₂_val]
  have hres2 : φ₂.map (residue R) = C (residue R (-2)) * X := by
    dsimp only [φ₂]
    rw [Polynomial.map_mul, map_X, Polynomial.map_sub, Polynomial.map_mul, map_C, map_C, map_X,
      (hϖ.residue_eq_zero_iff_dvd ϖ).mpr dvd_rfl, map_zero, zero_mul, zero_sub, mul_neg, mul_comm,
      map_neg, map_neg, neg_mul]
  have hdeg : ((panayiIter ϖ φ [1, 0]).map (residue R)).natDegree = 1 := by
    rw [hiter, hres2, natDegree_C_mul ((residue_ne_zero_iff_isUnit (-2 : R)).mpr hu2), natDegree_X]
  have hbr : IsPanayiBranch ϖ φ [1, 0] := by
    rw [isPanayiBranch_cons, primitivePart_eq_self_of_gaussAddVal_eq_zero hϖ hφ_val, hstep1,
      isPanayiBranch_cons, primitivePart_eq_self_of_gaussAddVal_eq_zero hϖ hφ₁_val]
    refine ⟨?_, ?_, trivial⟩
    · rw [IsRoot, eval_map_apply, show φ.eval 1 = 0 by simp [φ], map_zero]
    · rw [IsRoot, eval_map_apply, show φ₁.eval 0 = 0 by simp [φ₁], map_zero]
  have huniq : ∃! r : R, φ.IsRoot r ∧ r - panayiApprox ϖ [1, 0] ∈ Ideal.span {ϖ ^ 2} := by
    simpa only [List.length_cons, List.length_nil] using
      existsUnique_isRoot_in_disk_of_panayiIter_natDegree_eq_one hϖ hdeg
  exact ⟨hbr, hdeg, by simp, huniq, by simp [φ, IsRoot]⟩

/-- **Positive `5`-adic witness**: for `φ = (X - 1) * (X - 11)` over `ℤ_[5]` with uniformizer `5`,
the branch `[1, 0]` is valid, terminates with residual degree `1`, and certifies the unique root
`1` in the disk `1 + (5 ^ 2)`. -/
private theorem panayiIter_padicFive_witness :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let φ : ℤ_[5][X] := (X - 1) * (X - 11)
    IsPanayiBranch (5 : ℤ_[5]) φ [1, 0] ∧
      ((panayiIter (5 : ℤ_[5]) φ [1, 0]).map (residue ℤ_[5])).natDegree = 1 ∧
      panayiApprox (5 : ℤ_[5]) [1, 0] = 1 ∧
      (∃! r : ℤ_[5], φ.IsRoot r ∧
        r - panayiApprox (5 : ℤ_[5]) [1, 0] ∈ Ideal.span {(5 : ℤ_[5]) ^ 2}) ∧
      φ.IsRoot 1 := by
  intro _ φ
  let _ : HenselianLocalRing ℤ_[5] := TauCeti.IsAdicComplete.henselianLocalRing ℤ_[5]
  have hφ : φ = (X - C (1 : ℤ_[5])) * (X - C (1 + 2 * (5 : ℤ_[5]))) := by
    have h11 : (1 + 2 * (5 : ℤ_[5])) = 11 := by norm_cast
    rw [h11]; simp only [φ, map_one, map_ofNat]
  rw [hφ]
  exact panayiIter_quad_witness (R := ℤ_[5]) PadicInt.irreducible_p
    (PadicInt.isUnit_two (p := 5) (by decide)).neg

/-- **Negative `5`-adic witness**: along `List.replicate k 0`, `X ^ 2 : ℤ_[5][X]` stays fixed at
`X ^ 2` with residual degree `2` for every `k : ℕ`. -/
theorem panayiIter_X_sq_padicFive_nonterminating (k : ℕ) :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    IsPanayiBranch (5 : ℤ_[5]) (X ^ 2) (List.replicate k 0) ∧
      panayiIter (5 : ℤ_[5]) (X ^ 2) (List.replicate k 0) = X ^ 2 ∧
      ((panayiIter (5 : ℤ_[5]) (X ^ 2) (List.replicate k 0)).map
        (residue ℤ_[5])).natDegree = 2 := by
  intro _
  exact panayiIter_X_sq_replicate_zero (R := ℤ_[5]) PadicInt.irreducible_p k

/-- **Sharpness of separability**: over `ℤ_[5]`, no uniform termination bound holds for `X ^ 2`,
demonstrating that the separability hypothesis in `exists_panayi_terminates_of_separable` cannot
be dropped. -/
theorem not_panayi_terminates_X_sq_padicFive :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ¬ ∃ N : ℕ, ∀ ds : List ℤ_[5], IsPanayiBranch (5 : ℤ_[5]) (X ^ 2) ds → N < ds.length →
      ∃ k ≤ ds.length,
        ((panayiIter (5 : ℤ_[5]) (X ^ 2) (ds.take k)).map (residue ℤ_[5])).natDegree ≤ 1 := by
  intro _
  rintro ⟨N, hN⟩
  obtain ⟨k, hk, hdeg⟩ :=
    hN (List.replicate (N + 1) 0) (panayiIter_X_sq_padicFive_nonterminating (N + 1)).1 (by simp)
  rw [List.take_replicate, min_eq_left (by simpa using hk)] at hdeg
  have hdeg2 := (panayiIter_X_sq_padicFive_nonterminating k).2.2
  omega

end PadicWitnesses

end PaperLib.PanayiRootFinding

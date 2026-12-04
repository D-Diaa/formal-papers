module

public import PaperLib.Algebra.Homology.LinearContraction
public import PaperLib.Algebra.Homology.TwoTermKunneth
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Algebra.Homology.SquareZero.Quotient
public import TauCeti.LinearAlgebra.FreeModule.PID

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.AdjoinRoot

/-!
# Free-Module Cancellation, Base Change of Contractions, and Ungraded Universal Coefficients

This module develops four reusable homological algebra tools for square-zero differential modules
and cyclic polynomial modules:

1. **Free-module cancellation (Gaussian elimination)**: given a square-zero endomorphism `d` of
   `ι →₀ R` whose `(k, l)`-entry (`k ≠ l`) is a unit `u : Rˣ`, cancelling the pair `(k, l)` yields
   a `TauCeti.LinearSpecialContraction` onto `({i : ι // i ≠ k ∧ i ≠ l} →₀ R)` with explicit
   Schur-complement differential `d'(e_i)_j = d(e_i)_j - d(e_i)_l * u⁻¹ * d(e_k)_j`. Homogeneity
   with respect to general multiplicative subgroup-valued gradings is preserved, and iterating over
   finite `ι` produces a reduced free differential module with no off-diagonal unit entries.
2. **Base change and ideal-quotient transport of contractions**: tensoring with a module `N` or
   extending scalars along an `R`-algebra `S` preserves `LinearContraction` and
   `LinearSpecialContraction`, commutes with `TensorProduct.finsuppScalarRight` on free modules,
   and identifies quotient homology `H(M / I M)` with `H(M ⊗_R (R / I))` and `H((R / I) ⊗_R M)`.
3. **Ungraded Universal Coefficient Theorem over a PID**: for a square-zero endomorphism `d` of a
   projective module `M` over a PID `R` and any `R`-module `N`, freeness of `ker d` and `range d`
   splits `0 → ker d → M → range d → 0` and identifies `H(d ⊗ id_N)` with
   `(H(d) ⊗_R N) × Tor₁^R(N, H(d))`.
4. **Cyclic `k[X] ⧸ (X^a)` tensor, `Tor₁`, and rank formulas**:
   `(R ⧸ I) ⊗_R (R ⧸ J) ≃ₗ[R] R ⧸ (I ⊔ J)`, tensor products, multiplication kernels, categorical
   `Tor₁` formulas for `k[X] ⧸ (X^a)` and `k[X]`, and `Module.finrank k (k[X] ⧸ (X^m)) = m`.

## Main declarations

* `LinearMap.freeCancelHomotopy`, `LinearMap.freeCancelIncl`, `LinearMap.freeCancelProj`,
  `LinearMap.freeCancelDiff`, `LinearMap.freeCancelSpecialContraction`,
  `LinearMap.freeCancelDiff_comp_self`, `LinearMap.freeCancelHomologyEquiv`,
  `LinearMap.freeCancelHomotopy_mem_grading`, `LinearMap.freeCancelIncl_mem_grading`,
  `LinearMap.freeCancelProj_mem_grading`, `LinearMap.freeCancelDiff_mem_grading`: single-step
  Gaussian cancellation on free modules and grading preservation.
* `LinearMap.exists_reduced_specialContraction_graded`,
  `LinearMap.exists_reduced_specialContraction`, `LinearMap.exists_reduced_homologyEquiv`,
  `LinearMap.twoGenAcyclicDiff`, `LinearMap.twoGenAcyclicDiff_cancel_subsingleton`,
  `LinearMap.diagUnitSqZeroDiff_sharpness`: iterated cancellation on finite free modules,
  positive acyclic witness, and `k ≠ l` sharpness.
* `TauCeti.LinearContraction.rTensorModule`, `TauCeti.LinearSpecialContraction.rTensorModule`,
  `TauCeti.LinearContraction.baseChange`, `TauCeti.LinearSpecialContraction.baseChange`,
  `TauCeti.LinearContraction.baseChangeHomologyEquiv`, `LinearMap.finsuppBaseChange`,
  `LinearMap.finsuppScalarRight_comp_baseChange`, `LinearMap.finsuppBaseChange_comp_self`,
  `LinearMap.baseChangeHomologyEquivFinsupp`, `LinearMap.ideal_smul_top_le_comap`,
  `LinearMap.quotientSMulHomologyEquivRTensor`, `LinearMap.quotientSMulHomologyEquivLTensor`:
  tensor and base-change transport.
* `LinearMap.boundariesInclusion`, `LinearMap.splitKerRangeEquiv`,
  `LinearMap.ker_rTensor_range_subtype_eq`, `LinearMap.rTensorHomologyEquivOfPID`,
  `LinearMap.torOneIsoKerRTensorRangeSubtype`, `LinearMap.rTensorHomologyEquivProdTorOneOfPID`:
  ungraded Universal Coefficient Theorem over a PID.
* `Ideal.quotTensorQuotEquiv`, `Polynomial.span_X_pow_sup_span_X_pow`,
  `Polynomial.quotientXPowTensorEquiv`, `Polynomial.kerMulXPowQuotientEquiv`,
  `Polynomial.torOneQuotientXPowEquiv`, `Polynomial.isZero_torOne_self`,
  `Polynomial.finrank_quotient_span_X_pow`: cyclic quotient tensor, `Tor₁`, and rank formulas.
-/

public section

universe u

open CategoryTheory
open scoped Polynomial TensorProduct

/-! ### Section 1: Free-Module Cancellation (Gaussian Elimination) -/

namespace LinearMap

section FreeCancellation

variable {R ι : Type*} [Ring R]

private noncomputable def finsuppSubtypeDomain {α : Type*} (p : α → Prop) :
    (α →₀ R) →ₗ[R] (Subtype p →₀ R) where
  toFun := Finsupp.subtypeDomain p
  map_add' _ _ := Finsupp.subtypeDomain_add
  map_smul' r x := by
    ext i
    simp

@[simp]
private theorem finsuppSubtypeDomain_apply {α : Type*} (p : α → Prop) (x : α →₀ R)
    (i : Subtype p) :
    finsuppSubtypeDomain p x i = x i.1 :=
  rfl

/-- The contracting homotopy `h(x) = Finsupp.single k (x l * u⁻¹)` for cancelling the unit entry
`d (Finsupp.single k 1) l = u` on `ι →₀ R`. -/
noncomputable def freeCancelHomotopy (k l : ι) (u : Rˣ) : (ι →₀ R) →ₗ[R] (ι →₀ R) :=
  (Finsupp.lsingle k).comp ((LinearMap.mulRight R (↑u⁻¹ : R)).comp (Finsupp.lapply l))

/-- Definitional expansion of `freeCancelHomotopy`. -/
theorem freeCancelHomotopy_def (k l : ι) (u : Rˣ) :
    freeCancelHomotopy k l u =
      (Finsupp.lsingle k).comp ((LinearMap.mulRight R (↑u⁻¹ : R)).comp (Finsupp.lapply l)) :=
  (rfl)

/-- Pointwise evaluation of `freeCancelHomotopy`. -/
@[simp, grind =]
theorem freeCancelHomotopy_apply (k l : ι) (u : Rˣ) (x : ι →₀ R) :
    freeCancelHomotopy k l u x = Finsupp.single k (x l * (↑u⁻¹ : R)) :=
  (rfl)

/-- The inclusion `incl = (1 - h ∘ d) ∘ emb` of the Gaussian-cancelled complex
`{i : ι // i ≠ k ∧ i ≠ l} →₀ R` into `ι →₀ R`. -/
noncomputable def freeCancelIncl (d : (ι →₀ R) →ₗ[R] (ι →₀ R)) (k l : ι) (u : Rˣ) :
    ({i : ι // i ≠ k ∧ i ≠ l} →₀ R) →ₗ[R] (ι →₀ R) :=
  (LinearMap.id - freeCancelHomotopy k l u ∘ₗ d).comp (Finsupp.lmapDomain R R Subtype.val)

/-- Definitional expansion of `freeCancelIncl`. -/
theorem freeCancelIncl_def (d : (ι →₀ R) →ₗ[R] (ι →₀ R)) (k l : ι) (u : Rˣ) :
    freeCancelIncl d k l u =
      (LinearMap.id - freeCancelHomotopy k l u ∘ₗ d).comp (Finsupp.lmapDomain R R Subtype.val) :=
  (rfl)

/-- Action of `freeCancelIncl` on a basis vector `Finsupp.single i 1`. -/
@[simp, grind =]
theorem freeCancelIncl_single (d : (ι →₀ R) →ₗ[R] (ι →₀ R)) (k l : ι) (u : Rˣ)
    (i : {i : ι // i ≠ k ∧ i ≠ l}) :
    freeCancelIncl d k l u (Finsupp.single i 1) =
      Finsupp.single i.1 1 - Finsupp.single k (d (Finsupp.single i.1 1) l * (↑u⁻¹ : R)) := by
  simp [freeCancelIncl, Finsupp.lmapDomain_apply]

/-- The projection `proj = restrict ∘ (1 - d ∘ h)` from `ι →₀ R` onto the remaining generators
`{i : ι // i ≠ k ∧ i ≠ l} →₀ R`. -/
noncomputable def freeCancelProj (d : (ι →₀ R) →ₗ[R] (ι →₀ R)) (k l : ι) (u : Rˣ) :
    (ι →₀ R) →ₗ[R] ({i : ι // i ≠ k ∧ i ≠ l} →₀ R) :=
  (finsuppSubtypeDomain (fun i : ι ↦ i ≠ k ∧ i ≠ l)).comp
    (LinearMap.id - d ∘ₗ freeCancelHomotopy k l u)

/-- Coordinate formula for `freeCancelProj`. -/
@[simp, grind =]
theorem freeCancelProj_apply_apply (d : (ι →₀ R) →ₗ[R] (ι →₀ R)) (k l : ι) (u : Rˣ)
    (x : ι →₀ R) (j : {i : ι // i ≠ k ∧ i ≠ l}) :
    freeCancelProj d k l u x j = x j.1 - d (Finsupp.single k (x l * (↑u⁻¹ : R))) j.1 := by
  simp [freeCancelProj]

/-- The Schur-complement differential `d' = proj ∘ d ∘ emb` on the remaining free generators
`{i : ι // i ≠ k ∧ i ≠ l} →₀ R`. -/
noncomputable def freeCancelDiff (d : (ι →₀ R) →ₗ[R] (ι →₀ R)) (k l : ι) (u : Rˣ) :
    ({i : ι // i ≠ k ∧ i ≠ l} →₀ R) →ₗ[R] ({i : ι // i ≠ k ∧ i ≠ l} →₀ R) :=
  (freeCancelProj d k l u ∘ₗ d).comp (Finsupp.lmapDomain R R Subtype.val)

/-- Definitional expansion of `freeCancelDiff`. -/
theorem freeCancelDiff_def (d : (ι →₀ R) →ₗ[R] (ι →₀ R)) (k l : ι) (u : Rˣ) :
    freeCancelDiff d k l u =
      (freeCancelProj d k l u ∘ₗ d).comp (Finsupp.lmapDomain R R Subtype.val) :=
  (rfl)

/-- Matrix-entry Schur-complement formula for `freeCancelDiff`:
`d'(e_i)_j = d(e_i)_j - d(e_i)_l * u⁻¹ * d(e_k)_j`. -/
@[simp, grind =]
theorem freeCancelDiff_single_apply (d : (ι →₀ R) →ₗ[R] (ι →₀ R)) (k l : ι) (u : Rˣ)
    (i j : {i : ι // i ≠ k ∧ i ≠ l}) :
    freeCancelDiff d k l u (Finsupp.single i 1) j =
      d (Finsupp.single i.1 1) j.1 -
        d (Finsupp.single i.1 1) l * (↑u⁻¹ : R) * d (Finsupp.single k 1) j.1 := by
  have hsmul : Finsupp.single k (d (Finsupp.single i.1 1) l * (↑u⁻¹ : R)) =
      (d (Finsupp.single i.1 1) l * (↑u⁻¹ : R)) • Finsupp.single k (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [freeCancelDiff, comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    freeCancelProj_apply_apply, hsmul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma freeCancelHomotopy_comp_d_comp_freeCancelHomotopy
    {d : (ι →₀ R) →ₗ[R] (ι →₀ R)} {k l : ι} {u : Rˣ}
    (hu : d (Finsupp.single k 1) l = u) :
    freeCancelHomotopy k l u ∘ₗ d ∘ₗ freeCancelHomotopy k l u = freeCancelHomotopy k l u := by
  refine LinearMap.ext fun x ↦ Finsupp.ext fun j ↦ ?_
  have hsmul : Finsupp.single k (x l * (↑u⁻¹ : R)) =
      (x l * (↑u⁻¹ : R)) • Finsupp.single k (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [comp_apply, freeCancelHomotopy_apply]
  rw [hsmul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hu, mul_assoc,
    Units.mul_inv, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma freeCancelHomotopy_comp_self {k l : ι} {u : Rˣ} (hkl : k ≠ l) :
    freeCancelHomotopy k l u ∘ₗ freeCancelHomotopy k l u = 0 := by
  refine LinearMap.ext fun x ↦ Finsupp.ext fun j ↦ ?_
  simp only [comp_apply, freeCancelHomotopy_apply, LinearMap.zero_apply, Finsupp.coe_zero,
    Pi.zero_apply]
  rw [Finsupp.single_eq_of_ne hkl.symm, zero_mul, Finsupp.single_zero, Finsupp.coe_zero,
    Pi.zero_apply]

private lemma freeCancel_emb_comp_subtypeDomain_eq {k l : ι} (hkl : k ≠ l) (y : ι →₀ R) :
    Finsupp.lmapDomain R R Subtype.val (finsuppSubtypeDomain (fun i : ι ↦ i ≠ k ∧ i ≠ l) y) =
      y - Finsupp.single k (y k) - Finsupp.single l (y l) := by
  classical
  refine Finsupp.ext fun j ↦ ?_
  rw [Finsupp.lmapDomain_apply]
  simp only [Finsupp.coe_sub, Pi.sub_apply]
  by_cases hjk : j = k
  · subst hjk
    have hnotin : j ∉ Set.range (Subtype.val : {i : ι // i ≠ j ∧ i ≠ l} → ι) := by
      rintro ⟨a, ha⟩
      exact a.2.1 ha
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnotin, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hkl, sub_self, zero_sub, neg_zero]
  · by_cases hjl : j = l
    · subst hjl
      have hnotin : j ∉ Set.range (Subtype.val : {i : ι // i ≠ k ∧ i ≠ j} → ι) := by
        rintro ⟨a, ha⟩
        exact a.2.2 ha
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnotin, Finsupp.single_eq_of_ne hkl.symm,
        Finsupp.single_eq_same, sub_zero, sub_self]
    · let j' : {i : ι // i ≠ k ∧ i ≠ l} := ⟨j, hjk, hjl⟩
      have hj : Finsupp.mapDomain Subtype.val
          (finsuppSubtypeDomain (fun i : ι ↦ i ≠ k ∧ i ≠ l) y) j'.1 =
          finsuppSubtypeDomain (fun i : ι ↦ i ≠ k ∧ i ≠ l) y j' := by
        simp
      rw [hj, finsuppSubtypeDomain_apply, Finsupp.single_eq_of_ne hjk,
        Finsupp.single_eq_of_ne hjl, sub_zero, sub_zero]

private lemma freeCancel_incl_comp_proj
    {d : (ι →₀ R) →ₗ[R] (ι →₀ R)} (hd : d ∘ₗ d = 0) {k l : ι} (hkl : k ≠ l) {u : Rˣ}
    (hu : d (Finsupp.single k 1) l = u) :
    freeCancelIncl d k l u ∘ₗ freeCancelProj d k l u =
      LinearMap.id - (d ∘ₗ freeCancelHomotopy k l u + freeCancelHomotopy k l u ∘ₗ d) := by
  have hdd : ∀ y : ι →₀ R, d (d y) = 0 := fun y ↦ congr($hd y)
  refine LinearMap.ext fun x ↦ ?_
  set y : ι →₀ R := x - d (freeCancelHomotopy k l u x)
  have hyl : y l = 0 := by
    have hsmul : Finsupp.single k (x l * (↑u⁻¹ : R)) =
        (x l * (↑u⁻¹ : R)) • Finsupp.single k (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [y, Finsupp.coe_sub, Pi.sub_apply, freeCancelHomotopy_apply, hsmul, map_smul,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hu, mul_assoc, Units.inv_mul, mul_one, sub_self]
  have hdy : d y = d x := by
    simp only [y, map_sub, hdd, sub_zero]
  have hsingle_k : Finsupp.single k (y k) = (y k) • Finsupp.single k (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hhd_sk : freeCancelHomotopy k l u (d (Finsupp.single k (y k))) = Finsupp.single k (y k) := by
    rw [hsingle_k, map_smul, freeCancelHomotopy_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, hu, mul_assoc, Units.mul_inv, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hemb : Finsupp.lmapDomain R R Subtype.val
      (finsuppSubtypeDomain (fun i : ι ↦ i ≠ k ∧ i ≠ l) y) = y - Finsupp.single k (y k) := by
    rw [freeCancel_emb_comp_subtypeDomain_eq hkl y, hyl, Finsupp.single_zero, sub_zero]
  have hproj_x : freeCancelProj d k l u x =
      finsuppSubtypeDomain (fun i : ι ↦ i ≠ k ∧ i ≠ l) y := by
    simp only [freeCancelProj, comp_apply, LinearMap.sub_apply, LinearMap.id_apply, y]
  have hlhs : freeCancelIncl d k l u (freeCancelProj d k l u x) =
      (y - Finsupp.single k (y k)) - freeCancelHomotopy k l u (d (y - Finsupp.single k (y k))) := by
    rw [hproj_x, freeCancelIncl, comp_apply, hemb, LinearMap.sub_apply, LinearMap.id_apply,
      comp_apply]
  rw [comp_apply, hlhs, map_sub, map_sub, hdy, hhd_sk]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply, comp_apply, y]
  abel

/-- **Free-module cancellation theorem**: if `d : (ι →₀ R) →ₗ[R] (ι →₀ R)` satisfies `d ∘ₗ d = 0`
and `d (Finsupp.single k 1) l = u` for distinct `k ≠ l` and a unit `u : Rˣ`, then
`(freeCancelIncl, freeCancelProj, freeCancelHomotopy)` is a `TauCeti.LinearSpecialContraction`
from `d` onto `freeCancelDiff d k l u`. -/
noncomputable def freeCancelSpecialContraction {d : (ι →₀ R) →ₗ[R] (ι →₀ R)}
    (hd : d ∘ₗ d = 0) {k l : ι} (hkl : k ≠ l) {u : Rˣ}
    (hu : d (Finsupp.single k 1) l = u) :
    TauCeti.LinearSpecialContraction d (freeCancelDiff d k l u) where
  incl := freeCancelIncl d k l u
  proj := freeCancelProj d k l u
  homotopy := freeCancelHomotopy k l u
  dM_comp_incl := by
    have hdd : ∀ y : ι →₀ R, d (d y) = 0 := fun y ↦ congr($hd y)
    have hmain := freeCancel_incl_comp_proj hd hkl hu
    refine LinearMap.ext fun z ↦ ?_
    have hz_ip :
        freeCancelIncl d k l u
            (freeCancelProj d k l u (d (Finsupp.lmapDomain R R Subtype.val z))) =
          d (Finsupp.lmapDomain R R Subtype.val z) -
            d (freeCancelHomotopy k l u (d (Finsupp.lmapDomain R R Subtype.val z))) := by
      have h := congr($hmain (d (Finsupp.lmapDomain R R Subtype.val z)))
      simp only [comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
        hdd, map_zero, add_zero] at h
      exact h
    have hlhs : d (freeCancelIncl d k l u z) =
        d (Finsupp.lmapDomain R R Subtype.val z) -
          d (freeCancelHomotopy k l u (d (Finsupp.lmapDomain R R Subtype.val z))) := by
      simp only [freeCancelIncl, comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    rw [comp_apply, comp_apply, hlhs, ← hz_ip]
    rfl
  proj_comp_dM := by
    have hdd : ∀ y : ι →₀ R, d (d y) = 0 := fun y ↦ congr($hd y)
    have hhdh := freeCancelHomotopy_comp_d_comp_freeCancelHomotopy hu
    have hmain := freeCancel_incl_comp_proj hd hkl hu
    have hproj_dh : ∀ w : ι →₀ R,
        freeCancelProj d k l u (d (freeCancelHomotopy k l u w)) = 0 := fun w ↦ by
      refine Finsupp.ext fun j ↦ ?_
      have hw : freeCancelHomotopy k l u (d (freeCancelHomotopy k l u w)) =
          freeCancelHomotopy k l u w := congr($hhdh w)
      simp only [freeCancelProj_apply_apply, Finsupp.coe_zero, Pi.zero_apply]
      change d (freeCancelHomotopy k l u w) j.1 -
        d (freeCancelHomotopy k l u (d (freeCancelHomotopy k l u w))) j.1 = 0
      rw [hw, sub_self]
    refine LinearMap.ext fun x ↦ ?_
    have hx := congr($hmain x)
    simp only [comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply] at hx
    have hdx : d (freeCancelIncl d k l u (freeCancelProj d k l u x)) =
        d x - d (freeCancelHomotopy k l u (d x)) := by
      rw [hx, map_sub, map_add, hdd, zero_add]
    have hproj_dx : freeCancelProj d k l u (d (freeCancelIncl d k l u (freeCancelProj d k l u x))) =
        freeCancelProj d k l u (d x) := by
      rw [hdx, map_sub, hproj_dh (d x), sub_zero]
    have hrhs : freeCancelDiff d k l u (freeCancelProj d k l u x) =
        freeCancelProj d k l u (d (freeCancelIncl d k l u (freeCancelProj d k l u x))) := by
      simp only [freeCancelDiff, freeCancelIncl, comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_sub]
      rw [hproj_dh, sub_zero]
    rw [comp_apply, comp_apply, hrhs, hproj_dx]
  proj_comp_incl := by
    refine LinearMap.ext fun z ↦ Finsupp.ext fun j ↦ ?_
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, Finsupp.coe_add, Pi.add_apply] at hx hy ⊢
      rw [hx, hy]
    | single i r =>
      have hsingle : Finsupp.single i r = r • Finsupp.single i (1 : R) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsingle]
      simp only [comp_apply, LinearMap.id_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, freeCancelIncl_single, freeCancelProj_apply_apply, map_sub, Finsupp.coe_sub,
        Pi.sub_apply]
      rw [Finsupp.single_eq_of_ne i.2.2.symm, Finsupp.single_eq_of_ne hkl.symm,
        Finsupp.single_eq_of_ne j.2.1]
      simp only [zero_mul, Finsupp.single_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        sub_zero, sub_self]
      classical
      simp [Finsupp.single_apply, Subtype.ext_iff]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    rw [freeCancel_incl_comp_proj hd hkl hu, sub_sub_cancel]
  homotopy_comp_incl := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    | single i r =>
      have hsingle : Finsupp.single i r = r • Finsupp.single i (1 : R) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsingle]
      simp only [comp_apply, LinearMap.zero_apply, map_smul, freeCancelIncl_single,
        freeCancelHomotopy_apply, Finsupp.coe_sub, Pi.sub_apply]
      rw [Finsupp.single_eq_of_ne i.2.2.symm, Finsupp.single_eq_of_ne hkl.symm]
      simp
  proj_comp_homotopy := by
    refine LinearMap.ext fun x ↦ Finsupp.ext fun j ↦ ?_
    simp only [comp_apply, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply,
      freeCancelProj_apply_apply, freeCancelHomotopy_apply]
    rw [Finsupp.single_eq_of_ne j.2.1, Finsupp.single_eq_of_ne hkl.symm]
    simp
  homotopy_comp_homotopy := freeCancelHomotopy_comp_self hkl

/-- The cancelled differential `freeCancelDiff d k l u` squares to zero whenever `d ∘ₗ d = 0`
and `d (Finsupp.single k 1) l = u` for distinct `k ≠ l`. -/
theorem freeCancelDiff_comp_self {d : (ι →₀ R) →ₗ[R] (ι →₀ R)}
    (hd : d ∘ₗ d = 0) {k l : ι} (hkl : k ≠ l) {u : Rˣ}
    (hu : d (Finsupp.single k 1) l = u) :
    freeCancelDiff d k l u ∘ₗ freeCancelDiff d k l u = 0 :=
  (freeCancelSpecialContraction hd hkl hu).dN_comp_dN_eq_zero hd

/-- The `R`-linear homology equivalence between `(ι →₀ R, d)` and the Gaussian-cancelled complex
`({i : ι // i ≠ k ∧ i ≠ l} →₀ R, freeCancelDiff d k l u)`. -/
noncomputable def freeCancelHomologyEquiv {d : (ι →₀ R) →ₗ[R] (ι →₀ R)}
    (hd : d ∘ₗ d = 0) {k l : ι} (hkl : k ≠ l) {u : Rˣ}
    (hu : d (Finsupp.single k 1) l = u) :
    d.homology hd ≃ₗ[R] (freeCancelDiff d k l u).homology (freeCancelDiff_comp_self hd hkl hu) :=
  (freeCancelSpecialContraction hd hkl hu).toHomologyEquiv hd

/-- Grading shift for `freeCancelHomotopy`: if `u⁻¹ ∈ W (gr l - gr k - δ)`, then
`freeCancelHomotopy` shifts grading by `-δ`, i.e., `h(e_i)_j ∈ W (gr i - gr j - δ)`. -/
theorem freeCancelHomotopy_mem_grading {A : Type*} [AddCommGroup A]
    (W : A → AddSubgroup R) (gr : ι → A) (δ : A)
    {k l : ι} {u : Rˣ} (hu_inv : (↑u⁻¹ : R) ∈ W (gr l - gr k - δ)) (i j : ι) :
    freeCancelHomotopy k l u (Finsupp.single i 1) j ∈ W (gr i - gr j - δ) := by
  classical
  rw [freeCancelHomotopy_apply]
  by_cases hjk : k = j
  · subst hjk
    by_cases hil : i = l
    · subst hil
      simpa using hu_inv
    · rw [Finsupp.single_eq_of_ne (Ne.symm hil), zero_mul, Finsupp.single_zero]
      exact (W _).zero_mem
  · rw [Finsupp.single_eq_of_ne (Ne.symm hjk)]
    exact (W _).zero_mem

/-- Grading preservation for `freeCancelIncl`: if `d` is homogeneous of degree `δ`, `1 ∈ W 0`, and
`u⁻¹ ∈ W (gr l - gr k - δ)`, then `incl(e_i)_j ∈ W (gr i - gr j)`. -/
theorem freeCancelIncl_mem_grading {A : Type*} [AddCommGroup A]
    (W : A → AddSubgroup R) (hW_one : (1 : R) ∈ W 0)
    (hW_mul : ∀ a b x y, x ∈ W a → y ∈ W b → x * y ∈ W (a + b))
    (gr : ι → A) (δ : A) {d : (ι →₀ R) →ₗ[R] (ι →₀ R)}
    (hd_gr : ∀ i j : ι, d (Finsupp.single i 1) j ∈ W (gr i - gr j + δ))
    {k l : ι} {u : Rˣ} (hu_inv : (↑u⁻¹ : R) ∈ W (gr l - gr k - δ))
    (i : {i : ι // i ≠ k ∧ i ≠ l}) (j : ι) :
    freeCancelIncl d k l u (Finsupp.single i 1) j ∈ W (gr i.1 - gr j) := by
  classical
  rw [freeCancelIncl_single, Finsupp.coe_sub, Pi.sub_apply]
  refine (W _).sub_mem ?_ ?_
  · by_cases hij : i.1 = j
    · subst hij
      simpa [sub_self] using hW_one
    · rw [Finsupp.single_eq_of_ne (Ne.symm hij)]
      exact (W _).zero_mem
  · by_cases hkj : k = j
    · subst hkj
      rw [Finsupp.single_eq_same]
      have h1 := hW_mul _ _ _ _ (hd_gr i.1 l) hu_inv
      have hdeg : (gr i.1 - gr l + δ) + (gr l - gr k - δ) = gr i.1 - gr k := by abel
      rwa [hdeg] at h1
    · rw [Finsupp.single_eq_of_ne (Ne.symm hkj)]
      exact (W _).zero_mem

/-- Grading preservation for `freeCancelProj`: if `d` is homogeneous of degree `δ`, `1 ∈ W 0`, and
`u⁻¹ ∈ W (gr l - gr k - δ)`, then `proj(e_i)_j ∈ W (gr i - gr j)`. -/
theorem freeCancelProj_mem_grading {A : Type*} [AddCommGroup A]
    (W : A → AddSubgroup R) (hW_one : (1 : R) ∈ W 0)
    (hW_mul : ∀ a b x y, x ∈ W a → y ∈ W b → x * y ∈ W (a + b))
    (gr : ι → A) (δ : A) {d : (ι →₀ R) →ₗ[R] (ι →₀ R)}
    (hd_gr : ∀ i j : ι, d (Finsupp.single i 1) j ∈ W (gr i - gr j + δ))
    {k l : ι} {u : Rˣ} (hu_inv : (↑u⁻¹ : R) ∈ W (gr l - gr k - δ))
    (i : ι) (j : {i : ι // i ≠ k ∧ i ≠ l}) :
    freeCancelProj d k l u (Finsupp.single i 1) j ∈ W (gr i - gr j.1) := by
  classical
  rw [freeCancelProj_apply_apply]
  refine (W _).sub_mem ?_ ?_
  · by_cases hij : i = j.1
    · subst hij
      simpa [sub_self] using hW_one
    · rw [Finsupp.single_eq_of_ne (Ne.symm hij)]
      exact (W _).zero_mem
  · by_cases hil : i = l
    · subst hil
      have hsmul : Finsupp.single k ((Finsupp.single i (1 : R)) i * (↑u⁻¹ : R)) =
          (↑u⁻¹ : R) • Finsupp.single k (1 : R) := by
        rw [Finsupp.single_eq_same, one_mul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have h1 := hW_mul _ _ _ _ hu_inv (hd_gr k j.1)
      have hdeg : (gr i - gr k - δ) + (gr k - gr j.1 + δ) = gr i - gr j.1 := by abel
      rwa [hdeg] at h1
    · rw [Finsupp.single_eq_of_ne (Ne.symm hil), zero_mul, Finsupp.single_zero, map_zero]
      exact (W _).zero_mem

/-- Grading preservation for Gaussian cancellation: if `W : A → AddSubgroup R` is a multiplicative
family of additive subgroups (`W a * W b ⊆ W (a + b)`), `d` has homogeneous matrix entries
`d(e_i)_j ∈ W (gr i - gr j + δ)`, and the cancelled unit satisfies `u⁻¹ ∈ W (gr l - gr k - δ)`,
then `freeCancelDiff d k l u` preserves the same homogeneity condition. -/
theorem freeCancelDiff_mem_grading {A : Type*} [AddCommGroup A]
    (W : A → AddSubgroup R)
    (hW_mul : ∀ a b x y, x ∈ W a → y ∈ W b → x * y ∈ W (a + b))
    (gr : ι → A) (δ : A) {d : (ι →₀ R) →ₗ[R] (ι →₀ R)}
    (hd_gr : ∀ i j : ι, d (Finsupp.single i 1) j ∈ W (gr i - gr j + δ))
    {k l : ι} {u : Rˣ} (hu_inv : (↑u⁻¹ : R) ∈ W (gr l - gr k - δ))
    (i j : {i : ι // i ≠ k ∧ i ≠ l}) :
    freeCancelDiff d k l u (Finsupp.single i 1) j ∈ W (gr i.1 - gr j.1 + δ) := by
  rw [freeCancelDiff_single_apply]
  refine (W _).sub_mem (hd_gr i.1 j.1) ?_
  have h1 : d (Finsupp.single i.1 1) l * (↑u⁻¹ : R) ∈ W ((gr i.1 - gr l + δ) + (gr l - gr k - δ)) :=
    hW_mul _ _ _ _ (hd_gr i.1 l) hu_inv
  have h2 := hW_mul _ _ _ _ h1 (hd_gr k j.1)
  have hdeg : ((gr i.1 - gr l + δ) + (gr l - gr k - δ)) + (gr k - gr j.1 + δ) =
      gr i.1 - gr j.1 + δ := by
    abel
  rwa [hdeg] at h2

/-- Iterated Gaussian cancellation over a finite index type `ι` with grading preservation: there
exists a finite subset `S : Set ι` (with `Fintype S`), a square-zero endomorphism `d'` of `S →₀ R`,
and a `TauCeti.LinearSpecialContraction d d'` such that `d'` has no off-diagonal unit matrix
entries and preserves any multiplicative subgroup-valued grading `W` whose degree-`a` piece is
closed under taking inverses of units into degree `-a`. -/
theorem exists_reduced_specialContraction_graded [Finite ι]
    {A : Type*} [AddCommGroup A] (W : A → AddSubgroup R)
    (hW_mul : ∀ a b x y, x ∈ W a → y ∈ W b → x * y ∈ W (a + b))
    (hW_unit : ∀ a (u : Rˣ), (u : R) ∈ W a → (↑u⁻¹ : R) ∈ W (-a))
    (gr : ι → A) (δ : A)
    {d : (ι →₀ R) →ₗ[R] (ι →₀ R)} (hd : d ∘ₗ d = 0)
    (hd_gr : ∀ i j : ι, d (Finsupp.single i 1) j ∈ W (gr i - gr j + δ)) :
    ∃ (S : Set ι) (_ : Fintype S) (d' : (S →₀ R) →ₗ[R] (S →₀ R)),
      Nonempty (TauCeti.LinearSpecialContraction d d') ∧
      (∀ i j : S, i ≠ j → ¬ IsUnit (d' (Finsupp.single i 1) j)) ∧
      (∀ i j : S, d' (Finsupp.single i 1) j ∈ W (gr i.1 - gr j.1 + δ)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ (n : ℕ) (S : Set ι) [Fintype S] (dS : (S →₀ R) →ₗ[R] (S →₀ R)),
      Fintype.card S ≤ n → dS ∘ₗ dS = 0 →
      (∀ i j : S, dS (Finsupp.single i 1) j ∈ W (gr i.1 - gr j.1 + δ)) →
      ∃ (T : Set ι) (_ : Fintype T) (d' : (T →₀ R) →ₗ[R] (T →₀ R)),
        Nonempty (TauCeti.LinearSpecialContraction dS d') ∧
        (∀ i j : T, i ≠ j → ¬ IsUnit (d' (Finsupp.single i 1) j)) ∧
        (∀ i j : T, d' (Finsupp.single i 1) j ∈ W (gr i.1 - gr j.1 + δ)) by
    let eTop : (Set.univ : Set ι) ≃ ι := Equiv.Set.univ ι
    let eLin : ((Set.univ : Set ι) →₀ R) ≃ₗ[R] (ι →₀ R) := Finsupp.domLCongr eTop
    let dU : ((Set.univ : Set ι) →₀ R) →ₗ[R] ((Set.univ : Set ι) →₀ R) :=
      eLin.symm.toLinearMap ∘ₗ d ∘ₗ eLin.toLinearMap
    have hdU : dU ∘ₗ dU = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      simp only [dU, comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearMap.zero_apply]
      have hdd := congr($hd (eLin x))
      simp only [comp_apply, LinearMap.zero_apply] at hdd
      rw [hdd, map_zero]
    have hdU_gr : ∀ i j : (Set.univ : Set ι),
        dU (Finsupp.single i 1) j ∈ W (gr i.1 - gr j.1 + δ) := by
      intro i j
      have h1 : eLin (Finsupp.single i 1) = Finsupp.single i.1 1 := by
        simp [eLin, eTop]
      have h2 : ∀ z : ι →₀ R, eLin.symm z j = z j.1 := fun z ↦ by
        change Finsupp.equivMapDomain eTop.symm z j = z j.1
        rw [Finsupp.equivMapDomain_apply]
        rfl
      simp only [dU, comp_apply, LinearEquiv.coe_toLinearMap, h1, h2]
      exact hd_gr i.1 j.1
    obtain ⟨T, hFT, d', ⟨c⟩, hred, hgr⟩ :=
      h (Fintype.card (Set.univ : Set ι)) Set.univ dU le_rfl hdU hdU_gr
    have heq : d ∘ₗ eLin.toLinearMap = eLin.toLinearMap ∘ₗ dU := by
      refine LinearMap.ext fun x ↦ ?_
      simp [dU]
    exact ⟨T, hFT, d', ⟨(TauCeti.LinearSpecialContraction.ofLinearEquiv eLin heq).trans c⟩,
      hred, hgr⟩
  intro n
  induction n with
  | zero =>
    intro S _ dS hcard _ hS_gr
    refine ⟨S, inferInstance, dS, ⟨TauCeti.LinearSpecialContraction.refl dS⟩, ?_, hS_gr⟩
    intro i j hij
    have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact (hij (Subsingleton.elim i j)).elim
  | succ n ih =>
    intro S _ dS hcard hdS hS_gr
    by_cases hex : ∃ k l : S, k ≠ l ∧ IsUnit (dS (Finsupp.single k 1) l)
    · obtain ⟨k, l, hkl, hu_is⟩ := hex
      obtain ⟨u, hu⟩ := hu_is
      have hu' : dS (Finsupp.single k 1) l = u := hu.symm
      have hu_inv : (↑u⁻¹ : R) ∈ W (gr l.1 - gr k.1 - δ) := by
        have hmem : (u : R) ∈ W (gr k.1 - gr l.1 + δ) := hu' ▸ hS_gr k l
        have hneg : -(gr k.1 - gr l.1 + δ) = gr l.1 - gr k.1 - δ := by abel
        simpa only [hneg] using hW_unit _ u hmem
      let c1 : TauCeti.LinearSpecialContraction dS (freeCancelDiff dS k l u) :=
        freeCancelSpecialContraction hdS hkl hu'
      let T : Set ι := {x : ι | x ∈ S ∧ x ≠ k.1 ∧ x ≠ l.1}
      let eSub : T ≃ {i : S // i ≠ k ∧ i ≠ l} :=
        { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2.1 (congrArg Subtype.val h),
            fun h ↦ x.2.2.2 (congrArg Subtype.val h)⟩
          invFun := fun y ↦ ⟨y.1.1, y.1.2, fun h ↦ y.2.1 (Subtype.ext h),
            fun h ↦ y.2.2 (Subtype.ext h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let eLin : (T →₀ R) ≃ₗ[R] ({i : S // i ≠ k ∧ i ≠ l} →₀ R) := Finsupp.domLCongr eSub
      let dT : (T →₀ R) →ₗ[R] (T →₀ R) :=
        eLin.symm.toLinearMap ∘ₗ freeCancelDiff dS k l u ∘ₗ eLin.toLinearMap
      have hd1 : freeCancelDiff dS k l u ∘ₗ freeCancelDiff dS k l u = 0 :=
        freeCancelDiff_comp_self hdS hkl hu'
      have hdT : dT ∘ₗ dT = 0 := by
        refine LinearMap.ext fun x ↦ ?_
        simp only [dT, comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
          LinearMap.zero_apply]
        have hdd := congr($hd1 (eLin x))
        simp only [comp_apply, LinearMap.zero_apply] at hdd
        rw [hdd, map_zero]
      have hdT_gr : ∀ i j : T, dT (Finsupp.single i 1) j ∈ W (gr i.1 - gr j.1 + δ) := by
        intro i j
        have h1 : eLin (Finsupp.single i 1) = Finsupp.single (eSub i) 1 := by simp [eLin]
        have h2 : ∀ z : {i : S // i ≠ k ∧ i ≠ l} →₀ R, eLin.symm z j = z (eSub j) := fun z ↦ by
          change Finsupp.equivMapDomain eSub.symm z j = z (eSub j)
          rw [Finsupp.equivMapDomain_apply]
          simp
        simp only [dT, comp_apply, LinearEquiv.coe_toLinearMap, h1, h2]
        exact freeCancelDiff_mem_grading W hW_mul (fun s : S ↦ gr s.1) δ hS_gr hu_inv
          (eSub i) (eSub j)
      have hcardT : Fintype.card T ≤ n := by
        have hlt : Fintype.card {i : S // i ≠ k ∧ i ≠ l} < Fintype.card S := by
          refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
          intro hsurj
          obtain ⟨⟨x, hx⟩, hxk⟩ := hsurj k
          exact hx.1 hxk
        rw [Fintype.card_congr eSub]
        omega
      obtain ⟨T', hFT', d', ⟨c2⟩, hred, hgr⟩ := ih T dT hcardT hdT hdT_gr
      have heq : freeCancelDiff dS k l u ∘ₗ eLin.toLinearMap = eLin.toLinearMap ∘ₗ dT := by
        refine LinearMap.ext fun x ↦ ?_
        simp [dT]
      refine ⟨T', hFT', d',
        ⟨(c1.trans (TauCeti.LinearSpecialContraction.ofLinearEquiv eLin heq)).trans c2⟩,
        hred, hgr⟩
    · push Not at hex
      exact ⟨S, inferInstance, dS, ⟨TauCeti.LinearSpecialContraction.refl dS⟩, hex, hS_gr⟩

/-- Iterated Gaussian cancellation over a finite index type `ι`: every square-zero endomorphism `d`
of `ι →₀ R` admits a `TauCeti.LinearSpecialContraction` onto a finite subset `S : Set ι` with
differential `d'` having no off-diagonal unit matrix entries. -/
theorem exists_reduced_specialContraction [Finite ι]
    {d : (ι →₀ R) →ₗ[R] (ι →₀ R)} (hd : d ∘ₗ d = 0) :
    ∃ (S : Set ι) (_ : Fintype S) (d' : (S →₀ R) →ₗ[R] (S →₀ R)),
      Nonempty (TauCeti.LinearSpecialContraction d d') ∧
      (∀ i j : S, i ≠ j → ¬ IsUnit (d' (Finsupp.single i 1) j)) := by
  obtain ⟨S, hFS, d', hc, hred, _⟩ :=
    exists_reduced_specialContraction_graded (A := Unit) (W := fun _ ↦ ⊤)
      (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun _ ↦ ()) () hd (fun _ _ ↦ trivial)
  exact ⟨S, hFS, d', hc, hred⟩

/-- Homology equivalence corollary of iterated Gaussian cancellation over a finite index type. -/
theorem exists_reduced_homologyEquiv [Finite ι]
    {d : (ι →₀ R) →ₗ[R] (ι →₀ R)} (hd : d ∘ₗ d = 0) :
    ∃ (S : Set ι) (_ : Fintype S) (d' : (S →₀ R) →ₗ[R] (S →₀ R)) (hd' : d' ∘ₗ d' = 0),
      Nonempty (d.homology hd ≃ₗ[R] d'.homology hd') ∧
      (∀ i j : S, i ≠ j → ¬ IsUnit (d' (Finsupp.single i 1) j)) := by
  obtain ⟨S, hFS, d', ⟨c⟩, hred⟩ := exists_reduced_specialContraction hd
  exact ⟨S, hFS, d', c.dN_comp_dN_eq_zero hd, ⟨c.toHomologyEquiv hd⟩, hred⟩

end FreeCancellation

/-! #### Positive Witness and `k ≠ l` Sharpness Counterexample -/

/-- The acyclic two-generator differential on `Fin 2 →₀ R` sending `e_0 ↦ e_1` and `e_1 ↦ 0`. -/
noncomputable def twoGenAcyclicDiff (R : Type*) [Ring R] :
    (Fin 2 →₀ R) →ₗ[R] (Fin 2 →₀ R) :=
  (Finsupp.lsingle (1 : Fin 2)).comp (Finsupp.lapply (0 : Fin 2))

/-- Pointwise evaluation of `twoGenAcyclicDiff`. -/
@[simp, grind =]
theorem twoGenAcyclicDiff_apply (R : Type*) [Ring R] (x : Fin 2 →₀ R) :
    twoGenAcyclicDiff R x = Finsupp.single (1 : Fin 2) (x 0) :=
  (rfl)

/-- `twoGenAcyclicDiff R` squares to zero. -/
theorem twoGenAcyclicDiff_comp_self (R : Type*) [Ring R] :
    twoGenAcyclicDiff R ∘ₗ twoGenAcyclicDiff R = 0 := by
  refine LinearMap.ext fun x ↦ Finsupp.ext fun j ↦ ?_
  simp

/-- Positive `[Nontrivial]` witness: cancelling the unit entry `(0, 1)` of `twoGenAcyclicDiff R`
contracts `(Fin 2 →₀ R, twoGenAcyclicDiff R)` onto the empty index type and proves that its
homology is subsingleton (acyclic), while the chain module `Fin 2 →₀ R` itself is nontrivial. -/
theorem twoGenAcyclicDiff_cancel_subsingleton (R : Type*) [Ring R] [Nontrivial R] :
    Nontrivial (Fin 2 →₀ R) ∧
      Subsingleton ((twoGenAcyclicDiff R).homology (twoGenAcyclicDiff_comp_self R)) := by
  have hu : twoGenAcyclicDiff R (Finsupp.single (0 : Fin 2) 1) 1 = (1 : Rˣ) := by
    simp
  have hne : (0 : Fin 2) ≠ 1 := by decide
  let e := freeCancelHomologyEquiv (twoGenAcyclicDiff_comp_self R) hne hu
  have hempty : IsEmpty {i : Fin 2 // i ≠ 0 ∧ i ≠ 1} :=
    ⟨fun ⟨i, h0, h1⟩ ↦ by fin_cases i <;> contradiction⟩
  have hsub_dom : Subsingleton ({i : Fin 2 // i ≠ 0 ∧ i ≠ 1} →₀ R) :=
    ⟨fun x y ↦ Finsupp.ext fun i ↦ (hempty.false i).elim⟩
  have hker : Subsingleton
      (LinearMap.ker (freeCancelDiff (twoGenAcyclicDiff R) 0 1 (1 : Rˣ))) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have hsub_hom : Subsingleton
      ((freeCancelDiff (twoGenAcyclicDiff R) 0 1 (1 : Rˣ)).homology
        (freeCancelDiff_comp_self (twoGenAcyclicDiff_comp_self R) hne hu)) :=
    (Submodule.mkQ_surjective _).subsingleton
  refine ⟨⟨Finsupp.single (0 : Fin 2) (1 : R), 0, fun h ↦
    (one_ne_zero : (1 : R) ≠ 0) (by simpa using congr($h (0 : Fin 2)))⟩,
    e.symm.surjective.subsingleton⟩

/-- Sharpness counterexample for `k ≠ l`: over `ZMod 2`, the endomorphism `d` of `Fin 2 →₀ ZMod 2`
sending `e_0 ↦ e_0 + e_1` and `e_1 ↦ e_0 + e_1` satisfies `d ∘ₗ d = 0` and has diagonal unit entry
`d (e_0) 0 = 1`, yet `freeCancelHomotopy 0 0 1` fails the special-contraction condition `h ∘ₗ h = 0`
(its square is nonzero on `e_0`). -/
theorem diagUnitSqZeroDiff_sharpness :
    ∃ d : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 2 →₀ ZMod 2),
      d ∘ₗ d = 0 ∧
      d (Finsupp.single 0 1) 0 = (1 : (ZMod 2)ˣ) ∧
      freeCancelHomotopy (R := ZMod 2) (0 : Fin 2) 0 (1 : (ZMod 2)ˣ) ∘ₗ
        freeCancelHomotopy (R := ZMod 2) (0 : Fin 2) 0 (1 : (ZMod 2)ˣ) ≠ 0 := by
  let v : Fin 2 →₀ ZMod 2 := Finsupp.single 0 1 + Finsupp.single 1 1
  let φ : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.lapply (0 : Fin 2) + Finsupp.lapply (1 : Fin 2)
  let d : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 2 →₀ ZMod 2) := φ.smulRight v
  refine ⟨d, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x ↦ ?_
    have hv01 : φ v = 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simpa [φ, v] using h11
    simp [d, hv01]
  · simp [d, φ, v]
  · intro hsq
    have h0 := congr($hsq (Finsupp.single (0 : Fin 2) (1 : ZMod 2)))
    have h00 := congr($h0 (0 : Fin 2))
    simp at h00

end LinearMap

/-! ### Section 2: Base Change and Quotient-Ideal Differential Modules -/

namespace TauCeti

section TensorAndBaseChange

variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Right-tensoring a `LinearContraction` with an `R`-module `Q` preserves all contraction
identities. -/
noncomputable def LinearContraction.rTensorModule {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (Q : Type*) [AddCommGroup Q] [Module R Q] :
    LinearContraction (dM.rTensor Q) (dN.rTensor Q) where
  incl := c.incl.rTensor Q
  proj := c.proj.rTensor Q
  homotopy := c.homotopy.rTensor Q
  dM_comp_incl := by
    rw [← LinearMap.rTensor_comp, c.dM_comp_incl, LinearMap.rTensor_comp]
  proj_comp_dM := by
    rw [← LinearMap.rTensor_comp, c.proj_comp_dM, LinearMap.rTensor_comp]
  proj_comp_incl := by
    rw [← LinearMap.rTensor_comp, c.proj_comp_incl, LinearMap.rTensor_id]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_add,
      c.dM_comp_homotopy_add_homotopy_comp_dM, LinearMap.rTensor_sub, LinearMap.rTensor_id,
      LinearMap.rTensor_comp]

@[simp, grind =]
theorem LinearContraction.rTensorModule_incl {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (Q : Type*) [AddCommGroup Q] [Module R Q] :
    (c.rTensorModule Q).incl = c.incl.rTensor Q := (rfl)

@[simp, grind =]
theorem LinearContraction.rTensorModule_proj {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (Q : Type*) [AddCommGroup Q] [Module R Q] :
    (c.rTensorModule Q).proj = c.proj.rTensor Q := (rfl)

@[simp, grind =]
theorem LinearContraction.rTensorModule_homotopy {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (Q : Type*) [AddCommGroup Q] [Module R Q] :
    (c.rTensorModule Q).homotopy = c.homotopy.rTensor Q := (rfl)

/-- Right-tensoring a `LinearSpecialContraction` with an `R`-module `Q` preserves all three
annihilation side conditions. -/
noncomputable def LinearSpecialContraction.rTensorModule {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) (Q : Type*) [AddCommGroup Q] [Module R Q] :
    LinearSpecialContraction (dM.rTensor Q) (dN.rTensor Q) where
  __ := c.toLinearContraction.rTensorModule Q
  homotopy_comp_incl := by
    rw [LinearContraction.rTensorModule_homotopy, LinearContraction.rTensorModule_incl,
      ← LinearMap.rTensor_comp, c.homotopy_comp_incl, LinearMap.rTensor_zero]
  proj_comp_homotopy := by
    rw [LinearContraction.rTensorModule_proj, LinearContraction.rTensorModule_homotopy,
      ← LinearMap.rTensor_comp, c.proj_comp_homotopy, LinearMap.rTensor_zero]
  homotopy_comp_homotopy := by
    rw [LinearContraction.rTensorModule_homotopy, ← LinearMap.rTensor_comp,
      c.homotopy_comp_homotopy, LinearMap.rTensor_zero]

/-- Extending scalars of a `LinearContraction` along an `R`-algebra `S` yields an `S`-linear
contraction of `dM.baseChange S` onto `dN.baseChange S`. -/
noncomputable def LinearContraction.baseChange {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (S : Type*) [Ring S] [Algebra R S] :
    LinearContraction (dM.baseChange S) (dN.baseChange S) where
  incl := c.incl.baseChange S
  proj := c.proj.baseChange S
  homotopy := c.homotopy.baseChange S
  dM_comp_incl := by rw [← LinearMap.baseChange_comp, c.dM_comp_incl, LinearMap.baseChange_comp]
  proj_comp_dM := by rw [← LinearMap.baseChange_comp, c.proj_comp_dM, LinearMap.baseChange_comp]
  proj_comp_incl := by rw [← LinearMap.baseChange_comp, c.proj_comp_incl, LinearMap.baseChange_id]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_add,
      c.dM_comp_homotopy_add_homotopy_comp_dM, LinearMap.baseChange_sub, LinearMap.baseChange_id,
      LinearMap.baseChange_comp]

@[simp, grind =]
theorem LinearContraction.baseChange_incl {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (S : Type*) [Ring S] [Algebra R S] :
    (c.baseChange S).incl = c.incl.baseChange S := (rfl)

@[simp, grind =]
theorem LinearContraction.baseChange_proj {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (S : Type*) [Ring S] [Algebra R S] :
    (c.baseChange S).proj = c.proj.baseChange S := (rfl)

@[simp, grind =]
theorem LinearContraction.baseChange_homotopy {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (S : Type*) [Ring S] [Algebra R S] :
    (c.baseChange S).homotopy = c.homotopy.baseChange S := (rfl)

/-- Extending scalars of a `LinearSpecialContraction` along an `R`-algebra `S` preserves all three
annihilation side conditions. -/
noncomputable def LinearSpecialContraction.baseChange {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) (S : Type*) [Ring S] [Algebra R S] :
    LinearSpecialContraction (dM.baseChange S) (dN.baseChange S) where
  __ := c.toLinearContraction.baseChange S
  homotopy_comp_incl := by
    rw [LinearContraction.baseChange_homotopy, LinearContraction.baseChange_incl,
      ← LinearMap.baseChange_comp, c.homotopy_comp_incl, LinearMap.baseChange_zero]
  proj_comp_homotopy := by
    rw [LinearContraction.baseChange_proj, LinearContraction.baseChange_homotopy,
      ← LinearMap.baseChange_comp, c.proj_comp_homotopy, LinearMap.baseChange_zero]
  homotopy_comp_homotopy := by
    rw [LinearContraction.baseChange_homotopy, ← LinearMap.baseChange_comp,
      c.homotopy_comp_homotopy, LinearMap.baseChange_zero]

/-- Base change of a contraction induces an `S`-linear homology equivalence between
`dM.baseChange S` and `dN.baseChange S`. -/
noncomputable def LinearContraction.baseChangeHomologyEquiv {dM : Module.End R M}
    {dN : Module.End R N} (c : LinearContraction dM dN) (hdM : dM ∘ₗ dM = 0)
    (S : Type*) [Ring S] [Algebra R S] :
    (dM.baseChange S).homology
        (by rw [← LinearMap.baseChange_comp, hdM, LinearMap.baseChange_zero]) ≃ₗ[S]
      (dN.baseChange S).homology
        (by rw [← LinearMap.baseChange_comp, c.dN_comp_dN_eq_zero hdM,
          LinearMap.baseChange_zero]) :=
  (c.baseChange S).toHomologyEquiv
    (by rw [← LinearMap.baseChange_comp, hdM, LinearMap.baseChange_zero])

end TensorAndBaseChange

end TauCeti

namespace LinearMap

section FinsuppBaseChange

variable {R ι : Type*} [CommRing R] [DecidableEq ι]

/-- Transport of an `R`-linear endomorphism `d` of `ι →₀ R` to an `S`-linear endomorphism of
`ι →₀ S` along `TensorProduct.finsuppScalarRight R S S ι`. -/
noncomputable def finsuppBaseChange (S : Type*) [Ring S] [Algebra R S]
    (d : (ι →₀ R) →ₗ[R] (ι →₀ R)) : (ι →₀ S) →ₗ[S] (ι →₀ S) :=
  (TensorProduct.finsuppScalarRight R S S ι).toLinearMap ∘ₗ d.baseChange S ∘ₗ
    (TensorProduct.finsuppScalarRight R S S ι).symm.toLinearMap

variable {S : Type*} [Ring S] [Algebra R S]

/-- Definitional expansion of `finsuppBaseChange`. -/
theorem finsuppBaseChange_def (d : (ι →₀ R) →ₗ[R] (ι →₀ R)) :
    finsuppBaseChange S d =
      (TensorProduct.finsuppScalarRight R S S ι).toLinearMap ∘ₗ d.baseChange S ∘ₗ
        (TensorProduct.finsuppScalarRight R S S ι).symm.toLinearMap :=
  (rfl)

/-- Matrix-entry evaluation of `finsuppBaseChange`: the `(i, j)`-entry of `finsuppBaseChange S d`
is `algebraMap R S (d (Finsupp.single i 1) j)`. -/
@[simp, grind =]
theorem finsuppBaseChange_single_apply (d : (ι →₀ R) →ₗ[R] (ι →₀ R)) (i j : ι) :
    finsuppBaseChange S d (Finsupp.single i 1) j = algebraMap R S (d (Finsupp.single i 1) j) := by
  simp [finsuppBaseChange, Algebra.smul_def]

/-- `TensorProduct.finsuppScalarRight R S S ι` intertwines `d.baseChange S` with
`finsuppBaseChange S d`. -/
theorem finsuppScalarRight_comp_baseChange (d : (ι →₀ R) →ₗ[R] (ι →₀ R)) :
    (TensorProduct.finsuppScalarRight R S S ι).toLinearMap ∘ₗ d.baseChange S =
      finsuppBaseChange S d ∘ₗ (TensorProduct.finsuppScalarRight R S S ι).toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  simp [finsuppBaseChange]

/-- Base change of a square-zero endomorphism of `ι →₀ R` to `ι →₀ S` squares to zero. -/
theorem finsuppBaseChange_comp_self {d : (ι →₀ R) →ₗ[R] (ι →₀ R)} (hd : d ∘ₗ d = 0) :
    finsuppBaseChange S d ∘ₗ finsuppBaseChange S d = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  have hdS : d.baseChange S ∘ₗ d.baseChange S = 0 := by
    rw [← LinearMap.baseChange_comp, hd, LinearMap.baseChange_zero]
  simp only [finsuppBaseChange, comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.zero_apply]
  have h := congr($hdS ((TensorProduct.finsuppScalarRight R S S ι).symm x))
  simp only [comp_apply, LinearMap.zero_apply] at h
  rw [h, map_zero]

/-- `S`-linear homology equivalence between `d.baseChange S` on `S ⊗[R] (ι →₀ R)` and
`finsuppBaseChange S d` on `ι →₀ S`. -/
noncomputable def baseChangeHomologyEquivFinsupp {d : (ι →₀ R) →ₗ[R] (ι →₀ R)}
    (hd : d ∘ₗ d = 0) :
    (d.baseChange S).homology
        (by rw [← LinearMap.baseChange_comp, hd, LinearMap.baseChange_zero]) ≃ₗ[S]
      (finsuppBaseChange S d).homology (finsuppBaseChange_comp_self (S := S) hd) :=
  (TensorProduct.finsuppScalarRight R S S ι).homologyEquiv
    (by rw [← LinearMap.baseChange_comp, hd, LinearMap.baseChange_zero])
    (finsuppBaseChange_comp_self (S := S) hd)
    (finsuppScalarRight_comp_baseChange d)

end FinsuppBaseChange

section QuotientSMulHomology

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For any ideal `I : Ideal R` and `R`-linear endomorphism `d` of `M`, the submodule `I • ⊤` is
`d`-stable. -/
theorem ideal_smul_top_le_comap (I : Ideal R) (d : M →ₗ[R] M) :
    (I • (⊤ : Submodule R M)) ≤ (I • (⊤ : Submodule R M)).comap d := by
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
  exact Submodule.smul_mono (le_refl I) le_top

/-- `R`-linear homology equivalence between `d.quotientHomology hd (I • ⊤) _` on `M ⧸ (I • ⊤)` and
`(d.rTensor (R ⧸ I)).homology _` on `M ⊗[R] (R ⧸ I)`. -/
noncomputable def quotientSMulHomologyEquivRTensor {d : M →ₗ[R] M} (hd : d ∘ₗ d = 0)
    (I : Ideal R) :
    d.quotientHomology hd (I • (⊤ : Submodule R M)) (ideal_smul_top_le_comap I d) ≃ₗ[R]
      (d.rTensor (R ⧸ I)).homology (by rw [← LinearMap.rTensor_comp, hd, LinearMap.rTensor_zero]) :=
  (TensorProduct.tensorQuotEquivQuotSMul M I).symm.homologyEquiv
    (d.mapQ_comp_mapQ_eq_zero hd _ _)
    (by rw [← LinearMap.rTensor_comp, hd, LinearMap.rTensor_zero])
    (by
      refine LinearMap.ext fun q ↦ ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp)

/-- `R`-linear homology equivalence between `d.quotientHomology hd (I • ⊤) _` on `M ⧸ (I • ⊤)` and
`(d.lTensor (R ⧸ I)).homology _` on `(R ⧸ I) ⊗[R] M`. -/
noncomputable def quotientSMulHomologyEquivLTensor {d : M →ₗ[R] M} (hd : d ∘ₗ d = 0)
    (I : Ideal R) :
    d.quotientHomology hd (I • (⊤ : Submodule R M)) (ideal_smul_top_le_comap I d) ≃ₗ[R]
      (d.lTensor (R ⧸ I)).homology (by rw [← LinearMap.lTensor_comp, hd, LinearMap.lTensor_zero]) :=
  (TensorProduct.quotTensorEquivQuotSMul M I).symm.homologyEquiv
    (d.mapQ_comp_mapQ_eq_zero hd _ _)
    (by rw [← LinearMap.lTensor_comp, hd, LinearMap.lTensor_zero])
    (by
      refine LinearMap.ext fun q ↦ ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp)

end QuotientSMulHomology

/-! ### Section 3: Ungraded Universal Coefficient Theorem over a PID -/

section BoundariesInclusion

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The inclusion of boundaries `range d` into cycles `ker d` for a square-zero endomorphism
`d : Module.End R M`. -/
def boundariesInclusion {d : Module.End R M} (hd : d ∘ₗ d = 0) :
    LinearMap.range d →ₗ[R] LinearMap.ker d :=
  (LinearMap.range d).subtype.codRestrict (LinearMap.ker d) fun b ↦ by
    obtain ⟨x, hx⟩ := b.2
    rw [LinearMap.mem_ker, Submodule.subtype_apply, ← hx]
    exact congr($hd x)

/-- Definitional evaluation of `boundariesInclusion`. -/
@[simp, grind =]
theorem coe_boundariesInclusion_apply {d : Module.End R M} (hd : d ∘ₗ d = 0)
    (b : LinearMap.range d) :
    ((boundariesInclusion hd b : LinearMap.ker d) : M) = b.1 :=
  (rfl)

/-- `boundariesInclusion hd` is injective. -/
theorem boundariesInclusion_injective {d : Module.End R M} (hd : d ∘ₗ d = 0) :
    Function.Injective (boundariesInclusion hd) := fun _ _ h ↦
  Subtype.ext (congrArg (fun z : LinearMap.ker d ↦ (z : M)) h)

/-- The range of `boundariesInclusion hd` equals `d.boundariesInKer`. -/
theorem range_boundariesInclusion_eq {d : Module.End R M} (hd : d ∘ₗ d = 0) :
    LinearMap.range (boundariesInclusion hd) = d.boundariesInKer := by
  ext z
  simp only [LinearMap.mem_range, mem_boundariesInKer, Subtype.ext_iff,
    coe_boundariesInclusion_apply]
  exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ b.2, fun hz ↦ ⟨⟨z.1, hz⟩, rfl⟩⟩

end BoundariesInclusion

section UngradedUCT

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module.Projective R M]

/-- Splitting equivalence `M ≃ₗ[R] ker d × range d` over a PID, obtained from projectivity of
`range d` (which is free as a submodule of the projective module `M`). -/
noncomputable def splitKerRangeEquiv (d : Module.End R M) :
    M ≃ₗ[R] LinearMap.ker d × LinearMap.range d :=
  let _ : Module.Free R (LinearMap.range d) :=
    (LinearMap.range d).free_of_projective_of_isPrincipalIdealRing
  let _ : Module.Projective R (LinearMap.range d) := Module.Projective.of_free
  have hex : ∃ s : LinearMap.range d →ₗ[R] M, d.rangeRestrict ∘ₗ s = LinearMap.id :=
    Module.projective_lifting_property d.rangeRestrict LinearMap.id d.surjective_rangeRestrict
  let s : LinearMap.range d →ₗ[R] M := Classical.choose hex
  have hs : d.rangeRestrict ∘ₗ s = LinearMap.id := Classical.choose_spec hex
  have hds : ∀ y : LinearMap.range d, d (s y) = y.1 := fun y ↦
    congrArg Subtype.val (congr($hs y))
  LinearEquiv.ofLinearMap
    (((LinearMap.id - s ∘ₗ d.rangeRestrict).codRestrict (LinearMap.ker d) fun x ↦ by
      change d (x - s (d.rangeRestrict x)) = 0
      rw [map_sub, hds]
      exact sub_self (d x)).prod d.rangeRestrict)
    ((LinearMap.ker d).subtype.coprod s)
    (by
      refine LinearMap.ext fun ⟨z, b⟩ ↦ Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · have hsb : d.rangeRestrict (s b) = b := congr($hs b)
        have hz0 : d.rangeRestrict z.1 = 0 := Subtype.ext (LinearMap.mem_ker.mp z.2)
        change (z.1 + s b) - s (d.rangeRestrict (z.1 + s b)) = z.1
        rw [map_add, hz0, hsb, zero_add]
        abel
      · change d (z.1 + s b) = b.1
        rw [map_add, LinearMap.mem_ker.mp z.2, zero_add, hds])
    (by
      refine LinearMap.ext fun x ↦ ?_
      change (x - s (d.rangeRestrict x)) + s (d.rangeRestrict x) = x
      abel)

/-- Evaluation of the second component of `splitKerRangeEquiv d`. -/
@[simp, grind =]
theorem splitKerRangeEquiv_apply_snd (d : Module.End R M) (x : M) :
    ((splitKerRangeEquiv d x).2 : M) = d x :=
  (rfl)

/-- Evaluation of `(splitKerRangeEquiv d).symm` on `(z, 0)`. -/
@[simp, grind =]
theorem splitKerRangeEquiv_symm_apply_zero (d : Module.End R M) (z : LinearMap.ker d) :
    (splitKerRangeEquiv d).symm (z, 0) = z.1 := by
  simp [splitKerRangeEquiv]

private theorem splitKerRangeEquiv_conj_d {d : Module.End R M} (hd : d ∘ₗ d = 0) :
    (splitKerRangeEquiv d).toLinearMap ∘ₗ d ∘ₗ (splitKerRangeEquiv d).symm.toLinearMap =
      (LinearMap.inl R (LinearMap.ker d) (LinearMap.range d)) ∘ₗ
        (boundariesInclusion hd) ∘ₗ (LinearMap.snd R (LinearMap.ker d) (LinearMap.range d)) := by
  refine LinearMap.ext fun ⟨z, b⟩ ↦ ?_
  have hd_val : d ((splitKerRangeEquiv d).symm (z, b)) = b.1 := by
    have h := congrArg (fun p : LinearMap.ker d × LinearMap.range d ↦ p.2.1)
      ((splitKerRangeEquiv d).apply_symm_apply (z, b))
    simpa only [splitKerRangeEquiv_apply_snd] using h
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [comp_apply, LinearEquiv.coe_toLinearMap, hd_val, LinearMap.inl_apply,
      LinearMap.snd_apply, coe_boundariesInclusion_apply]
    have hb_ker : d b.1 = 0 := by
      obtain ⟨w, hw⟩ := b.2
      rw [← hw]
      exact congr($hd w)
    have hb_eq : splitKerRangeEquiv d b.1 = (⟨b.1, hb_ker⟩, 0) := by
      apply (splitKerRangeEquiv d).symm.injective
      rw [LinearEquiv.symm_apply_apply, splitKerRangeEquiv_symm_apply_zero]
    rw [hb_eq]
  · simp only [comp_apply, LinearEquiv.coe_toLinearMap, hd_val, splitKerRangeEquiv_apply_snd,
      LinearMap.inl_apply, LinearMap.snd_apply, ZeroMemClass.coe_zero]
    obtain ⟨w, hw⟩ := b.2
    rw [← hw]
    exact congr($hd w)

/-- Over a PID, `ker d` is a direct summand of the projective module `M`, so tensoring
`(ker d).subtype` with any `R`-module `N` is injective and hence
`ker ((range d).subtype.rTensor N) = ker ((boundariesInclusion hd).rTensor N)`. -/
theorem ker_rTensor_range_subtype_eq {d : Module.End R M} (hd : d ∘ₗ d = 0)
    (N : Type*) [AddCommGroup N] [Module R N] :
    LinearMap.ker ((LinearMap.range d).subtype.rTensor N) =
      LinearMap.ker ((boundariesInclusion hd).rTensor N) := by
  let r : M →ₗ[R] LinearMap.ker d :=
    (LinearMap.fst R (LinearMap.ker d) (LinearMap.range d)).comp
      (splitKerRangeEquiv d).toLinearMap
  have hr : r ∘ₗ (LinearMap.ker d).subtype = LinearMap.id := by
    refine LinearMap.ext fun z ↦ ?_
    have hz : splitKerRangeEquiv d z.1 = (z, 0) := by
      apply (splitKerRangeEquiv d).symm.injective
      rw [LinearEquiv.symm_apply_apply, splitKerRangeEquiv_symm_apply_zero]
    simp [r, hz]
  have hrN : r.rTensor N ∘ₗ (LinearMap.ker d).subtype.rTensor N = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id]
  have hinj : Function.Injective ((LinearMap.ker d).subtype.rTensor N) :=
    Function.LeftInverse.injective (fun x ↦ congr($hrN x))
  have hfac : (LinearMap.range d).subtype = (LinearMap.ker d).subtype ∘ₗ boundariesInclusion hd :=
    rfl
  rw [hfac, LinearMap.rTensor_comp,
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hinj)]

/-- **Ungraded Universal Coefficient Theorem over a PID (kernel form)**: for a square-zero
endomorphism `d` of a projective module `M` over a PID `R` and any `R`-module `N`,
`H(d ⊗ id_N) ≃ₗ[R] (H(d) ⊗_R N) × ker ((range d).subtype ⊗ id_N)`. -/
noncomputable def rTensorHomologyEquivOfPID {d : Module.End R M} (hd : d ∘ₗ d = 0)
    (N : Type*) [AddCommGroup N] [Module R N] :
    (d.rTensor N).homology (by rw [← LinearMap.rTensor_comp, hd, LinearMap.rTensor_zero]) ≃ₗ[R]
      (d.homology hd ⊗[R] N) × LinearMap.ker ((LinearMap.range d).subtype.rTensor N) := by
  let eSplit : M ⊗[R] N ≃ₗ[R] (LinearMap.ker d ⊗[R] N) × (LinearMap.range d ⊗[R] N) :=
    (LinearEquiv.rTensor N (splitKerRangeEquiv d)).trans
      (TensorProduct.prodLeft R R (LinearMap.ker d) (LinearMap.range d) N)
  let ιN : (LinearMap.range d ⊗[R] N) →ₗ[R] (LinearMap.ker d ⊗[R] N) :=
    (boundariesInclusion hd).rTensor N
  let dProd : Module.End R ((LinearMap.ker d ⊗[R] N) × (LinearMap.range d ⊗[R] N)) :=
    (LinearMap.inl R (LinearMap.ker d ⊗[R] N) (LinearMap.range d ⊗[R] N)) ∘ₗ
      ιN ∘ₗ (LinearMap.snd R (LinearMap.ker d ⊗[R] N) (LinearMap.range d ⊗[R] N))
  have hdProd : dProd ∘ₗ dProd = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    simp [dProd]
  have heSplit : eSplit.toLinearMap ∘ₗ d.rTensor N = dProd ∘ₗ eSplit.toLinearMap := by
    apply TensorProduct.ext'
    intro m n
    have hconj := congr($(splitKerRangeEquiv_conj_d hd) (splitKerRangeEquiv d m))
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.inl_apply, LinearMap.snd_apply] at hconj
    change TensorProduct.prodLeft R R _ _ N ((splitKerRangeEquiv d (d m)) ⊗ₜ[R] n) =
      dProd (TensorProduct.prodLeft R R _ _ N ((splitKerRangeEquiv d m) ⊗ₜ[R] n))
    rw [hconj]
    rcases splitKerRangeEquiv d m with ⟨z, b⟩
    simp [dProd, ιN]
  have h1 : (d.rTensor N).homology
        (by rw [← LinearMap.rTensor_comp, hd, LinearMap.rTensor_zero]) ≃ₗ[R]
      dProd.homology hdProd :=
    eSplit.homologyEquiv _ hdProd heSplit
  have hkerProd : LinearMap.ker dProd =
      (⊤ : Submodule R (LinearMap.ker d ⊗[R] N)).prod (LinearMap.ker ιN) := by
    ext ⟨x, y⟩
    simp [dProd, LinearMap.mem_ker, Submodule.mem_prod]
  let eKer : LinearMap.ker dProd ≃ₗ[R] (LinearMap.ker d ⊗[R] N) × LinearMap.ker ιN :=
    (LinearEquiv.ofEq _ _ hkerProd).trans
      (((⊤ : Submodule R _).prodEquiv (LinearMap.ker ιN)).trans
        (LinearEquiv.prodCongr Submodule.topEquiv (LinearEquiv.refl R _)))
  have hmap : dProd.boundariesInKer.map eKer.toLinearMap =
      (LinearMap.range ιN).prod (⊥ : Submodule R (LinearMap.ker ιN)) := by
    ext ⟨x, y⟩
    simp only [Submodule.mem_map, mem_boundariesInKer, LinearMap.mem_range, Submodule.mem_prod,
      Submodule.mem_bot]
    constructor
    · rintro ⟨⟨⟨u, v⟩, huv⟩, ⟨⟨a, b⟩, hab⟩, hxy⟩
      have hu : ιN b = u := congrArg Prod.fst hab
      have hv : (0 : LinearMap.range d ⊗[R] N) = v := congrArg Prod.snd hab
      have hx : u = x := congrArg Prod.fst hxy
      have hy : v = y.1 := congrArg (fun p ↦ p.2.1) hxy
      exact ⟨⟨b, hu.trans hx⟩, Subtype.ext (hy.symm.trans hv.symm)⟩
    · rintro ⟨⟨b, rfl⟩, rfl⟩
      refine ⟨⟨(ιN b, 0), by simp [dProd]⟩, ⟨(0, b), rfl⟩, ?_⟩
      exact Prod.ext rfl (Subtype.ext rfl)
  let h2 : dProd.homology hdProd ≃ₗ[R]
      ((LinearMap.ker d ⊗[R] N) ⧸ LinearMap.range ιN) × (LinearMap.ker ιN ⧸ (⊥ : Submodule R _)) :=
    (Submodule.Quotient.equiv _ _ eKer hmap).trans (Submodule.quotientProdEquiv _ _)
  let hCoker : ((LinearMap.ker d ⊗[R] N) ⧸ LinearMap.range ιN) ≃ₗ[R] (d.homology hd ⊗[R] N) :=
    ((boundariesInclusion hd).rTensorCokerEquiv N).trans
      (LinearEquiv.rTensor N
        (Submodule.quotEquivOfEq _ _ (range_boundariesInclusion_eq hd)))
  let hBot : (LinearMap.ker ιN ⧸ (⊥ : Submodule R _)) ≃ₗ[R]
      LinearMap.ker ((LinearMap.range d).subtype.rTensor N) :=
    (Submodule.quotEquivOfEqBot _ rfl).trans
      (LinearEquiv.ofEq _ _ (ker_rTensor_range_subtype_eq hd N).symm)
  exact h1.trans (h2.trans (LinearEquiv.prodCongr hCoker hBot))

end UngradedUCT

section UngradedUCTTor

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {M : Type u} [AddCommGroup M] [Module R M] [Module.Projective R M]

/-- Over a PID, `Tor₁^R(N, H(d))` is canonically isomorphic in `ModuleCat R` to
`ker ((range d).subtype.rTensor N)`. -/
noncomputable def torOneIsoKerRTensorRangeSubtype {d : Module.End R M} (hd : d ∘ₗ d = 0)
    (N : Type u) [AddCommGroup N] [Module R N] :
    ((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R N)).obj
        (ModuleCat.of R (d.homology hd)) ≅
      ModuleCat.of R (LinearMap.ker ((LinearMap.range d).subtype.rTensor N)) :=
  let _ : Module.Free R (LinearMap.range d) :=
    (LinearMap.range d).free_of_projective_of_isPrincipalIdealRing
  let _ : Module.Free R (LinearMap.ker d) :=
    (LinearMap.ker d).free_of_projective_of_isPrincipalIdealRing
  let _ : Module.Projective R (LinearMap.range d) := Module.Projective.of_free
  let _ : Module.Projective R (LinearMap.ker d) := Module.Projective.of_free
  let eHom : d.homology hd ≃ₗ[R]
      LinearMap.ker d ⧸ LinearMap.range (boundariesInclusion hd) :=
    Submodule.quotEquivOfEq _ _ (range_boundariesInclusion_eq hd).symm
  ((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R N)).mapIso eHom.toModuleIso ≪≫
    (boundariesInclusion hd).torOneIsoKerRTensor (boundariesInclusion_injective hd) N ≪≫
    (LinearEquiv.ofEq _ _ (ker_rTensor_range_subtype_eq hd N).symm).toModuleIso

/-- **Ungraded Universal Coefficient Theorem over a PID (`Tor₁` form)**: for a square-zero
endomorphism `d` of a projective module `M` over a PID `R` and any `R`-module `N`,
`H(d ⊗ id_N) ≃ₗ[R] (H(d) ⊗_R N) × Tor₁^R(N, H(d))`. -/
noncomputable def rTensorHomologyEquivProdTorOneOfPID {d : Module.End R M} (hd : d ∘ₗ d = 0)
    (N : Type u) [AddCommGroup N] [Module R N] :
    (d.rTensor N).homology (by rw [← LinearMap.rTensor_comp, hd, LinearMap.rTensor_zero]) ≃ₗ[R]
      (d.homology hd ⊗[R] N) ×
        (((CategoryTheory.Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R N)).obj
          (ModuleCat.of R (d.homology hd))) :=
  (rTensorHomologyEquivOfPID hd N).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl R _)
      (torOneIsoKerRTensorRangeSubtype hd N).symm.toLinearEquiv)

end UngradedUCTTor

end LinearMap

/-! ### Section 4: Cyclic `k[X] ⧸ (X^a)` Tensor, `Tor₁`, and Rank Formulas -/

namespace Ideal

section QuotTensorQuot

variable {R : Type*} [CommRing R]

/-- Canonical `R`-linear equivalence `(R ⧸ I) ⊗[R] (R ⧸ J) ≃ₗ[R] R ⧸ (I ⊔ J)` sending
`Ideal.Quotient.mk I a ⊗ₜ Ideal.Quotient.mk J b ↦ Ideal.Quotient.mk (I ⊔ J) (a * b)`. -/
noncomputable def quotTensorQuotEquiv (I J : Ideal R) :
    (R ⧸ I) ⊗[R] (R ⧸ J) ≃ₗ[R] R ⧸ (I ⊔ J) :=
  let bil : R →ₗ[R] R →ₗ[R] R ⧸ (I ⊔ J) :=
    LinearMap.mk₂ R (fun a b ↦ Ideal.Quotient.mk (I ⊔ J) (a * b))
      (fun a₁ a₂ b ↦ by rw [add_mul, map_add])
      (fun r a b ↦ by
        rw [smul_eq_mul, mul_assoc, map_mul]
        rfl)
      (fun a b₁ b₂ ↦ by rw [mul_add, map_add])
      (fun r a b ↦ by
        rw [smul_eq_mul, mul_left_comm, map_mul]
        rfl)
  let bilJ : R →ₗ[R] (R ⧸ J) →ₗ[R] R ⧸ (I ⊔ J) :=
    { toFun := fun a ↦ J.liftQ (bil a) fun b hb ↦ by
        rw [LinearMap.mem_ker]
        change Ideal.Quotient.mk (I ⊔ J) (a * b) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_left (I ⊔ J) a (Ideal.mem_sup_right hb)
      map_add' := fun a₁ a₂ ↦ by
        refine LinearMap.ext fun y ↦ ?_
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk (I ⊔ J) ((a₁ + a₂) * b) =
          Ideal.Quotient.mk (I ⊔ J) (a₁ * b) + Ideal.Quotient.mk (I ⊔ J) (a₂ * b)
        rw [add_mul, map_add]
      map_smul' := fun r a ↦ by
        refine LinearMap.ext fun y ↦ ?_
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk (I ⊔ J) ((r * a) * b) =
          r • Ideal.Quotient.mk (I ⊔ J) (a * b)
        rw [mul_assoc, map_mul]
        rfl }
  let fwd : (R ⧸ I) ⊗[R] (R ⧸ J) →ₗ[R] R ⧸ (I ⊔ J) :=
    TensorProduct.lift <| I.liftQ bilJ fun a ha ↦ by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (I ⊔ J) (a * b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right b (I ⊔ J) (Ideal.mem_sup_left ha)
  let invBase : R →ₗ[R] (R ⧸ I) ⊗[R] (R ⧸ J) :=
    (LinearMap.toSpanSingleton R ((R ⧸ I) ⊗[R] (R ⧸ J)) ((1 : R ⧸ I) ⊗ₜ[R] (1 : R ⧸ J)))
  let inv : (R ⧸ (I ⊔ J)) →ₗ[R] (R ⧸ I) ⊗[R] (R ⧸ J) :=
    (I ⊔ J).liftQ invBase fun r hr ↦ by
      rw [LinearMap.mem_ker]
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hr
      simp only [invBase, LinearMap.toSpanSingleton_apply, add_smul]
      have ha0 : a • ((1 : R ⧸ I) ⊗ₜ[R] (1 : R ⧸ J)) = 0 := by
        rw [TensorProduct.smul_tmul']
        have h1 : a • (1 : R ⧸ I) = 0 := by
          change Ideal.Quotient.mk I (a * 1) = 0
          rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
          exact ha
        rw [h1, TensorProduct.zero_tmul]
      have hb0 : b • ((1 : R ⧸ I) ⊗ₜ[R] (1 : R ⧸ J)) = 0 := by
        rw [← TensorProduct.tmul_smul]
        have h1 : b • (1 : R ⧸ J) = 0 := by
          change Ideal.Quotient.mk J (b * 1) = 0
          rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
          exact hb
        rw [h1, TensorProduct.tmul_zero]
      rw [ha0, hb0, add_zero]
  LinearEquiv.ofLinearMap fwd inv
    (by
      refine LinearMap.ext fun q ↦ ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      change fwd (r • ((1 : R ⧸ I) ⊗ₜ[R] (1 : R ⧸ J))) = Ideal.Quotient.mk (I ⊔ J) r
      rw [map_smul]
      change r • Ideal.Quotient.mk (I ⊔ J) (1 * 1) = Ideal.Quotient.mk (I ⊔ J) r
      rw [mul_one]
      change Ideal.Quotient.mk (I ⊔ J) (r * 1) = Ideal.Quotient.mk (I ⊔ J) r
      rw [mul_one])
    (by
      apply TensorProduct.ext'
      intro x y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change (a * b) • ((1 : R ⧸ I) ⊗ₜ[R] (1 : R ⧸ J)) =
        Ideal.Quotient.mk I a ⊗ₜ[R] Ideal.Quotient.mk J b
      rw [mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      congr 1
      · change Ideal.Quotient.mk I (a * 1) = Ideal.Quotient.mk I a
        rw [mul_one]
      · change Ideal.Quotient.mk J (b * 1) = Ideal.Quotient.mk J b
        rw [mul_one])

/-- Action of `Ideal.quotTensorQuotEquiv` on pure tensors. -/
@[simp, grind =]
theorem quotTensorQuotEquiv_tmul (I J : Ideal R) (a b : R) :
    quotTensorQuotEquiv I J (Ideal.Quotient.mk I a ⊗ₜ[R] Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk (I ⊔ J) (a * b) :=
  (rfl)

/-- Action of `(Ideal.quotTensorQuotEquiv I J).symm` on quotient classes. -/
@[simp, grind =]
theorem quotTensorQuotEquiv_symm_mk (I J : Ideal R) (r : R) :
    (quotTensorQuotEquiv I J).symm (Ideal.Quotient.mk (I ⊔ J) r) =
      Ideal.Quotient.mk I r ⊗ₜ[R] (1 : R ⧸ J) := by
  apply (quotTensorQuotEquiv I J).injective
  rw [LinearEquiv.apply_symm_apply, ← map_one (Ideal.Quotient.mk J), quotTensorQuotEquiv_tmul,
    mul_one]

end QuotTensorQuot

end Ideal

namespace Polynomial

section CyclicXPow

variable {R : Type*} [CommRing R]

/-- The supremum of principal ideals `(X^a)` and `(X^b)` in `R[X]` equals `(X^(min a b))`. -/
theorem span_X_pow_sup_span_X_pow (a b : ℕ) :
    Ideal.span {(X : R[X]) ^ a} ⊔ Ideal.span {(X : R[X]) ^ b} =
      Ideal.span {(X : R[X]) ^ min a b} := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, sup_eq_left, Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow X hab
  · rw [min_eq_right hba, sup_eq_right, Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow X hba

/-- Canonical `R[X]`-linear equivalence
`(R[X] ⧸ (X^a)) ⊗[R[X]] (R[X] ⧸ (X^b)) ≃ₗ[R[X]] R[X] ⧸ (X^(min a b))`. -/
noncomputable def quotientXPowTensorEquiv (a b : ℕ) :
    (R[X] ⧸ Ideal.span {(X : R[X]) ^ a}) ⊗[R[X]] (R[X] ⧸ Ideal.span {(X : R[X]) ^ b}) ≃ₗ[R[X]]
      R[X] ⧸ Ideal.span {(X : R[X]) ^ min a b} :=
  (Ideal.quotTensorQuotEquiv (Ideal.span {(X : R[X]) ^ a}) (Ideal.span {(X : R[X]) ^ b})).trans
    (Submodule.quotEquivOfEq _ _ (span_X_pow_sup_span_X_pow a b))

/-- Action of `quotientXPowTensorEquiv` on pure tensors. -/
@[simp, grind =]
theorem quotientXPowTensorEquiv_tmul (a b : ℕ) (p q : R[X]) :
    quotientXPowTensorEquiv a b
        (Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ a}) p ⊗ₜ[R[X]]
          Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ b}) q) =
      Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ min a b}) (p * q) := by
  simp only [quotientXPowTensorEquiv, LinearEquiv.trans_apply, Ideal.quotTensorQuotEquiv_tmul]
  rfl

/-- Kernel of multiplication by `X^a` on `R[X] ⧸ (X^n)` is `R[X]`-linearly equivalent to
`R[X] ⧸ (X^(min a n))` (valid over any commutative ring `R`). -/
noncomputable def kerMulXPowQuotientEquiv (a n : ℕ) :
    LinearMap.ker
        ((LinearMap.mulLeft R[X] ((X : R[X]) ^ a)).rTensor
          (R[X] ⧸ Ideal.span {(X : R[X]) ^ n})) ≃ₗ[R[X]]
      R[X] ⧸ Ideal.span {(X : R[X]) ^ min a n} := by
  let N := R[X] ⧸ Ideal.span {(X : R[X]) ^ n}
  let mulXa : N →ₗ[R[X]] N := LinearMap.lsmul R[X] N ((X : R[X]) ^ a)
  let eLid : R[X] ⊗[R[X]] N ≃ₗ[R[X]] N := TensorProduct.lid R[X] N
  have heLid : eLid.toLinearMap ∘ₗ (LinearMap.mulLeft R[X] ((X : R[X]) ^ a)).rTensor N =
      mulXa ∘ₗ eLid.toLinearMap := by
    apply TensorProduct.ext'
    intro p x
    simp only [eLid, mulXa, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, TensorProduct.lid_tmul,
      LinearMap.lsmul_apply, mul_smul]
  let eKer1 : LinearMap.ker ((LinearMap.mulLeft R[X] ((X : R[X]) ^ a)).rTensor N) ≃ₗ[R[X]]
      LinearMap.ker mulXa :=
    LinearEquiv.ofLinearMap
      ((eLid.toLinearMap.comp (LinearMap.ker _).subtype).codRestrict _ fun z ↦ by
        have h := congr($heLid z.1)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.mem_ker.mp z.2,
          map_zero] at h
        exact h.symm)
      ((eLid.symm.toLinearMap.comp (LinearMap.ker _).subtype).codRestrict _ fun z ↦ by
        apply eLid.injective
        have h := congr($heLid (eLid.symm z.1))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
          LinearMap.mem_ker.mp z.2] at h
        simpa [map_zero] using h)
      (by refine LinearMap.ext fun z ↦ Subtype.ext (eLid.apply_symm_apply z.1))
      (by refine LinearMap.ext fun z ↦ Subtype.ext (eLid.symm_apply_apply z.1))
  let φ : R[X] →ₗ[R[X]] LinearMap.ker mulXa :=
    ((Ideal.Quotient.mkₐ R[X] (Ideal.span {(X : R[X]) ^ n})).toLinearMap.comp
      (LinearMap.mulLeft R[X] ((X : R[X]) ^ (n - min a n)))).codRestrict _ fun p ↦ by
      rw [LinearMap.mem_ker]
      change (X : R[X]) ^ a •
        Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ n}) ((X : R[X]) ^ (n - min a n) * p) = 0
      change Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ n})
        ((X : R[X]) ^ a * ((X : R[X]) ^ (n - min a n) * p)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← mul_assoc, ← pow_add]
      exact dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) p
  have hkerφ : LinearMap.ker φ = Ideal.span {(X : R[X]) ^ min a n} := by
    ext p
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ n}) ((X : R[X]) ^ (n - min a n) * p) = 0 ↔
      p ∈ Ideal.span {(X : R[X]) ^ min a n}
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    have hpow : (X : R[X]) ^ n = (X : R[X]) ^ (n - min a n) * (X : R[X]) ^ min a n := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hreg : IsRegular ((X : R[X]) ^ (n - min a n)) := (monic_X_pow _).isRegular
      exact hreg.left (show (X : R[X]) ^ (n - min a n) * p =
        (X : R[X]) ^ (n - min a n) * ((X : R[X]) ^ min a n * q) by rw [← mul_assoc, hq])
    · rintro ⟨q, rfl⟩
      exact ⟨q, by ring⟩
  have hsurjφ : Function.Surjective φ := by
    intro ⟨y, hy⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker] at hy
    change Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ n}) ((X : R[X]) ^ a * p) = 0 at hy
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy
    obtain ⟨q, hq⟩ := hy
    have hdvd : (X : R[X]) ^ (n - min a n) ∣ p := by
      have hmin : (X : R[X]) ^ a * p =
          (X : R[X]) ^ min a n * ((X : R[X]) ^ (n - min a n) * q) := by
        rw [← mul_assoc, ← pow_add, show min a n + (n - min a n) = n by omega, hq]
      have ha_split : (X : R[X]) ^ a = (X : R[X]) ^ min a n * (X : R[X]) ^ (a - min a n) := by
        rw [← pow_add]
        congr 1
        omega
      rw [ha_split, mul_assoc] at hmin
      have hcancel : (X : R[X]) ^ (a - min a n) * p = (X : R[X]) ^ (n - min a n) * q :=
        (monic_X_pow (R := R) (min a n)).isRegular.left hmin
      rcases le_total a n with han | hna
      · have h0 : a - min a n = 0 := by omega
        rw [h0, pow_zero, one_mul] at hcancel
        exact ⟨q, hcancel⟩
      · have h0 : n - min a n = 0 := by omega
        rw [h0, pow_zero]
        exact one_dvd p
    obtain ⟨r, hr⟩ := hdvd
    refine ⟨r, Subtype.ext ?_⟩
    change Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ n}) ((X : R[X]) ^ (n - min a n) * r) =
      Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ n}) p
    rw [hr]
  let eKer2 : (R[X] ⧸ Ideal.span {(X : R[X]) ^ min a n}) ≃ₗ[R[X]] LinearMap.ker mulXa :=
    (Submodule.quotEquivOfEq _ _ hkerφ.symm).trans (φ.quotKerEquivOfSurjective hsurjφ)
  exact eKer1.trans eKer2.symm

/-- Over any nontrivial commutative ring `R`, the `R`-rank of `R[X] ⧸ (X^m)` equals `m`. -/
theorem finrank_quotient_span_X_pow [Nontrivial R] (m : ℕ) :
    Module.finrank R (R[X] ⧸ Ideal.span {(X : R[X]) ^ m}) = m := by
  have hm : ((X : R[X]) ^ m).Monic := monic_X_pow m
  let b : Module.Basis (Fin ((X : R[X]) ^ m).natDegree) R (R[X] ⧸ Ideal.span {(X : R[X]) ^ m}) :=
    (AdjoinRoot.powerBasis' hm).basis
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, natDegree_X_pow]

end CyclicXPow

section CyclicXPowTor

variable {R : Type u} [CommRing R]

/-- For any commutative ring `R` and `a, n : ℕ`, `Tor₁^{R[X]}(R[X] ⧸ (X^n), R[X] ⧸ (X^a))` is
`R[X]`-linearly equivalent to `R[X] ⧸ (X^(min a n))`. -/
noncomputable def torOneQuotientXPowEquiv (a n : ℕ) :
    (((CategoryTheory.Tor (ModuleCat.{u} R[X]) 1).obj
        (ModuleCat.of R[X] (R[X] ⧸ Ideal.span {(X : R[X]) ^ n}))).obj
      (ModuleCat.of R[X] (R[X] ⧸ Ideal.span {(X : R[X]) ^ a}))) ≃ₗ[R[X]]
      R[X] ⧸ Ideal.span {(X : R[X]) ^ min a n} := by
  let d : R[X] →ₗ[R[X]] R[X] := LinearMap.mulLeft R[X] ((X : R[X]) ^ a)
  have hd_inj : Function.Injective d := fun p q hpq ↦
    (monic_X_pow (R := R) a).isRegular.left hpq
  have hrange : LinearMap.range d = Ideal.span {(X : R[X]) ^ a} := by
    ext p
    simp [d, LinearMap.mem_range, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right, eq_comm]
  let eQuot : (R[X] ⧸ Ideal.span {(X : R[X]) ^ a}) ≃ₗ[R[X]] (R[X] ⧸ LinearMap.range d) :=
    Submodule.quotEquivOfEq _ _ hrange.symm
  let eIso :=
    ((CategoryTheory.Tor (ModuleCat.{u} R[X]) 1).obj
        (ModuleCat.of R[X] (R[X] ⧸ Ideal.span {(X : R[X]) ^ n}))).mapIso eQuot.toModuleIso ≪≫
      d.torOneIsoKerRTensor hd_inj (R[X] ⧸ Ideal.span {(X : R[X]) ^ n})
  exact eIso.toLinearEquiv.trans (kerMulXPowQuotientEquiv a n)

/-- Vanishing of `Tor₁^{R[X]}(N, R[X])` for any `R[X]`-module `N`, since `R[X]` is projective. -/
theorem isZero_torOne_self (N : Type u) [AddCommGroup N] [Module R[X] N] :
    Limits.IsZero (((CategoryTheory.Tor (ModuleCat.{u} R[X]) 1).obj (ModuleCat.of R[X] N)).obj
      (ModuleCat.of R[X] R[X])) := by
  have : CategoryTheory.Projective (ModuleCat.of R[X] R[X]) :=
    (ModuleCat.of R[X] R[X]).projective_of_categoryTheory_projective
  exact CategoryTheory.isZero_Tor_succ_of_projective (C := ModuleCat.{u} R[X])
    (ModuleCat.of R[X] N) (ModuleCat.of R[X] R[X]) 0

end CyclicXPowTor

end Polynomial

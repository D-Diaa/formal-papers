/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.InformationTheory.ConstacyclicQMDS.ExtendedGRS
public import PaperLib.InformationTheory.ConstacyclicQMDS.GaloisDescent

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Block
import PaperLib.FieldTheory.Finite.IrreducibleCount

/-!
# Hermitian Self-Orthogonality Criteria and Obstructions for GRS and Extended GRS Codes

This module establishes general criteria, constructions, and obstructions for Hermitian
self-orthogonality of standard and projectively extended Generalized Reed–Solomon codes over a
quadratic finite-field extension `(E, σ)` (`FiniteField.IsQuadraticInvolution`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Norm-lift criteria and Frobenius degree bounds**
   (`PaperLib.InformationTheory.grsCode_le_galoisDual_of_deg_le`,
   `PaperLib.InformationTheory.extGrsCode_le_galoisDual_of_deg_eq`): sufficient conditions reducing
   Hermitian self-orthogonality of `grsCode α v k` and `extGrsCode α v k` to fixed-subfield kernel
   vectors of `vandermondeCheck α` and `extVandermondeCheck α`.
2. **Root-of-`X^n - X` exponent-set criterion and affine-coset row equivalence**
   (`PaperLib.InformationTheory.codeMap_grsCode_le_of_pow_eq_self`,
   `PaperLib.InformationTheory.isRowEquivalent_vandermondeCheck_add_const`).
3. **Rootless polynomial-multiplier construction at length `q^2 + 1` and base-`q` Vandermonde
   obstruction at length `q^2`**
   (`PaperLib.InformationTheory.extGrsCode_polyMultiplier_le_galoisDual`,
   `PaperLib.InformationTheory.exists_extGrsCode_le_galoisDual_card_add_one`,
   `PaperLib.InformationTheory.not_grsCode_le_galoisDual_of_card_eq_sq`).

## Main definitions

* `PaperLib.InformationTheory.unitsMap`: coordinatewise conjugation of `v : ι → Rˣ` under `σ`.
* `PaperLib.InformationTheory.frobeniusLiftPoly`: twisted Frobenius polynomial lift
  `∑ s ∈ range m, C (σ (R.coeff s)) * X ^ (q * s)`.
* `PaperLib.InformationTheory.polyExtMultiplier`: extended column multiplier family evaluating a
  rootless polynomial `P : E[X]` at `Option.some a` and `1` at `Option.none`.

## Main results

* `PaperLib.InformationTheory.exists_units_mul_map_eq_of_fixedField`
* `PaperLib.InformationTheory.grsCode_le_galoisDual_of_vandermondeCheck`,
  `PaperLib.InformationTheory.grsCode_le_galoisDual_of_deg_le`
* `PaperLib.InformationTheory.extGrsCode_le_galoisDual_of_extVandermondeCheck`,
  `PaperLib.InformationTheory.extGrsCode_le_galoisDual_of_deg_eq`
* `PaperLib.InformationTheory.codeMap_grsCode_le_of_pow_eq_self`
* `PaperLib.InformationTheory.isRowEquivalent_vandermondeCheck_add_const`
* `PaperLib.InformationTheory.extGrsCode_polyMultiplier_le_galoisDual`,
  `PaperLib.InformationTheory.exists_extGrsCode_le_galoisDual_card_add_one`
* `PaperLib.InformationTheory.not_grsCode_le_galoisDual_of_card_eq_sq`

## References

* E. M. Rains, *Nonbinary quantum codes*, *IEEE Trans. Inf. Theory* 45(6), 1827–1832, 1999,
  doi:10.1109/18.782103.
* A. Ketkar, A. Klappenecker, S. Kumar, and P. K. Sarvepalli, *Nonbinary Stabilizer Codes Over
  Finite Fields*, *IEEE Trans. Inf. Theory* 52(11), 4892–4914, 2006, doi:10.1109/tit.2006.883612.
* W. Fang and F.-W. Fu, *New Constructions of MDS Euclidean Self-Dual Codes From GRS Codes and
  Extended GRS Codes*, *IEEE Trans. Inf. Theory* 65(9), 5574–5579, 2019,
  doi:10.1109/tit.2019.2916367.
* R. Lidl and H. Niederreiter, *Finite Fields*, Cambridge University Press, 1996,
  doi:10.1017/cbo9780511525926.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  Amsterdam, 1977, ISBN 0-444-85193-3.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  Cambridge, 2003, ISBN 978-0-521-78280-7.

## Tags

coding theory, Hermitian self-orthogonal code, generalized Reed–Solomon code, extended GRS code,
Galois descent
-/

public section

open Finset Matrix Polynomial

namespace PaperLib.InformationTheory

open TauCeti

section UnitsAndFrobeniusLift

/-- Image of `v : ι → Rˣ` under a ring automorphism `σ : R ≃+* R`. -/
def unitsMap {R ι : Type*} [Semiring R] (σ : R ≃+* R) (v : ι → Rˣ) : ι → Rˣ :=
  fun i ↦ Units.map σ.toMonoidHom (v i)

/-- Pointwise evaluation of `unitsMap σ v i`. -/
theorem unitsMap_apply {R ι : Type*} [Semiring R] (σ : R ≃+* R) (v : ι → Rˣ) (i : ι) :
    unitsMap σ v i = Units.map σ.toMonoidHom (v i) :=
  (rfl)

/-- Coercion of `unitsMap σ v i` is `σ (v i : R)`. -/
@[simp, grind =]
theorem coe_unitsMap {R ι : Type*} [Semiring R] (σ : R ≃+* R) (v : ι → Rˣ) (i : ι) :
    (unitsMap σ v i : R) = σ (v i : R) :=
  (rfl)

/-- Over a finite field `E` with quadratic involution `σ`, every nowhere-zero tuple `c` in the
fixed subfield lifts to `v : ι → Eˣ` satisfying `(v i : E) * σ (v i : E) = (c i : E)`. -/
theorem exists_units_mul_map_eq_of_fixedField {E ι : Type*} [Field E] [Finite E] (σ : E ≃+* E)
    [FiniteField.IsQuadraticInvolution (σ : E →+* E)]
    (c : ι → (σ : E →+* E).eqLocusField (RingHom.id E)) (hc : ∀ i, c i ≠ 0) :
    ∃ v : ι → Eˣ, ∀ i : ι, (v i : E) * σ (v i : E) = (c i : E) ∧
      (v i : E) ^ (Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) + 1) = (c i : E) := by
  have hex : ∀ i : ι, ∃ u : Eˣ, (u : E) * σ (u : E) = (c i : E) := by
    intro i
    obtain ⟨x, hx⟩ := FiniteField.IsQuadraticInvolution.relNorm_surjective (σ := (σ : E →+* E))
      (c i)
    have hx_ne : x ≠ 0 := by
      intro hx0
      apply hc i
      rw [← hx, hx0, map_zero]
    exact ⟨Units.mk0 x hx_ne, congrArg Subtype.val hx⟩
  choose v hv using hex
  refine ⟨v, fun i ↦ ⟨hv i, ?_⟩⟩
  rw [pow_succ, ← FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField
    (σ := (σ : E →+* E)) (v i : E), RingEquiv.coe_toRingHom, mul_comm, hv i]

/-- Twisted Frobenius polynomial lift `∑ s ∈ range m, C (σ (R.coeff s)) * X ^ (q * s)` evaluating to
`σ (R.eval a)` on every element `a : E` when `R.natDegree < m`. -/
noncomputable def frobeniusLiftPoly {E : Type*} [Field E] (σ : E ≃+* E)
    (m : ℕ) (R : E[X]) : E[X] :=
  ∑ s ∈ range m,
    Polynomial.C (σ (R.coeff s)) *
      X ^ (Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) * s)

/-- Evaluation of `frobeniusLiftPoly σ m R` equals `σ (R.eval a)` when `R.natDegree < m`. -/
theorem frobeniusLiftPoly_eval {E : Type*} [Field E] [Finite E] (σ : E ≃+* E)
    [FiniteField.IsQuadraticInvolution (σ : E →+* E)] {m : ℕ} {R : E[X]} (hR : R.natDegree < m)
    (a : E) :
    (frobeniusLiftPoly σ m R).eval a = σ (R.eval a) := by
  rw [Polynomial.eval_eq_sum_range' hR a, map_sum]
  dsimp only [frobeniusLiftPoly]
  rw [show Polynomial.eval a = Polynomial.evalRingHom a from rfl, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, map_mul, map_pow]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hσa : σ a = a ^ Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) :=
    FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField (σ := (σ : E →+* E)) a
  rw [hσa, ← pow_mul]

/-- Degree bound and top coefficient of `frobeniusLiftPoly σ m R` when `1 ≤ m`. -/
theorem frobeniusLiftPoly_mem_degreeLT_and_coeff {E : Type*} [Field E] [Finite E] (σ : E ≃+* E)
    {m : ℕ} (hm : 1 ≤ m) (R : E[X]) :
    frobeniusLiftPoly σ m R ∈
      Polynomial.degreeLT E
        (Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) * (m - 1) + 1) ∧
    (frobeniusLiftPoly σ m R).coeff
        (Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) * (m - 1)) =
      σ (R.coeff (m - 1)) := by
  set q := Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E))
  have hq_pos : 0 < q := lt_trans zero_lt_one
    (FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := (σ : E →+* E)))
  constructor
  · rw [Polynomial.mem_degreeLT]
    dsimp only [frobeniusLiftPoly]
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro ⟨s, hs⟩ _
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact_mod_cast Nat.lt_succ_of_le (Nat.mul_le_mul_left q (by omega))
  · have hsum_coeff : (frobeniusLiftPoly σ m R).coeff (q * (m - 1)) =
        ∑ s ∈ range m, (Polynomial.C (σ (R.coeff s)) * X ^ (q * s)).coeff (q * (m - 1)) := by
      dsimp only [frobeniusLiftPoly]
      exact map_sum (Polynomial.lcoeff E (q * (m - 1)))
        (fun s ↦ Polynomial.C (σ (R.coeff s)) * X ^ (q * s)) (range m)
    rw [hsum_coeff, Finset.sum_eq_single_of_mem (m - 1) (Finset.mem_range.mpr (by omega))]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro s _ hs_ne
      have hne_mul : q * (m - 1) ≠ q * s :=
        fun h ↦ hs_ne ((Nat.mul_right_inj hq_pos.ne').mp h).symm
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne_mul, ↓reduceIte, mul_zero]

/-- Frobenius degree inclusion `codeMap σ (grsCode α v k) ≤ grsCode α (unitsMap σ v) (q(k-1)+1)`
for `1 ≤ k`. -/
theorem codeMap_grsCode_le_grsCode_pow {E ι : Type*} [Field E] [Finite E] (σ : E ≃+* E)
    [FiniteField.IsQuadraticInvolution (σ : E →+* E)] (α : ι → E) (v : ι → Eˣ)
    {k : ℕ} (hk1 : 1 ≤ k) :
    codeMap σ (grsCode α v k) ≤
      grsCode α (unitsMap σ v)
        (Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) * (k - 1) + 1) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_codeMap.mp hy
  obtain ⟨f, hf, hfx⟩ := mem_grsCode.mp hx
  refine mem_grsCode.mpr ⟨frobeniusLiftPoly σ k f,
    (frobeniusLiftPoly_mem_degreeLT_and_coeff σ hk1 f).1, fun i ↦ ?_⟩
  rw [coe_unitsMap, frobeniusLiftPoly_eval σ (natDegree_lt_of_mem_degreeLT hf hk1) (α i),
    wordMap_apply, ← hfx i, map_mul]

/-- Frobenius degree inclusion for `extGrsCode`: for `1 ≤ k`,
`codeMap σ (extGrsCode α v k) ≤ extGrsCode α (unitsMap σ v) (q * (k - 1) + 1)`. -/
theorem codeMap_extGrsCode_le_extGrsCode_pow {E ι : Type*} [Field E] [Finite E] (σ : E ≃+* E)
    [FiniteField.IsQuadraticInvolution (σ : E →+* E)] (α : ι → E) (v : Option ι → Eˣ)
    {k : ℕ} (hk1 : 1 ≤ k) :
    codeMap σ (extGrsCode α v k) ≤
      extGrsCode α (unitsMap σ v)
        (Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) * (k - 1) + 1) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_codeMap.mp hy
  obtain ⟨f, hf, hfn, hfs⟩ := mem_extGrsCode.mp hx
  obtain ⟨hdeg, htop⟩ := frobeniusLiftPoly_mem_degreeLT_and_coeff σ hk1 f
  refine mem_extGrsCode.mpr ⟨frobeniusLiftPoly σ k f, hdeg, ?_, fun i ↦ ?_⟩
  · rw [Nat.add_sub_cancel, coe_unitsMap, htop, wordMap_apply, ← hfn, map_mul]
  · rw [coe_unitsMap, frobeniusLiftPoly_eval σ (natDegree_lt_of_mem_degreeLT hf hk1) (α i),
      wordMap_apply, ← hfs i, map_mul]

end UnitsAndFrobeniusLift

section DualCriteria

/-- **Standard GRS Hermitian self-orthogonality criterion**: if `c ≠ 0` solves
`vandermondeCheck α *ᵥ c = 0`, `(v i : E) * σ (v i : E) = c i`, `k ≤ Fintype.card ι`, and
`codeMap σ (grsCode α v k) ≤ grsCode α (unitsMap σ v) (Fintype.card ι - k)`, then `grsCode α v k`
is `σ`-Hermitian self-orthogonal. -/
theorem grsCode_le_galoisDual_of_vandermondeCheck {E ι : Type*} [Field E] [Fintype ι]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {α : ι → E} (hα : Function.Injective α)
    {v : ι → Eˣ} {c : ι → E} (hc_ne : c ≠ 0) (hc_ker : vandermondeCheck α *ᵥ c = 0)
    (hv : ∀ i, (v i : E) * σ (v i : E) = c i) {k : ℕ} (hk : k ≤ Fintype.card ι)
    (hinc : codeMap σ (grsCode α v k) ≤ grsCode α (unitsMap σ v) (Fintype.card ι - k)) :
    grsCode α v k ≤ σ.galoisDual (grsCode α v k) := by
  rw [le_galoisDual_iff_codeMap_le_euclideanDual hσ]
  have hdual : Submodule.euclideanDual (grsCode α v k) =
      grsCode α (unitsMap σ v) (Fintype.card ι - k) := by
    refine euclideanDual_grsCode_of_vandermondeCheck_ker hα v (unitsMap σ v) hc_ne hc_ker
      (fun i ↦ ?_) hk
    rw [coe_unitsMap, ← hv i]
    have hinv : ((v i)⁻¹ : Eˣ) * (v i : E) = 1 := Units.inv_mul (v i)
    calc σ (v i : E) = 1 * σ (v i : E) := (one_mul _).symm
      _ = (((v i)⁻¹ : Eˣ) * (v i : E)) * σ (v i : E) := by rw [hinv]
      _ = ((v i)⁻¹ : Eˣ) * ((v i : E) * σ (v i : E)) := by ring
  rwa [hdual]

/-- **Standard GRS degree-bound corollary**: under `vandermondeCheck α *ᵥ c = 0` and
`(v i : E) * σ (v i : E) = c i`, if `1 ≤ k` and `q * (k - 1) + 1 ≤ Fintype.card ι - k`, then
`grsCode α v k ≤ σ.galoisDual (grsCode α v k)`. -/
theorem grsCode_le_galoisDual_of_deg_le {E ι : Type*} [Field E] [Finite E] [Fintype ι]
    (σ : E ≃+* E) [hσ : FiniteField.IsQuadraticInvolution (σ : E →+* E)] {α : ι → E}
    (hα : Function.Injective α) {v : ι → Eˣ} {c : ι → E} (hc_ne : c ≠ 0)
    (hc_ker : vandermondeCheck α *ᵥ c = 0) (hv : ∀ i, (v i : E) * σ (v i : E) = c i)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hdeg : Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) * (k - 1) + 1 ≤
      Fintype.card ι - k) :
    grsCode α v k ≤ σ.galoisDual (grsCode α v k) := by
  have hk_le : k ≤ Fintype.card ι := by omega
  refine grsCode_le_galoisDual_of_vandermondeCheck hσ.involutive hα hc_ne hc_ker hv hk_le ?_
  exact (codeMap_grsCode_le_grsCode_pow σ α v hk1).trans (grsCode_mono α (unitsMap σ v) hdeg)

/-- **Extended GRS Hermitian self-orthogonality criterion**: if `c`
solves `extVandermondeCheck α *ᵥ c = 0`, `(v p : E) * σ (v p : E) = c p`,
`k ≤ Fintype.card ι + 1`, and
`codeMap σ (extGrsCode α v k) ≤ extGrsCode α (unitsMap σ v) (Fintype.card ι + 1 - k)`, then
`extGrsCode α v k` is `σ`-Hermitian self-orthogonal. -/
theorem extGrsCode_le_galoisDual_of_extVandermondeCheck {E ι : Type*} [Field E] [Fintype ι]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {α : ι → E} (hα : Function.Injective α)
    {v : Option ι → Eˣ} {c : Option ι → E} (hc_ker : extVandermondeCheck α *ᵥ c = 0)
    (hv : ∀ p, (v p : E) * σ (v p : E) = c p) {k : ℕ} (hk : k ≤ Fintype.card ι + 1)
    (hinc : codeMap σ (extGrsCode α v k) ≤
      extGrsCode α (unitsMap σ v) (Fintype.card ι + 1 - k)) :
    extGrsCode α v k ≤ σ.galoisDual (extGrsCode α v k) := by
  rw [le_galoisDual_iff_codeMap_le_euclideanDual hσ]
  have hdual : Submodule.euclideanDual (extGrsCode α v k) =
      extGrsCode α (unitsMap σ v) (Fintype.card ι + 1 - k) := by
    refine euclideanDual_extGrsCode_of_extVandermondeCheck_ker hα v (unitsMap σ v) hc_ker
      (fun p ↦ ?_) hk
    rw [coe_unitsMap, ← hv p]
    have hinv : ((v p)⁻¹ : Eˣ) * (v p : E) = 1 := Units.inv_mul (v p)
    calc σ (v p : E) = 1 * σ (v p : E) := (one_mul _).symm
      _ = (((v p)⁻¹ : Eˣ) * (v p : E)) * σ (v p : E) := by rw [hinv]
      _ = ((v p)⁻¹ : Eˣ) * ((v p : E) * σ (v p : E)) := by ring
  rwa [hdual]

/-- **Extended GRS degree-equality corollary**: under
`extVandermondeCheck α *ᵥ c = 0` and `(v p : E) * σ (v p : E) = c p`, if `1 ≤ k` and
`q * (k - 1) + 1 = Fintype.card ι + 1 - k`, then `extGrsCode α v k` is `σ`-Hermitian
self-orthogonal. -/
theorem extGrsCode_le_galoisDual_of_deg_eq {E ι : Type*} [Field E] [Finite E] [Fintype ι]
    (σ : E ≃+* E) [hσ : FiniteField.IsQuadraticInvolution (σ : E →+* E)] {α : ι → E}
    (hα : Function.Injective α) {v : Option ι → Eˣ} {c : Option ι → E}
    (hc_ker : extVandermondeCheck α *ᵥ c = 0) (hv : ∀ p, (v p : E) * σ (v p : E) = c p)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hdeg : Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) * (k - 1) + 1 =
      Fintype.card ι + 1 - k) :
    extGrsCode α v k ≤ σ.galoisDual (extGrsCode α v k) := by
  have hk_le : k ≤ Fintype.card ι + 1 := by omega
  refine extGrsCode_le_galoisDual_of_extVandermondeCheck hσ.involutive hα hc_ker hv hk_le ?_
  simpa only [hdeg] using codeMap_extGrsCode_le_extGrsCode_pow σ α v hk1

/-- Divisibility lemma for `X^n - X` evaluation loci: if `α : ι → E` is injective on a set of size
`n ≥ 2` with `∀ i, α i ^ n = α i`, then `(n - 1) ∣ (Nat.card E - 1)`. -/
theorem card_sub_one_dvd_natCard_sub_one_of_pow_eq_self {E ι : Type*} [Field E] [Finite E]
    [Fintype ι] {α : ι → E} (hα : Function.Injective α) (hn2 : 2 ≤ Fintype.card ι)
    (hroot : ∀ i : ι, α i ^ Fintype.card ι = α i) :
    Fintype.card ι - 1 ∣ Nat.card E - 1 := by
  classical
  let _ := Fintype.ofFinite E
  set m := Fintype.card ι - 1
  have hm_pos : 0 < m := by omega
  have hpow_unit : ∀ i : ι, α i ≠ 0 → α i ^ m = 1 := fun i hne ↦ by
    have hpow := hroot i
    have hn_eq : Fintype.card ι = m + 1 := by omega
    rw [hn_eq, pow_succ] at hpow
    exact mul_right_cancel₀ hne (by simpa using hpow)
  let P : E[X] := X ^ m - Polynomial.C (1 : E)
  have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hm_pos (1 : E)
  have hP_deg : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C (n := m) (a := (1 : E))
  have h0_mem : ∃ i₀ : ι, α i₀ = 0 := by
    by_contra hnone
    push Not at hnone
    have hsub : Finset.univ.image α ⊆ P.roots.toFinset := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simp [P, Polynomial.IsRoot, hpow_unit i (hnone i)]
    have hle1 := (Finset.card_image_of_injective _ hα).symm.trans_le (Finset.card_le_card hsub)
    rw [Finset.card_univ] at hle1
    have hle2 := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
    omega
  let H : Subgroup Eˣ :=
    { carrier := {u : Eˣ | u ^ m = 1}
      one_mem' := one_pow m
      mul_mem' := fun {a b} ha hb ↦ by
        change a ^ m = 1 at ha; change b ^ m = 1 at hb
        change (a * b) ^ m = 1; rw [mul_pow, ha, hb, mul_one]
      inv_mem' := fun {a} ha ↦ by
        change a ^ m = 1 at ha; change a⁻¹ ^ m = 1; rw [inv_pow, ha, inv_one] }
  have hH_ge : m ≤ Fintype.card H := by
    let S : Finset E := (Finset.univ.image α).erase 0
    obtain ⟨i₀, hi₀⟩ := h0_mem
    have hS : #S = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, hi₀⟩),
        Finset.card_image_of_injective _ hα, Finset.card_univ]
    rw [← hS, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun x ↦ if hx : x ∈ S then
        ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hx).2
          exact Units.ext (by simp [hpow_unit i (Finset.mem_erase.mp hx).1])⟩
        else 1)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    have hx₁' : x₁ ∈ S := Finset.mem_coe.mp hx₁
    have hx₂' : x₂ ∈ S := Finset.mem_coe.mp hx₂
    simp only [hx₁', hx₂', ↓reduceDIte] at heq
    exact congrArg (fun u : H ↦ (u.1 : E)) heq
  have hH_le : Fintype.card H ≤ m := by
    have hle_roots : Fintype.card H ≤ #P.roots.toFinset := by
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun u : H ↦ (u.1 : E))
        (fun u _ ↦ ?_) (fun u₁ _ u₂ _ h ↦ Subtype.ext (Units.ext h))
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      have hu : (u.1 : E) ^ m = 1 := congrArg Units.val u.2
      simp [P, Polynomial.IsRoot, hu]
    have hle2 := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
    omega
  have hcard_H : Nat.card H = m := by
    rw [Nat.card_eq_fintype_card]; omega
  have hdvd := Subgroup.card_subgroup_dvd_card H
  rwa [hcard_H, Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card] at hdvd

/-- **Root-of-`X^n - X` exponent-set inclusion**: if `α : ι → E` is injective on a
set of size `n = Fintype.card ι ≥ 2` with `∀ i, α i ^ n = α i`, `1 ≤ k < n`, and every
`1 ≤ j ≤ k - 1` satisfies `(q * j) % (n - 1) ≤ n - k - 1`, then
`codeMap σ (grsCode α v k) ≤ grsCode α (unitsMap σ v) (n - k)` for every `v : ι → Eˣ`. -/
theorem codeMap_grsCode_le_of_pow_eq_self {E ι : Type*} [Field E] [Finite E] [Fintype ι]
    (σ : E ≃+* E) [FiniteField.IsQuadraticInvolution (σ : E →+* E)] {α : ι → E}
    (hα : Function.Injective α) (hn2 : 2 ≤ Fintype.card ι)
    (hroot : ∀ i : ι, α i ^ Fintype.card ι = α i) (v : ι → Eˣ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < Fintype.card ι)
    (hmod : ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
      (Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) * j) % (Fintype.card ι - 1) ≤
        Fintype.card ι - k - 1) :
    codeMap σ (grsCode α v k) ≤ grsCode α (unitsMap σ v) (Fintype.card ι - k) := by
  set q := Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E))
  set m := Fintype.card ι - 1
  have hm_dvd : m ∣ q ^ 2 - 1 := by
    have hd := card_sub_one_dvd_natCard_sub_one_of_pow_eq_self hα hn2 hroot
    rwa [FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq
      (σ := (σ : E →+* E))] at hd
  have hq_gt1 : 1 < q :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := (σ : E →+* E))
  have hcop_qm : Nat.Coprime q m := by
    refine Nat.coprime_of_dvd' fun p _ hpq hpm ↦ ?_
    have hp_q2 : p ∣ q ^ 2 := dvd_pow hpq (by decide)
    have hp_sub : p ∣ q ^ 2 - 1 := dvd_trans hpm hm_dvd
    have hp1 : p ∣ q ^ 2 - (q ^ 2 - 1) := Nat.dvd_sub hp_q2 hp_sub
    rwa [Nat.sub_sub_self (by nlinarith : 1 ≤ q ^ 2)] at hp1
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_codeMap.mp hy
  obtain ⟨f, hf, hfx⟩ := mem_grsCode.mp hx
  let expMap : ℕ → ℕ := fun j ↦ if j = 0 then 0 else (q * j) % m
  let F : E[X] := ∑ j ∈ range k, Polynomial.C (σ (f.coeff j)) * X ^ expMap j
  refine mem_grsCode.mpr ⟨F, ?_, fun i ↦ ?_⟩
  · rw [Polynomial.mem_degreeLT]
    dsimp only [F]
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro ⟨j, hj⟩ _
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    by_cases hj0 : j = 0
    · subst hj0; simp only [expMap, ↓reduceIte, Nat.cast_lt]; omega
    · have hle := hmod j (by omega) (by omega)
      simp only [expMap, hj0, ↓reduceIte]
      exact_mod_cast (by omega : (q * j) % m < Fintype.card ι - k)
  · have hevalF : F.eval (α i) = σ (f.eval (α i)) := by
      rw [Polynomial.eval_eq_sum_range' (natDegree_lt_of_mem_degreeLT hf hk1) (α i), map_sum]
      dsimp only [F]
      rw [show Polynomial.eval (α i) = Polynomial.evalRingHom (α i) from rfl, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
        map_mul, map_pow]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      congr 1
      have hσa : σ (α i) = α i ^ q :=
        FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField
          (σ := (σ : E →+* E)) (α i)
      rw [hσa, ← pow_mul]
      by_cases hj0 : j = 0
      · subst hj0; simp [expMap]
      · have hj_lt_m : j < m := by rw [Finset.mem_range] at hj; omega
        have hrem_ne0 : (q * j) % m ≠ 0 := fun h0 ↦
          Nat.not_le_of_lt hj_lt_m
            (Nat.le_of_dvd (by omega)
              (hcop_qm.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)))
        simp only [expMap, hj0, ↓reduceIte]
        by_cases hα0 : α i = 0
        · rw [hα0, zero_pow hrem_ne0, zero_pow (mul_ne_zero (by omega) hj0)]
        · have hpow_m : α i ^ m = 1 := by
            have hpow := hroot i
            have hn_eq : Fintype.card ι = m + 1 := by omega
            rw [hn_eq, pow_succ] at hpow
            exact mul_right_cancel₀ hα0 (by simpa using hpow)
          conv_rhs => rw [← Nat.div_add_mod (q * j) m, pow_add, pow_mul, hpow_m, one_pow, one_mul]
    simp [wordMap_apply, ← hfx i, hevalF]

/-- **Affine-shift Vandermonde row equivalence**: for any scalar `β : K`,
`vandermondeCheck (fun i ↦ β + α i)` is row equivalent to `vandermondeCheck α`. -/
theorem isRowEquivalent_vandermondeCheck_add_const {K ι : Type*} [Field K] [Fintype ι]
    (β : K) (α : ι → K) :
    (vandermondeCheck fun i ↦ β + α i).IsRowEquivalent (vandermondeCheck α) := by
  let L : Matrix (Fin (Fintype.card ι - 1)) (Fin (Fintype.card ι - 1)) K :=
    fun r s ↦ if (s : ℕ) ≤ (r : ℕ) then (Nat.choose r s : K) * β ^ ((r : ℕ) - (s : ℕ)) else 0
  have hmul : L * vandermondeCheck α = vandermondeCheck fun i ↦ β + α i := by
    ext ⟨r, hr⟩ i
    simp only [Matrix.mul_apply, vandermondeCheck_apply]
    rw [add_comm β (α i), add_pow]
    have hsplit : (∑ s : Fin (Fintype.card ι - 1), L ⟨r, hr⟩ s * α i ^ (s : ℕ)) =
        ∑ s ∈ Finset.univ.filter (fun s : Fin (Fintype.card ι - 1) ↦ (s : ℕ) ≤ r),
          L ⟨r, hr⟩ s * α i ^ (s : ℕ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hsr : (s : ℕ) ≤ r
      · simp only [hsr, ↓reduceIte]
      · simp only [L, hsr, ↓reduceIte, zero_mul]
    rw [hsplit]
    refine Finset.sum_bij (fun s _ ↦ (s : ℕ)) ?_ ?_ ?_ ?_
    · intro s hs; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2)
    · intro s₁ _ s₂ _ h; exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      have hm_lt : m < Fintype.card ι - 1 := lt_of_le_of_lt (Nat.lt_succ_iff.mp hm) hr
      exact ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hm⟩, rfl⟩
    · intro s hs
      have hle := (Finset.mem_filter.mp hs).2
      simp only [L, hle, ↓reduceIte]
      ring
  have htri : L.BlockTriangular OrderDual.toDual := by
    intro r s hrs
    have hgt : (r : ℕ) < (s : ℕ) := hrs
    have hnot : ¬ (s : ℕ) ≤ (r : ℕ) := Nat.not_le.mpr hgt
    simp only [L, hnot, ↓reduceIte]
  have hdet : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L htri]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    simp [L]
  have hunit : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr (by rw [hdet]; exact isUnit_one)
  rw [← hmul]
  exact Matrix.isRowEquivalent_mul_left_of_isUnit hunit (vandermondeCheck α)

/-- Power sum identity over any finite field `K`: `∑ a : K, a ^ r = 0` for `r < Fintype.card K - 1`
and `∑ a : K, a ^ (Fintype.card K - 1) = -1`. -/
theorem sum_pow_finiteField {K : Type*} [Field K] [Fintype K] (r : ℕ)
    (hr : r ≤ Fintype.card K - 1) :
    ∑ a : K, a ^ r = if r = Fintype.card K - 1 then -1 else 0 := by
  classical
  have hcard : 2 ≤ Fintype.card K := by
    have h := Finite.one_lt_card (α := K)
    rwa [Nat.card_eq_fintype_card] at h
  by_cases htop : r = Fintype.card K - 1
  · subst htop
    simp only [↓reduceIte]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K)), zero_pow (by omega), add_zero]
    have h1 : ∀ a ∈ (Finset.univ.erase (0 : K)), a ^ (Fintype.card K - 1) = 1 := fun a ha ↦
      FiniteField.pow_card_sub_one_eq_one a (Finset.mem_erase.mp ha).1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega),
      FiniteField.cast_card_eq_zero, zero_sub, Nat.cast_one]
  · simp only [htop, ↓reduceIte]
    exact FiniteField.sum_pow_lt_card_sub_one K r (by omega)

/-- Degree-bounded product top-coefficient lemma: if `A ∈ degreeLT K (a₀ + 1)` and
`B ∈ degreeLT K (b₀ + 1)`, then `A * B ∈ degreeLT K (a₀ + b₀ + 1)` and
`(A * B).coeff (a₀ + b₀) = A.coeff a₀ * B.coeff b₀`. -/
theorem mul_mem_degreeLT_succ_and_coeff {K : Type*} [Field K] {A B : K[X]} {a₀ b₀ : ℕ}
    (hA : A ∈ Polynomial.degreeLT K (a₀ + 1)) (hB : B ∈ Polynomial.degreeLT K (b₀ + 1)) :
    A * B ∈ Polynomial.degreeLT K (a₀ + b₀ + 1) ∧
      (A * B).coeff (a₀ + b₀) = A.coeff a₀ * B.coeff b₀ := by
  constructor
  · rw [Polynomial.mem_degreeLT]
    refine (Polynomial.degree_mul_le A B).trans_lt ?_
    refine (add_le_add (degree_le_of_mem_degreeLT_succ hA)
      (degree_le_of_mem_degreeLT_succ hB)).trans_lt ?_
    exact_mod_cast Nat.lt_succ_self (a₀ + b₀)
  · rw [Polynomial.coeff_mul,
      Finset.sum_eq_single_of_mem (a₀, b₀) (Finset.mem_antidiagonal.mpr rfl)]
    rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : a₀ + 1 ≤ a
    · rw [Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLT.mp hA).trans_le (Nat.cast_le.mpr ha)), zero_mul]
    · have hb : b₀ + 1 ≤ b := by
        have : a ≠ a₀ := fun h ↦ hne (Prod.ext h (by omega))
        omega
      rw [Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLT.mp hB).trans_le (Nat.cast_le.mpr hb)), mul_zero]

/-- Extended column multiplier family `polyExtMultiplier P hP : Option E → Eˣ` evaluating a
rootless polynomial `P : E[X]` at `Option.some a` and `1` at `Option.none`. -/
def polyExtMultiplier {E : Type*} [Field E] (P : E[X]) (hP : ∀ a : E, P.eval a ≠ 0) :
    Option E → Eˣ
  | some a => Units.mk0 (P.eval a) (hP a)
  | none => 1

/-- Value of `polyExtMultiplier P hP` at `some a`. -/
@[simp]
theorem polyExtMultiplier_some {E : Type*} [Field E] (P : E[X]) (hP : ∀ a : E, P.eval a ≠ 0)
    (a : E) :
    polyExtMultiplier P hP (some a) = Units.mk0 (P.eval a) (hP a) :=
  (rfl)

/-- Value of `polyExtMultiplier P hP` at `none`. -/
@[simp]
theorem polyExtMultiplier_none {E : Type*} [Field E] (P : E[X]) (hP : ∀ a : E, P.eval a ≠ 0) :
    polyExtMultiplier P hP none = 1 :=
  (rfl)

/-- **Rootless polynomial-multiplier extended GRS construction**: if `3 ≤ q`,
`1 ≤ k ≤ q - 2`, and `P : E[X]` is monic of `natDegree = q - k` with `∀ a : E, P.eval a ≠ 0`, then
`extGrsCode id (polyExtMultiplier P hP) k` is `σ`-Hermitian self-orthogonal. -/
theorem extGrsCode_polyMultiplier_le_galoisDual {E : Type*} [Field E] [Fintype E] (σ : E ≃+* E)
    [FiniteField.IsQuadraticInvolution (σ : E →+* E)] {k : ℕ}
    (hq3 : 3 ≤ Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E))) (hk1 : 1 ≤ k)
    (hk : k ≤ Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) - 2) {P : E[X]}
    (hmonic : P.Monic)
    (hdegP : P.natDegree = Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) - k)
    (hP : ∀ a : E, P.eval a ≠ 0) :
    extGrsCode (id : E → E) (polyExtMultiplier P hP) k ≤
      σ.galoisDual (extGrsCode (id : E → E) (polyExtMultiplier P hP) k) := by
  set q := Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E))
  have hcardE : Fintype.card E = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := (σ : E →+* E))
  intro y hy
  rw [RingEquiv.mem_galoisDual]
  intro x hx
  rw [mem_extGrsCode] at hx hy
  obtain ⟨f, hf, hfn, hfs⟩ := hx
  obtain ⟨g, hg, hgn, hgs⟩ := hy
  let d := q - k
  let P_conj := frobeniusLiftPoly σ (d + 1) P
  let g_conj := frobeniusLiftPoly σ k g
  let Q : E[X] := (P * P_conj) * (f * g_conj)
  have hP_deg : P ∈ Polynomial.degreeLT E (d + 1) := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hmonic.ne_zero, hdegP]
    exact_mod_cast Nat.lt_succ_self d
  obtain ⟨hPconj_deg, hPconj_top⟩ :=
    frobeniusLiftPoly_mem_degreeLT_and_coeff σ (by omega : 1 ≤ d + 1) P
  rw [Nat.add_sub_cancel] at hPconj_deg hPconj_top
  obtain ⟨hgconj_deg, hgconj_top⟩ := frobeniusLiftPoly_mem_degreeLT_and_coeff σ hk1 g
  have hf_deg' : f ∈ Polynomial.degreeLT E ((k - 1) + 1) := by rwa [Nat.sub_add_cancel hk1]
  obtain ⟨hPP_deg, hPP_top⟩ := mul_mem_degreeLT_succ_and_coeff hP_deg hPconj_deg
  obtain ⟨hfg_deg, hfg_top⟩ := mul_mem_degreeLT_succ_and_coeff hf_deg' hgconj_deg
  obtain ⟨hQ_deg', hQ_top'⟩ := mul_mem_degreeLT_succ_and_coeff hPP_deg hfg_deg
  have hq2_pos : 1 ≤ q ^ 2 := by nlinarith
  have hidx : (d + q * d) + ((k - 1) + q * (k - 1)) = q ^ 2 - 1 := by
    have hdk : d + (k - 1) = q - 1 := by omega
    calc (d + q * d) + ((k - 1) + q * (k - 1)) = (q + 1) * (d + (k - 1)) := by ring
      _ = (q + 1) * (q - 1) := by rw [hdk]
      _ = q ^ 2 - 1 := by zify [show 1 ≤ q by omega, hq2_pos]; ring
  have hQ_deg : Q ∈ Polynomial.degreeLT E (q ^ 2) := by
    rwa [hidx, Nat.sub_add_cancel hq2_pos] at hQ_deg'
  have hPd : P.coeff d = 1 := by
    change P.coeff (q - k) = 1
    rw [← hdegP]
    exact hmonic.leadingCoeff
  have hQ_top : Q.coeff (q ^ 2 - 1) = f.coeff (k - 1) * σ (g.coeff (k - 1)) := by
    calc Q.coeff (q ^ 2 - 1) = Q.coeff ((d + q * d) + ((k - 1) + q * (k - 1))) := by rw [hidx]
      _ = (P * P_conj).coeff (d + q * d) * (f * g_conj).coeff ((k - 1) + q * (k - 1)) := hQ_top'
      _ = f.coeff (k - 1) * σ (g.coeff (k - 1)) := by
          rw [hPP_top, hPconj_top, hPd, map_one, mul_one, one_mul, hfg_top, hgconj_top]
  have hfinite_sum : ∑ a : E, x (some a) * σ (y (some a)) = -Q.coeff (q ^ 2 - 1) := by
    have hterm : ∀ a : E, x (some a) * σ (y (some a)) = Q.eval a := fun a ↦ by
      rw [← hfs a, ← hgs a]
      simp only [polyExtMultiplier, Units.val_mk0, id_eq, map_mul, Q, Polynomial.eval_mul,
        P_conj, g_conj, frobeniusLiftPoly_eval σ (by rw [hdegP]; omega : P.natDegree < d + 1),
        frobeniusLiftPoly_eval σ (natDegree_lt_of_mem_degreeLT hg hk1)]
      ring
    simp_rw [hterm]
    have hQ_as_sum : ∀ a : E, Q.eval a = ∑ r ∈ range (q ^ 2), Q.coeff r * a ^ r := fun a ↦
      Polynomial.eval_eq_sum_range' (natDegree_lt_of_mem_degreeLT hQ_deg hq2_pos) a
    simp_rw [hQ_as_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ range (q ^ 2),
        (∑ a : E, Q.coeff r * a ^ r) = if r = q ^ 2 - 1 then -Q.coeff r else 0 := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [← Finset.mul_sum, sum_pow_finiteField r (by omega), hcardE]
      split_ifs <;> ring
    have hmem_top : q ^ 2 - 1 ∈ range (q ^ 2) :=
      Finset.mem_range.mpr (Nat.sub_lt hq2_pos zero_lt_one)
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp only [hmem_top, ↓reduceIte]
  rw [Fintype.sum_option, hfinite_sum, hQ_top, ← hfn, ← hgn]
  simp [polyExtMultiplier]

/-- **Existence of Hermitian self-orthogonal `[q^2 + 1, k, q^2 + 2 - k]` MDS code**:
for `3 ≤ q` and `1 ≤ k ≤ q - 2`, there exists `v : Option E → Eˣ` such that
`extGrsCode (id : E → E) v k` is a `σ`-Hermitian self-orthogonal MDS code of dimension `k`. -/
theorem exists_extGrsCode_le_galoisDual_card_add_one {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] (σ : E ≃+* E) [FiniteField.IsQuadraticInvolution (σ : E →+* E)] {k : ℕ}
    (hq3 : 3 ≤ Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E))) (hk1 : 1 ≤ k)
    (hk : k ≤ Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) - 2) :
    ∃ v : Option E → Eˣ,
      IsMDS (extGrsCode (id : E → E) v k) ∧
      Module.finrank E (extGrsCode (id : E → E) v k) = k ∧
      extGrsCode (id : E → E) v k ≤ σ.galoisDual (extGrsCode (id : E → E) v k) := by
  set q := Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E))
  have hd2 : 2 ≤ q - k := by omega
  have hpos := Polynomial.monicIrreducibleCount_pos E (by omega : 0 < q - k)
  rw [Polynomial.monicIrreducibleCount_def] at hpos
  obtain ⟨⟨P, hP_mem⟩⟩ := Nat.card_pos_iff.mp hpos
  rcases Polynomial.mem_monicIrreduciblesOfDegree_iff.mp hP_mem with ⟨hmonic, hirr, hdegP⟩
  have hno_root : ∀ a : E, P.eval a ≠ 0 := by
    intro a ha
    have hdvd : X - Polynomial.C a ∣ P := Polynomial.dvd_iff_isRoot.mpr ha
    have hdiv_rev := (Polynomial.irreducible_X_sub_C a).dvd_symm hirr hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdiv_rev (Polynomial.X_sub_C_ne_zero a)
    have hdeg2 : 2 ≤ P.natDegree := hdegP.symm ▸ hd2
    rw [Polynomial.natDegree_X_sub_C] at hle
    omega
  have hcardE : Fintype.card E = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := (σ : E →+* E))
  have hk_le_q : k ≤ q := by omega
  have hk_top : k ≤ Fintype.card E + 1 := by rw [hcardE]; nlinarith
  exact ⟨polyExtMultiplier P hno_root,
    isMDS_extGrsCode Function.injective_id _ hk1 hk_top,
    finrank_extGrsCode Function.injective_id _ hk_top,
    extGrsCode_polyMultiplier_le_galoisDual σ hq3 hk1 hk hmonic hdegP hno_root⟩

/-- **Base-`q` Vandermonde obstruction**: over a finite field
`E` with quadratic involution `σ` (`|E| = q^2`), if `Fintype.card ι = q ^ 2`, `α : ι → E` is
injective, and `q ≤ k`, then `grsCode α v k` is *never* `σ`-Hermitian self-orthogonal. -/
theorem not_grsCode_le_galoisDual_of_card_eq_sq {E ι : Type*} [Field E] [Finite E] [Fintype ι]
    (σ : E ≃+* E) [FiniteField.IsQuadraticInvolution (σ : E →+* E)] {α : ι → E}
    (hα : Function.Injective α)
    (hcard : Fintype.card ι = Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) ^ 2)
    (v : ι → Eˣ) {k : ℕ}
    (hk : Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) ≤ k) :
    ¬ (grsCode α v k ≤ σ.galoisDual (grsCode α v k)) := by
  set q := Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E))
  have hq_gt1 : 1 < q :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := (σ : E →+* E))
  intro hH
  let c : ι → E := fun i ↦ (v i : E) * σ (v i : E)
  have hcard_pos : 1 ≤ Fintype.card ι := by rw [hcard]; nlinarith
  have ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp hcard_pos
  have hc_ne : c ≠ 0 := fun h0 ↦
    mul_ne_zero (v i₀).ne_zero (σ.map_ne_zero_iff.mpr (v i₀).ne_zero) (congrFun h0 i₀)
  have hc_dual : c ∈ Submodule.euclideanDual (reedSolomonCode α (Fintype.card ι)) := by
    rw [Submodule.mem_euclideanDual]
    intro w hw
    obtain ⟨f, hf, hfw⟩ := mem_reedSolomonCode.mp hw
    have hpow_zero : ∀ r ∈ range (Fintype.card ι), ∑ i : ι, α i ^ r * c i = 0 := by
      intro r hr
      rw [Finset.mem_range, hcard] at hr
      let a := r % q
      let b := r / q
      have ha_lt : a < k := lt_of_lt_of_le (Nat.mod_lt r (by omega)) hk
      have hb_lt : b < k := lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by rwa [← sq])) hk
      have hxa : (fun i ↦ (v i : E) * α i ^ a) ∈ grsCode α v k := mem_grsCode.mpr
        ⟨X ^ a, by rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact_mod_cast ha_lt,
          fun i ↦ by simp⟩
      have hxb : (fun i ↦ (v i : E) * α i ^ b) ∈ grsCode α v k := mem_grsCode.mpr
        ⟨X ^ b, by rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact_mod_cast hb_lt,
          fun i ↦ by simp⟩
      have horth := RingEquiv.mem_galoisDual _ _ _ |>.mp (hH hxb) _ hxa
      have hrew : (∑ i : ι, ((v i : E) * α i ^ a) * σ ((v i : E) * α i ^ b)) =
          ∑ i : ι, α i ^ r * c i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hσa : σ (α i) = α i ^ q :=
          FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField
            (σ := (σ : E →+* E)) (α i)
        rw [map_mul, map_pow, hσa, ← pow_mul]
        have hr_eq : a + q * b = r := by rw [add_comm]; exact Nat.div_add_mod r q
        calc ((v i : E) * α i ^ a) * (σ (v i : E) * α i ^ (q * b))
            = (α i ^ a * α i ^ (q * b)) * ((v i : E) * σ (v i : E)) := by ring
          _ = α i ^ r * c i := by rw [← pow_add, hr_eq]
      rwa [← hrew]
    have hdot_eq : w ⬝ᵥ c = ∑ r ∈ range (Fintype.card ι),
        f.coeff r * ∑ i : ι, α i ^ r * c i := by
      simp only [dotProduct]
      have hw_sum : ∀ i : ι, w i * c i =
          ∑ r ∈ range (Fintype.card ι), f.coeff r * (α i ^ r * c i) := fun i ↦ by
        rw [← hfw i,
          Polynomial.eval_eq_sum_range' (natDegree_lt_of_mem_degreeLT hf hcard_pos) (α i),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      simp_rw [hw_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hdot_eq]
    exact Finset.sum_eq_zero fun r hr ↦ by rw [hpow_zero r hr, mul_zero]
  rw [reedSolomonCode_eq_top_of_card_le hα le_rfl, Submodule.euclideanDual_top_eq_bot,
    Submodule.mem_bot] at hc_dual
  exact hc_ne hc_dual

end DualCriteria

end PaperLib.InformationTheory

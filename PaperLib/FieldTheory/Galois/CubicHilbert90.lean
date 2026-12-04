/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Galois.CubicNormTrace
public import PaperLib.FieldTheory.IntermediateField.DegBoundedTower

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Hilbert's Theorem 90 and Degree-Three Bounded Extensions for Order-Three Endomorphisms

This module develops additive and multiplicative Hilbert's Theorem 90 for nontrivial field
endomorphisms `σ : E →+* E` of order dividing `3`, identifies `σ.cyclicTrace 3` and
`σ.cyclicNorm 3` with the Galois field trace and norm of `E / σ.fixedSubfield`, defines the
canonical cubic norm-trace annihilating polynomial `cubicNormTracePoly` over `σ.fixedSubfield`,
and proves that adjoining any `w ∉ σ.fixedSubfield` realizes `E` as a degree-`3`-bounded step
and tower over any intermediate field containing `σ.fixedSubfield`. All results are proved using
standard Lean axioms.

## Main definitions

- `PaperLib.FieldTheory.Galois.cubicNormTracePoly`: the canonical monic cubic polynomial
  `X ^ 3 - Tr₃(w) X ^ 2 + Tr₃(w * σ w) X - N₃(w)` over `σ.fixedSubfield`.

## Main results

1. **Additive and multiplicative Hilbert 90 and trace/norm identification**:
   - `PaperLib.FieldTheory.Galois.cyclicTrace_three_apply_sub`,
     `PaperLib.FieldTheory.Galois.cyclicTrace_three_sub_apply`
   - `PaperLib.FieldTheory.Galois.cyclicNorm_three_div_apply`,
     `PaperLib.FieldTheory.Galois.cyclicNorm_three_apply_div`
   - `PaperLib.FieldTheory.Galois.cyclicTrace_fixedSubring_eq_three_mul`
   - `PaperLib.FieldTheory.Galois.cyclicTrace_fixedSubring_vanishing_iff`,
     `PaperLib.FieldTheory.Galois.cyclicTrace_fixedSubring_vanishing_iff_apply_sub`
   - `PaperLib.FieldTheory.Galois.cyclicNorm_three_eq_one_iff`,
     `PaperLib.FieldTheory.Galois.cyclicNorm_three_eq_one_iff_apply_div`
   - `PaperLib.FieldTheory.Galois.cyclicTrace_three_eq_algebra_trace`,
     `PaperLib.FieldTheory.Galois.cyclicNorm_three_eq_algebra_norm`
2. **Canonical cubic norm-trace polynomial and degree-3 bounded extensions**:
   - `PaperLib.FieldTheory.Galois.cubicNormTracePoly_def`,
     `PaperLib.FieldTheory.Galois.cubicNormTracePoly_monic`,
     `PaperLib.FieldTheory.Galois.cubicNormTracePoly_ne_zero`,
     `PaperLib.FieldTheory.Galois.cubicNormTracePoly_natDegree`,
     `PaperLib.FieldTheory.Galois.aeval_cubicNormTracePoly`,
     `PaperLib.FieldTheory.Galois.map_cubicNormTracePoly`
   - `PaperLib.FieldTheory.Galois.orderThreeEndo_isDegBoundedStep_three_of_fixedSubfield_le`,
     `PaperLib.FieldTheory.Galois.orderThreeEndo_isDegBoundedStep_three`,
     `PaperLib.FieldTheory.Galois.orderThreeEndo_isDegBoundedTower_three_of_fixedSubfield_le`,
     `PaperLib.FieldTheory.Galois.orderThreeEndo_isDegBoundedTower_three`

## References

- D. Hilbert, *Die Theorie der algebraischen Zahlkörper* (Zahlbericht), Jahresber. DMV 4 (1897),
  175–546; Gesammelte Abhandlungen, Vol. I, Springer-Verlag, Berlin, 1932,
  DOI `10.1007/978-3-642-50831-8_7`.
- E. Noether, *Der Hauptgeschlechtssatz für relativ-galoissche Zahlkörper*, Math. Ann. 108 (1933),
  411–419, DOI `10.1007/bf01452845`.
- S. Lang, *Algebra*, Revised 3rd ed., Graduate Texts in Mathematics 211, Springer, 2002,
  DOI `10.1007/978-1-4613-0041-0`, ISBN `978-0-387-95385-4`.
- J.-P. Serre, *Corps locaux*, 2nd ed., Hermann, Paris, 1968, MR354618.
- D. A. Cox, *Galois Theory*, 2nd ed., John Wiley & Sons, 2012,
  DOI `10.1002/9781118218457`.
-/

public section

open Polynomial IntermediateField

namespace PaperLib.FieldTheory.Galois

/-! ### Additive and multiplicative Hilbert 90 and trace/norm identification -/

section CubicHilbert90

/-- For an order-three endomorphism `σ`, `σ.cyclicTrace 3 (σ y - y) = 0`. -/
theorem cyclicTrace_three_apply_sub {E : Type*} [CommRing E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) (y : E) : σ.cyclicTrace 3 (σ y - y) = 0 := by
  simp only [RingHom.cyclicTrace_three, map_sub, hσ y]; ring

/-- For an order-three endomorphism `σ`, `σ.cyclicTrace 3 (y - σ y) = 0`. -/
theorem cyclicTrace_three_sub_apply {E : Type*} [CommRing E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) (y : E) : σ.cyclicTrace 3 (y - σ y) = 0 := by
  simp only [RingHom.cyclicTrace_three, map_sub, hσ y]; ring

/-- For an order-three field endomorphism `σ` and `y ≠ 0`, `σ.cyclicNorm 3 (y / σ y) = 1`. -/
theorem cyclicNorm_three_div_apply {E : Type*} [Field E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) {y : E} (hy : y ≠ 0) : σ.cyclicNorm 3 (y / σ y) = 1 := by
  have hy1 : σ y ≠ 0 := fun h ↦ hy (by simpa [h] using (hσ y).symm)
  have hy2 : σ (σ y) ≠ 0 := fun h ↦ hy (by simpa [h] using (hσ y).symm)
  simp only [RingHom.cyclicNorm_three, map_div₀, hσ y]; field_simp

/-- For an order-three field endomorphism `σ` and `y ≠ 0`, `σ.cyclicNorm 3 (σ y / y) = 1`. -/
theorem cyclicNorm_three_apply_div {E : Type*} [Field E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) {y : E} (hy : y ≠ 0) : σ.cyclicNorm 3 (σ y / y) = 1 := by
  have hy1 : σ y ≠ 0 := fun h ↦ hy (by simpa [h] using (hσ y).symm)
  have hy2 : σ (σ y) ≠ 0 := fun h ↦ hy (by simpa [h] using (hσ y).symm)
  simp only [RingHom.cyclicNorm_three, map_div₀, hσ y]; field_simp

/-- On the fixed subring of `σ`, the `3`-step cyclic trace acts as multiplication by `3`. -/
theorem cyclicTrace_fixedSubring_eq_three_mul {E : Type*} [CommRing E] {σ : E →+* E}
    {a : E} (ha : a ∈ σ.fixedSubring) : σ.cyclicTrace 3 a = 3 * a := by
  have ha' : σ a = a := ha; rw [RingHom.cyclicTrace_three, ha', ha']; ring

private lemma exists_notMem_fixedSubfield_of_ne_id {E : Type*} [Field E] {σ : E →+* E}
    (hσ_ne : σ ≠ RingHom.id E) : ∃ w : E, w ∉ σ.fixedSubfield := by
  by_contra! h; apply hσ_ne; ext x; exact h x

/-- Additive Hilbert 90 for a nontrivial order-three field endomorphism `σ`:
`σ.cyclicTrace 3 x = 0 ↔ ∃ y, y - σ y = x`. -/
theorem cyclicTrace_fixedSubring_vanishing_iff {E : Type*} [Field E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) (hσ_ne : σ ≠ RingHom.id E) (x : E) :
    σ.cyclicTrace 3 x = 0 ↔ ∃ y : E, y - σ y = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ cyclicTrace_three_sub_apply hσ y⟩
  obtain ⟨w, hw⟩ := exists_notMem_fixedSubfield_of_ne_id hσ_ne
  obtain ⟨u, hu⟩ := σ.exists_cyclicTrace_three_mul_ne_zero hσ hw one_ne_zero
  rw [one_mul] at hu; set t := σ.cyclicTrace 3 u
  have ht_fix : σ t = t := σ.cyclicTrace_three_mem_fixedSubring hσ u
  let c : E := u / t
  have hc_tr : σ.cyclicTrace 3 c = 1 := by
    simp only [c, RingHom.cyclicTrace_three, map_div₀, ht_fix]
    have hsum : u / t + σ u / t + σ (σ u) / t = (u + σ u + σ (σ u)) / t := by ring
    rw [hsum, ← RingHom.cyclicTrace_three]; exact div_self hu
  let y : E := x * σ c + (x + σ x) * σ (σ c)
  refine ⟨y, ?_⟩
  have hx' : x + σ x + σ (σ x) = 0 := by rwa [← RingHom.cyclicTrace_three]
  have hc' : c + σ c + σ (σ c) = 1 := by rwa [← RingHom.cyclicTrace_three]
  have hy_eval : σ y = σ x * σ (σ c) + (σ x + σ (σ x)) * c := by
    simp only [y, map_add, map_mul, hσ c]
  rw [hy_eval]; linear_combination x * hc' - c * hx'

/-- Additive Hilbert 90 (reversed coboundary orientation):
`σ.cyclicTrace 3 x = 0 ↔ ∃ y, σ y - y = x`. -/
theorem cyclicTrace_fixedSubring_vanishing_iff_apply_sub {E : Type*} [Field E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) (hσ_ne : σ ≠ RingHom.id E) (x : E) :
    σ.cyclicTrace 3 x = 0 ↔ ∃ y : E, σ y - y = x := by
  rw [cyclicTrace_fixedSubring_vanishing_iff hσ hσ_ne x]
  constructor <;> rintro ⟨y, hy⟩ <;>
    exact ⟨-y, by simpa [map_neg, sub_eq_add_neg, add_comm] using hy⟩

/-- Multiplicative Hilbert 90 for a nontrivial order-three field endomorphism `σ` via Vandermonde
nonvanishing: `σ.cyclicNorm 3 x = 1 ↔ ∃ y, y ≠ 0 ∧ x = y / σ y`. -/
theorem cyclicNorm_three_eq_one_iff {E : Type*} [Field E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) (hσ_ne : σ ≠ RingHom.id E) (x : E) :
    σ.cyclicNorm 3 x = 1 ↔ ∃ y : E, y ≠ 0 ∧ x = y / σ y := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy, heq⟩ ↦ heq ▸ cyclicNorm_three_div_apply hσ hy⟩
  obtain ⟨w, hw⟩ := exists_notMem_fixedSubfield_of_ne_id hσ_ne
  have hw_sub : w ∉ σ.fixedSubring := hw
  let f : Fin 3 → E := ![w, σ w, σ (σ w)]
  have hf0 : f 0 = w := rfl; have hf1 : f 1 = σ w := rfl; have hf2 : f 2 = σ (σ w) := rfl
  have hf_inj : Function.Injective f := by
    have h01 : w ≠ σ w := fun h ↦ hw_sub h.symm
    have h12 : σ w ≠ σ (σ w) := σ.apply_ne_apply_apply_of_notMem_fixedSubring hσ hw_sub
    have h20 : σ (σ w) ≠ w := σ.apply_apply_ne_self_of_notMem_fixedSubring hσ hw_sub
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij h01 | exact absurd hij h01.symm |
        exact absurd hij h12 | exact absurd hij h12.symm |
        exact absurd hij h20 | exact absurd hij h20.symm
  let v : Fin 3 → E := ![1, x, x * σ x]
  have hv0 : v 0 = 1 := rfl; have hv1 : v 1 = x := rfl; have hv2 : v 2 = x * σ x := rfl
  have hex : ∃ z : E, z + x * σ z + x * σ x * σ (σ z) ≠ 0 := by
    by_contra! hall
    have hsys : ∀ i : Fin 3, ∑ j : Fin 3, v j * f j ^ (i : ℕ) = 0 := by
      intro i; rw [Fin.sum_univ_three, hv0, hv1, hv2, hf0, hf1, hf2]
      fin_cases i
      · have h0 := hall 1; simp only [map_one] at h0
        simpa only [Fin.isValue, pow_zero, mul_one] using h0
      · simpa only [Fin.isValue, pow_one, one_mul] using hall w
      · have h2 := hall (w ^ 2); simp only [map_pow] at h2
        simpa only [Fin.isValue, one_mul] using h2
    have h10 : v 0 = 0 :=
      congr_fun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hsys) 0
    rw [hv0] at h10; exact one_ne_zero h10
  obtain ⟨z, hz⟩ := hex
  let y : E := z + x * σ z + x * σ x * σ (σ z)
  have hσy_mul : x * σ y = y := by
    have hx3 : x * σ x * σ (σ x) = 1 := by rwa [← RingHom.cyclicNorm_three]
    simp only [y, map_add, map_mul, hσ z]; linear_combination z * hx3
  have hσy0 : σ y ≠ 0 := fun h ↦ hz (by simpa [h] using hσy_mul.symm)
  exact ⟨y, hz, (eq_div_iff hσy0).mpr hσy_mul⟩

/-- Multiplicative Hilbert 90 (reciprocal coboundary orientation):
`σ.cyclicNorm 3 x = 1 ↔ ∃ y, y ≠ 0 ∧ x = σ y / y`. -/
theorem cyclicNorm_three_eq_one_iff_apply_div {E : Type*} [Field E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) (hσ_ne : σ ≠ RingHom.id E) (x : E) :
    σ.cyclicNorm 3 x = 1 ↔ ∃ y : E, y ≠ 0 ∧ x = σ y / y := by
  rw [cyclicNorm_three_eq_one_iff hσ hσ_ne x]
  constructor <;>
  · rintro ⟨y, hy, rfl⟩
    have hy1 : σ y ≠ 0 := fun h ↦ hy (by simpa [h] using (hσ y).symm)
    refine ⟨y⁻¹, inv_ne_zero hy, ?_⟩; rw [map_inv₀]; field_simp

private noncomputable def orderThreeFixedAlgEquiv {E : Type*} [Field E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) : E ≃ₐ[σ.fixedSubfield] E :=
  { toFun := σ, invFun := σ.comp σ, left_inv := fun x ↦ hσ x,
    right_inv := fun x ↦ by simpa only [RingHom.coe_comp, Function.comp_apply] using hσ x,
    map_mul' := σ.map_mul, map_add' := σ.map_add, commutes' := fun a ↦ a.2 }

private lemma gal_fixedSubfield_eq_univ_powers {E : Type*} [Field E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) {w : E} (hw : w ∉ σ.fixedSubfield) :
    have : FiniteDimensional σ.fixedSubfield E :=
      Module.Finite.of_basis (σ.powerBasisOfNotMemFixedSubfield hσ hw)
    IsGalois σ.fixedSubfield E ∧
      (∀ φ : Gal(E/σ.fixedSubfield), φ = 1 ∨ φ = orderThreeFixedAlgEquiv hσ ∨
        φ = orderThreeFixedAlgEquiv hσ ^ 2) ∧
      (1 : Gal(E/σ.fixedSubfield)) ≠ orderThreeFixedAlgEquiv hσ ∧
      orderThreeFixedAlgEquiv hσ ≠ orderThreeFixedAlgEquiv hσ ^ 2 ∧
      orderThreeFixedAlgEquiv hσ ^ 2 ≠ 1 := by
  classical
  have hfin : FiniteDimensional σ.fixedSubfield E :=
    Module.Finite.of_basis (σ.powerBasisOfNotMemFixedSubfield hσ hw)
  have hdeg : Module.finrank σ.fixedSubfield E = 3 := σ.finrank_fixedSubfield_eq_three hσ hw
  let τ : Gal(E/σ.fixedSubfield) := orderThreeFixedAlgEquiv hσ
  have hτ1 : (1 : Gal(E/σ.fixedSubfield)) ≠ τ := fun h ↦ hw (AlgEquiv.congr_fun h w).symm
  have hτ12 : τ ≠ τ ^ 2 := fun h ↦
    σ.apply_ne_apply_apply_of_notMem_fixedSubring hσ hw
      (by simpa [τ, sq, orderThreeFixedAlgEquiv] using AlgEquiv.congr_fun h w)
  have hτ21 : τ ^ 2 ≠ 1 := fun h ↦
    σ.apply_apply_ne_self_of_notMem_fixedSubring hσ hw
      (by simpa [τ, sq, orderThreeFixedAlgEquiv] using AlgEquiv.congr_fun h w)
  let s : Finset Gal(E/σ.fixedSubfield) := {1, τ, τ ^ 2}
  have hs_card : s.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hτ1, hτ21.symm]),
      Finset.card_insert_of_notMem (by simp [hτ12]), Finset.card_singleton]
  have hle : Fintype.card Gal(E/σ.fixedSubfield) ≤ 3 := hdeg ▸ AlgEquiv.card_le
  have hge : 3 ≤ Fintype.card Gal(E/σ.fixedSubfield) := hs_card ▸ Finset.card_le_univ s
  have hcard : Nat.card Gal(E/σ.fixedSubfield) = Module.finrank σ.fixedSubfield E := by
    rw [Nat.card_eq_fintype_card, hdeg]; omega
  have hgal : IsGalois σ.fixedSubfield E := IsGalois.of_card_aut_eq_finrank σ.fixedSubfield E hcard
  have huniv : Finset.univ = {1, τ, τ ^ 2} := by
    simpa only [s] using (Finset.eq_univ_of_card s (by omega)).symm
  refine ⟨hgal, fun φ ↦ ?_, hτ1, hτ12, hτ21⟩
  have hmem : φ ∈ ({1, τ, τ ^ 2} : Finset _) := by rw [← huniv]; exact Finset.mem_univ φ
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma gal_fixedSubfield_finset_data {E : Type*} [Field E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) {w : E} (hw : w ∉ σ.fixedSubfield)
    [DecidableEq Gal(E/σ.fixedSubfield)] :
    have : FiniteDimensional σ.fixedSubfield E :=
      Module.Finite.of_basis (σ.powerBasisOfNotMemFixedSubfield hσ hw)
    IsGalois σ.fixedSubfield E ∧
      (Finset.univ : Finset Gal(E/σ.fixedSubfield)) =
        {1, orderThreeFixedAlgEquiv hσ, orderThreeFixedAlgEquiv hσ ^ 2} ∧
      (1 : Gal(E/σ.fixedSubfield)) ∉
        ({orderThreeFixedAlgEquiv hσ, orderThreeFixedAlgEquiv hσ ^ 2} : Finset _) ∧
      orderThreeFixedAlgEquiv hσ ∉ ({orderThreeFixedAlgEquiv hσ ^ 2} : Finset _) := by
  have : FiniteDimensional σ.fixedSubfield E :=
    Module.Finite.of_basis (σ.powerBasisOfNotMemFixedSubfield hσ hw)
  obtain ⟨hgal, hmem, hτ1, hτ12, hτ21⟩ := gal_fixedSubfield_eq_univ_powers hσ hw
  refine ⟨hgal, ?_, ?_, ?_⟩
  · ext φ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hmem φ
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hτ1, hτ21.symm⟩
  · simp only [Finset.mem_singleton]; exact hτ12

/-- For an order-three endomorphism `σ` with `w ∉ σ.fixedSubfield`, the field trace of `E` over
`σ.fixedSubfield` coincides with `σ.cyclicTrace 3`. -/
theorem cyclicTrace_three_eq_algebra_trace {E : Type*} [Field E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) {w : E} (hw : w ∉ σ.fixedSubfield) (x : E) :
    algebraMap σ.fixedSubfield E (Algebra.trace σ.fixedSubfield E x) = σ.cyclicTrace 3 x := by
  classical
  have : FiniteDimensional σ.fixedSubfield E :=
    Module.Finite.of_basis (σ.powerBasisOfNotMemFixedSubfield hσ hw)
  obtain ⟨hgal, huniv, hmem1, hmem2⟩ := gal_fixedSubfield_finset_data hσ hw
  have hτ2 : ∀ y : E, (orderThreeFixedAlgEquiv hσ ^ 2) y = σ (σ y) := fun y ↦ by
    rw [sq, AlgEquiv.mul_apply]; rfl
  rw [trace_eq_sum_automorphisms, huniv, Finset.sum_insert hmem1, Finset.sum_insert hmem2,
    Finset.sum_singleton, AlgEquiv.one_apply, show ∀ y : E, orderThreeFixedAlgEquiv hσ y = σ y
      from fun _ ↦ rfl, hτ2, RingHom.cyclicTrace_three]
  ring

/-- For an order-three endomorphism `σ` with `w ∉ σ.fixedSubfield`, the field norm of `E` over
`σ.fixedSubfield` coincides with `σ.cyclicNorm 3`. -/
theorem cyclicNorm_three_eq_algebra_norm {E : Type*} [Field E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) {w : E} (hw : w ∉ σ.fixedSubfield) (x : E) :
    algebraMap σ.fixedSubfield E (Algebra.norm σ.fixedSubfield x) = σ.cyclicNorm 3 x := by
  classical
  have : FiniteDimensional σ.fixedSubfield E :=
    Module.Finite.of_basis (σ.powerBasisOfNotMemFixedSubfield hσ hw)
  obtain ⟨hgal, huniv, hmem1, hmem2⟩ := gal_fixedSubfield_finset_data hσ hw
  have hτ2 : ∀ y : E, (orderThreeFixedAlgEquiv hσ ^ 2) y = σ (σ y) := fun y ↦ by
    rw [sq, AlgEquiv.mul_apply]; rfl
  rw [Algebra.norm_eq_prod_automorphisms, huniv, Finset.prod_insert hmem1,
    Finset.prod_insert hmem2, Finset.prod_singleton, AlgEquiv.one_apply,
    show ∀ y : E, orderThreeFixedAlgEquiv hσ y = σ y from fun _ ↦ rfl, hτ2,
    RingHom.cyclicNorm_three]
  ring

end CubicHilbert90

/-! ### Canonical cubic norm-trace polynomial and degree-3 bounded steps/towers -/

section CubicNormTraceDegStep

/-- The canonical cubic norm-trace annihilating polynomial of `w : E` over `σ.fixedSubfield`:
`X ^ 3 - Tr₃(w) X ^ 2 + Tr₃(w * σ w) X - N₃(w)`. -/
@[expose] noncomputable def cubicNormTracePoly {E : Type*} [Field E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) (w : E) : (σ.fixedSubfield)[X] :=
  X ^ 3 - C ⟨σ.cyclicTrace 3 w, σ.cyclicTrace_three_mem_fixedSubring hσ w⟩ * X ^ 2 +
    C ⟨σ.cyclicTrace 3 (σ.adjNorm w), σ.cyclicTrace_three_mem_fixedSubring hσ (σ.adjNorm w)⟩ * X -
    C ⟨σ.cyclicNorm 3 w, σ.cyclicNorm_three_mem_fixedSubring hσ w⟩

/-- Definitional formula for `cubicNormTracePoly`. -/
theorem cubicNormTracePoly_def {E : Type*} [Field E] {σ : E →+* E} (hσ : σ.IsOrderThreeEndo)
    (w : E) :
    cubicNormTracePoly hσ w =
      X ^ 3 - C ⟨σ.cyclicTrace 3 w, σ.cyclicTrace_three_mem_fixedSubring hσ w⟩ * X ^ 2 +
        C ⟨σ.cyclicTrace 3 (σ.adjNorm w),
          σ.cyclicTrace_three_mem_fixedSubring hσ (σ.adjNorm w)⟩ * X -
        C ⟨σ.cyclicNorm 3 w, σ.cyclicNorm_three_mem_fixedSubring hσ w⟩ :=
  rfl

/-- `cubicNormTracePoly hσ w` is monic. -/
@[simp]
theorem cubicNormTracePoly_monic {E : Type*} [Field E] {σ : E →+* E} (hσ : σ.IsOrderThreeEndo)
    (w : E) : (cubicNormTracePoly hσ w).Monic := by
  rw [cubicNormTracePoly_def]
  monicity!

/-- `cubicNormTracePoly hσ w` is nonzero. -/
@[simp]
theorem cubicNormTracePoly_ne_zero {E : Type*} [Field E] {σ : E →+* E} (hσ : σ.IsOrderThreeEndo)
    (w : E) : cubicNormTracePoly hσ w ≠ 0 :=
  (cubicNormTracePoly_monic hσ w).ne_zero

/-- `cubicNormTracePoly hσ w` has degree `3`. -/
@[simp, grind =]
theorem cubicNormTracePoly_natDegree {E : Type*} [Field E] {σ : E →+* E} (hσ : σ.IsOrderThreeEndo)
    (w : E) : (cubicNormTracePoly hσ w).natDegree = 3 := by
  rw [cubicNormTracePoly_def]
  compute_degree!

/-- Every element `w : E` is a root of `cubicNormTracePoly hσ w`. -/
@[simp, grind =]
theorem aeval_cubicNormTracePoly {E : Type*} [Field E] {σ : E →+* E} (hσ : σ.IsOrderThreeEndo)
    (w : E) : Polynomial.aeval w (cubicNormTracePoly hσ w) = 0 := by
  rw [cubicNormTracePoly_def]
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
  change w ^ 3 - σ.cyclicTrace 3 w * w ^ 2 + σ.cyclicTrace 3 (σ.adjNorm w) * w -
    σ.cyclicNorm 3 w = 0
  simp only [RingHom.cyclicTrace_three, RingHom.cyclicNorm_three, RingHom.adjNorm_apply,
    map_mul, hσ w]
  ring

/-- Over `E`, `cubicNormTracePoly hσ w` factors completely into `(X - w)(X - σ w)(X - σ² w)`. -/
theorem map_cubicNormTracePoly {E : Type*} [Field E] {σ : E →+* E} (hσ : σ.IsOrderThreeEndo)
    (w : E) :
    (cubicNormTracePoly hσ w).map σ.fixedSubfield.subtype =
      (X - C w) * (X - C (σ w)) * (X - C (σ (σ w))) := by
  rw [cubicNormTracePoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Subfield.coe_subtype, RingHom.cyclicTrace_three,
    RingHom.cyclicNorm_three, RingHom.adjNorm_apply, map_mul, map_add, hσ w]
  ring

/-- If `K : IntermediateField F E` contains `σ.fixedSubfield` and `w ∉ σ.fixedSubfield`, then
adjoining `w` gives a single degree-`3`-bounded step `IsDegBoundedStep 3 K ⊤ w`. -/
theorem orderThreeEndo_isDegBoundedStep_three_of_fixedSubfield_le
    {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) {K : IntermediateField F E}
    (hfix : ∀ x ∈ σ.fixedSubfield, x ∈ K) {w : E} (hw : w ∉ σ.fixedSubfield) :
    IsDegBoundedStep 3 K ⊤ w := by
  let φ : σ.fixedSubfield →+* K :=
    { toFun := fun a ↦ ⟨a.1, hfix a.1 a.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let P : K[X] := (cubicNormTracePoly hσ w).map φ
  have hP_deg : P.natDegree = 3 := by
    rw [Polynomial.Monic.natDegree_map (cubicNormTracePoly_monic hσ w),
      cubicNormTracePoly_natDegree]
  have hP_ae : Polynomial.aeval w P = 0 := by
    have hcomp : (algebraMap K E).comp φ = algebraMap σ.fixedSubfield E := RingHom.ext fun _ ↦ rfl
    dsimp only [P]
    rw [aeval_def, eval₂_map, hcomp, ← aeval_def, aeval_cubicNormTracePoly]
  have hsup : ⊤ = K ⊔ F⟮w⟯ := by
    symm; rw [eq_top_iff]; intro x _
    have hx_span : x ∈ Submodule.span σ.fixedSubfield (Set.range ![1, w, w ^ 2]) := by
      rw [σ.span_powers_eq_top_of_notMem_fixedSubfield hσ hw]; trivial
    refine Submodule.span_induction (p := fun y _ ↦ y ∈ K ⊔ F⟮w⟯) ?_ ?_ ?_ ?_ hx_span
    · rintro y ⟨i, rfl⟩
      fin_cases i
      · exact one_mem _
      · exact le_sup_right (a := K) (mem_adjoin_simple_self F w)
      · exact pow_mem (le_sup_right (a := K) (mem_adjoin_simple_self F w)) 2
    · exact zero_mem _
    · exact fun _ _ _ _ ↦ add_mem
    · intro a y _ hy
      rw [Subfield.smul_def, smul_eq_mul]
      exact mul_mem (le_sup_left (a := K) (hfix a.1 a.2)) hy
  exact ⟨P, by rw [hP_deg]; decide, by rw [hP_deg], hP_ae, hsup⟩

/-- Over `σ.fixedSubfield`, any `w ∉ σ.fixedSubfield` for an order-three endomorphism `σ` yields
a single degree-`3`-bounded step `IsDegBoundedStep 3 ⊥ ⊤ w`. -/
theorem orderThreeEndo_isDegBoundedStep_three {E : Type*} [Field E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) {w : E} (hw : w ∉ σ.fixedSubfield) :
    IsDegBoundedStep 3 (⊥ : IntermediateField σ.fixedSubfield E) ⊤ w :=
  orderThreeEndo_isDegBoundedStep_three_of_fixedSubfield_le hσ
    (fun x hx ↦ IntermediateField.mem_bot.mpr ⟨⟨x, hx⟩, rfl⟩) hw

/-- If `K : IntermediateField F E` contains `σ.fixedSubfield` and `w ∉ σ.fixedSubfield`, then
`⊤` is a degree-`3`-bounded tower over `K`. -/
theorem orderThreeEndo_isDegBoundedTower_three_of_fixedSubfield_le
    {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) {K : IntermediateField F E}
    (hfix : ∀ x ∈ σ.fixedSubfield, x ∈ K) {w : E} (hw : w ∉ σ.fixedSubfield) :
    IsDegBoundedTower 3 K ⊤ :=
  (IsDegBoundedTower.self 3 K).snoc_step
    (orderThreeEndo_isDegBoundedStep_three_of_fixedSubfield_le hσ hfix hw)

/-- Over `σ.fixedSubfield`, any `w ∉ σ.fixedSubfield` for an order-three endomorphism `σ` yields
`IsDegBoundedTower 3 ⊥ ⊤` and `Algebra.IsDegBoundedExtension 3 σ.fixedSubfield E`. -/
theorem orderThreeEndo_isDegBoundedTower_three {E : Type*} [Field E] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) {w : E} (hw : w ∉ σ.fixedSubfield) :
    IsDegBoundedTower 3 (⊥ : IntermediateField σ.fixedSubfield E) ⊤ ∧
      Algebra.IsDegBoundedExtension 3 σ.fixedSubfield E := by
  have htwr : IsDegBoundedTower 3 (⊥ : IntermediateField σ.fixedSubfield E) ⊤ :=
    (IsDegBoundedTower.self 3 _).snoc_step (orderThreeEndo_isDegBoundedStep_three hσ hw)
  exact ⟨htwr, ⟨htwr⟩⟩

end CubicNormTraceDegStep

/-! ### Non-vacuity and sharpness checks -/

section Examples

example :
    let σ : GaloisField 2 3 →+* GaloisField 2 3 := frobenius (GaloisField 2 3) 2
    σ.IsOrderThreeEndo ∧ σ ≠ RingHom.id (GaloisField 2 3) ∧
      (∀ x : GaloisField 2 3, σ.cyclicTrace 3 x = 0 ↔ ∃ y : GaloisField 2 3, y - σ y = x) ∧
      (∀ x : GaloisField 2 3, σ.cyclicNorm 3 x = 1 ↔ ∃ y : GaloisField 2 3, y ≠ 0 ∧ x = y / σ y) ∧
      IsDegBoundedTower 3 (⊥ : IntermediateField σ.fixedSubfield (GaloisField 2 3)) ⊤ ∧
      Algebra.IsDegBoundedExtension 3 σ.fixedSubfield (GaloisField 2 3) := by
  have hσ : (frobenius (GaloisField 2 3) 2).IsOrderThreeEndo :=
    RingHom.isOrderThreeEndo_frobenius_galoisField_three 2
  obtain ⟨w, hw⟩ := RingHom.exists_notMem_fixedSubfield_frobenius_galoisField_three 2
  have hne : frobenius (GaloisField 2 3) 2 ≠ RingHom.id (GaloisField 2 3) := by
    intro h
    apply hw
    rw [RingHom.mem_fixedSubfield_iff, h, RingHom.id_apply]
  obtain ⟨htwr, hext⟩ := orderThreeEndo_isDegBoundedTower_three hσ hw
  exact ⟨hσ, hne,
    cyclicTrace_fixedSubring_vanishing_iff hσ hne,
    cyclicNorm_three_eq_one_iff hσ hne,
    htwr, hext⟩

example :
    let σ : ZMod 3 →+* ZMod 3 := RingHom.id (ZMod 3)
    σ.IsOrderThreeEndo ∧ σ.cyclicTrace 3 1 = 0 ∧ ¬ ∃ y : ZMod 3, y - σ y = 1 := by
  refine ⟨RingHom.isOrderThreeEndo_id, ?_, by rintro ⟨y, hy⟩; simp at hy⟩
  simp only [RingHom.cyclicTrace_three, RingHom.id_apply]; decide

example :
    let σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ := RingHom.id (AlgebraicClosure ℚ)
    σ.IsOrderThreeEndo ∧
    ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ 3 ∧ ζ ≠ 1 ∧ σ.cyclicNorm 3 ζ = 1 ∧
      (¬ ∃ y : AlgebraicClosure ℚ, y ≠ 0 ∧ ζ = y / σ y) ∧
      (¬ ∃ y : AlgebraicClosure ℚ, y ≠ 0 ∧ ζ = σ y / y) := by
  have : HasEnoughRootsOfUnity (AlgebraicClosure ℚ) 3 :=
    AlgebraicClosure.hasEnoughRootsOfUnity ℚ 3
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 3
  have hne : ζ ≠ 1 := hζ.ne_one (by decide)
  refine ⟨RingHom.isOrderThreeEndo_id, ζ, hζ, hne, ?_,
    by rintro ⟨y, hy, rfl⟩; simp [div_self hy] at hne,
    by rintro ⟨y, hy, rfl⟩; simp [div_self hy] at hne⟩
  rw [RingHom.cyclicNorm_three, RingHom.id_apply, RingHom.id_apply]
  linear_combination hζ.pow_eq_one

end Examples

end PaperLib.FieldTheory.Galois

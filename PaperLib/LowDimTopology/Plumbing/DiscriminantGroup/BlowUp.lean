/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.BlowUp
public import TauCeti.LowDimTopology.Plumbing.EdgeBlowUp
public import TauCeti.LowDimTopology.Plumbing.SpinC

import PaperLib.LowDimTopology.Plumbing.Basic

/-!
# Neumann Blow-Up Bijections on Plumbing $\mathrm{Spin}^c$ Orbits

For a finite plumbing graph `P : PlumbingGraph V`, Neumann vertex blow-ups `P.blowUpVertex v`
and edge blow-ups `P.blowUpEdge u v h` preserve the plumbed boundary three-manifold and hence
induce canonical bijections on torsion $\mathrm{Spin}^c$ orbits `P.characteristicOrbits`.

This module constructs the total-transform characteristic restrictions
`PaperLib.LowDimTopology.Plumbing.unblowUpVertexCharacteristic` and
`PaperLib.LowDimTopology.Plumbing.unblowUpEdgeCharacteristic`, proves unconditionally under
standard Lean axioms that every lifted characteristic covector `(k, ε)` with `Odd ε` is
$\mathrm{Spin}^c$-equivalent to `(k, -1)` and that $\mathrm{Spin}^c$-equivalence descends
faithfully across blow-ups, and packages the resulting explicit bijections
`PaperLib.LowDimTopology.Plumbing.blowUpVertexCharacteristicOrbitsEquiv` and
`PaperLib.LowDimTopology.Plumbing.blowUpEdgeCharacteristicOrbitsEquiv`.

## Main definitions

* `PaperLib.LowDimTopology.Plumbing.unblowUpVertexCharacteristic`: restriction of a characteristic
  covector of `P.blowUpVertex v` along `blowUpCovectorEquiv v`.
* `PaperLib.LowDimTopology.Plumbing.unblowUpEdgeCharacteristic`: restriction of a characteristic
  covector of `P.blowUpEdge u v h` along `blowUpEdgeCovectorEquiv u v`.
* `PaperLib.LowDimTopology.Plumbing.blowUpVertexCharacteristicOrbitsEquiv`: explicit bijection
  `P.characteristicOrbits ≃ (P.blowUpVertex v).characteristicOrbits`.
* `PaperLib.LowDimTopology.Plumbing.blowUpEdgeCharacteristicOrbitsEquiv`: explicit bijection
  `P.characteristicOrbits ≃ (P.blowUpEdge u v h).characteristicOrbits`.

## Main results

* `PaperLib.LowDimTopology.Plumbing.unblowUpVertexCharacteristic_blowUpCharacteristic`,
  `PaperLib.LowDimTopology.Plumbing.unblowUpEdgeCharacteristic_blowUpEdgeCharacteristic`:
  total-transform restriction is left inverse to characteristic blow-up lifting.
* `PaperLib.LowDimTopology.Plumbing.isSpinCEquivalent_blowUpCharacteristic_neg_one`,
  `PaperLib.LowDimTopology.Plumbing.isSpinCEquivalent_blowUpCharacteristic_iff`:
  $\mathrm{Spin}^c$-equivalence reduction and descent for vertex blow-ups.
* `PaperLib.LowDimTopology.Plumbing.isSpinCEquivalent_blowUpEdgeCharacteristic_neg_one`,
  `PaperLib.LowDimTopology.Plumbing.isSpinCEquivalent_blowUpEdgeCharacteristic_iff`:
  $\mathrm{Spin}^c$-equivalence reduction and descent for edge blow-ups.

## Implementation notes

The total-transform matrix-vector identities for `P.blowUpVertex v` and `P.blowUpEdge u v h`
are derived directly from `TauCeti`'s public intersection-form splitting theorems
`TauCeti.PlumbingGraph.intersectionForm_blowUpVertexEquiv` and
`TauCeti.PlumbingGraph.intersectionForm_blowUpEdgeEquiv` via
`TauCeti.PlumbingGraph.intersectionForm_single_right_eq_mulVec_apply`, avoiding `import all` on
`TauCeti`. `PaperLib.LowDimTopology.Plumbing.Basic` is imported privately for the proof-only
unfolding characterizations of `IsSpinCEquivalent`, `spinCSetoid`, and `characteristicOrbit`.

## References

* W. D. Neumann, *A calculus for plumbing applied to the topology of complex surface singularities
  and degenerating complex curves* (1981), Transactions of the American Mathematical Society 268(2),
  299-344, Section 2, doi:10.1090/s0002-9947-1981-0632532-8.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus* (1999), Graduate Studies in
  Mathematics 20, Chapter 5, Sections 5.3-5.4, doi:10.1090/gsm/020, ISBN 0-8218-0994-6.
* A. Némethi, *Lattice cohomology of normal surface singularities* (2008), Publ. Res. Inst. Math.
  Sci. 44(2), 507-543, Sections 2-3, arXiv:0709.0841.

## Tags

plumbing graph, Neumann blow-up, discriminant group, Spin^c structure, characteristic covector
-/

public section

namespace PaperLib.LowDimTopology.Plumbing

open TauCeti
open TauCeti.PlumbingGraph
open scoped Matrix

/-! ### 1. Total-Transform Characteristic Restrictions -/

section BlowUpCharacteristicRestriction

variable {V : Type*} [DecidableEq V] (P : PlumbingGraph V)

/-- Restriction of a characteristic covector of `P.blowUpVertex v` along the total-transform
embedding `blowUpCovectorEquiv v`. -/
def unblowUpVertexCharacteristic (v : V) (k' : (P.blowUpVertex v).characteristicVectors) :
    P.characteristicVectors :=
  ⟨((blowUpCovectorEquiv v).symm k'.val).1, by
    have hk' := k'.property
    rw [← (blowUpCovectorEquiv v).apply_symm_apply k'.val] at hk'
    exact ((P.isCharacteristicVector_blowUpCovectorEquiv_iff v _ _).mp hk').1⟩

/-- Underlying covector value of `unblowUpVertexCharacteristic P v k'`. -/
@[simp]
theorem unblowUpVertexCharacteristic_val (v : V) (k' : (P.blowUpVertex v).characteristicVectors) :
    (unblowUpVertexCharacteristic P v k').val = ((blowUpCovectorEquiv v).symm k'.val).1 :=
  (rfl)

/-- Restricting a vertex blow-up characteristic lift `P.blowUpCharacteristic v k ε hε` recovers
`k`. -/
@[simp]
theorem unblowUpVertexCharacteristic_blowUpCharacteristic (v : V) (k : P.characteristicVectors)
    (ε : ℤ) (hε : Odd ε) :
    unblowUpVertexCharacteristic P v (P.blowUpCharacteristic v k ε hε) = k := by
  apply Subtype.ext
  rw [unblowUpVertexCharacteristic_val, blowUpCharacteristic_val, LinearEquiv.symm_apply_apply]

/-- Restriction of a characteristic covector of `P.blowUpEdge u v h` along the total-transform
embedding `blowUpEdgeCovectorEquiv u v`. -/
def unblowUpEdgeCharacteristic (u v : V) (h : P.toSimpleGraph.Adj u v)
    (k' : (P.blowUpEdge u v h).characteristicVectors) :
    P.characteristicVectors :=
  ⟨((blowUpEdgeCovectorEquiv u v).symm k'.val).1, by
    have hk' := k'.property
    rw [← (blowUpEdgeCovectorEquiv u v).apply_symm_apply k'.val] at hk'
    exact ((P.isCharacteristicVector_blowUpEdgeCovectorEquiv_iff u v h _ _).mp hk').1⟩

/-- Underlying covector value of `unblowUpEdgeCharacteristic P u v h k'`. -/
@[simp]
theorem unblowUpEdgeCharacteristic_val (u v : V) (h : P.toSimpleGraph.Adj u v)
    (k' : (P.blowUpEdge u v h).characteristicVectors) :
    (unblowUpEdgeCharacteristic P u v h k').val =
      ((blowUpEdgeCovectorEquiv u v).symm k'.val).1 :=
  (rfl)

/-- Restricting an edge blow-up characteristic lift `P.blowUpEdgeCharacteristic u v h k ε hε`
recovers `k`. -/
@[simp]
theorem unblowUpEdgeCharacteristic_blowUpEdgeCharacteristic (u v : V)
    (h : P.toSimpleGraph.Adj u v) (k : P.characteristicVectors) (ε : ℤ) (hε : Odd ε) :
    unblowUpEdgeCharacteristic P u v h (P.blowUpEdgeCharacteristic u v h k ε hε) = k := by
  apply Subtype.ext
  rw [unblowUpEdgeCharacteristic_val, blowUpEdgeCharacteristic_val, LinearEquiv.symm_apply_apply]

private theorem blowUpCharacteristic_apply_some (v : V) (k : P.characteristicVectors)
    (ε : ℤ) (hε : Odd ε) (w : V) :
    (P.blowUpCharacteristic v k ε hε).val (some w) =
      k.val w - (if w = v then (1 : ℤ) else 0) * ε := by
  rw [blowUpCharacteristic_val, blowUpCovectorEquiv_apply_some]
  split_ifs <;> ring

private theorem exists_blowUpCharacteristic_eq (v : V)
    (k' : (P.blowUpVertex v).characteristicVectors) :
    ∃ (l : P.characteristicVectors) (ε : ℤ) (hε : Odd ε),
      P.blowUpCharacteristic v l ε hε = k' := by
  obtain ⟨l, ε, hε, hl⟩ := P.exists_blowUpCovectorEquiv_eq v k'
  refine ⟨l, ε, hε, Subtype.ext ?_⟩
  rw [blowUpCharacteristic_val]
  exact hl

private theorem blowUpEdgeCharacteristic_apply_some (u v : V) (h : P.toSimpleGraph.Adj u v)
    (k : P.characteristicVectors) (ε : ℤ) (hε : Odd ε) (w : V) :
    (P.blowUpEdgeCharacteristic u v h k ε hε).val (some w) =
      k.val w - (if w = u ∨ w = v then (1 : ℤ) else 0) * ε := by
  rw [blowUpEdgeCharacteristic_val, blowUpEdgeCovectorEquiv_apply_some]
  split_ifs <;> ring

private theorem exists_blowUpEdgeCharacteristic_eq (u v : V) (h : P.toSimpleGraph.Adj u v)
    (k' : (P.blowUpEdge u v h).characteristicVectors) :
    ∃ (l : P.characteristicVectors) (ε : ℤ) (hε : Odd ε),
      P.blowUpEdgeCharacteristic u v h l ε hε = k' := by
  obtain ⟨l, ε, hε, hl⟩ := P.exists_blowUpEdgeCovectorEquiv_eq u v h k'
  refine ⟨l, ε, hε, Subtype.ext ?_⟩
  rw [blowUpEdgeCharacteristic_val]
  exact hl

end BlowUpCharacteristicRestriction

/-! ### 2. Shared Option-Lattice Blow-Up Descent Helpers -/

section OptionHelpers

private theorem blowUpVertexEquiv_single_some {V : Type*} [DecidableEq V] (v w : V) :
    blowUpVertexEquiv v (Pi.single w 1, -(if w = v then (1 : ℤ) else 0)) =
      Pi.single (some w : Option V) (1 : ℤ) := by
  funext a
  cases a with
  | none =>
    simp only [blowUpVertexEquiv_apply_none, Pi.single_apply]
    by_cases hwv : w = v
    · subst hwv
      simp
    · simp [hwv, Ne.symm hwv]
  | some w' =>
    simp [Pi.single_apply]

private theorem blowUpEdgeEquiv_single_some {V : Type*} [DecidableEq V] {u v : V}
    (hne : u ≠ v) (w : V) :
    blowUpEdgeEquiv u v (Pi.single w 1, -(if w = u ∨ w = v then (1 : ℤ) else 0)) =
      Pi.single (some w : Option V) (1 : ℤ) := by
  funext a
  cases a with
  | none =>
    simp only [blowUpEdgeEquiv_apply_none]
    by_cases hwu : w = u <;> by_cases hwv : w = v
    · exact absurd (hwu.symm.trans hwv) hne
    · subst hwu
      simp [hne.symm]
    · subst hwv
      simp [hne]
    · simp [hwu, hwv, Ne.symm hwu, Ne.symm hwv]
  | some w' =>
    simp [Pi.single_apply]

private theorem option_mulVec_apply_none {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (P' : PlumbingGraph (Option V))
    (φ : ((V → ℤ) × ℤ) ≃ₗ[ℤ] (Option V → ℤ))
    (hform : ∀ x y s t, P'.intersectionForm (φ (x, s)) (φ (y, t)) =
      P.intersectionForm x y - s * t)
    (hzero : φ (0, 1) = Pi.single (none : Option V) (1 : ℤ))
    (y : V → ℤ) (t : ℤ) :
    (P'.intersectionMatrix *ᵥ φ (y, t)) none = -t := by
  rw [← P'.intersectionForm_single_right_eq_mulVec_apply, ← hzero, hform, map_zero, zero_sub,
    mul_one]

private theorem option_mulVec_apply_some {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (P' : PlumbingGraph (Option V))
    (φ : ((V → ℤ) × ℤ) ≃ₗ[ℤ] (Option V → ℤ)) (p : V → ℤ)
    (hform : ∀ x y s t, P'.intersectionForm (φ (x, s)) (φ (y, t)) =
      P.intersectionForm x y - s * t)
    (hsingle : ∀ w, φ (Pi.single w 1, -p w) = Pi.single (some w : Option V) (1 : ℤ))
    (y : V → ℤ) (t : ℤ) (w : V) :
    (P'.intersectionMatrix *ᵥ φ (y, t)) (some w) =
      (P.intersectionMatrix *ᵥ y) w + p w * t := by
  rw [← P'.intersectionForm_single_right_eq_mulVec_apply, ← hsingle w, hform,
    P.intersectionForm_single_right_eq_mulVec_apply]
  ring

private theorem isSpinCEquivalent_option_neg_one {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (P' : PlumbingGraph (Option V))
    (φ : ((V → ℤ) × ℤ) ≃ₗ[ℤ] (Option V → ℤ)) (p : V → ℤ)
    (hmul_none : ∀ y t, (P'.intersectionMatrix *ᵥ φ (y, t)) none = -t)
    (hmul_some : ∀ y t w, (P'.intersectionMatrix *ᵥ φ (y, t)) (some w) =
      (P.intersectionMatrix *ᵥ y) w + p w * t)
    (lift : P.characteristicVectors → (ε : ℤ) → Odd ε → P'.characteristicVectors)
    (hlift_none : ∀ k ε hε, (lift k ε hε).val none = ε)
    (hlift_some : ∀ k ε hε w, (lift k ε hε).val (some w) = k.val w - p w * ε)
    (k : P.characteristicVectors) (ε : ℤ) (hε : Odd ε) :
    P'.IsSpinCEquivalent (lift k ε hε) (lift k (-1) (by decide)) := by
  rw [P'.isSpinCEquivalent_iff]
  have hodd : ε % 2 = 1 := Int.odd_iff.mp hε
  refine ⟨φ (0, (ε + 1) / 2), funext fun a ↦ ?_⟩
  cases a with
  | none =>
    rw [hlift_none, hlift_none, hmul_none]
    omega
  | some w =>
    rw [hlift_some, hlift_some, hmul_some, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
    have hdiv : 2 * ((ε + 1) / 2) = ε + 1 := by omega
    calc
      k.val w - p w * (-1) = k.val w - p w * ε + p w * (ε + 1) := by ring
      _ = k.val w - p w * ε + p w * (2 * ((ε + 1) / 2)) := by rw [hdiv]
      _ = k.val w - p w * ε + 2 * (p w * ((ε + 1) / 2)) := by ring

private theorem isSpinCEquivalent_option_iff {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (P' : PlumbingGraph (Option V))
    (φ : ((V → ℤ) × ℤ) ≃ₗ[ℤ] (Option V → ℤ)) (p : V → ℤ)
    (hmul_none : ∀ y t, (P'.intersectionMatrix *ᵥ φ (y, t)) none = -t)
    (hmul_some : ∀ y t w, (P'.intersectionMatrix *ᵥ φ (y, t)) (some w) =
      (P.intersectionMatrix *ᵥ y) w + p w * t)
    (lift : P.characteristicVectors → (ε : ℤ) → Odd ε → P'.characteristicVectors)
    (hlift_none : ∀ k ε hε, (lift k ε hε).val none = ε)
    (hlift_some : ∀ k ε hε w, (lift k ε hε).val (some w) = k.val w - p w * ε)
    (k l : P.characteristicVectors) (ε₁ ε₂ : ℤ) (hε₁ : Odd ε₁) (hε₂ : Odd ε₂) :
    P'.IsSpinCEquivalent (lift k ε₁ hε₁) (lift l ε₂ hε₂) ↔ P.IsSpinCEquivalent k l := by
  have heq₁ := isSpinCEquivalent_option_neg_one P P' φ p hmul_none hmul_some lift
    hlift_none hlift_some k ε₁ hε₁
  have heq₂ := isSpinCEquivalent_option_neg_one P P' φ p hmul_none hmul_some lift
    hlift_none hlift_some l ε₂ hε₂
  constructor
  · intro h
    have h' : P'.IsSpinCEquivalent (lift k (-1) (by decide)) (lift l (-1) (by decide)) :=
      IsSpinCEquivalent.trans P' (IsSpinCEquivalent.symm P' heq₁)
        (IsSpinCEquivalent.trans P' h heq₂)
    rw [P'.isSpinCEquivalent_iff] at h'
    obtain ⟨z, hz⟩ := h'
    obtain ⟨⟨y, t⟩, rfl⟩ := φ.surjective z
    have hnone := congrFun hz none
    rw [hlift_none, hlift_none, hmul_none] at hnone
    have ht : t = 0 := by omega
    subst ht
    rw [P.isSpinCEquivalent_iff]
    refine ⟨y, funext fun w ↦ ?_⟩
    have hw := congrFun hz (some w)
    rw [hlift_some, hlift_some, hmul_some, mul_zero, add_zero] at hw
    linarith
  · intro h
    have hmid : P'.IsSpinCEquivalent (lift k (-1) (by decide)) (lift l (-1) (by decide)) := by
      rw [P.isSpinCEquivalent_iff] at h
      obtain ⟨x, hx⟩ := h
      rw [P'.isSpinCEquivalent_iff]
      refine ⟨φ (x, 0), funext fun a ↦ ?_⟩
      cases a with
      | none =>
        rw [hlift_none, hlift_none, hmul_none]
        omega
      | some w =>
        have hw := congrFun hx w
        rw [hlift_some, hlift_some, hmul_some, mul_zero, add_zero]
        linarith
    exact IsSpinCEquivalent.trans P' heq₁
      (IsSpinCEquivalent.trans P' hmid (IsSpinCEquivalent.symm P' heq₂))

private def optionCharacteristicOrbitsEquiv {V : Type*} [DecidableEq V] [Fintype V]
    (P : PlumbingGraph V) (P' : PlumbingGraph (Option V))
    (lift : P.characteristicVectors → (ε : ℤ) → Odd ε → P'.characteristicVectors)
    (res : P'.characteristicVectors → P.characteristicVectors)
    (hres_lift : ∀ k ε hε, res (lift k ε hε) = k)
    (hsurj : ∀ k' : P'.characteristicVectors, ∃ l ε hε, lift l ε hε = k')
    (hneg : ∀ k ε hε, P'.IsSpinCEquivalent (lift k ε hε) (lift k (-1) (by decide)))
    (hiff : ∀ k l ε₁ ε₂ hε₁ hε₂,
      P'.IsSpinCEquivalent (lift k ε₁ hε₁) (lift l ε₂ hε₂) ↔ P.IsSpinCEquivalent k l) :
    P.characteristicOrbits ≃ P'.characteristicOrbits where
  toFun := Quotient.lift
    (fun k ↦ P'.characteristicOrbit (lift k (-1) (by decide)))
    fun k l h ↦ by
      rw [P'.characteristicOrbit_eq_iff]
      exact (hiff k l (-1) (-1) (by decide) (by decide)).mpr ((P.spinCSetoid_equiv_iff k l).mp h)
  invFun := Quotient.lift
    (fun k' ↦ P.characteristicOrbit (res k'))
    fun k₁' k₂' h ↦ by
      have hEq : P'.IsSpinCEquivalent k₁' k₂' := (P'.spinCSetoid_equiv_iff k₁' k₂').mp h
      obtain ⟨l₁, ε₁, hε₁, rfl⟩ := hsurj k₁'
      obtain ⟨l₂, ε₂, hε₂, rfl⟩ := hsurj k₂'
      rw [hres_lift, hres_lift, P.characteristicOrbit_eq_iff]
      exact (hiff l₁ l₂ ε₁ ε₂ hε₁ hε₂).mp hEq
  left_inv s := by
    induction s using Quotient.inductionOn with
    | _ k =>
      change Quotient.lift _ _ (P'.characteristicOrbit (lift k (-1) (by decide))) =
        Quotient.mk P.spinCSetoid k
      rw [P'.characteristicOrbit_eq_mk, Quotient.lift_mk, hres_lift, P.characteristicOrbit_eq_mk]
  right_inv s' := by
    induction s' using Quotient.inductionOn with
    | _ k' =>
      obtain ⟨l, ε, hε, rfl⟩ := hsurj k'
      change Quotient.lift _ _ (P.characteristicOrbit (res (lift l ε hε))) =
        Quotient.mk P'.spinCSetoid (lift l ε hε)
      rw [P.characteristicOrbit_eq_mk, Quotient.lift_mk, hres_lift, ← P'.characteristicOrbit_eq_mk,
        P'.characteristicOrbit_eq_iff]
      exact IsSpinCEquivalent.symm P' (hneg l ε hε)

end OptionHelpers

/-! ### 3. Neumann Vertex and Edge Blow-Up Bijections on $\mathrm{Spin}^c$ Orbits -/

section CharacteristicOrbits

variable {V : Type*} [DecidableEq V] [Fintype V] (P : PlumbingGraph V)

private theorem blowUpVertex_mulVec_none (v : V) (y : V → ℤ) (t : ℤ) :
    ((P.blowUpVertex v).intersectionMatrix *ᵥ blowUpVertexEquiv v (y, t)) none = -t :=
  option_mulVec_apply_none P (P.blowUpVertex v) (blowUpVertexEquiv v)
    (P.intersectionForm_blowUpVertexEquiv v) (blowUpVertexEquiv_zero_one v) y t

private theorem blowUpVertex_mulVec_some (v : V) (y : V → ℤ) (t : ℤ) (w : V) :
    ((P.blowUpVertex v).intersectionMatrix *ᵥ blowUpVertexEquiv v (y, t)) (some w) =
      (P.intersectionMatrix *ᵥ y) w + (if w = v then (1 : ℤ) else 0) * t :=
  option_mulVec_apply_some P (P.blowUpVertex v) (blowUpVertexEquiv v)
    (fun w' ↦ if w' = v then 1 else 0) (P.intersectionForm_blowUpVertexEquiv v)
    (blowUpVertexEquiv_single_some v) y t w

/-- Every characteristic covector `(k, ε)` of the vertex blow-up `P.blowUpVertex v` with `Odd ε`
lies in the same $\mathrm{Spin}^c$ orbit as `(k, -1)`: adding `2 * A' (0, (ε + 1) / 2)` shifts the
exceptional value `ε` to `-1` while leaving the total-transform restriction `k` unchanged. -/
theorem isSpinCEquivalent_blowUpCharacteristic_neg_one (v : V) (k : P.characteristicVectors)
    (ε : ℤ) (hε : Odd ε) :
    (P.blowUpVertex v).IsSpinCEquivalent (P.blowUpCharacteristic v k ε hε)
      (P.blowUpCharacteristic v k (-1) (by decide)) :=
  isSpinCEquivalent_option_neg_one P (P.blowUpVertex v) (blowUpVertexEquiv v)
    (fun w ↦ if w = v then 1 else 0) (blowUpVertex_mulVec_none P v)
    (blowUpVertex_mulVec_some P v) (P.blowUpCharacteristic v)
    (fun l ε' hε' ↦ by rw [blowUpCharacteristic_val, blowUpCovectorEquiv_apply_none])
    (blowUpCharacteristic_apply_some P v) k ε hε

/-- Two lifted characteristic covectors of `P.blowUpVertex v` are $\mathrm{Spin}^c$-equivalent if
and only if their underlying covectors on `P` are $\mathrm{Spin}^c$-equivalent, regardless of their
odd exceptional values. -/
theorem isSpinCEquivalent_blowUpCharacteristic_iff (v : V) (k l : P.characteristicVectors)
    (ε₁ ε₂ : ℤ) (hε₁ : Odd ε₁) (hε₂ : Odd ε₂) :
    (P.blowUpVertex v).IsSpinCEquivalent (P.blowUpCharacteristic v k ε₁ hε₁)
      (P.blowUpCharacteristic v l ε₂ hε₂) ↔ P.IsSpinCEquivalent k l :=
  isSpinCEquivalent_option_iff P (P.blowUpVertex v) (blowUpVertexEquiv v)
    (fun w ↦ if w = v then 1 else 0) (blowUpVertex_mulVec_none P v)
    (blowUpVertex_mulVec_some P v) (P.blowUpCharacteristic v)
    (fun m ε hε ↦ by rw [blowUpCharacteristic_val, blowUpCovectorEquiv_apply_none])
    (blowUpCharacteristic_apply_some P v) k l ε₁ ε₂ hε₁ hε₂

/-- Explicit Neumann vertex blow-up bijection
`PaperLib.LowDimTopology.Plumbing.blowUpVertexCharacteristicOrbitsEquiv` on characteristic orbits:
`P.characteristicOrbits ≃ (P.blowUpVertex v).characteristicOrbits`, induced by lifting `k` to
`P.blowUpCharacteristic v k (-1) (by decide)` and restricting along total transforms in the inverse
direction. -/
def blowUpVertexCharacteristicOrbitsEquiv (v : V) :
    P.characteristicOrbits ≃ (P.blowUpVertex v).characteristicOrbits :=
  optionCharacteristicOrbitsEquiv P (P.blowUpVertex v) (P.blowUpCharacteristic v)
    (unblowUpVertexCharacteristic P v) (unblowUpVertexCharacteristic_blowUpCharacteristic P v)
    (exists_blowUpCharacteristic_eq P v) (isSpinCEquivalent_blowUpCharacteristic_neg_one P v)
    (isSpinCEquivalent_blowUpCharacteristic_iff P v)

/-- Evaluating `blowUpVertexCharacteristicOrbitsEquiv P v` on an orbit `[k]` sends it to the orbit
of `P.blowUpCharacteristic v k (-1) _`. -/
@[simp, grind =]
theorem blowUpVertexCharacteristicOrbitsEquiv_apply (v : V) (k : P.characteristicVectors) :
    blowUpVertexCharacteristicOrbitsEquiv P v (P.characteristicOrbit k) =
      (P.blowUpVertex v).characteristicOrbit (P.blowUpCharacteristic v k (-1) (by decide)) := by
  rw [P.characteristicOrbit_eq_mk]
  rfl

/-- Evaluating the inverse `(blowUpVertexCharacteristicOrbitsEquiv P v).symm` on an orbit `[k']`
sends it to the orbit of the total-transform restriction `unblowUpVertexCharacteristic P v k'`. -/
@[simp, grind =]
theorem blowUpVertexCharacteristicOrbitsEquiv_symm_apply (v : V)
    (k' : (P.blowUpVertex v).characteristicVectors) :
    (blowUpVertexCharacteristicOrbitsEquiv P v).symm
        ((P.blowUpVertex v).characteristicOrbit k') =
      P.characteristicOrbit (unblowUpVertexCharacteristic P v k') := by
  rw [(P.blowUpVertex v).characteristicOrbit_eq_mk]
  rfl

/-- The inverse vertex blow-up orbit bijection sends the orbit of any lifted characteristic covector
`(k, ε)` with `Odd ε` back to the orbit of `k`. -/
theorem blowUpVertexCharacteristicOrbitsEquiv_symm_blowUpCharacteristic (v : V)
    (k : P.characteristicVectors) (ε : ℤ) (hε : Odd ε) :
    (blowUpVertexCharacteristicOrbitsEquiv P v).symm
        ((P.blowUpVertex v).characteristicOrbit (P.blowUpCharacteristic v k ε hε)) =
      P.characteristicOrbit k := by
  rw [blowUpVertexCharacteristicOrbitsEquiv_symm_apply,
    unblowUpVertexCharacteristic_blowUpCharacteristic]

private theorem blowUpEdge_mulVec_none (u v : V) (h : P.toSimpleGraph.Adj u v)
    (y : V → ℤ) (t : ℤ) :
    ((P.blowUpEdge u v h).intersectionMatrix *ᵥ blowUpEdgeEquiv u v (y, t)) none = -t :=
  option_mulVec_apply_none P (P.blowUpEdge u v h) (blowUpEdgeEquiv u v)
    (P.intersectionForm_blowUpEdgeEquiv u v h) (blowUpEdgeEquiv_zero_one u v) y t

private theorem blowUpEdge_mulVec_some (u v : V) (h : P.toSimpleGraph.Adj u v)
    (y : V → ℤ) (t : ℤ) (w : V) :
    ((P.blowUpEdge u v h).intersectionMatrix *ᵥ blowUpEdgeEquiv u v (y, t)) (some w) =
      (P.intersectionMatrix *ᵥ y) w + (if w = u ∨ w = v then (1 : ℤ) else 0) * t :=
  option_mulVec_apply_some P (P.blowUpEdge u v h) (blowUpEdgeEquiv u v)
    (fun w' ↦ if w' = u ∨ w' = v then 1 else 0) (P.intersectionForm_blowUpEdgeEquiv u v h)
    (blowUpEdgeEquiv_single_some h.ne) y t w

/-- Every characteristic covector `(k, ε)` of the edge blow-up `P.blowUpEdge u v h` with `Odd ε`
lies in the same $\mathrm{Spin}^c$ orbit as `(k, -1)`. -/
theorem isSpinCEquivalent_blowUpEdgeCharacteristic_neg_one (u v : V)
    (h : P.toSimpleGraph.Adj u v) (k : P.characteristicVectors) (ε : ℤ) (hε : Odd ε) :
    (P.blowUpEdge u v h).IsSpinCEquivalent (P.blowUpEdgeCharacteristic u v h k ε hε)
      (P.blowUpEdgeCharacteristic u v h k (-1) (by decide)) :=
  isSpinCEquivalent_option_neg_one P (P.blowUpEdge u v h) (blowUpEdgeEquiv u v)
    (fun w ↦ if w = u ∨ w = v then 1 else 0) (blowUpEdge_mulVec_none P u v h)
    (blowUpEdge_mulVec_some P u v h) (P.blowUpEdgeCharacteristic u v h)
    (fun l ε' hε' ↦ by rw [blowUpEdgeCharacteristic_val, blowUpEdgeCovectorEquiv_apply_none])
    (blowUpEdgeCharacteristic_apply_some P u v h) k ε hε

/-- Two lifted characteristic covectors of `P.blowUpEdge u v h` are $\mathrm{Spin}^c$-equivalent if
and only if their underlying covectors on `P` are $\mathrm{Spin}^c$-equivalent, regardless of their
odd exceptional values. -/
theorem isSpinCEquivalent_blowUpEdgeCharacteristic_iff (u v : V) (h : P.toSimpleGraph.Adj u v)
    (k l : P.characteristicVectors) (ε₁ ε₂ : ℤ) (hε₁ : Odd ε₁) (hε₂ : Odd ε₂) :
    (P.blowUpEdge u v h).IsSpinCEquivalent (P.blowUpEdgeCharacteristic u v h k ε₁ hε₁)
      (P.blowUpEdgeCharacteristic u v h l ε₂ hε₂) ↔ P.IsSpinCEquivalent k l :=
  isSpinCEquivalent_option_iff P (P.blowUpEdge u v h) (blowUpEdgeEquiv u v)
    (fun w ↦ if w = u ∨ w = v then 1 else 0) (blowUpEdge_mulVec_none P u v h)
    (blowUpEdge_mulVec_some P u v h) (P.blowUpEdgeCharacteristic u v h)
    (fun m ε hε ↦ by rw [blowUpEdgeCharacteristic_val, blowUpEdgeCovectorEquiv_apply_none])
    (blowUpEdgeCharacteristic_apply_some P u v h) k l ε₁ ε₂ hε₁ hε₂

/-- Explicit Neumann edge blow-up bijection
`PaperLib.LowDimTopology.Plumbing.blowUpEdgeCharacteristicOrbitsEquiv` on characteristic orbits:
`P.characteristicOrbits ≃ (P.blowUpEdge u v h).characteristicOrbits`, induced by lifting `k` to
`P.blowUpEdgeCharacteristic u v h k (-1) (by decide)` and restricting along total transforms in the
inverse direction. -/
def blowUpEdgeCharacteristicOrbitsEquiv (u v : V) (h : P.toSimpleGraph.Adj u v) :
    P.characteristicOrbits ≃ (P.blowUpEdge u v h).characteristicOrbits :=
  optionCharacteristicOrbitsEquiv P (P.blowUpEdge u v h) (P.blowUpEdgeCharacteristic u v h)
    (unblowUpEdgeCharacteristic P u v h)
    (unblowUpEdgeCharacteristic_blowUpEdgeCharacteristic P u v h)
    (exists_blowUpEdgeCharacteristic_eq P u v h)
    (isSpinCEquivalent_blowUpEdgeCharacteristic_neg_one P u v h)
    (isSpinCEquivalent_blowUpEdgeCharacteristic_iff P u v h)

/-- Evaluating `blowUpEdgeCharacteristicOrbitsEquiv P u v h` on an orbit `[k]` sends it to the
orbit of `P.blowUpEdgeCharacteristic u v h k (-1) _`. -/
@[simp, grind =]
theorem blowUpEdgeCharacteristicOrbitsEquiv_apply (u v : V) (h : P.toSimpleGraph.Adj u v)
    (k : P.characteristicVectors) :
    blowUpEdgeCharacteristicOrbitsEquiv P u v h (P.characteristicOrbit k) =
      (P.blowUpEdge u v h).characteristicOrbit
        (P.blowUpEdgeCharacteristic u v h k (-1) (by decide)) := by
  rw [P.characteristicOrbit_eq_mk]
  rfl

/-- Evaluating the inverse `(blowUpEdgeCharacteristicOrbitsEquiv P u v h).symm` on an orbit `[k']`
sends it to the orbit of the total-transform restriction
`unblowUpEdgeCharacteristic P u v h k'`. -/
@[simp, grind =]
theorem blowUpEdgeCharacteristicOrbitsEquiv_symm_apply (u v : V) (h : P.toSimpleGraph.Adj u v)
    (k' : (P.blowUpEdge u v h).characteristicVectors) :
    (blowUpEdgeCharacteristicOrbitsEquiv P u v h).symm
        ((P.blowUpEdge u v h).characteristicOrbit k') =
      P.characteristicOrbit (unblowUpEdgeCharacteristic P u v h k') := by
  rw [(P.blowUpEdge u v h).characteristicOrbit_eq_mk]
  rfl

/-- The inverse edge blow-up orbit bijection sends the orbit of any lifted characteristic covector
`(k, ε)` with `Odd ε` back to the orbit of `k`. -/
theorem blowUpEdgeCharacteristicOrbitsEquiv_symm_blowUpEdgeCharacteristic (u v : V)
    (h : P.toSimpleGraph.Adj u v) (k : P.characteristicVectors) (ε : ℤ) (hε : Odd ε) :
    (blowUpEdgeCharacteristicOrbitsEquiv P u v h).symm
        ((P.blowUpEdge u v h).characteristicOrbit
          (P.blowUpEdgeCharacteristic u v h k ε hε)) =
      P.characteristicOrbit k := by
  rw [blowUpEdgeCharacteristicOrbitsEquiv_symm_apply,
    unblowUpEdgeCharacteristic_blowUpEdgeCharacteristic]

end CharacteristicOrbits

/-! ### 4. Sanity Checks on the `A₂` Plumbing -/

private theorem a2Plumbing_adj_zero_one : a2Plumbing.toSimpleGraph.Adj 0 1 := by
  by_contra h
  have hM := a2Plumbing.intersectionMatrix_apply_of_ne (by decide : (0 : Fin 2) ≠ 1)
  rw [a2Plumbing_intersectionMatrix] at hM
  simp [h] at hM

example :
    let k₀ : a2Plumbing.characteristicVectors :=
      ⟨a2Plumbing.canonicalCharacteristic,
        a2Plumbing.isCharacteristicVector_canonicalCharacteristic⟩
    (blowUpVertexCharacteristicOrbitsEquiv a2Plumbing 0).symm
        ((a2Plumbing.blowUpVertex 0).characteristicOrbit
          (a2Plumbing.blowUpCharacteristic 0 k₀ 3 (by decide))) =
      a2Plumbing.characteristicOrbit k₀ :=
  blowUpVertexCharacteristicOrbitsEquiv_symm_blowUpCharacteristic a2Plumbing 0 _ 3 (by decide)

example :
    let k₀ : a2Plumbing.characteristicVectors :=
      ⟨a2Plumbing.canonicalCharacteristic,
        a2Plumbing.isCharacteristicVector_canonicalCharacteristic⟩
    (blowUpEdgeCharacteristicOrbitsEquiv a2Plumbing 0 1 a2Plumbing_adj_zero_one).symm
        ((a2Plumbing.blowUpEdge 0 1 a2Plumbing_adj_zero_one).characteristicOrbit
          (a2Plumbing.blowUpEdgeCharacteristic 0 1 a2Plumbing_adj_zero_one k₀ 3 (by decide))) =
      a2Plumbing.characteristicOrbit k₀ :=
  blowUpEdgeCharacteristicOrbitsEquiv_symm_blowUpEdgeCharacteristic a2Plumbing 0 1
    a2Plumbing_adj_zero_one _ 3 (by decide)

end PaperLib.LowDimTopology.Plumbing

end

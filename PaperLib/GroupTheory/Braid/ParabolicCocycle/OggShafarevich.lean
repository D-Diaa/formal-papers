/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Braid.ParabolicCocycle.CocycleAction

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The Ogg--Shafarevich Dimension Formula for Parabolic Cocycle Quotients

This module computes the exact vector-space dimensions of the Dettweiler--Wewers parabolic
coboundary submodule `parabolicESubmodule g`, cocycle submodule `parabolicHSubmodule g`, and
parabolic quotient `ParabolicQuotient g` over a field `k` for a finite-dimensional vector space
`V`:

1. **Fixed-point and dual-fixed submodules**: defines `fixedSubmodule a`, `tupleFixedSubmodule g`,
   `dualFixedSubmodule a`, `dualTupleFixedSubmodule g`, and the irreducibility predicate
   `IsSimpleTuple g`.
2. **Rank-nullity and annihilator computations**: proves
   - `finrank_parabolicESubmodule_add` and `finrank_parabolicESubmodule_eq`:
     `finrank k E_g + finrank k V^g = finrank k V`;
   - `finrank_parabolicImageSubmodule_add`:
     `finrank k P_g + ∑ i, finrank k V^{g_i} = finrank k V * r`;
   - `dualAnnihilator_map_cocycleSumLinear`: identifies the dual annihilator of the image of
     `cocycleSumLinear g` on `parabolicImageSubmodule g` with `dualTupleFixedSubmodule g`, yielding
     `finrank_parabolicHSubmodule_add` and `finrank_parabolicHSubmodule_eq`.
3. **Ogg--Shafarevich dimension formula**: when `monodromyProd g = 1`, proves the exact identity
   `finrank k (ParabolicQuotient g) + ∑ i, finrank k (fixedSubmodule (g i)) + 2 * finrank k V =`
   `finrank k V * r + finrank k (tupleFixedSubmodule g) + finrank k (dualTupleFixedSubmodule g)`.
4. **Sharp formula for irreducible nonconstant tuples and rational witness**: deduces that under
   `IsSimpleTuple g` and `∃ i, g i ≠ 1`, both `tupleFixedSubmodule g = ⊥` and
   `dualTupleFixedSubmodule g = ⊥`; when additionally `monodromyProd g = 1`, proves
   `0 < finrank k V`, `2 ≤ r`, and `finrank k (ParabolicQuotient g) =`
   `finrank k V * (r - 2) - ∑ i, finrank k (fixedSubmodule (g i))`
   in both `ℕ` and `ℤ`, instantiated concretely on `ratThreeTuple` to compute
   `finrank ℚ (ParabolicQuotient ratThreeTuple) = 2`.

## Main definitions

* `TauCeti.BraidGroup.fixedSubmodule`, `TauCeti.BraidGroup.tupleFixedSubmodule`: fixed-point
  submodule `V^{g_i}` and simultaneous fixed-point submodule `V^g`.
* `TauCeti.BraidGroup.dualFixedSubmodule`, `TauCeti.BraidGroup.dualTupleFixedSubmodule`: dual
  fixed-point submodule `(V^*)^{g_i}` and simultaneous dual fixed-point submodule `(V^*)^g`.
* `TauCeti.BraidGroup.IsSimpleTuple`: irreducibility predicate for a tuple of linear
  automorphisms acting on `V`.

## Main results

* `TauCeti.BraidGroup.ker_coboundaryMap`: identifies `LinearMap.ker (coboundaryMap g)` with
  `tupleFixedSubmodule g`.
* `TauCeti.BraidGroup.finrank_parabolicESubmodule_add`,
  `TauCeti.BraidGroup.finrank_parabolicESubmodule_eq`: dimension of `E_g`.
* `TauCeti.BraidGroup.finrank_parabolicImageSubmodule_add`: dimension of `P_g`.
* `TauCeti.BraidGroup.dualAnnihilator_map_cocycleSumLinear`,
  `TauCeti.BraidGroup.finrank_map_cocycleSumLinear_add`,
  `TauCeti.BraidGroup.finrank_parabolicHSubmodule_add`,
  `TauCeti.BraidGroup.finrank_parabolicHSubmodule_add_sum`,
  `TauCeti.BraidGroup.finrank_parabolicHSubmodule_eq`: dual annihilator and dimension of `H_g`.
* `TauCeti.BraidGroup.finrank_parabolicQuotient_eq`: general Ogg--Shafarevich dimension formula
  for `W_g = H_g / E_g`.
* `TauCeti.BraidGroup.IsSimpleTuple.tupleFixedSubmodule_eq_bot`,
  `TauCeti.BraidGroup.IsSimpleTuple.dualTupleFixedSubmodule_eq_bot`,
  `TauCeti.BraidGroup.two_le_of_monodromyProd_eq_one_of_ne_one`,
  `TauCeti.BraidGroup.IsSimpleTuple.pos_finrank_and_two_le`,
  `TauCeti.BraidGroup.finrank_parabolicQuotient_add_of_isSimpleTuple`,
  `TauCeti.BraidGroup.finrank_parabolicQuotient_eq_of_isSimpleTuple_nat`,
  `TauCeti.BraidGroup.finrank_parabolicQuotient_eq_of_isSimpleTuple_int`: sharp dimension
  formula for simple nonconstant tuples.
* `TauCeti.BraidGroup.isSimpleTuple_ratThreeTuple`,
  `TauCeti.BraidGroup.fixedSubmodule_ratThreeTuple_eq_bot`,
  `TauCeti.BraidGroup.finrank_parabolicQuotient_ratThreeTuple`: concrete `ℚ`-witness of
  dimension `2`.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. III and Ch.
  XVII, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [J.-P. Serre, *Topics in Galois theory*][serre-galois] (2008), Research Notes in Mathematics 1,
  ISBN 978-1-56881-412-4, MR2363329.
* [S. Axler, *Linear algebra done right*][axler2024] (2024), Undergraduate Texts in Mathematics, Ch.
  3, Sections 3B and 3F, ISBN 978-3-031-41025-3.

## Tags

parabolic cohomology, Ogg--Shafarevich formula, braid group, dual annihilator, simple tuple
-/

public section

namespace TauCeti.BraidGroup

open PaperLib.GroupTheory.Braid.HurwitzAction

/-! ### 1. Fixed-Point Submodules and Tuple Irreducibility -/

section FixedSubmodules

variable {r : ℕ} {k V : Type*}

section Ring

variable [Ring k] [AddCommGroup V] [Module k V]

/-- Submodule of vectors fixed by `a : (V ≃ₗ[k] V)ᵐᵒᵖ` under `rightAct`. -/
@[expose] def fixedSubmodule (a : (V ≃ₗ[k] V)ᵐᵒᵖ) : Submodule k V :=
  LinearMap.ker (rightActLinear a - LinearMap.id)

/-- Definitional formula for `fixedSubmodule`. -/
theorem fixedSubmodule_def (a : (V ≃ₗ[k] V)ᵐᵒᵖ) :
    fixedSubmodule a = LinearMap.ker (rightActLinear a - LinearMap.id) := rfl

/-- Membership criterion for `fixedSubmodule a`. -/
@[simp, grind =]
theorem mem_fixedSubmodule {a : (V ≃ₗ[k] V)ᵐᵒᵖ} {v : V} :
    v ∈ fixedSubmodule a ↔ rightAct a v = v := by
  simp [fixedSubmodule_def, sub_eq_zero]

/-- Submodule of vectors simultaneously fixed by all coordinates of
`g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ`. -/
@[expose] def tupleFixedSubmodule (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) : Submodule k V :=
  ⨅ i : Fin r, fixedSubmodule (g i)

/-- Definitional formula for `tupleFixedSubmodule`. -/
theorem tupleFixedSubmodule_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    tupleFixedSubmodule g = ⨅ i : Fin r, fixedSubmodule (g i) := rfl

/-- Membership criterion for `tupleFixedSubmodule g`. -/
@[grind =]
theorem mem_tupleFixedSubmodule {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} {v : V} :
    v ∈ tupleFixedSubmodule g ↔ ∀ i : Fin r, rightAct (g i) v = v := by
  simp [tupleFixedSubmodule_def]

/-- The kernel of `coboundaryMap g` is `tupleFixedSubmodule g`. -/
@[simp]
theorem ker_coboundaryMap (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    LinearMap.ker (coboundaryMap g) = tupleFixedSubmodule g := by
  ext v
  simp [mem_tupleFixedSubmodule, funext_iff, sub_eq_zero]

end Ring

section CommRing

variable [CommRing k] [AddCommGroup V] [Module k V]

/-- Dual fixed-point submodule of `Module.Dual k V` for `a : (V ≃ₗ[k] V)ᵐᵒᵖ`, defined as the
dual annihilator of `LinearMap.range (rightActLinear a - LinearMap.id)`. -/
@[expose] def dualFixedSubmodule (a : (V ≃ₗ[k] V)ᵐᵒᵖ) : Submodule k (Module.Dual k V) :=
  (LinearMap.range (rightActLinear a - LinearMap.id)).dualAnnihilator

/-- Definitional formula for `dualFixedSubmodule`. -/
theorem dualFixedSubmodule_def (a : (V ≃ₗ[k] V)ᵐᵒᵖ) :
    dualFixedSubmodule a = (LinearMap.range (rightActLinear a - LinearMap.id)).dualAnnihilator :=
  rfl

/-- Membership criterion for `dualFixedSubmodule a`. -/
@[grind =]
theorem mem_dualFixedSubmodule {a : (V ≃ₗ[k] V)ᵐᵒᵖ} {φ : Module.Dual k V} :
    φ ∈ dualFixedSubmodule a ↔ ∀ v : V, φ (rightAct a v) = φ v := by
  simp only [dualFixedSubmodule_def, Submodule.mem_dualAnnihilator, LinearMap.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, LinearMap.sub_apply, rightActLinear_apply,
    LinearMap.id_apply, map_sub, sub_eq_zero]

/-- Dual fixed-point submodule of `Module.Dual k V` simultaneously fixed by every coordinate of
`g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ`. -/
@[expose] def dualTupleFixedSubmodule (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    Submodule k (Module.Dual k V) :=
  ⨅ i : Fin r, dualFixedSubmodule (g i)

/-- Definitional formula for `dualTupleFixedSubmodule`. -/
theorem dualTupleFixedSubmodule_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    dualTupleFixedSubmodule g = ⨅ i : Fin r, dualFixedSubmodule (g i) := rfl

/-- Membership criterion for `dualTupleFixedSubmodule g`. -/
@[grind =]
theorem mem_dualTupleFixedSubmodule {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} {φ : Module.Dual k V} :
    φ ∈ dualTupleFixedSubmodule g ↔ ∀ i : Fin r, ∀ v : V, φ (rightAct (g i) v) = φ v := by
  simp [dualTupleFixedSubmodule_def, mem_dualFixedSubmodule]

end CommRing

section Simple

variable [Semiring k] [AddCommMonoid V] [Module k V]

/-- Irreducibility predicate for a tuple `g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ`: `V` is nontrivial and
every `g`-invariant `k`-submodule of `V` is either `⊥` or `⊤`. -/
@[expose] def IsSimpleTuple (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule k V, (∀ i : Fin r, ∀ w ∈ W, rightAct (g i) w ∈ W) → W = ⊥ ∨ W = ⊤

/-- Definitional characterization of `IsSimpleTuple g`. -/
theorem isSimpleTuple_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    IsSimpleTuple g ↔
      Nontrivial V ∧
        ∀ W : Submodule k V, (∀ i : Fin r, ∀ w ∈ W, rightAct (g i) w ∈ W) → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

end Simple

end FixedSubmodules

/-! ### 2. Dimension Computations for `E_g`, `P_g`, `H_g`, and `W_g` -/

section DimensionFormulas

variable {r : ℕ} {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Rank-nullity dimension identity `finrank k E_g + finrank k V^g = finrank k V`. -/
theorem finrank_parabolicESubmodule_add (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    Module.finrank k (parabolicESubmodule g) + Module.finrank k (tupleFixedSubmodule g) =
      Module.finrank k V := by
  have hrn := (coboundaryMap g).finrank_range_add_finrank_ker
  rwa [← parabolicESubmodule_def, ker_coboundaryMap] at hrn

/-- Dimension formula `finrank k E_g = finrank k V - finrank k V^g`. -/
theorem finrank_parabolicESubmodule_eq (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    Module.finrank k (parabolicESubmodule g) =
      Module.finrank k V - Module.finrank k (tupleFixedSubmodule g) := by
  have h := finrank_parabolicESubmodule_add g
  omega

private def parabolicImageEquivPi (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    parabolicImageSubmodule g ≃ₗ[k]
      (i : Fin r) → LinearMap.range (rightActLinear (g i) - LinearMap.id) where
  toFun v i := ⟨v.1 i, mem_parabolicImageSubmodule.mp v.2 i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun i ↦ (f i).1, mem_parabolicImageSubmodule.mpr fun i ↦ (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Dimension identity for `parabolicImageSubmodule g`:
`finrank k P_g + ∑ i, finrank k V^{g_i} = finrank k V * r`. -/
theorem finrank_parabolicImageSubmodule_add (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    Module.finrank k (parabolicImageSubmodule g) +
        ∑ i : Fin r, Module.finrank k (fixedSubmodule (g i)) =
      Module.finrank k V * r := by
  rw [(parabolicImageEquivPi g).finrank_eq, Module.finrank_pi_fintype, ← Finset.sum_add_distrib]
  have hterm :
      ∀ i : Fin r,
        Module.finrank k (LinearMap.range (rightActLinear (g i) - LinearMap.id)) +
            Module.finrank k (fixedSubmodule (g i)) =
          Module.finrank k V := fun i ↦ by
    rw [fixedSubmodule_def]
    exact (rightActLinear (g i) - LinearMap.id).finrank_range_add_finrank_ker
  simp only [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin,
    smul_eq_mul, mul_comm]

omit [FiniteDimensional k V] in
private lemma mem_dualTupleFixed_iff_closure {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    {φ : Module.Dual k V} (hφ : φ ∈ dualTupleFixedSubmodule g)
    {a : (V ≃ₗ[k] V)ᵐᵒᵖ} (ha : a ∈ Subgroup.closure (Set.range g)) (u : V) :
    φ (rightAct a u) = φ u := by
  rw [mem_dualTupleFixedSubmodule] at hφ
  let S : Subgroup (V ≃ₗ[k] V)ᵐᵒᵖ :=
    { carrier := {x | ∀ w : V, φ (rightAct x w) = φ w}
      one_mem' := fun w ↦ by simp
      mul_mem' := fun {x y} hx hy w ↦ by rw [rightAct_mul, hy, hx]
      inv_mem' := fun {x} hx w ↦ by simpa using (hx (rightAct x⁻¹ w)).symm }
  have hle : Subgroup.closure (Set.range g) ≤ S := Subgroup.closure_le S |>.mpr <| by
    rintro _ ⟨i, rfl⟩ w
    exact hφ i w
  exact hle ha u

omit [FiniteDimensional k V] in
private lemma dualAnnihilator_cocycleSum_downward (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    {φ : Module.Dual k V}
    (hrel : ∀ i : Fin r, ∀ u : V,
      φ (rightAct (g i * suffixProd g i) u) = φ (rightAct (suffixProd g i) u)) :
    ∀ (d : ℕ) (i : Fin r), r - 1 - i.1 = d →
      (∀ u : V, φ (rightAct (suffixProd g i) u) = φ u) ∧
        (∀ u : V, φ (rightAct (g i) u) = φ u)
  | 0, i, hd => by
    have hilast : i.1 + 1 = r := by have := i.isLt; omega
    have hsuf : suffixProd g i = 1 := by
      rw [suffixProd_def, hilast, List.drop_of_length_le (by simp)]
      rfl
    refine ⟨fun u ↦ by rw [hsuf, rightAct_one], fun u ↦ ?_⟩
    simpa [hsuf] using hrel i u
  | d + 1, i, hd => by
    have hi1 : i.1 + 1 < r := by have := i.isLt; omega
    let i' : Fin r := ⟨i.1 + 1, hi1⟩
    have ih := dualAnnihilator_cocycleSum_downward g hrel d i' (by dsimp [i']; omega)
    have hsuf : ∀ u : V, φ (rightAct (suffixProd g i) u) = φ u := fun u ↦ by
      rw [← mul_suffixProd_succ g i hi1, rightAct_mul, ih.1, ih.2]
    refine ⟨hsuf, fun u ↦ ?_⟩
    have hr := hrel i u
    rw [rightAct_mul, hsuf (rightAct (g i) u), hsuf u] at hr
    exact hr

omit [FiniteDimensional k V] in
/-- The dual annihilator of `(parabolicImageSubmodule g).map (cocycleSumLinear g)` equals
`dualTupleFixedSubmodule g`. -/
theorem dualAnnihilator_map_cocycleSumLinear (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    ((parabolicImageSubmodule g).map (cocycleSumLinear g)).dualAnnihilator =
      dualTupleFixedSubmodule g := by
  ext φ
  rw [Submodule.mem_dualAnnihilator, mem_dualTupleFixedSubmodule]
  constructor
  · -- Step 1: Test `φ` on single-coordinate parabolic vectors and induct downward from `r - 1`.
    intro hφ
    have hrel : ∀ i : Fin r, ∀ u : V,
        φ (rightAct (g i * suffixProd g i) u) = φ (rightAct (suffixProd g i) u) := by
      intro i u
      let w : Fin r → V := Pi.single i (rightAct (g i) u - u)
      have hw : w ∈ parabolicImageSubmodule g := by
        rw [mem_parabolicImageSubmodule]
        intro q
        by_cases hq : q = i
        · subst hq
          exact ⟨u, by simp [w, rightAct_def]⟩
        · exact ⟨0, by simp [w, hq]⟩
      have hsum : cocycleSumLinear g w = rightAct (suffixProd g i) (rightAct (g i) u - u) := by
        rw [cocycleSumLinear_apply, cocycleSum_def, Finset.sum_eq_single i
          (fun q _ hq ↦ by simp [w, hq]) (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp [w]
      have h0 := hφ (cocycleSumLinear g w) (Submodule.mem_map.mpr ⟨w, hw, rfl⟩)
      rw [hsum, rightAct_sub, ← rightAct_mul, map_sub, sub_eq_zero] at h0
      exact h0
    intro i u
    exact (dualAnnihilator_cocycleSum_downward g hrel (r - 1 - i.1) i rfl).2 u
  · -- Step 2: Any dual-fixed `φ` annihilates each suffix-acted coordinate summand.
    intro hφ
    have hφ' : φ ∈ dualTupleFixedSubmodule g := mem_dualTupleFixedSubmodule.mpr hφ
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_parabolicImageSubmodule] at hv
    choose u hu using hv
    rw [cocycleSumLinear_apply, cocycleSum_def, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hui : rightAct (g i) (u i) - u i = v i := hu i
    rw [← hui, rightAct_sub, map_sub, mem_dualTupleFixed_iff_closure hφ'
      (suffixProd_mem_closure g i), mem_dualTupleFixed_iff_closure hφ'
      (suffixProd_mem_closure g i), hφ i (u i), sub_self]

/-- Dimension identity `finrank k ((parabolicImageSubmodule g).map (cocycleSumLinear g)) +`
`finrank k (dualTupleFixedSubmodule g) = finrank k V`. -/
theorem finrank_map_cocycleSumLinear_add (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    Module.finrank k ((parabolicImageSubmodule g).map (cocycleSumLinear g)) +
        Module.finrank k (dualTupleFixedSubmodule g) =
      Module.finrank k V := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq
    ((parabolicImageSubmodule g).map (cocycleSumLinear g))
  rwa [dualAnnihilator_map_cocycleSumLinear] at h

private def parabolicHSubmoduleKerEquiv (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    parabolicHSubmodule g ≃ₗ[k]
      LinearMap.ker ((cocycleSumLinear g).domRestrict (parabolicImageSubmodule g)) where
  toFun v := ⟨⟨v.1, (mem_parabolicHSubmodule.mp v.2).1⟩, by
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, cocycleSumLinear_apply]
    exact (mem_parabolicHSubmodule.mp v.2).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v.1.1, mem_parabolicHSubmodule.mpr ⟨v.1.2, by
    have hv := v.2
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, cocycleSumLinear_apply] at hv
    exact hv⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Dimension identity relating `parabolicHSubmodule g`, `parabolicImageSubmodule g`, and
`dualTupleFixedSubmodule g`. -/
theorem finrank_parabolicHSubmodule_add (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    Module.finrank k (parabolicHSubmodule g) + Module.finrank k V =
      Module.finrank k (parabolicImageSubmodule g) +
        Module.finrank k (dualTupleFixedSubmodule g) := by
  have hrn :=
    ((cocycleSumLinear g).domRestrict (parabolicImageSubmodule g)).finrank_range_add_finrank_ker
  have hrange : LinearMap.range ((cocycleSumLinear g).domRestrict (parabolicImageSubmodule g)) =
      (parabolicImageSubmodule g).map (cocycleSumLinear g) := by
    ext y
    simp [LinearMap.mem_range, Submodule.mem_map]
  rw [hrange, ← (parabolicHSubmoduleKerEquiv g).finrank_eq] at hrn
  have hdual := finrank_map_cocycleSumLinear_add g
  omega

/-- Additive Ogg--Shafarevich dimension identity for `parabolicHSubmodule g`. -/
theorem finrank_parabolicHSubmodule_add_sum (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    Module.finrank k (parabolicHSubmodule g) +
        ∑ i : Fin r, Module.finrank k (fixedSubmodule (g i)) +
        Module.finrank k V =
      Module.finrank k V * r + Module.finrank k (dualTupleFixedSubmodule g) := by
  have h1 := finrank_parabolicHSubmodule_add g
  have h2 := finrank_parabolicImageSubmodule_add g
  omega

/-- Explicit `ℕ`-subtraction dimension formula for `parabolicHSubmodule g`. -/
theorem finrank_parabolicHSubmodule_eq (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    Module.finrank k (parabolicHSubmodule g) =
      Module.finrank k V * r - ∑ i : Fin r, Module.finrank k (fixedSubmodule (g i)) -
        (Module.finrank k V - Module.finrank k (dualTupleFixedSubmodule g)) := by
  have h := finrank_parabolicHSubmodule_add_sum g
  have hle : Module.finrank k (dualTupleFixedSubmodule g) ≤ Module.finrank k V := by
    have hd := finrank_map_cocycleSumLinear_add g
    omega
  omega

/-- **Ogg--Shafarevich dimension formula** for `ParabolicQuotient g` when `monodromyProd g = 1`:
`finrank k (ParabolicQuotient g) + ∑ i, finrank k (fixedSubmodule (g i)) + 2 * finrank k V =`
`finrank k V * r + finrank k (tupleFixedSubmodule g) + finrank k (dualTupleFixedSubmodule g)`. -/
theorem finrank_parabolicQuotient_eq {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hg : monodromyProd g = 1) :
    Module.finrank k (ParabolicQuotient g) +
        ∑ i : Fin r, Module.finrank k (fixedSubmodule (g i)) +
        2 * Module.finrank k V =
      Module.finrank k V * r + Module.finrank k (tupleFixedSubmodule g) +
        Module.finrank k (dualTupleFixedSubmodule g) := by
  have hle : parabolicESubmodule g ≤ parabolicHSubmodule g :=
    parabolicESubmodule_le_parabolicHSubmodule hg
  have hcomap_eq :
      Module.finrank k ((parabolicESubmodule g).comap (parabolicHSubmodule g).subtype) =
        Module.finrank k (parabolicESubmodule g) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hquot :
      Module.finrank k (ParabolicQuotient g) + Module.finrank k (parabolicESubmodule g) =
        Module.finrank k (parabolicHSubmodule g) := by
    have hq :=
      ((parabolicESubmodule g).comap (parabolicHSubmodule g).subtype).finrank_quotient_add_finrank
    rwa [hcomap_eq] at hq
  have hE := finrank_parabolicESubmodule_add g
  have hH := finrank_parabolicHSubmodule_add_sum g
  omega

end DimensionFormulas

/-! ### 3. Sharp Formula for Simple Nonconstant Tuples and Rational Witness -/

section SimpleTuple

variable {r : ℕ} {k V : Type*}

section GeneralSimple

variable [CommRing k] [AddCommGroup V] [Module k V]

/-- Under `IsSimpleTuple g` and `∃ i, g i ≠ 1`, the joint fixed submodule
`tupleFixedSubmodule g` is `⊥`. -/
theorem IsSimpleTuple.tupleFixedSubmodule_eq_bot {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hs : IsSimpleTuple g) (hne : ∃ i : Fin r, g i ≠ 1) :
    tupleFixedSubmodule g = ⊥ := by
  have hinv :
      ∀ i : Fin r, ∀ w ∈ tupleFixedSubmodule g, rightAct (g i) w ∈ tupleFixedSubmodule g := by
    intro i w hw
    rw [mem_tupleFixedSubmodule] at hw ⊢
    intro j
    rw [hw i]
    exact hw j
  rcases hs.2 (tupleFixedSubmodule g) hinv with hbot | htop
  · exact hbot
  · exfalso
    rcases hne with ⟨i, hi⟩
    apply hi
    apply MulOpposite.unop_injective
    ext v
    have hv : v ∈ tupleFixedSubmodule g := htop ▸ Submodule.mem_top
    rw [mem_tupleFixedSubmodule] at hv
    exact hv i

/-- Under `IsSimpleTuple g` and `∃ i, g i ≠ 1`, the dual fixed submodule
`dualTupleFixedSubmodule g` is `⊥`. -/
theorem IsSimpleTuple.dualTupleFixedSubmodule_eq_bot {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hs : IsSimpleTuple g) (hne : ∃ i : Fin r, g i ≠ 1) :
    dualTupleFixedSubmodule g = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  rw [mem_dualTupleFixedSubmodule] at hφ
  have hker_inv : ∀ i : Fin r, ∀ w ∈ LinearMap.ker φ, rightAct (g i) w ∈ LinearMap.ker φ := by
    intro i w hw
    rw [LinearMap.mem_ker] at hw ⊢
    rw [hφ i w, hw]
  rcases hs.2 (LinearMap.ker φ) hker_inv with hbot | htop
  · exfalso
    rcases hne with ⟨i, hi⟩
    apply hi
    apply MulOpposite.unop_injective
    ext v
    have hdiff : rightAct (g i) v - v ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, hφ i v, sub_self]
    rw [hbot, Submodule.mem_bot, sub_eq_zero] at hdiff
    exact hdiff
  · ext v
    have hv : v ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    simpa [LinearMap.mem_ker] using hv

/-- Any tuple with `monodromyProd g = 1` and `∃ i, g i ≠ 1` must have length `2 ≤ r`. -/
theorem two_le_of_monodromyProd_eq_one_of_ne_one {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hg : monodromyProd g = 1) (hne : ∃ i : Fin r, g i ≠ 1) : 2 ≤ r := by
  rcases hne with ⟨i, hi⟩
  by_contra hlt
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with rfl | rfl
  · exact i.elim0
  · rw [Fin.eq_zero i] at hi
    rw [monodromyProd_one] at hg
    exact hi hg

end GeneralSimple

section FieldSimple

variable [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- For a simple nonconstant tuple with `monodromyProd g = 1`, `0 < finrank k V` and `2 ≤ r`. -/
theorem IsSimpleTuple.pos_finrank_and_two_le {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hs : IsSimpleTuple g) (hg : monodromyProd g = 1) (hne : ∃ i : Fin r, g i ≠ 1) :
    0 < Module.finrank k V ∧ 2 ≤ r := by
  have : Nontrivial V := hs.1
  exact ⟨Module.finrank_pos, two_le_of_monodromyProd_eq_one_of_ne_one hg hne⟩

/-- Additive sharp Ogg--Shafarevich dimension formula under `IsSimpleTuple g`,
`monodromyProd g = 1`, and `∃ i, g i ≠ 1`. -/
theorem finrank_parabolicQuotient_add_of_isSimpleTuple {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hs : IsSimpleTuple g) (hg : monodromyProd g = 1) (hne : ∃ i : Fin r, g i ≠ 1) :
    Module.finrank k (ParabolicQuotient g) +
        ∑ i : Fin r, Module.finrank k (fixedSubmodule (g i)) =
      Module.finrank k V * (r - 2) := by
  have hmain := finrank_parabolicQuotient_eq hg
  rw [hs.tupleFixedSubmodule_eq_bot hne, hs.dualTupleFixedSubmodule_eq_bot hne,
    finrank_bot, finrank_bot, add_zero, add_zero] at hmain
  have hr2 : 2 ≤ r := two_le_of_monodromyProd_eq_one_of_ne_one hg hne
  have hr_eq : Module.finrank k V * r = Module.finrank k V * (r - 2) + 2 * Module.finrank k V := by
    have hsplit : r = (r - 2) + 2 := (Nat.sub_add_cancel hr2).symm
    conv_lhs => rw [hsplit, mul_add]
    ring
  omega

/-- Sharp `ℕ` Ogg--Shafarevich formula under `IsSimpleTuple g`, `monodromyProd g = 1`, and
`∃ i, g i ≠ 1`. -/
theorem finrank_parabolicQuotient_eq_of_isSimpleTuple_nat {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hs : IsSimpleTuple g) (hg : monodromyProd g = 1) (hne : ∃ i : Fin r, g i ≠ 1) :
    Module.finrank k (ParabolicQuotient g) =
      Module.finrank k V * (r - 2) - ∑ i : Fin r, Module.finrank k (fixedSubmodule (g i)) := by
  have h := finrank_parabolicQuotient_add_of_isSimpleTuple hs hg hne
  omega

/-- Sharp `ℤ` Ogg--Shafarevich formula under `IsSimpleTuple g`, `monodromyProd g = 1`, and
`∃ i, g i ≠ 1`. -/
theorem finrank_parabolicQuotient_eq_of_isSimpleTuple_int {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hs : IsSimpleTuple g) (hg : monodromyProd g = 1) (hne : ∃ i : Fin r, g i ≠ 1) :
    (Module.finrank k (ParabolicQuotient g) : ℤ) =
      (Module.finrank k V : ℤ) * ((r : ℤ) - 2) -
        ∑ i : Fin r, (Module.finrank k (fixedSubmodule (g i)) : ℤ) := by
  have h := finrank_parabolicQuotient_add_of_isSimpleTuple hs hg hne
  have hr2 : 2 ≤ r := two_le_of_monodromyProd_eq_one_of_ne_one hg hne
  have hz := congrArg (Nat.cast (R := ℤ)) h
  push_cast [hr2] at hz ⊢
  linarith

end FieldSimple

section RationalWitnessOggShafarevich

private lemma ratRot90Mat2_vecMul_eval (w : Fin 2 → ℚ) :
    Matrix.vecMul w (ratRot90Mat2 : Matrix (Fin 2) (Fin 2) ℚ) = ![w 1, -w 0] := by
  ext j
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  fin_cases j <;> simp [ratRot90Mat2]

private lemma ratNegIdMat2_vecMul_eval (w : Fin 2 → ℚ) :
    Matrix.vecMul w (ratNegIdMat2 : Matrix (Fin 2) (Fin 2) ℚ) = ![-w 0, -w 1] := by
  ext j
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  fin_cases j <;> simp [ratNegIdMat2]

/-- The rational `3`-tuple `ratThreeTuple` acts irreducibly on `Fin 2 → ℚ`. -/
theorem isSimpleTuple_ratThreeTuple : IsSimpleTuple ratThreeTuple := by
  refine ⟨inferInstance, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_top_iff']
    -- Step 1: Pick nonzero `w ∈ W` and form its `90°`-rotated partner `![w 1, -w 0] ∈ W`.
    obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hbot
    have hw1 : rightAct (ratThreeTuple 1) w ∈ W := hW 1 w hwW
    have hw1' : ![w 1, -w 0] ∈ W := by
      change Matrix.vecMul w (ratRot90Mat2 : Matrix (Fin 2) (Fin 2) ℚ) ∈ W at hw1
      rwa [ratRot90Mat2_vecMul_eval] at hw1
    -- Step 2: Combine `w` and `![w 1, -w 0]` to isolate the two standard basis vectors in `W`.
    have hdet : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
      intro hsq
      have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      exact hw0 (by ext k; fin_cases k <;> simp [h0, h1])
    have he0 : Pi.single (0 : Fin 2) (1 : ℚ) ∈ W := by
      have hsmul0 : w 0 • w + w 1 • ![w 1, -w 0] ∈ W :=
        W.add_mem (W.smul_mem _ hwW) (W.smul_mem _ hw1')
      have hinv := W.smul_mem (w 0 ^ 2 + w 1 ^ 2)⁻¹ hsmul0
      have heq : (w 0 ^ 2 + w 1 ^ 2)⁻¹ • (w 0 • w + w 1 • ![w 1, -w 0]) =
          Pi.single (0 : Fin 2) (1 : ℚ) := by
        ext k
        fin_cases k
        · change (w 0 ^ 2 + w 1 ^ 2)⁻¹ * (w 0 * w 0 + w 1 * w 1) = 1
          field_simp
        · change (w 0 ^ 2 + w 1 ^ 2)⁻¹ * (w 0 * w 1 + w 1 * (-w 0)) = 0
          ring
      rwa [heq] at hinv
    have he1 : Pi.single (1 : Fin 2) (1 : ℚ) ∈ W := by
      have hsmul1 : w 1 • w + (-w 0) • ![w 1, -w 0] ∈ W :=
        W.add_mem (W.smul_mem _ hwW) (W.smul_mem _ hw1')
      have hinv := W.smul_mem (w 0 ^ 2 + w 1 ^ 2)⁻¹ hsmul1
      have heq : (w 0 ^ 2 + w 1 ^ 2)⁻¹ • (w 1 • w + (-w 0) • ![w 1, -w 0]) =
          Pi.single (1 : Fin 2) (1 : ℚ) := by
        ext k
        fin_cases k
        · change (w 0 ^ 2 + w 1 ^ 2)⁻¹ * (w 1 * w 0 + (-w 0) * w 1) = 0
          ring
        · change (w 0 ^ 2 + w 1 ^ 2)⁻¹ * (w 1 * w 1 + (-w 0) * (-w 0)) = 1
          field_simp
          ring
      rwa [heq] at hinv
    -- Step 3: Span any `v : Fin 2 → ℚ` by `he0` and `he1`.
    intro v
    have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : ℚ) + v 1 • Pi.single (1 : Fin 2) (1 : ℚ) := by
      ext k
      fin_cases k <;> simp
    rw [hv]
    exact W.add_mem (W.smul_mem _ he0) (W.smul_mem _ he1)

private lemma fixed_of_rot90_eq {w : Fin 2 → ℚ}
    (hw : Matrix.vecMul w (ratRot90Mat2 : Matrix (Fin 2) (Fin 2) ℚ) = w) : w = 0 := by
  have h0 := congrFun hw 0
  have h1 := congrFun hw 1
  rw [ratRot90Mat2_vecMul_eval] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  ext k; fin_cases k <;> dsimp <;> linarith

/-- Each matrix in `ratThreeTuple` has trivial fixed subspace in `Fin 2 → ℚ`. -/
theorem fixedSubmodule_ratThreeTuple_eq_bot (i : Fin 3) :
    fixedSubmodule (ratThreeTuple i) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [mem_fixedSubmodule] at hw
  fin_cases i <;> dsimp at hw
  · have h0 := congrFun hw 0
    have h1 := congrFun hw 1
    change Matrix.vecMul w (ratNegIdMat2 : Matrix (Fin 2) (Fin 2) ℚ) 0 = w 0 at h0
    change Matrix.vecMul w (ratNegIdMat2 : Matrix (Fin 2) (Fin 2) ℚ) 1 = w 1 at h1
    rw [ratNegIdMat2_vecMul_eval] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext k; fin_cases k <;> dsimp <;> linarith
  · exact fixed_of_rot90_eq hw
  · exact fixed_of_rot90_eq hw

/-- `ParabolicQuotient ratThreeTuple` has dimension `2` over `ℚ` by the sharp Ogg--Shafarevich
formula. -/
theorem finrank_parabolicQuotient_ratThreeTuple :
    Module.finrank ℚ (ParabolicQuotient ratThreeTuple) = 2 := by
  have hne : ∃ i : Fin 3, ratThreeTuple i ≠ 1 := by
    refine ⟨0, fun h ↦ ?_⟩
    have hv := congrArg (fun g : ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ))ᵐᵒᵖ ↦
      rightAct g ![1, 0] 0) h
    change Matrix.vecMul ![1, 0] (ratNegIdMat2 : Matrix (Fin 2) (Fin 2) ℚ) 0 = 1 at hv
    rw [ratNegIdMat2_vecMul_eval] at hv
    norm_num at hv
  have hsharp := finrank_parabolicQuotient_eq_of_isSimpleTuple_nat
    isSimpleTuple_ratThreeTuple ratThreeTuple_monodromyProd_eq_one hne
  have hsum : ∑ i : Fin 3, Module.finrank ℚ (fixedSubmodule (ratThreeTuple i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [fixedSubmodule_ratThreeTuple_eq_bot i, finrank_bot]
  rw [hsum] at hsharp
  simpa using hsharp

end RationalWitnessOggShafarevich

end SimpleTuple

end TauCeti.BraidGroup

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.HopfAlgebra.Nichols.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Coalgebra.Convolution

/-!
# Self-Duality of the Nichols Hopf Algebras $\mathbb{H}_{2^{m+1}}$

This module constructs the canonical self-duality bialgebra homomorphism
`PaperLib.HopfAlgebra.NicholsHopf.dualBialgHom` from `HopfAlgebra.NicholsHopf R m` to its finite
convolution dual `TauCeti.ConvolutionDual R (HopfAlgebra.NicholsHopf R m)` over any commutative
ring `R`, derives its explicit closed formula on every canonical basis element `basisElem b S`, and
promotes it to a canonical bialgebra equivalence `PaperLib.HopfAlgebra.NicholsHopf.dualBialgEquiv`
whenever `2` is invertible in `R` (`[Invertible (2 : R)]`). All results are proved unconditionally
under standard Lean axioms.

Let `dualBasis b S` denote the dual basis functional `(g^b x_S)^*` in
`TauCeti.ConvolutionDual R (NicholsHopf R m)`. The map `dualBialgHom` sends
$g \mapsto 1^* - g^*$ and $x_i \mapsto x_i^* - (gx_i)^*$, and on every basis monomial
$e_{b, S} = g^b x_S$ satisfies
\[
  \Phi(e_{b, S}) = (-1)^{[b]|S|} \bigl(e_{0, S}^* + (-1)^{[b] + |S|} e_{1, S}^*\bigr).
\]
For each fixed subset $S \subseteq \mathrm{Fin}\, m$, the $2 \times 2$ block on
$(e_{0, S}, e_{1, S})$ squares to $2 I_2$, yielding an explicit two-sided inverse when
`[Invertible (2 : R)]`. Over `ZMod 2`, $\Phi(1 + g) = 0$ while $1 + g \neq 0$, demonstrating
sharpness of the invertibility hypothesis.

## Main definitions

* `PaperLib.HopfAlgebra.NicholsHopf.dualBasis`: dual basis functional `(g^b x_S)^*` in
  `TauCeti.ConvolutionDual R (NicholsHopf R m)`.
* `PaperLib.HopfAlgebra.NicholsHopf.dualG`, `PaperLib.HopfAlgebra.NicholsHopf.dualX`:
  distinguished group-like and skew-primitive dual generators `1^* - g^*` and `x_i^* - (gx_i)^*`.
* `PaperLib.HopfAlgebra.NicholsHopf.dualAlgHom`,
  `PaperLib.HopfAlgebra.NicholsHopf.dualBialgHom`: canonical `R`-algebra and `R`-bialgebra
  homomorphism into the convolution dual over any commutative ring `R`.
* `PaperLib.HopfAlgebra.NicholsHopf.dualInvLinearMap`,
  `PaperLib.HopfAlgebra.NicholsHopf.dualBialgEquiv`: explicit `R`-linear inverse and canonical
  self-duality bialgebra equivalence under `[Invertible (2 : R)]`.

## Main results

* `PaperLib.HopfAlgebra.NicholsHopf.dualBasis_decomp`,
  `PaperLib.HopfAlgebra.NicholsHopf.convMul_ofConv_basisElem`,
  `PaperLib.HopfAlgebra.NicholsHopf.convOne_eq_dualBasis`: dual-basis decomposition and explicit
  convolution multiplication on canonical basis elements.
* `PaperLib.HopfAlgebra.NicholsHopf.dualBialgHom_g`,
  `PaperLib.HopfAlgebra.NicholsHopf.dualBialgHom_x`,
  `PaperLib.HopfAlgebra.NicholsHopf.dualBialgHom_basisElem`: generator values and explicit closed
  formula for `dualBialgHom` on every `basisElem b S`.
* `PaperLib.HopfAlgebra.NicholsHopf.dualBialgEquiv_symm_dualBasis`,
  `PaperLib.HopfAlgebra.NicholsHopf.dualBialgEquiv_symm_dualBasis_one`,
  `PaperLib.HopfAlgebra.NicholsHopf.dualBialgEquiv_symm_dualBasis_g`,
  `PaperLib.HopfAlgebra.NicholsHopf.dualBialgEquiv_symm_dualBasis_x`,
  `PaperLib.HopfAlgebra.NicholsHopf.dualBialgEquiv_symm_dualBasis_gx`: explicit inverse formulas
  for `dualBialgEquiv.symm`.
* `PaperLib.HopfAlgebra.NicholsHopf.finrank_rat_two`,
  `PaperLib.HopfAlgebra.NicholsHopf.x_zero_mul_x_one_ne_rat`,
  `PaperLib.HopfAlgebra.NicholsHopf.dualBialgEquiv_rat_one_symm_one`,
  `PaperLib.HopfAlgebra.NicholsHopf.dualBialgEquiv_rat_two_x_mul_ne_zero`,
  `PaperLib.HopfAlgebra.NicholsHopf.not_injective_dualBialgHom_zmod_two`: concrete witnesses on `ℚ`
  and characteristic-`2` sharpness over `ZMod 2`.

## References

* W. D. Nichols, *Bialgebras of type one*, Communications in Algebra **6** (1978), 1521–1552,
  `doi:10.1080/00927877808822306`.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics **82**, American Mathematical Society, 1993, `doi:10.1090/cbms/082`.
* D. E. Radford, *Hopf Algebras*, Series on Knots and Everything **49**, World Scientific, 2011,
  `doi:10.1142/8055`.

## Tags

Nichols Hopf algebra, Sweedler algebra, convolution dual, self-duality, bialgebra
-/

public section

open Coalgebra Bialgebra TensorProduct HopfAlgebra HopfAlgebra.NicholsHopf

universe u

namespace PaperLib.HopfAlgebra.NicholsHopf

section DualBasis

variable {R : Type u} [CommRing R] {m : ℕ}

/-- Dual basis functional `(g^b x_S)^*` in `TauCeti.ConvolutionDual R (NicholsHopf R m)`
extracting the `(b, S)`-coordinate. -/
@[expose] noncomputable def dualBasis (b : Bool) (S : Finset (Fin m)) :
    TauCeti.ConvolutionDual R (NicholsHopf R m) :=
  WithConv.toConv ((basis (R := R) (m := m)).coord (b, S))

/-- Definitional unfolding of `dualBasis`. -/
theorem dualBasis_def (b : Bool) (S : Finset (Fin m)) :
    (dualBasis b S : TauCeti.ConvolutionDual R (NicholsHopf R m)) =
      WithConv.toConv ((basis (R := R) (m := m)).coord (b, S)) := rfl

/-- Evaluation of `dualBasis b S` on `u : NicholsHopf R m` equals `u.coeff (b, S)`. -/
@[simp, grind =]
theorem dualBasis_ofConv_apply (b : Bool) (S : Finset (Fin m)) (u : NicholsHopf R m) :
    (dualBasis b S).ofConv u = u.coeff (b, S) := by
  rw [dualBasis_def, WithConv.ofConv_toConv, basis_coord_apply]

/-- Kronecker delta evaluation of `dualBasis b S` on `basisElem b' S'`. -/
@[grind =]
theorem dualBasis_ofConv_basisElem (b : Bool) (S : Finset (Fin m))
    (b' : Bool) (S' : Finset (Fin m)) :
    (dualBasis b S : TauCeti.ConvolutionDual R (NicholsHopf R m)).ofConv (basisElem b' S') =
      if b' = b ∧ S' = S then 1 else 0 := by
  simp only [dualBasis_ofConv_apply, basisElem_coeff, Prod.mk.injEq, eq_comm]

/-- Every element of `TauCeti.ConvolutionDual R (NicholsHopf R m)` expands uniquely in
`dualBasis`. -/
theorem dualBasis_decomp (φ : TauCeti.ConvolutionDual R (NicholsHopf R m)) :
    ∑ p : Bool × Finset (Fin m), φ.ofConv (basisElem p.1 p.2) • dualBasis p.1 p.2 = φ := by
  apply WithConv.ofConv_injective
  refine linearMap_ext fun b S ↦ ?_
  rw [show (∑ p : Bool × Finset (Fin m),
      φ.ofConv (basisElem p.1 p.2) • dualBasis p.1 p.2).ofConv =
      ∑ p : Bool × Finset (Fin m),
        (φ.ofConv (basisElem p.1 p.2) • dualBasis p.1 p.2).ofConv from
    map_sum (WithConv.linearEquiv R _) _ _]
  rw [LinearMap.sum_apply, Finset.sum_eq_single (b, S)]
  · simp
  · intro p _ hne
    have hnot : ¬ (b = p.1 ∧ S = p.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
    rw [WithConv.ofConv_smul, LinearMap.smul_apply, dualBasis_ofConv_basisElem]
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ (b, S)) h

/-- Evaluation of a convolution product in `TauCeti.ConvolutionDual R (NicholsHopf R m)` on a
canonical basis element `basisElem b S`. -/
theorem convMul_ofConv_basisElem (φ ψ : TauCeti.ConvolutionDual R (NicholsHopf R m))
    (b : Bool) (S : Finset (Fin m)) :
    (φ * ψ).ofConv (basisElem b S) =
      ∑ T ∈ S.powerset, (-1 : R) ^ invCount T (S \ T) *
        (φ.ofConv (basisElem (xor b (T.card % 2 == 1)) (S \ T)) *
          ψ.ofConv (basisElem b T)) := by
  rw [LinearMap.convMul_apply, comul_basisElem, map_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [map_smul, map_smul, TensorProduct.map_tmul, LinearMap.mul'_apply, smul_eq_mul]

/-- The multiplicative unit `1` of `TauCeti.ConvolutionDual R (NicholsHopf R m)` equals
`dualBasis false ∅ + dualBasis true ∅`. -/
theorem convOne_eq_dualBasis :
    (1 : TauCeti.ConvolutionDual R (NicholsHopf R m)) =
      dualBasis false ∅ + dualBasis true ∅ := by
  apply WithConv.ofConv_injective
  refine linearMap_ext fun b S ↦ ?_
  rw [LinearMap.ofConv_one_eq_counit, counit_basisElem, WithConv.ofConv_add, LinearMap.add_apply,
    dualBasis_ofConv_basisElem, dualBasis_ofConv_basisElem]
  cases b <;> by_cases hS : S = ∅ <;> simp [hS]

/-- Distinguished group-like dual generator `1^* - g^*` in
`TauCeti.ConvolutionDual R (NicholsHopf R m)`. -/
@[expose] noncomputable def dualG : TauCeti.ConvolutionDual R (NicholsHopf R m) :=
  dualBasis false ∅ - dualBasis true ∅

/-- Distinguished skew-primitive dual generator `x_i^* - (gx_i)^*` in
`TauCeti.ConvolutionDual R (NicholsHopf R m)`. -/
@[expose] noncomputable def dualX (i : Fin m) : TauCeti.ConvolutionDual R (NicholsHopf R m) :=
  dualBasis false {i} - dualBasis true {i}

/-- Definitional unfolding of `dualG`. -/
theorem dualG_def :
    (dualG : TauCeti.ConvolutionDual R (NicholsHopf R m)) =
      dualBasis false ∅ - dualBasis true ∅ := rfl

/-- Definitional unfolding of `dualX`. -/
theorem dualX_def (i : Fin m) :
    (dualX i : TauCeti.ConvolutionDual R (NicholsHopf R m)) =
      dualBasis false {i} - dualBasis true {i} := rfl

/-- Evaluation of `dualG` on a canonical basis element `basisElem b S`. -/
@[simp, grind =]
theorem dualG_ofConv_basisElem (b : Bool) (S : Finset (Fin m)) :
    (dualG : TauCeti.ConvolutionDual R (NicholsHopf R m)).ofConv (basisElem b S) =
      if S = ∅ then (if b then -1 else 1) else 0 := by
  rw [dualG_def, WithConv.ofConv_sub, LinearMap.sub_apply, dualBasis_ofConv_basisElem,
    dualBasis_ofConv_basisElem]
  cases b <;> by_cases hS : S = ∅ <;> simp [hS]

/-- Evaluation of `dualX i` on a canonical basis element `basisElem b S`. -/
@[simp, grind =]
theorem dualX_ofConv_basisElem (i : Fin m) (b : Bool) (S : Finset (Fin m)) :
    (dualX i : TauCeti.ConvolutionDual R (NicholsHopf R m)).ofConv (basisElem b S) =
      if S = {i} then (if b then -1 else 1) else 0 := by
  rw [dualX_def, WithConv.ofConv_sub, LinearMap.sub_apply, dualBasis_ofConv_basisElem,
    dualBasis_ofConv_basisElem]
  cases b <;> by_cases hS : S = {i} <;> simp [hS]

/-- Evaluation of `dualG` at `1 : NicholsHopf R m`. -/
@[simp, grind =]
theorem dualG_ofConv_one :
    (dualG : TauCeti.ConvolutionDual R (NicholsHopf R m)).ofConv 1 = 1 := by
  rw [← basisElem_false_empty, dualG_ofConv_basisElem]; simp

/-- Evaluation of `dualX i` at `1 : NicholsHopf R m`. -/
@[simp, grind =]
theorem dualX_ofConv_one (i : Fin m) :
    (dualX i : TauCeti.ConvolutionDual R (NicholsHopf R m)).ofConv 1 = 0 := by
  rw [← basisElem_false_empty, dualX_ofConv_basisElem]; simp

/-- The dual generator `dualG` satisfies `dualG * dualG = 1` in `ConvolutionDual`. -/
theorem dualG_mul_dualG :
    (dualG : TauCeti.ConvolutionDual R (NicholsHopf R m)) * dualG = 1 := by
  apply WithConv.ofConv_injective
  refine linearMap_ext fun b S ↦ ?_
  rw [convMul_ofConv_basisElem, LinearMap.ofConv_one_eq_counit, counit_basisElem]
  by_cases hS : S = ∅
  · subst hS; cases b <;> simp
  · simp only [hS, ↓reduceIte]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    by_cases hT0 : T = ∅
    · subst hT0; simp [hS]
    · simp [hT0]

/-- Each dual skew-primitive generator `dualX i` squares to `0` in `ConvolutionDual`. -/
theorem dualX_mul_dualX_self (i : Fin m) :
    (dualX i : TauCeti.ConvolutionDual R (NicholsHopf R m)) * dualX i = 0 := by
  apply WithConv.ofConv_injective
  refine linearMap_ext fun b S ↦ ?_
  rw [convMul_ofConv_basisElem, WithConv.ofConv_zero, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  by_cases h1 : S \ T = {i}
  · by_cases h2 : T = {i}
    · exfalso
      have hi : i ∈ S \ T := h1.symm ▸ Finset.mem_singleton_self i
      exact (Finset.mem_sdiff.mp hi).2 (h2.symm ▸ Finset.mem_singleton_self i)
    · simp [h2]
  · simp [h1]

/-- The dual generators skew-commute: `dualX i * dualG = -(dualG * dualX i)`. -/
theorem dualX_mul_dualG (i : Fin m) :
    (dualX i : TauCeti.ConvolutionDual R (NicholsHopf R m)) * dualG = -(dualG * dualX i) := by
  apply WithConv.ofConv_injective
  refine linearMap_ext fun b S ↦ ?_
  rw [convMul_ofConv_basisElem, WithConv.ofConv_neg, LinearMap.neg_apply, convMul_ofConv_basisElem]
  by_cases hS : S = {i}
  · subst hS
    rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
    · rw [Finset.sum_eq_single ({i} : Finset (Fin m))]
      · cases b <;> simp
      · intro T _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_powerset_self _) h
    · intro T _ hne; simp [hne]
    · intro h; exact absurd (Finset.empty_mem_powerset _) h
  · have hL : ∀ T ∈ S.powerset,
        (-1 : R) ^ invCount T (S \ T) *
          ((dualX i).ofConv (basisElem (xor b (T.card % 2 == 1)) (S \ T)) *
            dualG.ofConv (basisElem b T)) = 0 := fun T _ ↦ by
      by_cases hT0 : T = ∅
      · subst hT0; simp [hS]
      · simp [hT0]
    have hR : ∀ T ∈ S.powerset,
        (-1 : R) ^ invCount T (S \ T) *
          (dualG.ofConv (basisElem (xor b (T.card % 2 == 1)) (S \ T)) *
            (dualX i).ofConv (basisElem b T)) = 0 := fun T hT ↦ by
      by_cases hTi : T = {i}
      · subst hTi
        have hsne : S \ {i} ≠ ∅ := fun hemp ↦
          hS (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp)
            (Finset.mem_powerset.mp hT))
        simp [hsne]
      · simp [hTi]
    rw [Finset.sum_eq_zero hL, Finset.sum_eq_zero hR, neg_zero]

/-- Distinct dual skew-primitive generators anticommute:
`dualX i * dualX j = -(dualX j * dualX i)`. -/
theorem dualX_mul_dualX_comm {i j : Fin m} (hij : i ≠ j) :
    (dualX i : TauCeti.ConvolutionDual R (NicholsHopf R m)) * dualX j =
      -(dualX j * dualX i) := by
  apply WithConv.ofConv_injective
  refine linearMap_ext fun b S ↦ ?_
  rw [convMul_ofConv_basisElem, WithConv.ofConv_neg, LinearMap.neg_apply, convMul_ofConv_basisElem]
  by_cases hS : S = {i, j}
  · subst hS
    have hmem_j : ({j} : Finset (Fin m)) ∈ ({i, j} : Finset (Fin m)).powerset :=
      Finset.mem_powerset.mpr (by intro a ha; simp [Finset.mem_singleton.mp ha])
    have hmem_i : ({i} : Finset (Fin m)) ∈ ({i, j} : Finset (Fin m)).powerset :=
      Finset.mem_powerset.mpr (by intro a ha; simp [Finset.mem_singleton.mp ha])
    have hsj : ({i, j} : Finset (Fin m)) \ {j} = {i} := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun h ↦ ⟨Or.inl h, h ▸ hij⟩⟩
    have hsi : ({i, j} : Finset (Fin m)) \ {i} = {j} := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hij.symm⟩⟩
    rw [Finset.sum_eq_single ({j} : Finset (Fin m)),
      Finset.sum_eq_single ({i} : Finset (Fin m))]
    · simp only [hsj, hsi, dualX_ofConv_basisElem, ↓reduceIte, Finset.card_singleton,
        invCount_singleton_singleton]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · cases b <;> simp [hlt, not_lt_of_gt hlt]
      · cases b <;> simp [hgt, not_lt_of_gt hgt]
    · intro T _ hne; simp [hne]
    · intro h; exact absurd hmem_i h
    · intro T _ hne; simp [hne]
    · intro h; exact absurd hmem_j h
  · have hzero : ∀ (a c : Fin m), a ≠ c → S ≠ {a, c} →
        ∀ T ∈ S.powerset,
          (-1 : R) ^ invCount T (S \ T) *
            ((dualX a).ofConv (basisElem (xor b (T.card % 2 == 1)) (S \ T)) *
              (dualX c).ofConv (basisElem b T)) = 0 := fun a c _ hSne T hT ↦ by
      by_cases hTc : T = {c}
      · subst hTc
        have hsub : {c} ⊆ S := Finset.mem_powerset.mp hT
        have hne : S \ {c} ≠ {a} := fun heq ↦ by
          apply hSne
          rw [← Finset.sdiff_union_of_subset hsub, heq, Finset.union_comm]
          ext u; simp [or_comm]
        simp [hne]
      · simp [hTc]
    have hS' : S ≠ {j, i} := fun h ↦ hS (by rw [h, Finset.pair_comm])
    rw [Finset.sum_eq_zero (hzero i j hij hS), Finset.sum_eq_zero (hzero j i hij.symm hS'),
      neg_zero]

/-- Underlying `R`-algebra homomorphism `NicholsHopf R m →ₐ[R] ConvolutionDual R (NicholsHopf R m)`
sending `g ↦ 1^* - g^*` and `x i ↦ x_i^* - (gx_i)^*`. -/
@[expose] noncomputable def dualAlgHom :
    NicholsHopf R m →ₐ[R] TauCeti.ConvolutionDual R (NicholsHopf R m) :=
  liftAlgHom dualG dualX dualG_mul_dualG dualX_mul_dualX_self dualX_mul_dualG
    (fun _ _ hij ↦ dualX_mul_dualX_comm hij)

/-- Definitional unfolding of `dualAlgHom`. -/
theorem dualAlgHom_def :
    (dualAlgHom : NicholsHopf R m →ₐ[R] TauCeti.ConvolutionDual R (NicholsHopf R m)) =
      liftAlgHom dualG dualX dualG_mul_dualG dualX_mul_dualX_self dualX_mul_dualG
        (fun _ _ hij ↦ dualX_mul_dualX_comm hij) :=
  rfl

/-- Image of the group-like generator `g` under `dualAlgHom`. -/
@[simp, grind =] theorem dualAlgHom_g :
    dualAlgHom (g : NicholsHopf R m) = dualBasis false ∅ - dualBasis true ∅ :=
  liftAlgHom_g _ _ _ _ _ _

/-- Image of a skew-primitive generator `x i` under `dualAlgHom`. -/
@[simp, grind =] theorem dualAlgHom_x (i : Fin m) :
    dualAlgHom (x i : NicholsHopf R m) = dualBasis false {i} - dualBasis true {i} :=
  liftAlgHom_x _ _ _ _ _ _ i

private lemma dualDistribEquiv_ext_basis
    {w₁ w₂ : TauCeti.ConvolutionDual R (NicholsHopf R m) ⊗[R]
      TauCeti.ConvolutionDual R (NicholsHopf R m)}
    (h : ∀ b₁ S₁ b₂ S₂,
      TauCeti.ConvolutionDual.dualDistribEquiv R (NicholsHopf R m) w₁
        (basisElem b₁ S₁ ⊗ₜ[R] basisElem b₂ S₂) =
      TauCeti.ConvolutionDual.dualDistribEquiv R (NicholsHopf R m) w₂
        (basisElem b₁ S₁ ⊗ₜ[R] basisElem b₂ S₂)) :
    w₁ = w₂ := by
  apply (TauCeti.ConvolutionDual.dualDistribEquiv R (NicholsHopf R m)).injective
  apply TensorProduct.ext'
  intro u v
  rw [← basis_decomp u, ← basis_decomp v]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, tmul_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg _ (Finset.sum_congr rfl fun q _ ↦ ?_)
  rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, map_smul, h]

private lemma dualAlgHom_comul_g :
    (Algebra.TensorProduct.map (dualAlgHom (R := R) (m := m)) (dualAlgHom (R := R) (m := m)))
        (Bialgebra.comulAlgHom R (NicholsHopf R m) g) =
      Bialgebra.comulAlgHom R (TauCeti.ConvolutionDual R (NicholsHopf R m)) (dualAlgHom g) := by
  refine dualDistribEquiv_ext_basis fun b₁ S₁ b₂ S₂ ↦ ?_
  simp only [Bialgebra.comulAlgHom_apply, comul_g, Algebra.TensorProduct.map_tmul, dualAlgHom_g,
    ← dualG_def, TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply,
    TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply, basisElem_mul_basisElem]
  by_cases h1 : S₁ = ∅
  · by_cases h2 : S₂ = ∅
    · subst h1 h2; cases b₁ <;> cases b₂ <;> simp
    · subst h1; simp [h2]
  · by_cases hd : Disjoint S₁ S₂
    · have hne : S₁ ∪ S₂ ≠ ∅ := fun h ↦ h1 (Finset.union_eq_empty.mp h).1
      simp [h1, hd, hne]
    · simp [h1, hd]

private lemma dualAlgHom_comul_x (i : Fin m) :
    (Algebra.TensorProduct.map (dualAlgHom (R := R) (m := m)) (dualAlgHom (R := R) (m := m)))
        (Bialgebra.comulAlgHom R (NicholsHopf R m) (x i)) =
      Bialgebra.comulAlgHom R (TauCeti.ConvolutionDual R (NicholsHopf R m)) (dualAlgHom (x i)) := by
  refine dualDistribEquiv_ext_basis fun b₁ S₁ b₂ S₂ ↦ ?_
  simp only [Bialgebra.comulAlgHom_apply, comul_x, map_add, Algebra.TensorProduct.map_tmul,
    dualAlgHom_g, dualAlgHom_x, map_one, ← dualG_def, ← dualX_def, LinearMap.add_apply,
    TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply,
    TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply, LinearMap.ofConv_one_eq_counit,
    counit_basisElem, basisElem_mul_basisElem]
  by_cases h1 : S₁ = ∅
  · subst h1
    by_cases h2 : S₂ = {i}
    · subst h2; cases b₁ <;> cases b₂ <;> simp
    · simp [h2]
  · by_cases h2 : S₂ = ∅
    · subst h2
      by_cases h1i : S₁ = {i}
      · subst h1i; cases b₁ <;> cases b₂ <;> simp
      · cases b₂ <;> simp [h1, h1i]
    · by_cases hd : Disjoint S₁ S₂
      · have hne : S₁ ∪ S₂ ≠ {i} := by
          intro hu
          have h1ne : S₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr h1
          have h2ne : S₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr h2
          rcases h1ne with ⟨a, ha⟩
          rcases h2ne with ⟨c, hc⟩
          have hai : a = i := Finset.mem_singleton.mp (hu ▸ Finset.mem_union_left S₂ ha)
          have hci : c = i := Finset.mem_singleton.mp (hu ▸ Finset.mem_union_right S₁ hc)
          exact Finset.disjoint_left.mp hd (hai ▸ ha) (hci ▸ hc)
        simp [h1, h2, hd, hne]
      · simp [h1, h2, hd]

private lemma dualAlgHom_counit :
    (Bialgebra.counitAlgHom R (TauCeti.ConvolutionDual R (NicholsHopf R m))).comp
        (dualAlgHom (R := R) (m := m)) =
      Bialgebra.counitAlgHom R (NicholsHopf R m) := by
  refine algHom_ext ?_ fun i ↦ ?_
  · simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
      TauCeti.ConvolutionDual.counit_apply, dualAlgHom_g, ← dualG_def,
      ← basisElem_false_empty, dualG_ofConv_basisElem, counit_g]
    simp
  · simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
      TauCeti.ConvolutionDual.counit_apply, dualAlgHom_x, ← dualX_def,
      ← basisElem_false_empty, dualX_ofConv_basisElem, counit_x]
    simp

private lemma dualAlgHom_comul :
    (Algebra.TensorProduct.map (dualAlgHom (R := R) (m := m)) (dualAlgHom (R := R) (m := m))).comp
        (Bialgebra.comulAlgHom R (NicholsHopf R m)) =
      (Bialgebra.comulAlgHom R (TauCeti.ConvolutionDual R (NicholsHopf R m))).comp
        (dualAlgHom (R := R) (m := m)) :=
  algHom_ext
    (A := TauCeti.ConvolutionDual R (NicholsHopf R m) ⊗[R]
      TauCeti.ConvolutionDual R (NicholsHopf R m))
    (by simpa [AlgHom.comp_apply] using dualAlgHom_comul_g (R := R) (m := m))
    (fun i ↦ by simpa [AlgHom.comp_apply] using dualAlgHom_comul_x (R := R) (m := m) i)

/-- Canonical `R`-bialgebra homomorphism from `HopfAlgebra.NicholsHopf R m` to its finite
convolution dual `TauCeti.ConvolutionDual R (NicholsHopf R m)`, valid over any commutative ring
`R` without characteristic hypotheses. -/
@[expose] noncomputable def dualBialgHom :
    NicholsHopf R m →ₐc[R] TauCeti.ConvolutionDual R (NicholsHopf R m) :=
  BialgHom.ofAlgHom dualAlgHom (by exact dualAlgHom_counit) (by exact dualAlgHom_comul)

/-- Coercion of `dualBialgHom` to an `R`-algebra homomorphism equals `dualAlgHom`. -/
theorem dualBialgHom_def :
    ((dualBialgHom : NicholsHopf R m →ₐc[R] TauCeti.ConvolutionDual R (NicholsHopf R m)) :
      NicholsHopf R m →ₐ[R] TauCeti.ConvolutionDual R (NicholsHopf R m)) = dualAlgHom := rfl

/-- Image of the group-like generator `g` under `dualBialgHom`. -/
@[simp, grind =]
theorem dualBialgHom_g :
    dualBialgHom (g : NicholsHopf R m) = dualBasis false ∅ - dualBasis true ∅ := dualAlgHom_g

/-- Image of a skew-primitive generator `x i` under `dualBialgHom`. -/
@[simp, grind =]
theorem dualBialgHom_x (i : Fin m) :
    dualBialgHom (x i : NicholsHopf R m) = dualBasis false {i} - dualBasis true {i} :=
  dualAlgHom_x i

private lemma mod_two_and_neg_one_pow (n : ℕ) :
    ((n % 2 == 1) = false ∧ (-1 : R) ^ n = 1) ∨
      ((n % 2 == 1) = true ∧ (-1 : R) ^ n = -1) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    refine ⟨?_, ?_⟩
    · have : n % 2 = 0 := by omega
      simp [this]
    · rw [hk, ← two_mul, pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow]
  · right
    refine ⟨?_, ?_⟩
    · have : n % 2 = 1 := by omega
      simp [this]
    · rw [hk, pow_succ, pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow, one_mul]

private lemma dualBialgHom_basisElem_false (S : Finset (Fin m)) :
    dualBialgHom (basisElem false S : NicholsHopf R m) =
      dualBasis false S + (-1 : R) ^ S.card • dualBasis true S := by
  induction S using finset_induction_min with
  | h0 =>
    rw [basisElem_false_empty, map_one, convOne_eq_dualBasis]
    simp
  | hstep a U hlt ih =>
    have ha : a ∉ U := fun haU ↦ lt_irrefl a (hlt a haU)
    rw [← x_mul_basisElem_of_lt hlt, map_mul, dualBialgHom_x, ← dualX_def, ih]
    apply WithConv.ofConv_injective
    refine linearMap_ext fun b' S' ↦ ?_
    rw [convMul_ofConv_basisElem]
    simp only [WithConv.ofConv_add, LinearMap.add_apply, WithConv.ofConv_smul, LinearMap.smul_apply,
      dualBasis_ofConv_basisElem]
    by_cases hS' : S' = insert a U
    · subst hS'
      have hUmem : U ∈ (insert a U).powerset :=
        Finset.mem_powerset.mpr (Finset.subset_insert a U)
      have hsdiff : insert a U \ U = {a} := by
        ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h, hnu⟩ ↦ h.resolve_right hnu, fun h ↦ ⟨Or.inl h, h ▸ ha⟩⟩
      have hinv : invCount U {a} = U.card := by
        rw [invCount_singleton_right, Finset.filter_true_of_mem hlt]
      rw [Finset.sum_eq_single U]
      · simp only [hsdiff, hinv, dualX_ofConv_basisElem, ↓reduceIte, smul_eq_mul,
          Finset.card_insert_of_notMem ha]
        rcases mod_two_and_neg_one_pow (R := R) U.card with ⟨hmod, hpow⟩ | ⟨hmod, hpow⟩ <;>
          cases b' <;> simp [hmod, hpow, pow_succ]
      · intro T _ hne; simp [hne]
      · intro h; exact absurd hUmem h
    · simp only [hS', and_false, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      by_cases hTU : T = U
      · subst hTU
        have hsub : T ⊆ S' := Finset.mem_powerset.mp hT
        have hsne : S' \ T ≠ {a} := fun heq ↦ by
          apply hS'
          rw [← Finset.sdiff_union_of_subset hsub, heq, Finset.singleton_union]
        simp [hsne]
      · simp [hTU]

/-- Explicit closed formula for `dualBialgHom` on every canonical basis element `basisElem b S`. -/
theorem dualBialgHom_basisElem (b : Bool) (S : Finset (Fin m)) :
    dualBialgHom (basisElem b S : NicholsHopf R m) =
      (-1 : R) ^ (if b then S.card else 0) •
        (dualBasis false S + (-1 : R) ^ ((if b then 1 else 0) + S.card) • dualBasis true S) := by
  cases b
  · simpa using dualBialgHom_basisElem_false (R := R) S
  · have hmul : (basisElem true S : NicholsHopf R m) = g * basisElem false S := by
      rw [g_mul_basisElem]; rfl
    rw [hmul, map_mul, dualBialgHom_g, ← dualG_def, dualBialgHom_basisElem_false]
    apply WithConv.ofConv_injective
    refine linearMap_ext fun b' S' ↦ ?_
    rw [convMul_ofConv_basisElem]
    simp only [WithConv.ofConv_smul, LinearMap.smul_apply, WithConv.ofConv_add,
      LinearMap.add_apply, dualBasis_ofConv_basisElem]
    by_cases hSS' : S' = S
    · subst hSS'
      rw [Finset.sum_eq_single S']
      · simp only [Finset.sdiff_self, invCount_empty_right, pow_zero, one_mul,
          dualG_ofConv_basisElem, ↓reduceIte, smul_eq_mul]
        rcases mod_two_and_neg_one_pow (R := R) S'.card with ⟨hmod, hpow⟩ | ⟨hmod, hpow⟩ <;>
          cases b' <;> simp [hmod, hpow, pow_add]
      · intro T hT hne
        have hsne : S' \ T ≠ ∅ := fun hemp ↦
          hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hT)
            (Finset.sdiff_eq_empty_iff_subset.mp hemp))
        simp [hsne]
      · intro h; exact absurd (Finset.mem_powerset_self S') h
    · simp only [hSS', and_false, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      by_cases hTS : T = S
      · subst hTS
        have hsne : S' \ T ≠ ∅ := fun hemp ↦
          hSS' (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp)
            (Finset.mem_powerset.mp hT))
        simp [hsne]
      · simp [hTS]

/-- Image of the product generator `gx i = g * x i` under `dualBialgHom`. -/
@[simp, grind =]
theorem dualBialgHom_gx (i : Fin m) :
    dualBialgHom (gx i : NicholsHopf R m) = -(dualBasis false {i} + dualBasis true {i}) := by
  rw [gx_def, dualBialgHom_basisElem]
  simp only [↓reduceIte, Finset.card_singleton, pow_one, one_add_one_eq_two, neg_one_sq,
    one_smul, neg_one_smul]

end DualBasis

/-! ### 2. Self-duality bialgebra equivalence under `[Invertible (2 : R)]` -/

section SelfDuality

variable {R : Type u} [CommRing R] [Invertible (2 : R)] {m : ℕ}

/-- Explicit `R`-linear inverse of `dualBialgHom` under `[Invertible (2 : R)]`, sending
`dualBasis b S` to
`⅟(2 : R) • (-1)^(if b then S.card else 0) • (e_{false, S} + (-1)^([b] + |S|) • e_{true, S})`. -/
@[expose] noncomputable def dualInvLinearMap :
    TauCeti.ConvolutionDual R (NicholsHopf R m) →ₗ[R] NicholsHopf R m where
  toFun φ :=
    ∑ p : Bool × Finset (Fin m),
      φ.ofConv (basisElem p.1 p.2) •
        (⅟(2 : R) • ((-1 : R) ^ (if p.1 then p.2.card else 0) •
          (basisElem false p.2 +
            (-1 : R) ^ ((if p.1 then 1 else 0) + p.2.card) • basisElem true p.2)))
  map_add' φ ψ := by
    simp only [WithConv.ofConv_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r φ := by
    simp only [WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul,
      RingHom.id_apply, Finset.smul_sum]

/-- Definitional unfolding of `dualInvLinearMap`. -/
theorem dualInvLinearMap_def (φ : TauCeti.ConvolutionDual R (NicholsHopf R m)) :
    dualInvLinearMap φ =
      ∑ p : Bool × Finset (Fin m),
        φ.ofConv (basisElem p.1 p.2) •
          (⅟(2 : R) • ((-1 : R) ^ (if p.1 then p.2.card else 0) •
            (basisElem false p.2 +
              (-1 : R) ^ ((if p.1 then 1 else 0) + p.2.card) • basisElem true p.2))) := rfl

/-- Action of `dualInvLinearMap` on a dual basis functional `dualBasis b S`. -/
@[simp, grind =]
theorem dualInvLinearMap_dualBasis (b : Bool) (S : Finset (Fin m)) :
    dualInvLinearMap (dualBasis b S : TauCeti.ConvolutionDual R (NicholsHopf R m)) =
      ⅟(2 : R) • ((-1 : R) ^ (if b then S.card else 0) •
        (basisElem false S + (-1 : R) ^ ((if b then 1 else 0) + S.card) • basisElem true S)) := by
  rw [dualInvLinearMap_def]
  rw [Finset.sum_eq_single (b, S)]
  · simp
  · intro p _ hne
    have h0 : (dualBasis b S : TauCeti.ConvolutionDual R (NicholsHopf R m)).ofConv
        (basisElem p.1 p.2) = 0 := by
      rw [dualBasis_ofConv_basisElem]
      have : ¬ (p.1 = b ∧ p.2 = S) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
      simp [this]
    rw [h0, zero_smul]
  · intro h; exact absurd (Finset.mem_univ (b, S)) h

private lemma block_invol_aux {M : Type*} [AddCommGroup M] [Module R M]
    (e₀ e₁ : M) (k : ℕ) (b : Bool) :
    (-1 : R) ^ (if b then k else 0) •
      (⅟(2 : R) • (e₀ + (-1 : R) ^ k • e₁) +
        (-1 : R) ^ ((if b then 1 else 0) + k) •
          (⅟(2 : R) • ((-1 : R) ^ k • (e₀ + (-1 : R) ^ (1 + k) • e₁)))) =
      if b then e₁ else e₀ := by
  have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow]
  have h11 : ⅟(2 : R) + ⅟(2 : R) = 1 := by
    calc ⅟(2 : R) + ⅟(2 : R) = ⅟(2 : R) * (1 + 1) := by ring
      _ = ⅟(2 : R) * 2 := by rw [one_add_one_eq_two]
      _ = 1 := invOf_mul_self 2
  have hpow1 : (-1 : R) ^ (1 + k) = -((-1 : R) ^ k) := by rw [pow_add, pow_one]; ring
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, zero_add, hpow1, smul_add, smul_smul,
      one_mul]
    have h0 : ⅟(2 : R) + (-1 : R) ^ k * (⅟(2 : R) * (-1 : R) ^ k) = 1 := by
      calc ⅟(2 : R) + (-1 : R) ^ k * (⅟(2 : R) * (-1 : R) ^ k)
          = ⅟(2 : R) + ⅟(2 : R) * ((-1 : R) ^ k * (-1 : R) ^ k) := by ring
        _ = 1 := by rw [hsq, mul_one, h11]
    have h1 : ⅟(2 : R) * (-1 : R) ^ k +
        (-1 : R) ^ k * (⅟(2 : R) * ((-1 : R) ^ k * -((-1 : R) ^ k))) = 0 := by
      calc ⅟(2 : R) * (-1 : R) ^ k +
          (-1 : R) ^ k * (⅟(2 : R) * ((-1 : R) ^ k * -((-1 : R) ^ k)))
          = ⅟(2 : R) * (-1 : R) ^ k -
            ⅟(2 : R) * ((-1 : R) ^ k * (-1 : R) ^ k) * (-1 : R) ^ k := by ring
        _ = 0 := by rw [hsq]; ring
    calc
      ⅟(2 : R) • e₀ + (⅟(2 : R) * (-1 : R) ^ k) • e₁ +
          (((-1 : R) ^ k * (⅟(2 : R) * (-1 : R) ^ k)) • e₀ +
          ((-1 : R) ^ k * (⅟(2 : R) * ((-1 : R) ^ k * -((-1 : R) ^ k)))) • e₁)
        = (⅟(2 : R) + (-1 : R) ^ k * (⅟(2 : R) * (-1 : R) ^ k)) • e₀ +
          (⅟(2 : R) * (-1 : R) ^ k +
            (-1 : R) ^ k * (⅟(2 : R) * ((-1 : R) ^ k * -((-1 : R) ^ k)))) • e₁ := by
          simp only [add_smul]; abel
      _ = e₀ := by rw [h0, h1, one_smul, zero_smul, add_zero]
  · simp only [↓reduceIte, hpow1, smul_add, smul_smul]
    have h0 : (-1 : R) ^ k * ⅟(2 : R) +
        (-1 : R) ^ k * (-((-1 : R) ^ k) * (⅟(2 : R) * (-1 : R) ^ k)) = 0 := by
      calc (-1 : R) ^ k * ⅟(2 : R) +
          (-1 : R) ^ k * (-((-1 : R) ^ k) * (⅟(2 : R) * (-1 : R) ^ k))
          = ⅟(2 : R) * (-1 : R) ^ k -
            ⅟(2 : R) * ((-1 : R) ^ k * (-1 : R) ^ k) * (-1 : R) ^ k := by ring
        _ = 0 := by rw [hsq]; ring
    have h1 : (-1 : R) ^ k * (⅟(2 : R) * (-1 : R) ^ k) +
        (-1 : R) ^ k * (-((-1 : R) ^ k) * (⅟(2 : R) * ((-1 : R) ^ k * -((-1 : R) ^ k)))) = 1 := by
      calc (-1 : R) ^ k * (⅟(2 : R) * (-1 : R) ^ k) +
          (-1 : R) ^ k * (-((-1 : R) ^ k) * (⅟(2 : R) * ((-1 : R) ^ k * -((-1 : R) ^ k))))
          = ⅟(2 : R) * ((-1 : R) ^ k * (-1 : R) ^ k) +
            ⅟(2 : R) * (((-1 : R) ^ k * (-1 : R) ^ k) * ((-1 : R) ^ k * (-1 : R) ^ k)) := by ring
        _ = 1 := by rw [hsq, mul_one, mul_one, mul_one, h11]
    calc
      ((-1 : R) ^ k * ⅟(2 : R)) • e₀ + ((-1 : R) ^ k * (⅟(2 : R) * (-1 : R) ^ k)) • e₁ +
          (((-1 : R) ^ k * (-((-1 : R) ^ k) * (⅟(2 : R) * (-1 : R) ^ k))) • e₀ +
          ((-1 : R) ^ k * (-((-1 : R) ^ k) *
            (⅟(2 : R) * ((-1 : R) ^ k * -((-1 : R) ^ k))))) • e₁)
        = ((-1 : R) ^ k * ⅟(2 : R) +
            (-1 : R) ^ k * (-((-1 : R) ^ k) * (⅟(2 : R) * (-1 : R) ^ k))) • e₀ +
          ((-1 : R) ^ k * (⅟(2 : R) * (-1 : R) ^ k) +
            (-1 : R) ^ k * (-((-1 : R) ^ k) *
              (⅟(2 : R) * ((-1 : R) ^ k * -((-1 : R) ^ k))))) • e₁ := by
          simp only [add_smul]; abel
      _ = e₁ := by rw [h0, h1, zero_smul, one_smul, zero_add]

private lemma dualInvLinearMap_dualBialgHom_basisElem (b : Bool) (S : Finset (Fin m)) :
    dualInvLinearMap (dualBialgHom (basisElem b S : NicholsHopf R m)) = basisElem b S := by
  rw [dualBialgHom_basisElem, map_smul, map_add, map_smul, dualInvLinearMap_dualBasis,
    dualInvLinearMap_dualBasis]
  have h := block_invol_aux (R := R) (basisElem false S : NicholsHopf R m) (basisElem true S)
    S.card b
  cases b <;> simpa using h

private lemma dualBialgHom_dualInvLinearMap_dualBasis (b : Bool) (S : Finset (Fin m)) :
    dualBialgHom (dualInvLinearMap (dualBasis b S : TauCeti.ConvolutionDual R (NicholsHopf R m))) =
      dualBasis b S := by
  rw [dualInvLinearMap_dualBasis, map_smul, map_smul, map_add, map_smul,
    dualBialgHom_basisElem, dualBialgHom_basisElem]
  have hswap : ∀ (x : TauCeti.ConvolutionDual R (NicholsHopf R m)),
      ⅟(2 : R) • ((-1 : R) ^ (if b then S.card else 0) • x) =
      (-1 : R) ^ (if b then S.card else 0) • (⅟(2 : R) • x) := fun x ↦ by
    rw [smul_smul, smul_smul, mul_comm]
  rw [hswap, smul_add, smul_comm (⅟(2 : R)) ((-1 : R) ^ ((if b then 1 else 0) + S.card))]
  have h := block_invol_aux (R := R)
    (dualBasis false S : TauCeti.ConvolutionDual R (NicholsHopf R m)) (dualBasis true S) S.card b
  have hcomm : ⅟(2 : R) • ((-1 : R) ^ S.card •
      (dualBasis false S + (-1 : R) ^ (1 + S.card) • dualBasis true S :
        TauCeti.ConvolutionDual R (NicholsHopf R m))) =
      (-1 : R) ^ S.card • (⅟(2 : R) •
      (dualBasis false S + (-1 : R) ^ (1 + S.card) • dualBasis true S)) :=
    smul_comm _ _ _
  cases b <;> simpa [hcomm] using h

private lemma dualInvLinearMap_left_inv (u : NicholsHopf R m) :
    dualInvLinearMap (dualBialgHom u) = u := by
  rw [← basis_decomp u]
  simp only [map_sum, map_smul, dualInvLinearMap_dualBialgHom_basisElem]

private lemma dualInvLinearMap_right_inv (φ : TauCeti.ConvolutionDual R (NicholsHopf R m)) :
    dualBialgHom (dualInvLinearMap φ) = φ := by
  rw [← dualBasis_decomp φ]
  simp only [map_sum, map_smul, dualBialgHom_dualInvLinearMap_dualBasis]

/-- Canonical self-duality `R`-bialgebra equivalence
`NicholsHopf R m ≃ₐc[R] TauCeti.ConvolutionDual R (NicholsHopf R m)` whenever `2` is invertible
in `R`. -/
@[expose] noncomputable def dualBialgEquiv :
    NicholsHopf R m ≃ₐc[R] TauCeti.ConvolutionDual R (NicholsHopf R m) :=
  let eAlg : NicholsHopf R m ≃ₐ[R] TauCeti.ConvolutionDual R (NicholsHopf R m) :=
    { toFun := dualBialgHom
      invFun := dualInvLinearMap
      left_inv := fun u ↦ by exact dualInvLinearMap_left_inv u
      right_inv := fun φ ↦ by exact dualInvLinearMap_right_inv φ
      map_mul' := map_mul dualBialgHom
      map_add' := map_add dualBialgHom
      commutes' := dualBialgHom.toAlgHom.commutes }
  BialgEquiv.ofAlgEquiv eAlg
    (BialgHom.counitAlgHom_comp (dualBialgHom (R := R) (m := m)))
    (BialgHom.map_comp_comulAlgHom (dualBialgHom (R := R) (m := m)))

/-- Forward action of `dualBialgEquiv` agrees with `dualBialgHom`. -/
theorem dualBialgEquiv_def (u : NicholsHopf R m) :
    dualBialgEquiv u = dualBialgHom u := rfl

/-- Inverse action of `dualBialgEquiv` agrees with `dualInvLinearMap`. -/
theorem dualBialgEquiv_symm_def (φ : TauCeti.ConvolutionDual R (NicholsHopf R m)) :
    dualBialgEquiv.symm φ = dualInvLinearMap φ := rfl

/-- Image of the group-like generator `g` under `dualBialgEquiv`. -/
@[simp, grind =]
theorem dualBialgEquiv_g :
    dualBialgEquiv (g : NicholsHopf R m) = dualBasis false ∅ - dualBasis true ∅ :=
  dualBialgHom_g

/-- Image of a skew-primitive generator `x i` under `dualBialgEquiv`. -/
@[simp, grind =]
theorem dualBialgEquiv_x (i : Fin m) :
    dualBialgEquiv (x i : NicholsHopf R m) = dualBasis false {i} - dualBasis true {i} :=
  dualBialgHom_x i

/-- Image of the product generator `gx i = g * x i` under `dualBialgEquiv`. -/
@[simp, grind =]
theorem dualBialgEquiv_gx (i : Fin m) :
    dualBialgEquiv (gx i : NicholsHopf R m) = -(dualBasis false {i} + dualBasis true {i}) :=
  dualBialgHom_gx i

/-- Explicit formula for `dualBialgEquiv.symm` on every dual basis element `dualBasis b S`. -/
@[simp, grind =]
theorem dualBialgEquiv_symm_dualBasis (b : Bool) (S : Finset (Fin m)) :
    dualBialgEquiv.symm (dualBasis b S : TauCeti.ConvolutionDual R (NicholsHopf R m)) =
      ⅟(2 : R) • ((-1 : R) ^ (if b then S.card else 0) •
        (basisElem false S + (-1 : R) ^ ((if b then 1 else 0) + S.card) • basisElem true S)) :=
  dualInvLinearMap_dualBasis b S

/-- Inverse image of the dual unit basis element `dualBasis false ∅` under `dualBialgEquiv`. -/
@[grind =]
theorem dualBialgEquiv_symm_dualBasis_one :
    dualBialgEquiv.symm (dualBasis false ∅ : TauCeti.ConvolutionDual R (NicholsHopf R m)) =
      ⅟(2 : R) • (1 + g) := by
  rw [dualBialgEquiv_symm_dualBasis]
  simp [g_def]

/-- Inverse image of `dualBasis true ∅` under `dualBialgEquiv`. -/
@[grind =]
theorem dualBialgEquiv_symm_dualBasis_g :
    dualBialgEquiv.symm (dualBasis true ∅ : TauCeti.ConvolutionDual R (NicholsHopf R m)) =
      ⅟(2 : R) • (1 - g) := by
  rw [dualBialgEquiv_symm_dualBasis]
  simp [g_def, sub_eq_add_neg]

/-- Inverse image of `dualBasis false {i}` under `dualBialgEquiv`. -/
@[grind =]
theorem dualBialgEquiv_symm_dualBasis_x (i : Fin m) :
    dualBialgEquiv.symm (dualBasis false {i} : TauCeti.ConvolutionDual R (NicholsHopf R m)) =
      ⅟(2 : R) • (x i - gx i) := by
  rw [dualBialgEquiv_symm_dualBasis]
  simp [x_def, gx_def, sub_eq_add_neg]

/-- Inverse image of `dualBasis true {i}` under `dualBialgEquiv`. -/
@[grind =]
theorem dualBialgEquiv_symm_dualBasis_gx (i : Fin m) :
    dualBialgEquiv.symm (dualBasis true {i} : TauCeti.ConvolutionDual R (NicholsHopf R m)) =
      -(⅟(2 : R) • (x i + gx i)) := by
  rw [dualBialgEquiv_symm_dualBasis]
  simp only [↓reduceIte, Finset.card_singleton, pow_one, one_add_one_eq_two, neg_one_sq,
    one_smul, neg_one_smul, smul_neg, x_def, gx_def]

end SelfDuality

/-! ### 3. Concrete `[Nontrivial]` witnesses on `ℚ` and `ZMod 2` -/

section Witnesses

private lemma x_zero_mul_x_one_coeff_rat :
    ((x (0 : Fin 2) : NicholsHopf ℚ 2) * x 1).coeff (false, {0, 1}) = 1 := by
  rw [x_def, x_def, basisElem_mul_basisElem]
  have hinv : invCount ({(0 : Fin 2)} : Finset (Fin 2)) {1} = 0 := by
    rw [invCount_singleton_singleton]; decide
  simp [hinv]

/-- Over `ℚ`, the eight-dimensional Nichols Hopf algebra `NicholsHopf ℚ 2` has `finrank` `8`. -/
theorem finrank_rat_two : Module.finrank ℚ (NicholsHopf ℚ 2) = 8 := by
  rw [finrank_eq]; norm_num

/-- Over `ℚ`, the generators `x 0` and `x 1` of `NicholsHopf ℚ 2` do not commute. -/
theorem x_zero_mul_x_one_ne_rat :
    (x (0 : Fin 2) : NicholsHopf ℚ 2) * x 1 ≠ x 1 * x 0 := by
  intro h
  have hcomm : (x (0 : Fin 2) : NicholsHopf ℚ 2) * x 1 = -(x 1 * x 0) :=
    x_mul_x_comm (by decide)
  have hneg := congrArg (fun u : NicholsHopf ℚ 2 ↦ u.coeff (false, {0, 1})) (h.symm.trans hcomm)
  rw [← h] at hneg
  simp only [neg_coeff, x_zero_mul_x_one_coeff_rat] at hneg
  norm_num at hneg

/-- Concrete self-duality witness over `ℚ` at `m = 1`: `dualBialgEquiv.symm (dualBasis false ∅)`
equals `(2 : ℚ)⁻¹ • (1 + g)`. -/
theorem dualBialgEquiv_rat_one_symm_one :
    (@dualBialgEquiv ℚ _ (invertibleOfNonzero (by norm_num)) 1).symm (dualBasis false ∅) =
      ((2 : ℚ)⁻¹) • (1 + g) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  rw [dualBialgEquiv_symm_dualBasis_one, invOf_eq_inv]

/-- Concrete self-duality witness over `ℚ` at `m = 2`: `dualBialgEquiv (x 0 * x 1)` is nonzero. -/
theorem dualBialgEquiv_rat_two_x_mul_ne_zero :
    (@dualBialgEquiv ℚ _ (invertibleOfNonzero (by norm_num)) 2) (x 0 * x 1) ≠ 0 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  intro h
  have h1 : (x (0 : Fin 2) : NicholsHopf ℚ 2) * x 1 = 0 := by
    have hinj := (@dualBialgEquiv ℚ _ (invertibleOfNonzero (by norm_num)) 2).injective
    apply hinj
    change (@dualBialgEquiv ℚ _ (invertibleOfNonzero (by norm_num)) 2) (x 0 * x 1) =
      (@dualBialgEquiv ℚ _ (invertibleOfNonzero (by norm_num)) 2) 0
    rw [h, map_zero]
  have hzero := congrArg (fun u : NicholsHopf ℚ 2 ↦ u.coeff (false, {0, 1})) h1
  rw [x_zero_mul_x_one_coeff_rat, zero_coeff] at hzero
  exact one_ne_zero hzero

/-- Sharpness witness in characteristic `2`: over `ZMod 2`, `dualBialgHom` is not injective
because `1 + g ≠ 0` lies in its kernel. -/
theorem not_injective_dualBialgHom_zmod_two (m : ℕ) :
    ¬ Function.Injective (dualBialgHom (R := ZMod 2) (m := m)) := by
  intro hinj
  have hmap : dualBialgHom (1 + g : NicholsHopf (ZMod 2) m) = dualBialgHom 0 := by
    rw [map_add, map_one, map_zero, convOne_eq_dualBasis, dualBialgHom_g]
    apply WithConv.ofConv_injective
    refine linearMap_ext fun b S ↦ ?_
    rw [WithConv.ofConv_add, LinearMap.add_apply, WithConv.ofConv_add, LinearMap.add_apply,
      WithConv.ofConv_sub, LinearMap.sub_apply, WithConv.ofConv_zero, LinearMap.zero_apply,
      dualBasis_ofConv_basisElem, dualBasis_ofConv_basisElem]
    cases b <;> by_cases hS : S = ∅
    · simp only [hS, true_and, Bool.false_eq_true, false_and, ↓reduceIte, add_zero, sub_zero]
      decide
    · simp [hS]
    · simp only [hS, Bool.true_eq_false, false_and, ↓reduceIte, true_and, zero_add, zero_sub,
        ZMod.neg_eq_self_mod_two]
      decide
    · simp [hS]
  have heq : (1 + g : NicholsHopf (ZMod 2) m) = 0 := hinj hmap
  have h1 := congrArg (fun u : NicholsHopf (ZMod 2) m ↦ u.coeff (false, ∅)) heq
  simp at h1

end Witnesses

end PaperLib.HopfAlgebra.NicholsHopf

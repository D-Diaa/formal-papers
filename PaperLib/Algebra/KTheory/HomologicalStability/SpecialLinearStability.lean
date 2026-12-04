/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames
public import PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameAcyclicity
public import TauCeti.RepresentationTheory.Homological.GroupHomology.DirectedUnion

import Mathlib.Tactic.Abel

/-!
# Unconditional Homological Stability for Special Linear Groups

Following R. M. Charney (*Invent. Math.* **56** (1980), 1–17) and W. van der Kallen
(*Invent. Math.* **60** (1980), 269–295), this module proves **unconditional homological stability**
with integral coefficients for `SL_n(R) → SL_{n+1}(R) → SL(R)` over every commutative ring `R`
satisfying Bass stable range `Ring.HasStableRange 2 R` (in particular every Dedekind domain `R`,
every Dedekind ring `R`, and every number-field ring of integers `𝓞 F`), under standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`).

Combining the `SL_N(R)`-equivariant split unimodular frame complex, Shapiro identification, and
first-page `E^1`-differential computation from `SpecialLinearFrames` with the unconditional high
acyclicity of split-frame chains from `SplitFrameAcyclicity`, a direct element-level staircase
induction on the homological degree `q` establishes that both finite-rank stabilization
`slHomologyStabilize ℤ n R ℤ q` and colimit stabilization `slHomologyToStable ℤ n R ℤ q` are
isomorphisms whenever `2 * q + 2 ≤ n`.

## Main definitions

* `PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearStability`:
  `slHomologyStabilizeAddEquiv`, `slHomologyToStableAddEquiv`,
  `slHomologyStabilizeAddEquivDedekind`, and `slHomologyToStableAddEquivDedekind`.

## Main results

* `slHomologyStabilize_bijective_of_hasStableRange_two`,
  `slHomologyStabilize_surjective_of_hasStableRange_two`,
  `slHomologyStabilize_injective_of_hasStableRange_two`,
  `isIso_slHomologyStabilize_of_hasStableRange_two`,
  `isIso_slHomologyStabilizeLe_of_hasStableRange_two`: unconditional finite-rank homological
  stability for `2 * q + 2 ≤ n`.
* `isIso_slHomologyToStable_of_step_isIso` and `isIso_slHomologyToStable_of_hasStableRange_two`:
  colimit stabilization isomorphism `IsIso (slHomologyToStable ℤ n R ℤ q)` for `2 * q + 2 ≤ n`.
* `isIso_slHomologyStabilize_dedekind`, `isIso_slHomologyToStable_dedekind`,
  `isIso_slHomologyStabilize_dedekindRing`, `isIso_slHomologyToStable_dedekindRing`,
  `isIso_slHomologyStabilize_ringOfIntegers`, `isIso_slHomologyToStable_ringOfIntegers`:
  specializations to Dedekind domains, Dedekind rings, and number-field rings of integers `𝓞 F`.
* `not_surjective_slHomologyStabilize_one_one_int`,
  `not_injective_slHomologyStabilize_one_two_int`,
  `not_surjective_slHomologyStabilize_one_one_zmod_two`,
  `not_injective_slHomologyStabilize_one_two_zmod_two`, and
  `specialLinearStability_ground_and_sharpness`: concrete ground witnesses, `SL → GL` homology
  compatibility, and low-rank sharpness over `ℤ`, `ℚ`, `GaussianInt`, and `ZMod 2`.

## References

* R. M. Charney, *Homology stability for $\mathrm{GL}_n$ of a Dedekind domain*, Invent. Math. **56**
  (1980), 1–17.
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. **60** (1980), 269–295.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics **145**, AMS (2013).
-/

public noncomputable section

open CategoryTheory Matrix NumberField
open PaperLib.Algebra.KTheory.HomologyStability
  (trivialGLRep trivialStableGLRep hasStableRange_two_of_isDedekindDomain
    hasStableRange_two_of_isDedekindRing)
open PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex
  (splitFrameBoundary)
open PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameAcyclicity
  (splitFrameBoundary_surjective_zero ker_splitFrameBoundary_eq_range)
open PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames
  (slStabilize slStabilizeLe slToStable coe_slStabilize_apply slToStable_slStabilizeLe
    slToStable_injective exists_slToStable slHomologyStabilize slHomologyStabilizeLe
    slHomologyToStable slToGLHomology stableSLToGLHomology slHomologyStabilizeLe_comp_toStable
    slHomologyStabilize_comp_slToGLHomology slHomologyToStable_comp_stableSLToGLHomology
    isIso_slHomologyStabilize_zero isIso_slHomologyStabilizeLe_of_step_isIso splitFrameSLRep
    splitFrameSLBoundaryRep splitFrameSLBoundaryRep_comp splitFrameSLShapiroIso
    splitFrameSLBoundaryRep_homologyMap_zero splitFrameSLBoundaryRep_homologyMap_eq_zero_of_odd
    splitFrameSLBoundaryRep_homologyMap_of_even)
open scoped BigOperators NumberField TensorProduct commutatorElement

namespace PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearStability

universe u

/-! ### 1. Horizontal Exactness and First-Quadrant Staircase Chase -/

private theorem mapRange_surjective {α M M' : Type} [AddCommGroup M] [AddCommGroup M']
    {f : M →ₗ[ℤ] M'} (hf : Function.Surjective f) :
    Function.Surjective (Finsupp.mapRange.linearMap (α := α) (R := ℤ) f) := by
  classical
  intro x
  choose s hs using hf
  refine ⟨∑ a ∈ x.support, Finsupp.single a (s (x a)), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hs]

private theorem mapRange_exact {α L M M' : Type} [AddCommGroup L] [AddCommGroup M]
    [AddCommGroup M'] {g : L →ₗ[ℤ] M} {f : M →ₗ[ℤ] M'}
    (hex : LinearMap.ker f = LinearMap.range g) {x : α →₀ M}
    (hx : Finsupp.mapRange.linearMap (α := α) (R := ℤ) f x = 0) :
    ∃ y : α →₀ L, Finsupp.mapRange.linearMap (α := α) (R := ℤ) g y = x := by
  classical
  have hmem : ∀ a : α, x a ∈ LinearMap.range g := fun a ↦ by
    rw [← hex, LinearMap.mem_ker]
    have ha := DFunLike.congr_fun hx a
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.zero_apply] at ha
    exact ha
  choose s hs using hmem
  refine ⟨∑ a ∈ x.support, Finsupp.single a (s a), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hs]

private theorem chainsMap_splitFrameSLBoundary_comp (R : Type) [CommRing R] (N p : ℕ) :
    groupHomology.chainsMap (MonoidHom.id (SpecialLinearGroup (Fin N) R))
        (B := splitFrameSLRep R N (p + 1)) (splitFrameSLBoundaryRep R N (p + 1)) ≫
      groupHomology.chainsMap (MonoidHom.id (SpecialLinearGroup (Fin N) R))
        (B := splitFrameSLRep R N p) (splitFrameSLBoundaryRep R N p) = 0 := by
  rw [← groupHomology.chainsMap_comp]
  have hzero := splitFrameSLBoundaryRep_comp R N p
  refine HomologicalComplex.hom_ext _ _ fun q ↦ ModuleCat.hom_ext (Finsupp.lhom_ext fun g u ↦ ?_)
  change ((groupHomology.chainsMap (MonoidHom.id (SpecialLinearGroup (Fin N) R))
      (B := splitFrameSLRep R N p)
      (splitFrameSLBoundaryRep R N (p + 1) ≫ splitFrameSLBoundaryRep R N p)).f q).hom
        (Finsupp.single g u) = 0
  rw [groupHomology.chainsMap_id_f_hom_eq_mapRange, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single]
  have h0 : (splitFrameSLBoundaryRep R N (p + 1) ≫ splitFrameSLBoundaryRep R N p).hom.toLinearMap
      u = 0 := by
    rw [hzero]
    rfl
  change Finsupp.single g
      ((splitFrameSLBoundaryRep R N (p + 1) ≫ splitFrameSLBoundaryRep R N p).hom.toLinearMap u) = 0
  rw [h0, Finsupp.single_zero]

private theorem chainsMap_splitFrameSLBoundary_zero_surjective (R : Type) [CommRing R] {N : ℕ}
    (hN : 1 ≤ N) (q : ℕ) :
    Function.Surjective
      ((groupHomology.chainsMap (MonoidHom.id (SpecialLinearGroup (Fin N) R))
        (B := splitFrameSLRep R N 0) (splitFrameSLBoundaryRep R N 0)).f q) := by
  intro x
  have hsurj := mapRange_surjective (α := Fin q → SpecialLinearGroup (Fin N) R)
    (splitFrameBoundary_surjective_zero R hN)
  obtain ⟨y, hy⟩ := hsurj x
  refine ⟨y, ?_⟩
  change ((groupHomology.chainsMap (MonoidHom.id (SpecialLinearGroup (Fin N) R))
    (B := splitFrameSLRep R N 0) (splitFrameSLBoundaryRep R N 0)).f q).hom y = x
  rw [groupHomology.chainsMap_id_f_hom_eq_mapRange]
  exact hy

private theorem chainsMap_splitFrameSLBoundary_exact (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {N p : ℕ} (hpN : 2 * p + 3 ≤ N) (q : ℕ)
    (x : (groupHomology.inhomogeneousChains (splitFrameSLRep R N (p + 1))).X q)
    (hx : (groupHomology.chainsMap (MonoidHom.id (SpecialLinearGroup (Fin N) R))
        (B := splitFrameSLRep R N p) (splitFrameSLBoundaryRep R N p)).f q x = 0) :
    ∃ y : (groupHomology.inhomogeneousChains (splitFrameSLRep R N (p + 2))).X q,
      (groupHomology.chainsMap (MonoidHom.id (SpecialLinearGroup (Fin N) R))
        (B := splitFrameSLRep R N (p + 1)) (splitFrameSLBoundaryRep R N (p + 1))).f q y = x := by
  have hx' : Finsupp.mapRange.linearMap (α := Fin q → SpecialLinearGroup (Fin N) R) (R := ℤ)
      (splitFrameBoundary p N R) x = 0 := by
    change ((groupHomology.chainsMap (MonoidHom.id (SpecialLinearGroup (Fin N) R))
      (B := splitFrameSLRep R N p) (splitFrameSLBoundaryRep R N p)).f q).hom x = 0 at hx
    rw [groupHomology.chainsMap_id_f_hom_eq_mapRange] at hx
    exact hx
  obtain ⟨y, hy⟩ := mapRange_exact (ker_splitFrameBoundary_eq_range R hpN) hx'
  refine ⟨y, ?_⟩
  change ((groupHomology.chainsMap (MonoidHom.id (SpecialLinearGroup (Fin N) R))
    (B := splitFrameSLRep R N (p + 1)) (splitFrameSLBoundaryRep R N (p + 1))).f q).hom y = x
  rw [groupHomology.chainsMap_id_f_hom_eq_mapRange]
  exact hy

private theorem homologyMap_moduleCatCyclesMk {K L : ChainComplex (ModuleCat ℤ) ℕ} (φ : K ⟶ L)
    (r : ℕ) (x : K.X r) (hx : K.d r ((ComplexShape.down ℕ).next r) x = 0) :
    HomologicalComplex.homologyMap φ r
        (K.homologyπ r (K.moduleCatCyclesMk x ((ComplexShape.down ℕ).next r) rfl hx)) =
      L.homologyπ r (L.moduleCatCyclesMk (φ.f r x) ((ComplexShape.down ℕ).next r) rfl
        (HomologicalComplex.Hom.d_apply_eq_zero_of_d_apply_eq_zero φ r _ x hx)) := by
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
  congr 1
  apply L.moduleCat_iCycles_injective r
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]

private theorem homologyπ_moduleCatCyclesMk_d_eq_zero (K : ChainComplex (ModuleCat ℤ) ℕ)
    (r : ℕ) (a : K.X (r + 1)) :
    K.homologyπ r (K.moduleCatCyclesMk (K.d (r + 1) r a) ((ComplexShape.down ℕ).next r) rfl
      (K.d_comp_d_apply (r + 1) r _ a)) = 0 := by
  rw [K.moduleCat_homologyπ_eq_zero_iff (m := r + 1) (by simp)]
  refine ⟨a, ?_⟩
  apply K.moduleCat_iCycles_injective r
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk]

private theorem staircase_kill {K : ℕ → ChainComplex (ModuleCat ℤ) ℕ}
    (hMap : ∀ p, K (p + 1) ⟶ K p)
    (hcomp : ∀ p, hMap (p + 1) ≫ hMap p = 0) :
    ∀ (r k : ℕ) (w : (K (k + 1)).X r),
      (∃ a : (K (k + 1)).X (r + 1), (K (k + 1)).d (r + 1) r a = w) →
      (hMap k).f r w = 0 →
      (∀ j ≤ r, ∀ u : (K (k + j + 1)).X (r - j),
        (hMap (k + j)).f (r - j) u = 0 → ∃ v, (hMap (k + j + 1)).f (r - j) v = u) →
      (∀ j ≤ r, ∀ c : (K (k + j + 2)).homology (r - j),
        HomologicalComplex.homologyMap (hMap (k + j + 1)) (r - j) c = 0 →
          ∃ c' : (K (k + j + 3)).homology (r - j),
            HomologicalComplex.homologyMap (hMap (k + j + 2)) (r - j) c' = c) →
      ∃ y : (K (k + 1)).X (r + 1), (K (k + 1)).d (r + 1) r y = w ∧ (hMap k).f (r + 1) y = 0 := by
  intro r
  induction r with
  | zero =>
    intro k w ⟨a, ha⟩ hwh hHex hE1
    obtain ⟨u, hu⟩ := hHex 0 le_rfl w hwh
    have hu_cyc : (K (k + 2)).d 0 ((ComplexShape.down ℕ).next 0) u = 0 := by
      rw [(K (k + 2)).shape 0 ((ComplexShape.down ℕ).next 0) (by simp)]
      rfl
    let c : (K (k + 2)).homology 0 :=
      (K (k + 2)).homologyπ 0 ((K (k + 2)).moduleCatCyclesMk u _ rfl hu_cyc)
    have hc0 : HomologicalComplex.homologyMap (hMap (k + 1)) 0 c = 0 := by
      dsimp only [c]
      rw [homologyMap_moduleCatCyclesMk]
      have hsame : (K (k + 1)).moduleCatCyclesMk ((hMap (k + 1)).f 0 u) _ rfl
          (HomologicalComplex.Hom.d_apply_eq_zero_of_d_apply_eq_zero _ _ _ _ hu_cyc) =
        (K (k + 1)).moduleCatCyclesMk ((K (k + 1)).d 1 0 a) _ rfl
          ((K (k + 1)).d_comp_d_apply 1 0 _ a) := by
        apply (K (k + 1)).moduleCat_iCycles_injective 0
        rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
          HomologicalComplex.iCycles_moduleCatCyclesMk, hu, ha]
      rw [hsame]
      exact homologyπ_moduleCatCyclesMk_d_eq_zero (K (k + 1)) 0 a
    obtain ⟨c', hc'⟩ := hE1 0 le_rfl c hc0
    obtain ⟨z', rfl⟩ := (K (k + 3)).moduleCat_homologyπ_surjective 0 c'
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ] at hc'
    obtain ⟨z, hz⟩ := ((K (k + 2)).moduleCat_homologyπ_eq_iff (m := 1) (by simp) _ _).mp hc'.symm
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply] at hz
    refine ⟨(hMap (k + 1)).f 1 z, ?_, ?_⟩
    · change (K (k + 1)).d 1 0 ((hMap (k + 1)).f 1 z) = w
      rw [HomologicalComplex.Hom.comm_apply, hz, map_sub, hu]
      have h0 : (hMap (k + 1)).f 0 ((hMap (k + 2)).f 0 ((K (k + 3)).iCycles 0 z')) = 0 := by
        have hcomp_f : ((hMap (k + 2)).f 0 ≫ (hMap (k + 1)).f 0) = 0 := by
          rw [← HomologicalComplex.comp_f, hcomp (k + 1)]
          rfl
        rw [← ModuleCat.comp_apply, hcomp_f]
        rfl
      rw [h0, sub_zero]
    · have hcomp_f : ((hMap (k + 1)).f 1 ≫ (hMap k).f 1) = 0 := by
        rw [← HomologicalComplex.comp_f, hcomp k]
        rfl
      rw [← ModuleCat.comp_apply, hcomp_f]
      rfl
  | succ s ih =>
    intro k w ⟨a, ha⟩ hwh hHex hE1
    obtain ⟨u, hu⟩ := hHex 0 (Nat.zero_le _) w hwh
    dsimp only [Nat.add_zero, Nat.sub_zero] at u hu
    let w' : (K (k + 2)).X s := (K (k + 2)).d (s + 1) s u
    have hw'_h : (hMap (k + 1)).f s w' = 0 := by
      dsimp only [w']
      rw [← HomologicalComplex.Hom.comm_apply, hu, ← ha,
        HomologicalComplex.d_comp_d_apply]
    obtain ⟨y', hy'_v, hy'_h⟩ := ih (k + 1) w' ⟨u, rfl⟩ hw'_h
      (fun j hj ↦ by
        have hstep := hHex (j + 1) (by omega)
        have heq1 : k + (j + 1) = k + 1 + j := by omega
        have heq2 : s + 1 - (j + 1) = s - j := by omega
        rw [heq1, heq2] at hstep
        exact hstep)
      (fun j hj ↦ by
        have hstep := hE1 (j + 1) (by omega)
        have heq1 : k + (j + 1) = k + 1 + j := by omega
        have heq2 : s + 1 - (j + 1) = s - j := by omega
        rw [heq1, heq2] at hstep
        exact hstep)
    let u' : (K (k + 2)).X (s + 1) := u - y'
    have hu'_h : (hMap (k + 1)).f (s + 1) u' = w := by
      dsimp only [u']
      rw [map_sub, hu, hy'_h, sub_zero]
    have hu'_cyc : (K (k + 2)).d (s + 1) ((ComplexShape.down ℕ).next (s + 1)) u' = 0 := by
      have hnext : (ComplexShape.down ℕ).next (s + 1) = s := by simp
      rw [hnext]
      dsimp only [u']
      rw [map_sub, hy'_v]
      exact sub_self w'
    let c : (K (k + 2)).homology (s + 1) :=
      (K (k + 2)).homologyπ (s + 1) ((K (k + 2)).moduleCatCyclesMk u' _ rfl hu'_cyc)
    have hc0 : HomologicalComplex.homologyMap (hMap (k + 1)) (s + 1) c = 0 := by
      dsimp only [c]
      rw [homologyMap_moduleCatCyclesMk]
      have hsame : (K (k + 1)).moduleCatCyclesMk ((hMap (k + 1)).f (s + 1) u') _ rfl
          (HomologicalComplex.Hom.d_apply_eq_zero_of_d_apply_eq_zero _ _ _ _ hu'_cyc) =
        (K (k + 1)).moduleCatCyclesMk ((K (k + 1)).d (s + 2) (s + 1) a) _ rfl
          ((K (k + 1)).d_comp_d_apply (s + 2) (s + 1) _ a) := by
        apply (K (k + 1)).moduleCat_iCycles_injective (s + 1)
        rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
          HomologicalComplex.iCycles_moduleCatCyclesMk, hu'_h, ha]
      rw [hsame]
      exact homologyπ_moduleCatCyclesMk_d_eq_zero (K (k + 1)) (s + 1) a
    obtain ⟨c', hc'⟩ := hE1 0 (Nat.zero_le _) c hc0
    dsimp only [Nat.add_zero, Nat.sub_zero] at c' hc'
    obtain ⟨z', rfl⟩ := (K (k + 3)).moduleCat_homologyπ_surjective (s + 1) c'
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ] at hc'
    obtain ⟨z, hz⟩ :=
      ((K (k + 2)).moduleCat_homologyπ_eq_iff (m := s + 2) (by simp) _ _).mp hc'.symm
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
      HomologicalComplex.moduleCat_iCycles_cyclesMap_apply] at hz
    refine ⟨(hMap (k + 1)).f (s + 2) z, ?_, ?_⟩
    · change (K (k + 1)).d (s + 2) (s + 1) ((hMap (k + 1)).f (s + 2) z) = w
      rw [HomologicalComplex.Hom.comm_apply, hz, map_sub, hu'_h]
      have h0 : (hMap (k + 1)).f (s + 1)
          ((hMap (k + 2)).f (s + 1) ((K (k + 3)).iCycles (s + 1) z')) = 0 := by
        have hcomp_f : ((hMap (k + 2)).f (s + 1) ≫ (hMap (k + 1)).f (s + 1)) = 0 := by
          rw [← HomologicalComplex.comp_f, hcomp (k + 1)]
          rfl
        rw [← ModuleCat.comp_apply, hcomp_f]
        rfl
      rw [h0, sub_zero]
    · have hcomp_f : ((hMap (k + 1)).f (s + 2) ≫ (hMap k).f (s + 2)) = 0 := by
        rw [← HomologicalComplex.comp_f, hcomp k]
        rfl
      rw [← ModuleCat.comp_apply, hcomp_f]
      rfl

/-! ### 2. Unconditional Special Linear Homology Stability (`2 * q + 2 ≤ n`) -/

private theorem bijective_slHomologyStabilizeLe_of_step {R : Type} [CommRing R] {m m' q : ℕ}
    (hm : m' = m + 1) (h : Function.Bijective (slHomologyStabilize ℤ m R ℤ q)) :
    Function.Bijective (slHomologyStabilizeLe ℤ (by omega : m ≤ m') R ℤ q) := by
  subst hm
  exact h

private theorem bijective_of_iso_square {X Y X' Y' : ModuleCat ℤ} (eX : X ≅ X') (eY : Y ≅ Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (hsq : eX.hom ≫ g = f ≫ eY.hom) :
    Function.Bijective f ↔ Function.Bijective g := by
  have heX : Function.Bijective eX.hom :=
    ⟨(ModuleCat.mono_iff_injective eX.hom).mp inferInstance,
      (ModuleCat.epi_iff_surjective eX.hom).mp inferInstance⟩
  have heY : Function.Bijective eY.hom :=
    ⟨(ModuleCat.mono_iff_injective eY.hom).mp inferInstance,
      (ModuleCat.epi_iff_surjective eY.hom).mp inferInstance⟩
  have hfn : (g ∘ eX.hom) = (eY.hom ∘ f) := by
    funext x
    exact ConcreteCategory.congr_hom hsq x
  constructor
  · intro hf
    have hcomp : Function.Bijective (g ∘ eX.hom) := hfn ▸ heY.comp hf
    exact ⟨fun a b hab ↦ by
        obtain ⟨a', rfl⟩ := heX.2 a
        obtain ⟨b', rfl⟩ := heX.2 b
        exact congrArg eX.hom (hcomp.1 hab),
      fun y ↦ by
        obtain ⟨x, hx⟩ := hcomp.2 y
        exact ⟨eX.hom x, hx⟩⟩
  · intro hg
    have hcomp : Function.Bijective (eY.hom ∘ f) := hfn ▸ hg.comp heX
    exact ⟨fun a b hab ↦ hcomp.1 (congrArg eY.hom hab),
      fun y ↦ by
        obtain ⟨x, hx⟩ := hcomp.2 (eY.hom y)
        exact ⟨x, heY.1 hx⟩⟩

private theorem e1_exact_of_ih (R : Type) [CommRing R] [Ring.HasStableRange 2 R] {N q : ℕ}
    (hIH : ∀ r < q, ∀ m : ℕ, 2 * r + 2 ≤ m → Function.Bijective (slHomologyStabilize ℤ m R ℤ r))
    {m r : ℕ} (hrq : r < q) (_hm1 : 1 ≤ m)
    (hpN : if Even (m + 1) then m + 4 ≤ N else m + 3 ≤ N)
    (hrN : if Even (m + 1) then 2 * r + 2 ≤ N - (m + 2) else 2 * r + 2 ≤ N - (m + 1))
    (c : groupHomology (splitFrameSLRep R N (m + 1)) r)
    (hc : groupHomology.map (MonoidHom.id (SpecialLinearGroup (Fin N) R))
      (B := splitFrameSLRep R N m) (splitFrameSLBoundaryRep R N m) r c = 0) :
    ∃ c' : groupHomology (splitFrameSLRep R N (m + 2)) r,
      groupHomology.map (MonoidHom.id (SpecialLinearGroup (Fin N) R))
        (B := splitFrameSLRep R N (m + 1)) (splitFrameSLBoundaryRep R N (m + 1)) r c' = c := by
  rcases Nat.even_or_odd (m + 1) with hev | hodd
  · simp only [hev, ↓reduceIte] at hpN hrN
    have hbij_step := hIH r hrq (N - (m + 2)) hrN
    have hbij_le := bijective_slHomologyStabilizeLe_of_step (R := R) (m' := N - (m + 1))
      (by omega) hbij_step
    have hbij_d1 := (bijective_of_iso_square
      (splitFrameSLShapiroIso R N (m + 2) r (Or.inr (by omega)))
      (splitFrameSLShapiroIso R N (m + 1) r (Or.inr (by omega)))
      (splitFrameSLBoundaryRep_homologyMap_of_even R (p := m + 1) (by omega) hev r)).mp hbij_le
    exact hbij_d1.2 c
  · have hnot : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hodd
    simp only [hnot, ↓reduceIte] at hpN hrN
    have hm_even : Even m := by
      obtain ⟨t, ht⟩ := hodd
      exact ⟨t, by omega⟩
    have hbij_step := hIH r hrq (N - (m + 1)) hrN
    have hbij_le := bijective_slHomologyStabilizeLe_of_step (R := R) (m' := N - m)
      (by omega) hbij_step
    have hbij_d1 := (bijective_of_iso_square
      (splitFrameSLShapiroIso R N (m + 1) r (Or.inr (by omega)))
      (splitFrameSLShapiroIso R N m r (Or.inr (by omega)))
      (splitFrameSLBoundaryRep_homologyMap_of_even R (p := m) (by omega) hm_even r)).mp hbij_le
    have hc_eq0 : c = 0 := hbij_d1.1 (by
      simpa only [map_zero] using hc)
    exact ⟨0, by rw [map_zero, hc_eq0]⟩

/-- **Unconditional Finite-Rank `SL_n` Homological Stability (Bijective Form)**: over any
commutative ring `R` with `Ring.HasStableRange 2 R`, the step stabilization map
`slHomologyStabilize ℤ n R ℤ q : H_q(SL_n(R), ℤ) ⟶ H_q(SL_{n + 1}(R), ℤ)` is bijective whenever
`2 * q + 2 ≤ n` (`\label{thm:hs-sls-step-stab}`). -/
theorem slHomologyStabilize_bijective_of_hasStableRange_two (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] (q : ℕ) :
    ∀ n : ℕ, 2 * q + 2 ≤ n → Function.Bijective (slHomologyStabilize ℤ n R ℤ q) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro n hn
    cases q with
    | zero =>
      have : IsIso (slHomologyStabilize ℤ n R ℤ 0) :=
        isIso_slHomologyStabilize_zero ℤ n R ℤ
      exact ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
        (ModuleCat.epi_iff_surjective _).mp inferInstance⟩
    | succ r =>
      let N : ℕ := n + 1
      have _hN : 2 * (r + 1) + 3 ≤ N := by omega
      let K : ℕ → ChainComplex (ModuleCat ℤ) ℕ := fun p ↦
        groupHomology.inhomogeneousChains (splitFrameSLRep R N p)
      let hMap : ∀ p, K (p + 1) ⟶ K p := fun p ↦
        groupHomology.chainsMap (MonoidHom.id (SpecialLinearGroup (Fin N) R))
          (B := splitFrameSLRep R N p) (splitFrameSLBoundaryRep R N p)
      have hcomp : ∀ p, hMap (p + 1) ≫ hMap p = 0 := chainsMap_splitFrameSLBoundary_comp R N
      have hbij_step : Function.Bijective
          (slHomologyStabilizeLe ℤ (by omega : N - 1 ≤ N - 0) R ℤ (r + 1)) ↔
          Function.Bijective (slHomologyStabilize ℤ n R ℤ (r + 1)) :=
        Iff.rfl
      rw [← hbij_step, bijective_of_iso_square
        (splitFrameSLShapiroIso R N 1 (r + 1) (Or.inr (by omega)))
        (splitFrameSLShapiroIso R N 0 (r + 1) (Or.inl rfl))
        (splitFrameSLBoundaryRep_homologyMap_zero R (by omega) (r + 1))]
      change Function.Bijective (HomologicalComplex.homologyMap (hMap 0) (r + 1))
      constructor
      · intro a b hab
        rw [← sub_eq_zero] at hab ⊢
        rw [← map_sub] at hab
        generalize a - b = cls at hab ⊢
        obtain ⟨z₁, rfl⟩ := (K 1).moduleCat_homologyπ_surjective (r + 1) cls
        rw [HomologicalComplex.moduleCat_homologyMap_homologyπ] at hab
        obtain ⟨y₀, hy₀⟩ := ((K 0).moduleCat_homologyπ_eq_zero_iff (m := r + 2) (by simp) _).mp hab
        have hy₀_eq : (K 0).d (r + 2) (r + 1) y₀ =
            (hMap 0).f (r + 1) ((K 1).iCycles (r + 1) z₁) := by
          have hi := congrArg ((K 0).iCycles (r + 1)) hy₀
          rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
            HomologicalComplex.moduleCat_iCycles_cyclesMap_apply] at hi
          exact hi
        obtain ⟨z₁lift, hz₁lift⟩ :=
          chainsMap_splitFrameSLBoundary_zero_surjective R (by omega) (r + 2) y₀
        let x₁ : (K 1).X (r + 1) := (K 1).iCycles (r + 1) z₁ - (K 1).d (r + 2) (r + 1) z₁lift
        have hx₁_cyc : (K 1).d (r + 1) ((ComplexShape.down ℕ).next (r + 1)) x₁ = 0 := by
          dsimp only [x₁]
          rw [map_sub, HomologicalComplex.moduleCat_d_iCycles_apply,
            HomologicalComplex.d_comp_d_apply, sub_zero]
        have hx₁_cls : (K 1).homologyπ (r + 1) z₁ =
            (K 1).homologyπ (r + 1) ((K 1).moduleCatCyclesMk x₁ _ rfl hx₁_cyc) := by
          rw [(K 1).moduleCat_homologyπ_eq_iff (m := r + 2) (by simp)]
          refine ⟨z₁lift, ?_⟩
          rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
          dsimp only [x₁]
          abel
        have hx₁_h : (hMap 0).f (r + 1) x₁ = 0 := by
          dsimp only [x₁]
          rw [map_sub, ← HomologicalComplex.Hom.comm_apply, hz₁lift, hy₀_eq, sub_self]
        obtain ⟨x₂, hx₂⟩ := chainsMap_splitFrameSLBoundary_exact R (by omega : 2 * 0 + 3 ≤ N)
          (r + 1) x₁ hx₁_h
        let w₂ : (K 2).X r := (K 2).d (r + 1) r x₂
        have hw₂_h : (hMap 1).f r w₂ = 0 := by
          dsimp only [w₂]
          rw [← HomologicalComplex.Hom.comm_apply, hx₂]
          dsimp only [x₁]
          rw [map_sub, HomologicalComplex.moduleCat_d_iCycles_apply,
            HomologicalComplex.d_comp_d_apply, sub_zero]
        obtain ⟨y₂, hy₂_v, hy₂_h⟩ := staircase_kill hMap hcomp r 1 w₂ ⟨x₂, rfl⟩ hw₂_h
          (fun j hj u hu ↦ chainsMap_splitFrameSLBoundary_exact R (by omega) (r - j) u hu)
          (fun j hj c hc ↦ e1_exact_of_ih R ih (m := 1 + j + 1) (r := r - j) (by omega) (by omega)
            (by
              split_ifs with hev
              · have hj1 : 1 ≤ j := by
                  rcases Nat.eq_zero_or_pos j with rfl | hpos
                  · obtain ⟨t, ht⟩ := hev
                    omega
                  · exact hpos
                omega
              · omega)
            (by
              split_ifs with hev
              · have hj1 : 1 ≤ j := by
                  rcases Nat.eq_zero_or_pos j with rfl | hpos
                  · obtain ⟨t, ht⟩ := hev
                    omega
                  · exact hpos
                omega
              · omega)
            c hc)
        let x₂' : (K 2).X (r + 1) := x₂ - y₂
        have hx₂'_cyc : (K 2).d (r + 1) ((ComplexShape.down ℕ).next (r + 1)) x₂' = 0 := by
          have hnext : (ComplexShape.down ℕ).next (r + 1) = r := by simp
          rw [hnext]
          dsimp only [x₂']
          rw [map_sub, hy₂_v]
          exact sub_self w₂
        have hx₂'_h : (hMap 1).f (r + 1) x₂' = x₁ := by
          dsimp only [x₂']
          rw [map_sub, hx₂, hy₂_h, sub_zero]
        have h1_zero : HomologicalComplex.homologyMap (hMap 1) (r + 1) = 0 :=
          splitFrameSLBoundaryRep_homologyMap_eq_zero_of_odd R (by omega : 1 + 3 ≤ N)
            ⟨0, rfl⟩ (r + 1)
        rw [hx₁_cls]
        have hmap_eq := homologyMap_moduleCatCyclesMk (hMap 1) (r + 1) x₂' hx₂'_cyc
        have hcyc_eq : (K 1).moduleCatCyclesMk ((hMap 1).f (r + 1) x₂') _ rfl
            (HomologicalComplex.Hom.d_apply_eq_zero_of_d_apply_eq_zero _ _ _ _ hx₂'_cyc) =
            (K 1).moduleCatCyclesMk x₁ _ rfl hx₁_cyc := by
          apply (K 1).moduleCat_iCycles_injective (r + 1)
          rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
            HomologicalComplex.iCycles_moduleCatCyclesMk, hx₂'_h]
        rw [← hcyc_eq, ← hmap_eq, h1_zero]
        rfl
      · intro cls
        obtain ⟨z₀, rfl⟩ := (K 0).moduleCat_homologyπ_surjective (r + 1) cls
        obtain ⟨x₁, hx₁⟩ := chainsMap_splitFrameSLBoundary_zero_surjective R (by omega) (r + 1)
          ((K 0).iCycles (r + 1) z₀)
        let w₁ : (K 1).X r := (K 1).d (r + 1) r x₁
        have hw₁_h : (hMap 0).f r w₁ = 0 := by
          dsimp only [w₁]
          rw [← HomologicalComplex.Hom.comm_apply, hx₁,
            HomologicalComplex.moduleCat_d_iCycles_apply]
        obtain ⟨y₁, hy₁_v, hy₁_h⟩ := staircase_kill hMap hcomp r 0 w₁ ⟨x₁, rfl⟩ hw₁_h
          (fun j hj u hu ↦ chainsMap_splitFrameSLBoundary_exact R (by omega) (r - j) u hu)
          (fun j hj c hc ↦ e1_exact_of_ih R ih (m := 0 + j + 1) (r := r - j) (by omega) (by omega)
            (by
              split_ifs
              · omega
              · omega)
            (by
              split_ifs
              · omega
              · omega)
            c hc)
        let x₁' : (K 1).X (r + 1) := x₁ - y₁
        have hx₁'_cyc : (K 1).d (r + 1) ((ComplexShape.down ℕ).next (r + 1)) x₁' = 0 := by
          have hnext : (ComplexShape.down ℕ).next (r + 1) = r := by simp
          rw [hnext]
          dsimp only [x₁']
          rw [map_sub, hy₁_v]
          exact sub_self w₁
        have hx₁'_h : (hMap 0).f (r + 1) x₁' = (K 0).iCycles (r + 1) z₀ := by
          dsimp only [x₁']
          rw [map_sub, hx₁, hy₁_h, sub_zero]
        refine ⟨(K 1).homologyπ (r + 1) ((K 1).moduleCatCyclesMk x₁' _ rfl hx₁'_cyc), ?_⟩
        rw [homologyMap_moduleCatCyclesMk]
        congr 1
        apply (K 0).moduleCat_iCycles_injective (r + 1)
        rw [HomologicalComplex.iCycles_moduleCatCyclesMk, hx₁'_h]

/-- Surjective step homological stability `H_q(SL_n(R), ℤ) ↠ H_q(SL_{n + 1}(R), ℤ)` for
`2 * q + 2 ≤ n` (`\label{thm:hs-sls-step-stab}`). -/
theorem slHomologyStabilize_surjective_of_hasStableRange_two (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    Function.Surjective (slHomologyStabilize ℤ n R ℤ q) :=
  (slHomologyStabilize_bijective_of_hasStableRange_two R q n hn).2

/-- Injective step homological stability `H_q(SL_n(R), ℤ) ↪ H_q(SL_{n + 1}(R), ℤ)` for
`2 * q + 2 ≤ n` (`\label{thm:hs-sls-step-stab}`). -/
theorem slHomologyStabilize_injective_of_hasStableRange_two (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    Function.Injective (slHomologyStabilize ℤ n R ℤ q) :=
  (slHomologyStabilize_bijective_of_hasStableRange_two R q n hn).1

/-- **Unconditional Finite-Rank `SL_n` Homological Stability (`IsIso` Form)**: over any commutative
ring `R` with `Ring.HasStableRange 2 R`, `slHomologyStabilize ℤ n R ℤ q` is an isomorphism in
`ModuleCat ℤ` whenever `2 * q + 2 ≤ n` (`\label{thm:hs-sls-step-stab}`). -/
theorem isIso_slHomologyStabilize_of_hasStableRange_two (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (slHomologyStabilize ℤ n R ℤ q) := by
  have hbij := slHomologyStabilize_bijective_of_hasStableRange_two R q n hn
  have : Mono (slHomologyStabilize ℤ n R ℤ q) := (ModuleCat.mono_iff_injective _).mpr hbij.1
  have : Epi (slHomologyStabilize ℤ n R ℤ q) := (ModuleCat.epi_iff_surjective _).mpr hbij.2
  exact isIso_of_mono_of_epi _

/-- **Multi-Step `SL_n` Homological Stability**: `slHomologyStabilizeLe ℤ h R ℤ q` is an
isomorphism for all `2 * q + 2 ≤ n ≤ N` (`\label{thm:hs-sls-step-stab}`). -/
theorem isIso_slHomologyStabilizeLe_of_hasStableRange_two (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {q n N : ℕ} (hn : 2 * q + 2 ≤ n) (h : n ≤ N) :
    IsIso (slHomologyStabilizeLe ℤ h R ℤ q) :=
  isIso_slHomologyStabilizeLe_of_step_isIso
    (fun _ hm ↦ isIso_slHomologyStabilize_of_hasStableRange_two R (hn.trans hm)) h

/-! ### 3. Directed-Union Colimit Stability into `SL(R)` and Dedekind Specializations -/

/-- **Directed-Union Colimit Homological Stability for `SL(R)`**: if every finite-rank step
stabilization `slHomologyStabilize k m R A q` (`m ≥ n₀`) is an isomorphism, then the colimit
stabilization morphism `slHomologyToStable k n₀ R A q : H_q(SL_{n₀}(R), A) ⟶ H_q(SL(R), A)` is an
isomorphism (`\label{thm:hs-sls-colimit}`). -/
theorem isIso_slHomologyToStable_of_step_isIso (k : Type u) [CommRing k] (R : Type u) [CommRing R]
    (A : Type u) [AddCommGroup A] [Module k A] {n₀ q : ℕ}
    (hIso : ∀ m : ℕ, n₀ ≤ m → IsIso (slHomologyStabilize k m R A q)) :
    IsIso (slHomologyToStable k n₀ R A q) := by
  let S : ℕ → Subgroup (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) :=
    fun m ↦ (slToStable m R).range
  have hmono : Monotone S := fun m l hml ↦ by
    rintro _ ⟨s, rfl⟩
    exact ⟨slStabilizeLe hml R s, slToStable_slStabilizeLe hml s⟩
  have hS : Directed (· ≤ ·) S := hmono.directed_le
  have hG : ⨆ m, S m = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨m, s, rfl⟩ := exists_slToStable x
    exact Subgroup.mem_iSup_of_mem m ⟨s, rfl⟩
  let e : ∀ m, SpecialLinearGroup (Fin m) R ≃* S m := fun m ↦
    MulEquiv.ofBijective (slToStable m R).rangeRestrict
      ⟨fun a b hab ↦ slToStable_injective m R (congrArg Subtype.val hab),
        (slToStable m R).rangeRestrict_surjective⟩
  let φe : ∀ m, Rep.trivial k (SpecialLinearGroup (Fin m) R) A ⟶
      Rep.res (e m).toMonoidHom
        (Rep.res (S m).subtype
          (Rep.trivial k
            (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A)) :=
    fun _ ↦ Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  let φeInv : ∀ m,
      Rep.res (S m).subtype
        (Rep.trivial k
          (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A) ⟶
      Rep.res (e m).symm.toMonoidHom (Rep.trivial k (SpecialLinearGroup (Fin m) R) A) :=
    fun _ ↦ Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  have he_sub : ∀ m, (S m).subtype.comp (e m).toMonoidHom = slToStable m R := fun _ ↦
    MonoidHom.ext fun _ ↦ rfl
  have hfactor : ∀ m,
      groupHomology.map (e m).toMonoidHom (φe m) q ≫
        groupHomology.map (S m).subtype
          (𝟙 (Rep.res (S m).subtype
            (Rep.trivial k
              (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A))) q =
        slHomologyToStable k m R A q := fun m ↦ by
    rw [← groupHomology.map_comp]
    exact groupHomology.map_congr (he_sub m) rfl q
  have hsurj : Function.Surjective (slHomologyToStable k n₀ R A q) := fun x ↦ by
    obtain ⟨m, y, hy⟩ := groupHomology.exists_map_subtype_eq
      (A := Rep.trivial k
        (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A) hS hG x
    let z : groupHomology (Rep.trivial k (SpecialLinearGroup (Fin m) R) A) q :=
      groupHomology.map (e m).symm.toMonoidHom (φeInv m) q y
    have hz_map : slHomologyToStable k m R A q z = x := by
      rw [← hfactor m, ModuleCat.comp_apply]
      have hback : groupHomology.map (e m).toMonoidHom (φe m) q z = y := by
        dsimp only [z]
        rw [← ModuleCat.comp_apply, ← groupHomology.map_comp]
        have hcomp : (e m).toMonoidHom.comp (e m).symm.toMonoidHom = MonoidHom.id (S m) :=
          MonoidHom.ext fun s ↦ (e m).apply_symm_apply s
        have hid : groupHomology.map ((e m).toMonoidHom.comp (e m).symm.toMonoidHom)
            (φeInv m ≫ (Rep.resFunctor (e m).symm.toMonoidHom).map (φe m)) q = 𝟙 _ :=
          (groupHomology.map_congr hcomp rfl q).trans (groupHomology.map_id q)
        rw [hid]
        rfl
      rw [hback, hy]
    let M : ℕ := max n₀ m
    have hnM : n₀ ≤ M := le_max_left n₀ m
    have hmM : m ≤ M := le_max_right n₀ m
    have : IsIso (slHomologyStabilizeLe k hnM R A q) :=
      isIso_slHomologyStabilizeLe_of_step_isIso hIso hnM
    have hsurjLe : Function.Surjective (slHomologyStabilizeLe k hnM R A q) :=
      (ModuleCat.epi_iff_surjective _).mp inferInstance
    obtain ⟨w, hw⟩ := hsurjLe (slHomologyStabilizeLe k hmM R A q z)
    refine ⟨w, ?_⟩
    rw [← slHomologyStabilizeLe_comp_toStable k hnM R A q, ModuleCat.comp_apply, hw,
      ← ModuleCat.comp_apply, slHomologyStabilizeLe_comp_toStable k hmM R A q, hz_map]
  have hinj : Function.Injective (slHomologyToStable k n₀ R A q) := fun u v huv ↦ by
    rw [← sub_eq_zero] at huv ⊢
    rw [← map_sub] at huv
    generalize u - v = z at huv ⊢
    let y : groupHomology
        (Rep.res (S n₀).subtype
          (Rep.trivial k
            (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A)) q :=
      groupHomology.map (e n₀).toMonoidHom (φe n₀) q z
    have hy0 : groupHomology.map (S n₀).subtype
        (𝟙 (Rep.res (S n₀).subtype
          (Rep.trivial k
            (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A))) q y = 0 := by
      dsimp only [y]
      rw [← ModuleCat.comp_apply, hfactor n₀]
      exact huv
    obtain ⟨m, hle, hm0⟩ := groupHomology.exists_map_inclusion_eq_zero
      (A := Rep.trivial k
        (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A) hS hG y hy0
    let M : ℕ := max n₀ m
    have hnM : n₀ ≤ M := le_max_left n₀ m
    have hmM : m ≤ M := le_max_right n₀ m
    have hSM : S m ≤ S M := hmono hmM
    have hinc_eq : ((Subgroup.inclusion hSM).comp (Subgroup.inclusion hle)).comp
        (e n₀).toMonoidHom = (e M).toMonoidHom.comp (slStabilizeLe hnM R) :=
      MonoidHom.ext fun g ↦ Subtype.ext (slToStable_slStabilizeLe hnM g).symm
    have hstab_eq : groupHomology.map (e M).toMonoidHom (φe M) q
        (slHomologyStabilizeLe k hnM R A q z) = 0 := by
      rw [← ModuleCat.comp_apply]
      have hcomm : slHomologyStabilizeLe k hnM R A q ≫
          groupHomology.map (e M).toMonoidHom (φe M) q =
          (groupHomology.map (e n₀).toMonoidHom (φe n₀) q ≫
            groupHomology.map (Subgroup.inclusion hle)
              (Rep.resInclusionHom
                (Rep.trivial k
                  (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A)
                hle) q) ≫
            groupHomology.map (Subgroup.inclusion hSM)
              (Rep.resInclusionHom
                (Rep.trivial k
                  (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A)
                hSM) q := by
        change groupHomology.map (slStabilizeLe hnM R) _ q ≫ _ = _
        rw [← groupHomology.map_comp, ← groupHomology.map_comp, ← groupHomology.map_comp]
        refine groupHomology.map_congr hinc_eq.symm ?_ q
        refine LinearMap.ext fun a ↦ ?_
        change a =
          (Rep.resInclusionHom
            (Rep.trivial k
              (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A) hSM).hom
            ((Rep.resInclusionHom
              (Rep.trivial k
                (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) A)
              hle).hom a)
        rw [Rep.resInclusionHom_hom_apply, Rep.resInclusionHom_hom_apply]
      rw [hcomm, ModuleCat.comp_apply, ModuleCat.comp_apply]
      change groupHomology.map (Subgroup.inclusion hSM) _ q
        (groupHomology.map (Subgroup.inclusion hle) _ q y) = 0
      rw [hm0, map_zero]
    have hstab0 : slHomologyStabilizeLe k hnM R A q z = 0 := by
      have heM_iso : IsIso (groupHomology.map (e M).toMonoidHom (φe M) q) := by
        refine ⟨⟨groupHomology.map (e M).symm.toMonoidHom (φeInv M) q, ?_, ?_⟩⟩
        · rw [← groupHomology.map_comp]
          have hcomp : (e M).symm.toMonoidHom.comp (e M).toMonoidHom = MonoidHom.id _ :=
            MonoidHom.ext fun g ↦ (e M).symm_apply_apply g
          exact (groupHomology.map_congr hcomp rfl q).trans (groupHomology.map_id q)
        · rw [← groupHomology.map_comp]
          have hcomp : (e M).toMonoidHom.comp (e M).symm.toMonoidHom = MonoidHom.id _ :=
            MonoidHom.ext fun s ↦ (e M).apply_symm_apply s
          exact (groupHomology.map_congr hcomp rfl q).trans (groupHomology.map_id q)
      have heM_inj : Function.Injective (groupHomology.map (e M).toMonoidHom (φe M) q) :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      exact heM_inj (hstab_eq.trans (map_zero _).symm)
    have : IsIso (slHomologyStabilizeLe k hnM R A q) :=
      isIso_slHomologyStabilizeLe_of_step_isIso hIso hnM
    have hle_inj : Function.Injective (slHomologyStabilizeLe k hnM R A q) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    exact hle_inj (hstab0.trans (map_zero _).symm)
  have : Mono (slHomologyToStable k n₀ R A q) := (ModuleCat.mono_iff_injective _).mpr hinj
  have : Epi (slHomologyToStable k n₀ R A q) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-- **Unconditional Stable `SL` Homological Stability**: over any commutative ring `R` with
`Ring.HasStableRange 2 R`, `slHomologyToStable ℤ n R ℤ q : H_q(SL_n(R), ℤ) ⟶ H_q(SL(R), ℤ)` is an
isomorphism for every `2 * q + 2 ≤ n` (`\label{thm:hs-sls-colimit}`). -/
theorem isIso_slHomologyToStable_of_hasStableRange_two (R : Type) [CommRing R]
    [Ring.HasStableRange 2 R] {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (slHomologyToStable ℤ n R ℤ q) :=
  isIso_slHomologyToStable_of_step_isIso ℤ R ℤ fun _ hm ↦
    isIso_slHomologyStabilize_of_hasStableRange_two R (hn.trans hm)

/-- Explicit additive equivalence `H_q(SL_n(R), ℤ) ≃+ H_q(SL_{n + 1}(R), ℤ)` induced by
`slHomologyStabilize ℤ n R ℤ q` for `2 * q + 2 ≤ n` (`\label{thm:hs-sls-step-stab}`). -/
@[expose] def slHomologyStabilizeAddEquiv (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    groupHomology (Rep.trivial ℤ (SpecialLinearGroup (Fin n) R) ℤ) q ≃+
      groupHomology (Rep.trivial ℤ (SpecialLinearGroup (Fin (n + 1)) R) ℤ) q :=
  have : IsIso (slHomologyStabilize ℤ n R ℤ q) :=
    isIso_slHomologyStabilize_of_hasStableRange_two R hn
  (ModuleCat.Hom.hom (slHomologyStabilize ℤ n R ℤ q)).toAddMonoidHom.toAddEquiv
    (ModuleCat.Hom.hom (inv (slHomologyStabilize ℤ n R ℤ q))).toAddMonoidHom
    (AddMonoidHom.ext fun x ↦ by
      change (slHomologyStabilize ℤ n R ℤ q ≫ inv (slHomologyStabilize ℤ n R ℤ q)) x = x
      rw [IsIso.hom_inv_id]
      rfl)
    (AddMonoidHom.ext fun y ↦ by
      change (inv (slHomologyStabilize ℤ n R ℤ q) ≫ slHomologyStabilize ℤ n R ℤ q) y = y
      rw [IsIso.inv_hom_id]
      rfl)

/-- Forward evaluation of `slHomologyStabilizeAddEquiv` (`\label{thm:hs-sls-step-stab}`). -/
@[scoped simp]
theorem slHomologyStabilizeAddEquiv_apply (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n)
    (x : groupHomology (Rep.trivial ℤ (SpecialLinearGroup (Fin n) R) ℤ) q) :
    slHomologyStabilizeAddEquiv R hn x = slHomologyStabilize ℤ n R ℤ q x :=
  rfl

/-- Explicit additive equivalence `H_q(SL_n(R), ℤ) ≃+ H_q(SL(R), ℤ)` induced by
`slHomologyToStable ℤ n R ℤ q` for `2 * q + 2 ≤ n` (`\label{thm:hs-sls-colimit}`). -/
@[expose] def slHomologyToStableAddEquiv (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    groupHomology (Rep.trivial ℤ (SpecialLinearGroup (Fin n) R) ℤ) q ≃+
      groupHomology
        (Rep.trivial ℤ (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) ℤ)
        q :=
  have : IsIso (slHomologyToStable ℤ n R ℤ q) :=
    isIso_slHomologyToStable_of_hasStableRange_two R hn
  (ModuleCat.Hom.hom (slHomologyToStable ℤ n R ℤ q)).toAddMonoidHom.toAddEquiv
    (ModuleCat.Hom.hom (inv (slHomologyToStable ℤ n R ℤ q))).toAddMonoidHom
    (AddMonoidHom.ext fun x ↦ by
      change (slHomologyToStable ℤ n R ℤ q ≫ inv (slHomologyToStable ℤ n R ℤ q)) x = x
      rw [IsIso.hom_inv_id]
      rfl)
    (AddMonoidHom.ext fun y ↦ by
      change (inv (slHomologyToStable ℤ n R ℤ q) ≫ slHomologyToStable ℤ n R ℤ q) y = y
      rw [IsIso.inv_hom_id]
      rfl)

/-- Forward evaluation of `slHomologyToStableAddEquiv` (`\label{thm:hs-sls-colimit}`). -/
@[scoped simp]
theorem slHomologyToStableAddEquiv_apply (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n)
    (x : groupHomology (Rep.trivial ℤ (SpecialLinearGroup (Fin n) R) ℤ) q) :
    slHomologyToStableAddEquiv R hn x = slHomologyToStable ℤ n R ℤ q x :=
  rfl

/-- **Dedekind Domain Step `SL_n` Homological Stability**: over any Dedekind domain `R`,
`slHomologyStabilize ℤ n R ℤ q` is an isomorphism for `2 * q + 2 ≤ n`
(`\label{cor:hs-sls-dedekind}`). -/
theorem isIso_slHomologyStabilize_dedekind (R : Type) [CommRing R] [IsDedekindDomain R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (slHomologyStabilize ℤ n R ℤ q) := by
  have : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindDomain R
  exact isIso_slHomologyStabilize_of_hasStableRange_two R hn

/-- **Dedekind Domain Stable `SL` Homological Stability**: over any Dedekind domain `R`,
`slHomologyToStable ℤ n R ℤ q` is an isomorphism for `2 * q + 2 ≤ n`
(`\label{cor:hs-sls-dedekind}`). -/
theorem isIso_slHomologyToStable_dedekind (R : Type) [CommRing R] [IsDedekindDomain R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (slHomologyToStable ℤ n R ℤ q) := by
  have : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindDomain R
  exact isIso_slHomologyToStable_of_hasStableRange_two R hn

/-- **Dedekind Ring Step `SL_n` Homological Stability**: over any Dedekind ring `R`,
`slHomologyStabilize ℤ n R ℤ q` is an isomorphism for `2 * q + 2 ≤ n`
(`\label{cor:hs-sls-dedekind}`). -/
theorem isIso_slHomologyStabilize_dedekindRing (R : Type) [CommRing R] [IsDedekindRing R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (slHomologyStabilize ℤ n R ℤ q) := by
  have : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindRing R
  exact isIso_slHomologyStabilize_of_hasStableRange_two R hn

/-- **Dedekind Ring Stable `SL` Homological Stability**: over any Dedekind ring `R`,
`slHomologyToStable ℤ n R ℤ q` is an isomorphism for `2 * q + 2 ≤ n`
(`\label{cor:hs-sls-dedekind}`). -/
theorem isIso_slHomologyToStable_dedekindRing (R : Type) [CommRing R] [IsDedekindRing R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (slHomologyToStable ℤ n R ℤ q) := by
  have : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindRing R
  exact isIso_slHomologyToStable_of_hasStableRange_two R hn

/-- **Number-Field Ring of Integers Step `SL_n` Homological Stability**: for every number field
`F`, `slHomologyStabilize ℤ n (𝓞 F) ℤ q` is an isomorphism for `2 * q + 2 ≤ n`
(`\label{cor:hs-sls-dedekind}`). -/
theorem isIso_slHomologyStabilize_ringOfIntegers (F : Type) [Field F] [NumberField F]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (slHomologyStabilize ℤ n (𝓞 F) ℤ q) :=
  isIso_slHomologyStabilize_dedekind (𝓞 F) hn

/-- **Number-Field Ring of Integers Stable `SL` Homological Stability**: for every number field
`F`, `slHomologyToStable ℤ n (𝓞 F) ℤ q` is an isomorphism for `2 * q + 2 ≤ n`
(`\label{cor:hs-sls-dedekind}`). -/
theorem isIso_slHomologyToStable_ringOfIntegers (F : Type) [Field F] [NumberField F]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    IsIso (slHomologyToStable ℤ n (𝓞 F) ℤ q) :=
  isIso_slHomologyToStable_dedekind (𝓞 F) hn

/-- Dedekind domain step additive equivalence `H_q(SL_n(R), ℤ) ≃+ H_q(SL_{n + 1}(R), ℤ)` for
`2 * q + 2 ≤ n` (`\label{cor:hs-sls-dedekind}`). -/
@[expose] def slHomologyStabilizeAddEquivDedekind (R : Type) [CommRing R] [IsDedekindDomain R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    groupHomology (Rep.trivial ℤ (SpecialLinearGroup (Fin n) R) ℤ) q ≃+
      groupHomology (Rep.trivial ℤ (SpecialLinearGroup (Fin (n + 1)) R) ℤ) q :=
  have : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindDomain R
  slHomologyStabilizeAddEquiv R hn

/-- Dedekind domain stable additive equivalence `H_q(SL_n(R), ℤ) ≃+ H_q(SL(R), ℤ)` for
`2 * q + 2 ≤ n` (`\label{cor:hs-sls-dedekind}`). -/
@[expose] def slHomologyToStableAddEquivDedekind (R : Type) [CommRing R] [IsDedekindDomain R]
    {q n : ℕ} (hn : 2 * q + 2 ≤ n) :
    groupHomology (Rep.trivial ℤ (SpecialLinearGroup (Fin n) R) ℤ) q ≃+
      groupHomology
        (Rep.trivial ℤ (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.specialSubgroup R) ℤ)
        q :=
  have : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindDomain R
  slHomologyToStableAddEquiv R hn

/-! ### 4. Concrete Ground Witnesses and Sharpness over `ℤ`, `ℚ`, `GaussianInt`, and `ZMod 2` -/

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := x.val_lt
  have hcast : (x.val : ZMod 2) = x := ZMod.natCast_zmod_val x
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left
    rw [← hcast, Nat.lt_one_iff.mp h0, Nat.cast_zero]
  · right
    rw [← hcast, h1, Nat.cast_one]

private def h1IntEquivAb (G : Type) [Group G] :
    groupHomology (Rep.trivial ℤ G ℤ) 1 ≃+ Additive (Group.Abelianization G) :=
  (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).trans
    (TensorProduct.rid ℤ (Additive (Group.Abelianization G))).toAddEquiv

private theorem h1IntEquivAb_naturality {G H : Type} [Group G] [Group H] (f : G →* H)
    (x : groupHomology (Rep.trivial ℤ G ℤ) 1) :
    h1IntEquivAb H
        (groupHomology.map f
          (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
            Rep.trivial ℤ G ℤ ⟶ Rep.res f (Rep.trivial ℤ H ℤ)) 1 x) =
      (Group.Abelianization.map f).toAdditive (h1IntEquivAb G x) := by
  dsimp only [h1IntEquivAb, AddEquiv.trans_apply]
  rw [TauCeti.groupHomology.H1AddEquivOfIsTrivial_map]
  refine TensorProduct.inductionOn (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ) x)
    (fun z a ↦ by
      change (TensorProduct.rid ℤ _) ((Group.Abelianization.map f).toAdditive z ⊗ₜ[ℤ] a) =
        (Group.Abelianization.map f).toAdditive ((TensorProduct.rid ℤ _) (z ⊗ₜ[ℤ] a))
      rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_zsmul])
    fun _ _ h₁ h₂ ↦ by
      simp only [map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]

private def nonzeroVecEquivFinThree : Fin 3 ≃ {v : Fin 2 → ZMod 2 // v ≠ 0} where
  toFun i :=
    if i = 0 then ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0)⟩
    else if i = 1 then ⟨![0, 1], fun h ↦ one_ne_zero (congrFun h 1)⟩
    else ⟨![1, 1], fun h ↦ one_ne_zero (congrFun h 0)⟩
  invFun v :=
    if v.1 0 = 1 then (if v.1 1 = 0 then 0 else 2) else 1
  left_inv i := by
    fin_cases i
    · simp
    · simp
    · simp
  right_inv v := by
    apply Subtype.ext
    rcases zmod_two_eq_zero_or_one (v.1 0) with h0 | h0
    · rcases zmod_two_eq_zero_or_one (v.1 1) with h1 | h1
      · exfalso
        exact v.2 (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
      · simp only [h0, zero_ne_one, ↓reduceIte, Fin.one_eq_zero_iff]
        exact funext (Fin.forall_fin_two.mpr ⟨h0.symm, h1.symm⟩)
    · rcases zmod_two_eq_zero_or_one (v.1 1) with h1 | h1
      · simp only [h0, h1, ↓reduceIte]
        exact funext (Fin.forall_fin_two.mpr ⟨h0.symm, h1.symm⟩)
      · simp only [h0, h1, one_ne_zero, ↓reduceIte]
        have h20 : (2 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by omega)
        have h21 : (2 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by omega)
        simp only [h20, h21, ↓reduceIte]
        exact funext (Fin.forall_fin_two.mpr ⟨h0.symm, h1.symm⟩)

private def sl2ZModTwoActPerm (s : SpecialLinearGroup (Fin 2) (ZMod 2)) :
    Equiv.Perm {v : Fin 2 → ZMod 2 // v ≠ 0} where
  toFun v := ⟨s.1 *ᵥ v.1, fun h0 ↦ v.2 (by
    have h := congrArg (s⁻¹.1 *ᵥ ·) h0
    have hmul : s⁻¹.1 * s.1 = 1 := congrArg Subtype.val (inv_mul_cancel s)
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h)⟩
  invFun v := ⟨s⁻¹.1 *ᵥ v.1, fun h0 ↦ v.2 (by
    have h := congrArg (s.1 *ᵥ ·) h0
    have hmul : s.1 * s⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel s)
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h)⟩
  left_inv v := Subtype.ext (by
    change s⁻¹.1 *ᵥ (s.1 *ᵥ v.1) = v.1
    have hmul : s⁻¹.1 * s.1 = 1 := congrArg Subtype.val (inv_mul_cancel s)
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec])
  right_inv v := Subtype.ext (by
    change s.1 *ᵥ (s⁻¹.1 *ᵥ v.1) = v.1
    have hmul : s.1 * s⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel s)
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec])

private def sl2ZModTwoToPerm : SpecialLinearGroup (Fin 2) (ZMod 2) →* Equiv.Perm (Fin 3) where
  toFun s := nonzeroVecEquivFinThree.permCongr.symm (sl2ZModTwoActPerm s)
  map_one' := Equiv.ext fun i ↦ by
    change nonzeroVecEquivFinThree.symm (sl2ZModTwoActPerm 1 (nonzeroVecEquivFinThree i)) = i
    have h1 : sl2ZModTwoActPerm 1 (nonzeroVecEquivFinThree i) = nonzeroVecEquivFinThree i := by
      apply Subtype.ext
      change (1 : SpecialLinearGroup (Fin 2) (ZMod 2)).1 *ᵥ (nonzeroVecEquivFinThree i).1 = _
      rw [SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    rw [h1, Equiv.symm_apply_apply]
  map_mul' a b := Equiv.ext fun i ↦ by
    change nonzeroVecEquivFinThree.symm (sl2ZModTwoActPerm (a * b) (nonzeroVecEquivFinThree i)) =
      nonzeroVecEquivFinThree.symm
        (sl2ZModTwoActPerm a
          (nonzeroVecEquivFinThree
            (nonzeroVecEquivFinThree.symm (sl2ZModTwoActPerm b (nonzeroVecEquivFinThree i)))))
    rw [Equiv.apply_symm_apply]
    congr 1
    apply Subtype.ext
    change (a * b).1 *ᵥ (nonzeroVecEquivFinThree i).1 =
      a.1 *ᵥ (b.1 *ᵥ (nonzeroVecEquivFinThree i).1)
    rw [SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

private theorem sl2ZModTwoToPerm_apply (s : SpecialLinearGroup (Fin 2) (ZMod 2)) (i : Fin 3)
    (v : {w : Fin 2 → ZMod 2 // w ≠ 0}) (hv : s.1 *ᵥ (nonzeroVecEquivFinThree i).1 = v.1) :
    sl2ZModTwoToPerm s i = nonzeroVecEquivFinThree.symm v := by
  change nonzeroVecEquivFinThree.symm (sl2ZModTwoActPerm s (nonzeroVecEquivFinThree i)) = _
  congr 1
  exact Subtype.ext hv

private def sl2Transvection (R : Type) [CommRing R] : SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![1, 1], ![0, 1]], by
    rw [Matrix.det_fin_two]
    simp⟩

private def sl2Sign {R : Type} [CommRing R] (φ : R →+* ZMod 2) :
    SpecialLinearGroup (Fin 2) R →* ℤˣ :=
  Equiv.Perm.sign.comp <| sl2ZModTwoToPerm.comp <| SpecialLinearGroup.map φ

private theorem sl2Sign_transvection {R : Type} [CommRing R] (φ : R →+* ZMod 2) :
    sl2Sign φ (sl2Transvection R) = -1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using h2
  let s : SpecialLinearGroup (Fin 2) (ZMod 2) := SpecialLinearGroup.map φ (sl2Transvection R)
  have hperm : sl2ZModTwoToPerm s = Equiv.swap (1 : Fin 3) 2 := by
    refine Equiv.ext fun i ↦ ?_
    have hs_coe : (s : Matrix (Fin 2) (Fin 2) (ZMod 2)) = φ.mapMatrix (sl2Transvection R).1 :=
      SpecialLinearGroup.map_apply_coe φ (sl2Transvection R)
    fin_cases i
    · change sl2ZModTwoToPerm s 0 = Equiv.swap (1 : Fin 3) 2 0
      have hv : s.1 *ᵥ (nonzeroVecEquivFinThree 0).1 = (nonzeroVecEquivFinThree 0).1 := by
        rw [hs_coe]
        refine funext (Fin.forall_fin_two.mpr ?_)
        constructor
        · simp [sl2Transvection, nonzeroVecEquivFinThree, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]
        · simp [sl2Transvection, nonzeroVecEquivFinThree, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]
      rw [sl2ZModTwoToPerm_apply s 0 (nonzeroVecEquivFinThree 0) hv, Equiv.symm_apply_apply]
      rfl
    · change sl2ZModTwoToPerm s 1 = Equiv.swap (1 : Fin 3) 2 1
      have hv : s.1 *ᵥ (nonzeroVecEquivFinThree 1).1 = (nonzeroVecEquivFinThree 2).1 := by
        rw [hs_coe]
        refine funext (Fin.forall_fin_two.mpr ?_)
        constructor
        · simp [sl2Transvection, nonzeroVecEquivFinThree, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]
        · simp [sl2Transvection, nonzeroVecEquivFinThree, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]
      rw [sl2ZModTwoToPerm_apply s 1 (nonzeroVecEquivFinThree 2) hv, Equiv.symm_apply_apply]
      rfl
    · change sl2ZModTwoToPerm s 2 = Equiv.swap (1 : Fin 3) 2 2
      have hv : s.1 *ᵥ (nonzeroVecEquivFinThree 2).1 = (nonzeroVecEquivFinThree 1).1 := by
        rw [hs_coe]
        refine funext (Fin.forall_fin_two.mpr ?_)
        constructor
        · simp [sl2Transvection, nonzeroVecEquivFinThree, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, h11]
        · simp [sl2Transvection, nonzeroVecEquivFinThree, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]
      rw [sl2ZModTwoToPerm_apply s 2 (nonzeroVecEquivFinThree 1) hv, Equiv.symm_apply_apply]
      rfl
  change Equiv.Perm.sign (sl2ZModTwoToPerm s) = -1
  rw [hperm, Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by omega))]

private theorem not_surjective_slHomologyStabilize_one_one_of_hom {R : Type} [CommRing R]
    (φ : R →+* ZMod 2) : ¬ Function.Surjective (slHomologyStabilize ℤ 1 R ℤ 1) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj ((h1IntEquivAb (SpecialLinearGroup (Fin 2) R)).symm
    (Additive.ofMul (Group.Abelianization.of (sl2Transvection R))))
  have hnat := h1IntEquivAb_naturality (slStabilize 1 R) x
  change h1IntEquivAb (SpecialLinearGroup (Fin 2) R) (slHomologyStabilize ℤ 1 R ℤ 1 x) = _ at hnat
  rw [hx, AddEquiv.apply_symm_apply] at hnat
  have hab : Group.Abelianization.map (slStabilize 1 R)
      (Additive.toMul (h1IntEquivAb (SpecialLinearGroup (Fin 1) R) x)) =
      Group.Abelianization.of (sl2Transvection R) :=
    Additive.ofMul.injective hnat.symm
  obtain ⟨g, hg⟩ : ∃ g : SpecialLinearGroup (Fin 1) R,
      Group.Abelianization.of g =
        Additive.toMul (h1IntEquivAb (SpecialLinearGroup (Fin 1) R) x) :=
    QuotientGroup.mk'_surjective (commutator (SpecialLinearGroup (Fin 1) R)) _
  have hg1 : g = 1 := Subtype.ext (Matrix.ext fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    have hd := g.2
    rw [Matrix.det_fin_one] at hd
    simpa [Matrix.one_apply] using hd)
  rw [← hg, hg1, map_one, map_one] at hab
  have hsign := congrArg (Group.Abelianization.lift (sl2Sign φ)) hab
  rw [map_one, Group.Abelianization.lift_apply_of, sl2Sign_transvection] at hsign
  have hval := congrArg Units.val hsign
  norm_num at hval

private theorem not_injective_slHomologyStabilize_one_two_of_hom {R : Type} [CommRing R]
    (φ : R →+* ZMod 2) : ¬ Function.Injective (slHomologyStabilize ℤ 2 R ℤ 1) := by
  intro hinj
  let a : SpecialLinearGroup (Fin 3) R :=
    ⟨Matrix.of ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]], by
      rw [Matrix.det_fin_three]
      simp⟩
  let b : SpecialLinearGroup (Fin 3) R :=
    ⟨Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]], by
      rw [Matrix.det_fin_three]
      simp⟩
  have hcomm_eq : a * b = slStabilize 2 R (sl2Transvection R) * b * a := by
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    ext i j
    simp only [Matrix.mul_apply, coe_slStabilize_apply, Matrix.one_apply]
    fin_cases i
    all_goals fin_cases j
    all_goals dsimp only
    all_goals simp [a, b, sl2Transvection, Fin.sum_univ_three]
  have hmem : slStabilize 2 R (sl2Transvection R) ∈ commutator (SpecialLinearGroup (Fin 3) R) := by
    have hbracket : slStabilize 2 R (sl2Transvection R) = ⁅a, b⁆ := by
      rw [commutatorElement_def, hcomm_eq]
      group
    rw [hbracket]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  let x : groupHomology (Rep.trivial ℤ (SpecialLinearGroup (Fin 2) R) ℤ) 1 :=
    (h1IntEquivAb (SpecialLinearGroup (Fin 2) R)).symm
      (Additive.ofMul (Group.Abelianization.of (sl2Transvection R)))
  have hx_map : slHomologyStabilize ℤ 2 R ℤ 1 x = slHomologyStabilize ℤ 2 R ℤ 1 0 := by
    apply (h1IntEquivAb (SpecialLinearGroup (Fin 3) R)).injective
    have hnat := h1IntEquivAb_naturality (slStabilize 2 R) x
    change h1IntEquivAb (SpecialLinearGroup (Fin 3) R) (slHomologyStabilize ℤ 2 R ℤ 1 x) = _ at hnat
    rw [hnat, map_zero, map_zero]
    dsimp only [x]
    rw [AddEquiv.apply_symm_apply]
    have h1 : Group.Abelianization.of (slStabilize 2 R (sl2Transvection R)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmem
    change Additive.ofMul (Group.Abelianization.of (slStabilize 2 R (sl2Transvection R))) = 0
    rw [h1]
    rfl
  have hx0 : x = 0 := hinj hx_map
  have hab1 : Group.Abelianization.of (sl2Transvection R) = 1 := by
    have h := congrArg (h1IntEquivAb (SpecialLinearGroup (Fin 2) R)) hx0
    dsimp only [x] at h
    rw [AddEquiv.apply_symm_apply, map_zero] at h
    exact Additive.ofMul.injective h
  have hsign := congrArg (Group.Abelianization.lift (sl2Sign φ)) hab1
  rw [Group.Abelianization.lift_apply_of, sl2Sign_transvection, map_one] at hsign
  have hval := congrArg Units.val hsign
  norm_num at hval

/-- Sharpness at `(q = 1, n = 1)` over `𝔽₂`: `H_1(SL_1(𝔽₂), ℤ) ⟶ H_1(SL_2(𝔽₂), ℤ)` is not
surjective (`\label{prop:hs-sls-ground}`). -/
theorem not_surjective_slHomologyStabilize_one_one_zmod_two :
    ¬ Function.Surjective (slHomologyStabilize ℤ 1 (ZMod 2) ℤ 1) :=
  not_surjective_slHomologyStabilize_one_one_of_hom (RingHom.id (ZMod 2))

/-- Sharpness at `(q = 1, n = 2)` over `𝔽₂`: `H_1(SL_2(𝔽₂), ℤ) ⟶ H_1(SL_3(𝔽₂), ℤ)` is not
injective (`\label{prop:hs-sls-ground}`). -/
theorem not_injective_slHomologyStabilize_one_two_zmod_two :
    ¬ Function.Injective (slHomologyStabilize ℤ 2 (ZMod 2) ℤ 1) :=
  not_injective_slHomologyStabilize_one_two_of_hom (RingHom.id (ZMod 2))

/-- Sharpness at `(q = 1, n = 1)` over `ℤ`: `H_1(SL_1(ℤ), ℤ) ⟶ H_1(SL_2(ℤ), ℤ)` is not surjective
(`\label{prop:hs-sls-ground}`). -/
theorem not_surjective_slHomologyStabilize_one_one_int :
    ¬ Function.Surjective (slHomologyStabilize ℤ 1 ℤ ℤ 1) :=
  not_surjective_slHomologyStabilize_one_one_of_hom (Int.castRingHom (ZMod 2))

/-- Sharpness at `(q = 1, n = 2)` over `ℤ`: `H_1(SL_2(ℤ), ℤ) ⟶ H_1(SL_3(ℤ), ℤ)` is not injective
(`\label{prop:hs-sls-ground}`). -/
theorem not_injective_slHomologyStabilize_one_two_int :
    ¬ Function.Injective (slHomologyStabilize ℤ 2 ℤ ℤ 1) :=
  not_injective_slHomologyStabilize_one_two_of_hom (Int.castRingHom (ZMod 2))

/-- **Concrete Ground, Compatibility, and Sharpness Verification**: verifies unconditional `SL_n`
and stable `SL` homology stability isomorphisms at `(q = 1, n = 4)` and `(q = 2, n = 6)` over `ℤ`,
`ℚ`, `GaussianInt`, and `ZMod 2`, compatibility with `SL → GL` on group homology, and low-rank
sharpness failures at `(q = 1, n = 1, 2)` over `ℤ` and `ZMod 2`
(`\label{prop:hs-sls-ground}`). -/
theorem specialLinearStability_ground_and_sharpness :
    IsIso (slHomologyStabilize ℤ 4 ℤ ℤ 1) ∧
      IsIso (slHomologyToStable ℤ 4 ℤ ℤ 1) ∧
      IsIso (slHomologyStabilize ℤ 6 ℤ ℤ 2) ∧
      IsIso (slHomologyToStable ℤ 6 ℤ ℤ 2) ∧
      IsIso (slHomologyToStable ℤ 6 ℚ ℤ 2) ∧
      IsIso (slHomologyToStable ℤ 6 GaussianInt ℤ 2) ∧
      IsIso (slHomologyToStable ℤ 6 (ZMod 2) ℤ 2) ∧
      (slHomologyToStable ℤ 6 ℤ ℤ 2 ≫ stableSLToGLHomology ℤ ℤ ℤ 2 =
        slToGLHomology ℤ 6 ℤ ℤ 2 ≫
          groupHomology.map (TauCeti.StableGeneralLinearGroup.of ℤ 6)
            (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩ :
              trivialGLRep ℤ 6 ℤ ℤ ⟶
                Rep.res (TauCeti.StableGeneralLinearGroup.of ℤ 6)
                  (trivialStableGLRep ℤ ℤ ℤ)) 2) ∧
      ¬ Function.Surjective (slHomologyStabilize ℤ 1 ℤ ℤ 1) ∧
      ¬ Function.Injective (slHomologyStabilize ℤ 2 ℤ ℤ 1) ∧
      ¬ Function.Surjective (slHomologyStabilize ℤ 1 (ZMod 2) ℤ 1) ∧
      ¬ Function.Injective (slHomologyStabilize ℤ 2 (ZMod 2) ℤ 1) :=
  ⟨isIso_slHomologyStabilize_dedekind ℤ (by omega),
    isIso_slHomologyToStable_dedekind ℤ (by omega),
    isIso_slHomologyStabilize_dedekind ℤ (by omega),
    isIso_slHomologyToStable_dedekind ℤ (by omega),
    isIso_slHomologyToStable_dedekind ℚ (by omega),
    isIso_slHomologyToStable_dedekind GaussianInt (by omega),
    isIso_slHomologyToStable_dedekind (ZMod 2) (by omega),
    slHomologyToStable_comp_stableSLToGLHomology ℤ 6 ℤ ℤ 2,
    not_surjective_slHomologyStabilize_one_one_int,
    not_injective_slHomologyStabilize_one_two_int,
    not_surjective_slHomologyStabilize_one_one_zmod_two,
    not_injective_slHomologyStabilize_one_two_zmod_two⟩

end PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearStability

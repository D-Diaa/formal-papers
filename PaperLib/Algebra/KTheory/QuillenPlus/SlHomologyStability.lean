/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.BassMilnorSerre.IntegralK2Torsion
public import PaperLib.Algebra.KTheory.BassMilnorSerre.SpecialK1Trivial
public import PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex
public import PaperLib.Algebra.KTheory.HomologyStability.HyperhomologyStabilization
public import PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpace.BlockDirectSum

import Mathlib.LinearAlgebra.Matrix.Block
import PaperLib.Algebra.KTheory.DedekindHomologyStability
import PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames
import PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearStability
import PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameAcyclicity
import TauCeti.RepresentationTheory.Homological.GroupHomology.DirectedUnion

/-!
# Dedekind `SL_N` Homology Stability and Stabilization to `E_∞(𝓞_{F₀})`

Following W. van der Kallen (*Invent. Math.* **60** (1980), 269–295), R. M. Charney
(*Invent. Math.* **56** (1980), 1–17), and H. Bass, J. Milnor, and J.-P. Serre
(*Publ. Math. IHÉS* **33** (1967), 59–137), this module instantiates
`HyperhomologyStabilization.EquivariantStabilityTower` (`a = 3, b = 3`) on the ordered split
unimodular frame complex for `SL_N(R)` over an arbitrary Dedekind domain `R`, establishes
single-step and iterated integral homology stability `H_q(SL_N(R); ℤ) ≃ H_q(SL_M(R); ℤ)` for
`3 * q + 4 ≤ N ≤ M`, and deduces the directed-union stabilization isomorphism
`H_q(SL_N(𝓞 F₀); ℤ) ≃ H_q(E_∞(𝓞 F₀); ℤ)` for every number field `F₀`, `4 ≤ N`, and
`3 * q + 4 ≤ N` (`\label{sec:qp-shs-main}`).
-/

public noncomputable section

open CategoryTheory Limits Matrix NumberField TauCeti
open PaperLib.Algebra.KTheory.HomologyStability (hasStableRange_two_of_isDedekindDomain)
open PaperLib.Algebra.KTheory.BassMilnorSerre.IntegralK2Torsion
open PaperLib.Algebra.KTheory.BassMilnorSerre.SpecialK1Trivial
open PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearFrames
open PaperLib.Algebra.KTheory.HomologicalStability.SpecialLinearStability
open PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameAcyclicity
open PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex
open PaperLib.Algebra.KTheory.HomologyStability.EquivariantSimplicialBicomplex
open PaperLib.Algebra.KTheory.HomologyStability.HyperhomologyStabilization
open PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability
open PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpaceStructure
open scoped BigOperators NumberField
open scoped PaperLib.Algebra.KTheory.HomologyStability.EquivariantSimplicialBicomplex
open scoped PaperLib.Algebra.KTheory.HomologyStability.HyperhomologyStabilization

namespace PaperLib.Algebra.KTheory.QuillenPlus.SlHomologyStability

/-! ### 1. Special Linear Stabilization Tower and Split Frame Complex -/

/-- Block stabilization matrix `diag(A, 1)` from `M_N(R)` to `M_{N+1}(R)`
(`\label{def:qp-behc-sl-tower}`). -/
@[expose] def slInclMat {R : Type} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin 1) _ R))

private theorem slInclMat_apply {R : Type} [CommRing R] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (p q : Fin (N + 1)) :
    slInclMat A p q =
      if hp : p.val < N then if hq : q.val < N then A ⟨p.val, hp⟩ ⟨q.val, hq⟩ else 0
      else if p = q then 1 else 0 := by
  have hfin : ∀ r : Fin (N + 1),
      finSumFinEquiv.symm r =
        if hr : r.val < N then Sum.inl ⟨r.val, hr⟩ else Sum.inr 0 := fun r ↦ by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    by_cases hr : r.val < N
    · simp only [hr, ↓reduceDIte]
      exact Fin.ext rfl
    · simp only [hr, ↓reduceDIte]
      exact Fin.ext (by
        simp [finSumFinEquiv]
        omega)
  simp only [slInclMat, Matrix.reindex_apply, Matrix.submatrix_apply, hfin]
  by_cases hp : p.val < N
  · by_cases hq : q.val < N
    · simp [hp, hq]
    · simp [hp, hq]
  · by_cases hq : q.val < N
    · have hne : p ≠ q := fun h ↦ hp (h ▸ hq)
      simp [hp, hq, hne]
    · have heq : p = q := Fin.ext (by omega)
      simp [hq, heq]

/-- Single-step stabilization homomorphism `SL_N(R) →* SL_{N+1}(R)` (`A ↦ diag(A, 1)`)
(`\label{def:qp-behc-sl-tower}`). -/
@[expose] def slInclHom (R : Type) [CommRing R] (N : ℕ) :
    Matrix.SpecialLinearGroup (Fin N) R →* Matrix.SpecialLinearGroup (Fin (N + 1)) R where
  toFun A := ⟨slInclMat A.1, by
    rw [slInclMat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact A.2⟩
  map_one' := Subtype.ext <| Matrix.ext fun p q ↦ by
    change slInclMat (1 : Matrix (Fin N) (Fin N) R) p q = (1 : Matrix (Fin (N + 1)) _ R) p q
    rw [slInclMat_apply]
    simp only [Matrix.one_apply, Fin.ext_iff]
    by_cases hp : p.val < N
    · by_cases hq : q.val < N
      · simp [hp, hq]
      · have hne : p.val ≠ q.val := by omega
        simp [hp, hq, hne]
    · simp [hp]
  map_mul' A B := Subtype.ext <| by
    change slInclMat (A.1 * B.1) = slInclMat A.1 * slInclMat B.1
    rw [slInclMat, slInclMat, slInclMat, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp

/-- Entry evaluation of `slInclHom` (`\label{def:qp-behc-sl-tower}`). -/
@[scoped simp]
theorem slInclHom_coe (R : Type) [CommRing R] (N : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin N) R) :
    (slInclHom R N A : Matrix (Fin (N + 1)) (Fin (N + 1)) R) = slInclMat A.1 := rfl

/-- Directed tower of special linear groups `SL_0(R) → SL_1(R) → SL_2(R) → ⋯`
(`\label{def:qp-behc-sl-tower}`). -/
abbrev slTower (R : Type) [CommRing R] : GroupTower.{0} where
  G N := Matrix.SpecialLinearGroup (Fin N) R
  instGroup _ := inferInstance
  incl N := slInclHom R N

private theorem slInclHom_eq_slStabilize (R : Type) [CommRing R] (N : ℕ) :
    slInclHom R N = slStabilize N R := by
  refine MonoidHom.ext fun A ↦ Subtype.ext <| Matrix.ext fun p q ↦ ?_
  rw [slInclHom_coe, slInclMat_apply, coe_slStabilize_apply]
  by_cases hp : p.val < N
  · by_cases hq : q.val < N
    · simp [hp, hq]
    · have hne : p ≠ q := fun h ↦ hq (h ▸ hp)
      simp [hp, hq, hne]
  · by_cases hq : q.val < N
    · have hne : p ≠ q := fun h ↦ hp (h.symm ▸ hq)
      simp [hp, hq, hne]
    · simp [hp, hq, Matrix.one_apply]

private theorem slTower_inclIter_toGL {R : Type} [CommRing R] {m : ℕ} :
    ∀ {n : ℕ} (h : m ≤ n) (A : Matrix.SpecialLinearGroup (Fin m) R),
      ((slTower R).inclIter m n h A).toGL = TauCeti.stabilizeGL R h A.toGL
  | 0, h, A => (Nat.eq_zero_of_le_zero h) ▸ by simp [GroupTower.inclIter_refl]
  | n + 1, h, A => by
    by_cases hEq : m = n + 1
    · subst hEq
      simp [GroupTower.inclIter_refl]
    · have hmn : m ≤ n := by omega
      rw [GroupTower.inclIter_succ_right (slTower R) hmn, MonoidHom.comp_apply]
      change (slInclHom R n ((slTower R).inclIter m n hmn A)).toGL = _
      rw [slInclHom_eq_slStabilize, toGL_slStabilize]
      change TauCeti.stabilizeGL R (Nat.le_succ n) ((slTower R).inclIter m n hmn A).toGL = _
      rw [slTower_inclIter_toGL hmn A, TauCeti.stabilizeGL_stabilizeGL]

private theorem slTower_inclIter_eq_slStabilizeLe (R : Type) [CommRing R] {m n : ℕ} (h : m ≤ n) :
    (slTower R).inclIter m n h = slStabilizeLe h R :=
  MonoidHom.ext fun A ↦ Matrix.SpecialLinearGroup.toGL_injective <|
    (slTower_inclIter_toGL h A).trans (toGL_slStabilizeLe h A).symm

/-- The `SL_M(R)`-equivariant split unimodular frame semi-simplicial complex
(`\label{def:qp-behc-sl-tower}`). -/
@[expose] def slSplitFrameComplex (R : Type) [CommRing R] (M : ℕ) :
    EquivariantSemiSimplicialComplex ((slTower R).G M) where
  simplex m := SplitUnimodularFrame (m + 1) M R
  instAction _ :=
    { smul := fun s u ↦ splitFrameAct s.toGL u
      one_smul := fun u ↦ (by simp [splitFrameAct_one] :
        splitFrameAct (1 : Matrix.SpecialLinearGroup (Fin M) R).toGL u = u)
      mul_smul := fun s t u ↦ (by simp [splitFrameAct_mul] :
        splitFrameAct (s * t).toGL u = splitFrameAct s.toGL (splitFrameAct t.toGL u)) }
  face _ i u := splitFrameFace i u
  face_smul _ i s u := splitFrameFace_splitFrameAct s.toGL i u
  face_comp _ _ _ hab u := (splitFrameFace_comp_succ hab u).symm

/-! ### 2. Equivariant Stability Tower and Integral Homology Stability -/

private def slAcycDeg (M : ℕ) : ℕ :=
  if M = 0 then 0 else if M ≤ 2 then 1 else if M ≤ 4 then 2 else (M - 2) / 3 + 1

private theorem slAcycDeg_bounds {M p : ℕ} (hp : p < slAcycDeg M) :
    (p = 0 → 1 ≤ M) ∧ (p = 1 → 3 ≤ M) ∧ (∀ r, p = r + 2 → 2 * (r + 1) + 3 ≤ M) := by
  dsimp only [slAcycDeg] at hp
  split_ifs at hp
  · omega
  · exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ _ ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ _ ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ _ ↦ by omega⟩

private theorem lt_slAcycDeg {M k : ℕ} (h : 3 * k + 2 ≤ M) : k < slAcycDeg M := by
  by_cases h2 : M ≤ 2
  · simp [slAcycDeg, show M ≠ 0 by omega, h2, show k = 0 by omega]
  · by_cases h4 : M ≤ 4
    · simp [slAcycDeg, show M ≠ 0 by omega, h2, h4, show k = 0 by omega]
    · rw [slAcycDeg, ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h4]
      omega

private theorem ite_le_of_both {q a b n : ℕ} (h0 : q = 0 → a ≤ n) (h1 : q ≠ 0 → b ≤ n) :
    (if q = 0 then a else b) ≤ n := by
  by_cases h : q = 0
  · rw [ite_eq_left h]
    exact h0 h
  · rw [ite_eq_right h]
    exact h1 h

private theorem slSplitFrameComplex_augmented_exact (R : Type) [CommRing R] [IsDedekindDomain R]
    (M p : ℕ) (hp : p < slAcycDeg M)
    (x : ((slSplitFrameComplex R M).augmentedChainComplex ℤ).X p)
    (hx : p = 0 ∨ (((slSplitFrameComplex R M).augmentedChainComplex ℤ).d p (p - 1)).hom x = 0) :
    ∃ y : ((slSplitFrameComplex R M).augmentedChainComplex ℤ).X (p + 1),
      (((slSplitFrameComplex R M).augmentedChainComplex ℤ).d (p + 1) p).hom y = x := by
  have hSR := hasStableRange_two_of_isDedekindDomain R
  let cEq (α : Type) : MonoidAlgebra ℤ α ≃ₗ[ℤ] (α →₀ ℤ) := MonoidAlgebra.coeffLinearEquiv ℤ
  let c := slSplitFrameComplex R M
  let K : EquivariantSemiSimplicialComplex ((slTower R).G M) :=
    ⟨fun m ↦ SplitUnimodularFrame (m + 1) M R, c.instAction, c.face, c.face_smul, c.face_comp⟩
  let _ : MulAction ((slTower R).G M) (SplitUnimodularFrame 1 M R) := K.instAction 0
  have haug : ∀ b : SplitUnimodularFrame 1 M R →₀ ℤ,
      (augRepHom ℤ ((slTower R).G M) _).hom ((cEq _).symm b) = splitFrameAugment M R b := fun b ↦
    Finsupp.induction_linear b (by simp)
      (fun _ _ ha hc ↦ by rw [map_add, map_add, map_add, ha, hc]) fun σ v ↦ by
        change (augRepHom ℤ _ _).hom (MonoidAlgebra.single σ v) = _
        rw [augRepHom_hom_single, splitFrameAugment_single]
  have hbd : ∀ (m : ℕ) (b : SplitUnimodularFrame (m + 2) M R →₀ ℤ),
      cEq _ ((K.faceDiff ℤ m).hom ((cEq _).symm b)) = splitFrameBoundary (m + 1) M R b :=
    fun m b ↦ Finsupp.induction_linear b (by simp)
      (fun _ _ ha hc ↦ by rw [map_add, map_add, map_add, map_add, ha, hc]) fun σ v ↦ by
        change cEq _ ((K.faceDiff ℤ m).hom (MonoidAlgebra.single σ v)) = _
        rw [EquivariantSemiSimplicialComplex.faceDiff_hom_single, splitFrameBoundary_single,
          map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (map_zsmul _ _ _).trans rfl
  rcases p with _ | m
  · have hM1 : 1 ≤ M := (slAcycDeg_bounds hp).1 rfl
    let b : SplitUnimodularFrame 1 M R →₀ ℤ := Finsupp.single (tailStdSplitFrame 1 M R hM1) (x : ℤ)
    refine ⟨(cEq _).symm b, (congrArg (fun φ ↦ φ.hom ((cEq _).symm b))
      (augmentedChainComplex_d_one K ℤ)).trans ((haug b).trans (splitFrameAugment_single _ _))⟩
  · have hx' := hx.resolve_left (Nat.succ_ne_zero m)
    let xM : MonoidAlgebra ℤ (SplitUnimodularFrame (m + 1) M R) := x
    let z := cEq _ xM
    have hsymm : (cEq _).symm z = xM := (cEq _).symm_apply_apply xM
    have hlift : ∀ (k : ℕ) (x' : MonoidAlgebra ℤ (SplitUnimodularFrame (k + 1) M R))
        (b : SplitUnimodularFrame (k + 2) M R →₀ ℤ), splitFrameBoundary (k + 1) M R b = cEq _ x' →
        ∃ y : (K.augmentedChainComplex ℤ).X (k + 2),
          ((K.augmentedChainComplex ℤ).d (k + 2) (k + 1)).hom y = x' := fun k x' b hb ↦
      ⟨(cEq _).symm b, (congrArg (fun φ ↦ φ.hom ((cEq _).symm b))
        (augmentedChainComplex_d_succ_succ K ℤ k)).trans <| (cEq _).injective ((hbd k b).trans hb)⟩
    rcases m with _ | r
    · have hz_ker : z ∈ LinearMap.ker (splitFrameBoundary 0 M R) := by
        rw [LinearMap.mem_ker]
        apply (splitFrameZeroChainEquiv M R).injective
        rw [map_zero]
        change ((splitFrameZeroChainEquiv M R).toLinearMap.comp (splitFrameBoundary 0 M R)) z = 0
        rw [← splitFrameAugment_eq_zeroEquiv_comp_boundary, ← haug z, hsymm]
        exact (congrArg (fun φ ↦ φ.hom x) (augmentedChainComplex_d_one K ℤ)).symm.trans hx'
      rw [ker_splitFrameBoundary_eq_range R ((slAcycDeg_bounds hp).2.1 rfl)] at hz_ker
      exact hz_ker.elim fun b hb ↦ hlift 0 xM b hb
    · have hz_ker : z ∈ LinearMap.ker (splitFrameBoundary (r + 1) M R) := by
        rw [LinearMap.mem_ker, ← hbd r z, hsymm]
        exact (congrArg (cEq _) ((congrArg (fun φ ↦ φ.hom x)
          (augmentedChainComplex_d_succ_succ K ℤ r)).symm.trans hx')).trans (map_zero _)
      rw [ker_splitFrameBoundary_eq_range R ((slAcycDeg_bounds hp).2.2 r rfl)] at hz_ker
      exact hz_ker.elim fun b hb ↦ hlift (r + 1) xM b hb

private def slTailStabEquiv (R : Type) [CommRing R] (M m : ℕ) (hm : m + 1 ≤ M) :
    (slTower R).G (M - (m + 1)) ≃*
      @MulAction.stabilizer _ ((slSplitFrameComplex R M).simplex m) inferInstance
        ((slSplitFrameComplex R M).instAction m) (tailStdSplitFrame (m + 1) M R hm) :=
  (tailSLStabilizerMulEquiv (m + 1) M R hm).symm.trans
    ⟨⟨fun s ↦ ⟨s.1, s.2⟩, fun s ↦ ⟨s.1, s.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private theorem splitFrameAct_trans_of_std {R : Type} [CommRing R] {M m : ℕ}
    {s₁ s₂ : Matrix.SpecialLinearGroup (Fin M) R} {u v std : SplitUnimodularFrame (m + 1) M R}
    (h₁ : splitFrameAct s₁.toGL u = std) (h₂ : splitFrameAct s₂.toGL v = std) :
    splitFrameAct (s₂⁻¹ * s₁).toGL u = v := by
  rw [map_mul, splitFrameAct_mul, h₁, ← h₂, ← splitFrameAct_mul, ← map_mul, inv_mul_cancel,
    map_one, splitFrameAct_one]

/-- **Dedekind `SL_N` Equivariant Stability Tower (`a = 3, b = 3`)**
(`\label{thm:qp-behc-sl-stab}`). -/
def slStabilityTower (R : Type) [CommRing R] [IsDedekindDomain R] :
    EquivariantStabilityTower (slTower R) ℤ 3 3 where
  slope_ge_two := by omega
  complex := slSplitFrameComplex R
  acycDeg := slAcycDeg
  stabDeg M := M - 2
  stabDeg_le M := Nat.sub_le M 2
  acyc_surj _ _ _ := lt_slAcycDeg (by omega)
  acyc_iso _ _ _ := lt_slAcycDeg (by omega)
  stab_surj _ _ _ := ite_le_of_both (fun _ ↦ by omega) (fun _ ↦ by omega)
  stab_iso _ _ _ := ite_le_of_both (fun _ ↦ by omega) (fun _ ↦ by omega)
  augmented_exact := slSplitFrameComplex_augmented_exact R
  transitive M m hm := ⟨fun u v ↦ by
    have hSR := hasStableRange_two_of_isDedekindDomain R
    obtain ⟨s₁, hs₁⟩ := exists_sl_splitFrameAct_eq_tailStdSplitFrame (R := R) (k := m + 1) (N := M)
      (Or.inr (by omega)) u
    obtain ⟨s₂, hs₂⟩ := exists_sl_splitFrameAct_eq_tailStdSplitFrame (R := R) (k := m + 1) (N := M)
      (Or.inr (by omega)) v
    exact ⟨s₂⁻¹ * s₁, splitFrameAct_trans_of_std hs₁ hs₂⟩⟩
  baseSimplex M m hm := tailStdSplitFrame (m + 1) M R (by omega)
  stabIso M m hm := slTailStabEquiv R M m (by omega)
  aug_compat M h0 := ⟨1, fun x ↦ by
    simp only [slTailStabEquiv, MulEquiv.trans_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      coe_tailSLStabilizerMulEquiv_symm, one_mul, inv_one, mul_one]
    exact (congrArg (fun f : _ →* _ ↦ f x)
      (slTower_inclIter_eq_slStabilizeLe R (Nat.sub_le M 1))).symm⟩
  face_compat M m hm i :=
    ⟨faceSLMatrix (k := m + 1) (N := M) R (by omega) i, 1,
     (splitFrameAct_faceSLMatrix (k := m + 1) (N := M) R (by omega) i).symm, fun x ↦ by
       simp only [slTailStabEquiv, MulEquiv.trans_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
         coe_tailSLStabilizerMulEquiv_symm, inv_one, one_mul, mul_one,
         slTower_inclIter_eq_slStabilizeLe]
       have hcomm := faceSLMatrix_comm_slStabilizeLe (k := m + 1) (N := M) R (by omega) i x
       have hcomp : slStabilizeLe (Nat.sub_le M (m + 1)) R
           (slStabilizeLe (show M - (m + 2) ≤ M - (m + 1) by omega) R x) =
           slStabilizeLe (Nat.sub_le M (m + 2)) R x := by
         apply Matrix.SpecialLinearGroup.toGL_injective
         rw [toGL_slStabilizeLe, toGL_slStabilizeLe, toGL_slStabilizeLe]
         exact TauCeti.stabilizeGL_stabilizeGL (show M - (m + 2) ≤ M - (m + 1) by omega)
           (Nat.sub_le M (m + 1)) x.toGL
       rw [hcomp, mul_assoc, ← hcomm, ← mul_assoc, inv_mul_cancel, one_mul]⟩

/-- **Dedekind `SL_N` Integral Homology Stability (Single Step)**
(`\label{thm:qp-behc-sl-stab}`): for `3 * q + 4 ≤ N`, `H_q(SL_N(R); ℤ) ⟶ H_q(SL_{N+1}(R); ℤ)`
is bijective. -/
theorem bijective_slHomologyStabilize_of_ge (R : Type) [CommRing R] [IsDedekindDomain R]
    {q N : ℕ} (hN : 3 * q + 4 ≤ N) :
    Function.Bijective ((slTower R).homologyMap ℤ N q).hom :=
  ((slStabilityTower R).homologyStability_surj_and_iso q).2 N hN

/-- **Dedekind `SL_N` Integral Homology Stability (Iterated Step)**
(`\label{thm:qp-behc-sl-stab}`): for `3 * q + 4 ≤ N ≤ M`,
`H_q(SL_N(R); ℤ) ⟶ H_q(SL_M(R); ℤ)` is bijective. -/
theorem bijective_slHomologyStabilizeIter_of_ge (R : Type) [CommRing R] [IsDedekindDomain R]
    {q N M : ℕ} (hN : 3 * q + 4 ≤ N) (hNM : N ≤ M) :
    Function.Bijective
      (groupHomology.map ((slTower R).inclIter N M hNM)
        (trivialResHom ℤ ((slTower R).inclIter N M hNM)) q).hom := by
  have hSR := hasStableRange_two_of_isDedekindDomain R
  have hiso : IsIso (slHomologyStabilizeLe ℤ hNM R ℤ q) :=
    isIso_slHomologyStabilizeLe_of_hasStableRange_two R (by omega : 2 * q + 2 ≤ N) hNM
  have heq : groupHomology.map ((slTower R).inclIter N M hNM)
        (trivialResHom ℤ ((slTower R).inclIter N M hNM)) q =
      slHomologyStabilizeLe ℤ hNM R ℤ q :=
    groupHomology.map_congr (slTower_inclIter_eq_slStabilizeLe R hNM)
      (LinearMap.ext fun _ ↦ rfl) q
  rw [heq]
  exact (ConcreteCategory.isIso_iff_bijective _).1 hiso

/-! ### 3. Directed-Union Stabilization `H_q(SL_N(𝓞 F₀); ℤ) ≃ H_q(E_∞(𝓞 F₀); ℤ)` -/

/-- Canonical isomorphism `SL_N(𝓞 F₀) →* E_N(𝓞 F₀)` (`4 ≤ N`) sending `A ↦ A.toGL`
(`\label{def:qp-behc-sl-tower}`). -/
@[expose] def slToElemGLHom (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) (hN : 4 ≤ N) :
    Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) →* TauCeti.elementarySubgroup (Fin N) (𝓞 F₀) where
  toFun A := ⟨A.toGL, (mem_elemSubgroup_iff_toGL A).1 (elemSubgroup_eq_top F₀ hN ▸ trivial)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' A B := Subtype.ext (map_mul _ A B)

/-- Underlying `GL_N(𝓞 F₀)` value of `slToElemGLHom` (`\label{def:qp-behc-sl-tower}`). -/
@[scoped simp]
theorem slToElemGLHom_coe (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) (hN : 4 ≤ N)
    (A : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) :
    (slToElemGLHom F₀ N hN A : GL (Fin N) (𝓞 F₀)) = A.toGL := rfl

/-- Canonical stabilization homomorphism `SL_N(𝓞 F₀) →* E_∞(𝓞 F₀)` for `4 ≤ N`
(`\label{def:qp-behc-sl-tower}`). -/
@[expose] def slToStableElemHom (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) (hN : 4 ≤ N) :
    Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) →*
      TauCeti.StableGeneralLinearGroup.elementarySubgroup (𝓞 F₀) :=
  (elementaryToStable N (𝓞 F₀)).comp (slToElemGLHom F₀ N hN)

private theorem slToStableElemHom_val (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ)
    (hN : 4 ≤ N) (A : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) :
    ((slToStableElemHom F₀ N hN A :
        TauCeti.StableGeneralLinearGroup.elementarySubgroup (𝓞 F₀)) :
      TauCeti.StableGeneralLinearGroup (𝓞 F₀)) =
      TauCeti.StableGeneralLinearGroup.of (𝓞 F₀) N A.toGL :=
  elementaryToStable_val N (𝓞 F₀) (slToElemGLHom F₀ N hN A)

private theorem slToElemGLHom_bijective (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ)
    (hN : 4 ≤ N) : Function.Bijective (slToElemGLHom F₀ N hN) := by
  refine ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h), fun u ↦ ?_⟩
  have hdet : (u.1 : Matrix (Fin N) (Fin N) (𝓞 F₀)).det = 1 := by
    have h1 : GeneralLinearGroup.det u.1 = 1 :=
      TauCeti.elementarySubgroup_le_iff
        (H := (GeneralLinearGroup.det (n := Fin N) (R := 𝓞 F₀)).ker).2
        (fun _ _ hij c ↦ TauCeti.det_transvectionUnit hij c) u.2
    rw [← GeneralLinearGroup.val_det_apply, h1, Units.val_one]
  exact ⟨⟨u.1.1, hdet⟩, Subtype.ext (Units.ext rfl)⟩

private theorem slToStableElemHom_injective (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ)
    (hN : 4 ≤ N) : Function.Injective (slToStableElemHom F₀ N hN) :=
  (elementaryToStable_injective N (𝓞 F₀)).comp (slToElemGLHom_bijective F₀ N hN).1

private theorem slToStableElemHom_comp_inclIter (F₀ : Type) [Field F₀] [NumberField F₀]
    {N M : ℕ} (hN : 4 ≤ N) (hNM : N ≤ M) :
    (slToStableElemHom F₀ M (by omega)).comp ((slTower (𝓞 F₀)).inclIter N M hNM) =
      slToStableElemHom F₀ N hN := by
  refine MonoidHom.ext fun A ↦ Subtype.ext ?_
  rw [MonoidHom.comp_apply, slToStableElemHom_val, slToStableElemHom_val,
    slTower_inclIter_toGL hNM A, TauCeti.StableGeneralLinearGroup.of_stabilizeGL]

private theorem groupHomology_map_comp_mapIso_comm {G₁ G₂ E : Type} [Group G₁] [Group G₂] [Group E]
    {S₁ S₂ : Subgroup E} (hS : S₁ ≤ S₂) (f : G₁ →* G₂) (e₁ : G₁ ≃* S₁) (e₂ : G₂ ≃* S₂)
    (hcomm : e₂.toMonoidHom.comp f = (Subgroup.inclusion hS).comp e₁.toMonoidHom) (q : ℕ) :
    groupHomology.map f (trivialResHom ℤ f) q ≫
        (groupHomology.mapIso (A := Rep.trivial ℤ G₂ ℤ)
          (B := Rep.res S₂.subtype (Rep.trivial ℤ E ℤ))
          e₂ (LinearEquiv.refl ℤ ℤ) (fun _ ↦ LinearMap.ext fun _ ↦ rfl) q).hom =
      (groupHomology.mapIso (A := Rep.trivial ℤ G₁ ℤ)
          (B := Rep.res S₁.subtype (Rep.trivial ℤ E ℤ))
          e₁ (LinearEquiv.refl ℤ ℤ) (fun _ ↦ LinearMap.ext fun _ ↦ rfl) q).hom ≫
        groupHomology.map (Subgroup.inclusion hS)
          (Rep.resInclusionHom (Rep.trivial ℤ E ℤ) hS) q := by
  rw [groupHomology.mapIso_hom, groupHomology.mapIso_hom, ← groupHomology.map_comp,
    ← groupHomology.map_comp]
  refine groupHomology.map_congr hcomm (LinearMap.ext fun a ↦ ?_) q
  change (trivialResHom ℤ f).hom a = (Rep.resInclusionHom (Rep.trivial ℤ E ℤ) hS).hom a
  rw [Rep.resInclusionHom_hom_apply]
  rfl

/-- **Stable `SL_N → E_∞` Group Homology Isomorphism (`4 ≤ N`, `3 * q + 4 ≤ N`)**
(`\label{thm:qp-behc-sl-stab}`): for every number field `F₀`, `4 ≤ N`, and `3 * q + 4 ≤ N`,
`slToStableElemHom F₀ N hN` induces a bijection on `H_q(-; ℤ)`. -/
theorem bijective_slToStableElem_groupHomology (F₀ : Type) [Field F₀] [NumberField F₀]
    {N q : ℕ} (hN : 4 ≤ N) (hstab : 3 * q + 4 ≤ N) :
    Function.Bijective
      (groupHomology.map (slToStableElemHom F₀ N hN)
        (B := Rep.trivial ℤ (TauCeti.StableGeneralLinearGroup.elementarySubgroup (𝓞 F₀)) ℤ)
        (𝟙 (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ)) q).hom := by
  let E := TauCeti.StableGeneralLinearGroup.elementarySubgroup (𝓞 F₀)
  let A_E : Rep ℤ E := Rep.trivial ℤ E ℤ
  have htriv_eq : groupHomology.map (slToStableElemHom F₀ N hN) (B := A_E)
        (𝟙 (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ)) q =
      groupHomology.map (slToStableElemHom F₀ N hN)
        (trivialResHom ℤ (slToStableElemHom F₀ N hN)) q :=
    groupHomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) q
  rw [htriv_eq]
  let S : ℕ → Subgroup E := fun n ↦ (elementaryToStable n (𝓞 F₀)).range
  have hS_mono : Monotone S := fun m n hmn x ⟨a, ha⟩ ↦
    ⟨elementaryStabilize (𝓞 F₀) hmn a, by
      rw [← MonoidHom.comp_apply, elementaryToStable_comp_stabilize, ha]⟩
  have hS_dir : Directed (· ≤ ·) S := hS_mono.directed_le
  have hS_top : ⨆ n, S n = ⊤ := eq_top_iff.2 fun x _ ↦ by
    obtain ⟨n, u, hu, hxu⟩ := TauCeti.StableGeneralLinearGroup.mem_elementarySubgroup_iff.1 x.2
    exact Subgroup.mem_iSup_of_mem n
      ⟨⟨u, hu⟩, Subtype.ext ((elementaryToStable_val n _ _).trans hxu)⟩
  let isoSL : ∀ (M : ℕ) (_ : 4 ≤ M),
      Matrix.SpecialLinearGroup (Fin M) (𝓞 F₀) ≃* S M := fun M hM ↦
    MulEquiv.ofBijective
      ({ toFun := fun A ↦ ⟨slToStableElemHom F₀ M hM A, ⟨slToElemGLHom F₀ M hM A, rfl⟩⟩
         map_one' := Subtype.ext (map_one _)
         map_mul' := fun A B ↦ Subtype.ext (map_mul _ A B) } :
        Matrix.SpecialLinearGroup (Fin M) (𝓞 F₀) →* S M)
      ⟨fun _ _ h ↦ slToStableElemHom_injective F₀ M hM (congrArg Subtype.val h),
        fun ⟨y, ⟨b, hb⟩⟩ ↦ by
          obtain ⟨A, hA⟩ := (slToElemGLHom_bijective F₀ M hM).2 b
          exact ⟨A, Subtype.ext (by
            change elementaryToStable M (𝓞 F₀) (slToElemGLHom F₀ M hM A) = y
            rw [hA, hb])⟩⟩
  have hsub_eq : ∀ (M : ℕ) (hM : 4 ≤ M),
      (S M).subtype.comp (isoSL M hM).toMonoidHom = slToStableElemHom F₀ M hM := fun M hM ↦
    MonoidHom.ext fun _ ↦ rfl
  let eIso : ∀ (M : ℕ) (_ : 4 ≤ M),
      groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin M) (𝓞 F₀)) ℤ) q ≅
        groupHomology (Rep.res (S M).subtype A_E) q := fun M hM ↦
    groupHomology.mapIso (A := Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin M) (𝓞 F₀)) ℤ)
      (B := Rep.res (S M).subtype A_E)
      (isoSL M hM) (LinearEquiv.refl ℤ ℤ) (fun _ ↦ LinearMap.ext fun _ ↦ rfl) q
  have hmap_fac : ∀ (M : ℕ) (hM : 4 ≤ M),
      groupHomology.map (slToStableElemHom F₀ M hM)
          (trivialResHom ℤ (slToStableElemHom F₀ M hM)) q =
        (eIso M hM).hom ≫
          groupHomology.map (S M).subtype (𝟙 (Rep.res (S M).subtype A_E)) q := fun M hM ↦ by
    dsimp only [eIso]
    rw [groupHomology.mapIso_hom, ← groupHomology.map_comp]
    exact groupHomology.map_congr (hsub_eq M hM).symm (LinearMap.ext fun _ ↦ rfl) q
  let iterH (M : ℕ) (hNM : N ≤ M) :=
    groupHomology.map ((slTower (𝓞 F₀)).inclIter N M hNM)
      (trivialResHom ℤ ((slTower (𝓞 F₀)).inclIter N M hNM)) q
  have hiter_fac : ∀ (M : ℕ) (hNM : N ≤ M),
      groupHomology.map (slToStableElemHom F₀ N hN)
          (trivialResHom ℤ (slToStableElemHom F₀ N hN)) q =
        iterH M hNM ≫
          groupHomology.map (slToStableElemHom F₀ M (by omega))
            (trivialResHom ℤ (slToStableElemHom F₀ M (by omega))) q := fun M hNM ↦ by
    dsimp only [iterH]
    rw [← groupHomology.map_comp]
    exact groupHomology.map_congr (slToStableElemHom_comp_inclIter F₀ hN hNM).symm
      (LinearMap.ext fun _ ↦ rfl) q
  refine ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    let y : groupHomology (Rep.res (S N).subtype A_E) q := (eIso N hN).hom.hom x
    have hy0 : groupHomology.map (S N).subtype (𝟙 (Rep.res (S N).subtype A_E)) q y = 0 :=
      (congrArg (fun φ ↦ φ.hom x) (hmap_fac N hN)).symm.trans hx
    obtain ⟨M, hSNM, hM0⟩ := groupHomology.exists_map_inclusion_eq_zero hS_dir hS_top y hy0
    let M' := max N M
    have hNM' : N ≤ M' := le_max_left N M
    have hMM' : M ≤ M' := le_max_right N M
    have hSMM' : S M ≤ S M' := hS_mono hMM'
    have hM'0 : groupHomology.map (Subgroup.inclusion (hSNM.trans hSMM'))
        (Rep.resInclusionHom A_E (hSNM.trans hSMM')) q y = 0 := by
      have hcomp : groupHomology.map (Subgroup.inclusion (hSNM.trans hSMM'))
            (Rep.resInclusionHom A_E (hSNM.trans hSMM')) q =
          groupHomology.map (Subgroup.inclusion hSNM) (Rep.resInclusionHom A_E hSNM) q ≫
          groupHomology.map (Subgroup.inclusion hSMM') (Rep.resInclusionHom A_E hSMM') q := by
        rw [← groupHomology.map_comp]
        refine groupHomology.map_congr (MonoidHom.ext fun _ ↦ rfl) (LinearMap.ext fun a ↦ ?_) q
        change (Rep.resInclusionHom A_E (hSNM.trans hSMM')).hom a =
          (Rep.resInclusionHom A_E hSMM').hom ((Rep.resInclusionHom A_E hSNM).hom a)
        simp [Rep.resInclusionHom_hom_apply]
      rw [hcomp]
      change (groupHomology.map (Subgroup.inclusion hSMM') (Rep.resInclusionHom A_E hSMM') q).hom
        ((groupHomology.map (Subgroup.inclusion hSNM) (Rep.resInclusionHom A_E hSNM) q).hom y) = 0
      rw [hM0, map_zero]
    have hcomm : (isoSL M' (by omega)).toMonoidHom.comp ((slTower (𝓞 F₀)).inclIter N M' hNM') =
        (Subgroup.inclusion (hSNM.trans hSMM')).comp (isoSL N hN).toMonoidHom := by
      refine MonoidHom.ext fun A ↦ Subtype.ext ?_
      change slToStableElemHom F₀ M' (by omega) ((slTower (𝓞 F₀)).inclIter N M' hNM' A) =
        slToStableElemHom F₀ N hN A
      exact congrArg (fun φ : _ →* _ ↦ φ A) (slToStableElemHom_comp_inclIter F₀ hN hNM')
    have hdiag : iterH M' hNM' ≫ (eIso M' (by omega)).hom =
        (eIso N hN).hom ≫ groupHomology.map (Subgroup.inclusion (hSNM.trans hSMM'))
          (Rep.resInclusionHom A_E (hSNM.trans hSMM')) q :=
      groupHomology_map_comp_mapIso_comm (hSNM.trans hSMM')
        ((slTower (𝓞 F₀)).inclIter N M' hNM') (isoSL N hN) (isoSL M' (by omega)) hcomm q
    have hiter0 : (iterH M' hNM').hom x = 0 := by
      have h2 : (eIso M' (by omega)).hom.hom ((iterH M' hNM').hom x) = 0 :=
        (congrArg (fun φ ↦ φ.hom x) hdiag).trans hM'0
      have hinj := ((ConcreteCategory.isIso_iff_bijective (eIso M' (by omega)).hom).1
        inferInstance).1
      exact hinj (h2.trans (map_zero _).symm)
    exact (bijective_slHomologyStabilizeIter_of_ge (𝓞 F₀) hstab hNM').1
      (hiter0.trans (map_zero _).symm)
  · intro c
    obtain ⟨M, y, rfl⟩ := groupHomology.exists_map_subtype_eq hS_dir hS_top c
    let M' := max N M
    have hNM' : N ≤ M' := le_max_left N M
    have hMM' : M ≤ M' := le_max_right N M
    have hSMM' : S M ≤ S M' := hS_mono hMM'
    let y' : groupHomology (Rep.res (S M').subtype A_E) q :=
      groupHomology.map (Subgroup.inclusion hSMM') (Rep.resInclusionHom A_E hSMM') q y
    have hy'_eq : groupHomology.map (S M').subtype (𝟙 (Rep.res (S M').subtype A_E)) q y' =
        groupHomology.map (S M).subtype (𝟙 (Rep.res (S M).subtype A_E)) q y :=
      congrArg (fun φ ↦ φ.hom y) (Rep.map_inclusion_comp_map_subtype A_E hSMM' q)
    obtain ⟨z, hz⟩ := ((ConcreteCategory.isIso_iff_bijective (eIso M' (by omega)).hom).1
      inferInstance).2 y'
    obtain ⟨x, hx⟩ := (bijective_slHomologyStabilizeIter_of_ge (𝓞 F₀) hstab hNM').2 z
    refine ⟨x, ?_⟩
    rw [congrArg (fun φ ↦ φ.hom x) (hiter_fac M' hNM')]
    change (groupHomology.map (slToStableElemHom F₀ M' (by omega))
        (trivialResHom ℤ (slToStableElemHom F₀ M' (by omega))) q).hom ((iterH M' hNM').hom x) = _
    rw [hx, congrArg (fun φ ↦ φ.hom z) (hmap_fac M' (by omega))]
    change (groupHomology.map (S M').subtype (𝟙 (Rep.res (S M').subtype A_E)) q).hom
      ((eIso M' (by omega)).hom.hom z) = _
    rw [hz, hy'_eq]

end PaperLib.Algebra.KTheory.QuillenPlus.SlHomologyStability

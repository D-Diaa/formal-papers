/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecialLinearTwo.Automorphisms
public import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Borel

import PaperLib.GroupTheory.SpecialLinearTwo.Burnside
import PaperLib.GroupTheory.SpecialLinearTwo.ParabolicSubfield
import Mathlib.GroupTheory.Sylow
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Dickson–Larsen–Pink Dichotomy for Proper Subgroups of `SL(2, k)`

This module establishes the bounded-index Dickson / Larsen–Pink dichotomy for proper subgroups of
`SL(2, k)` over a finite field `k` of odd characteristic: every proper subgroup `H < SL(2, k)`
contains a subgroup `H' ≤ H` of index `[H : H'] ≤ 60` such that either:

1. `H'` is conjugate in `SL(2, AlgebraicClosure k)` to a subgroup of the upper-triangular Borel
   subgroup `TauCeti.SL2Borel (AlgebraicClosure k)`; or
2. `H'` is conjugate in `GL(2, k)` (and hence also in `SL(2, AlgebraicClosure k)`) to a subgroup
   of `SL(2, k₀)` for a proper subfield `k₀ < k`.

Passing to `AlgebraicClosure k` (or a quadratic extension) in the Borel alternative is
mathematically necessary: over `ZMod p` for primes `p ≡ 3 (mod 4)`,
`PaperLib.GroupTheory.SpecialLinearTwo.Subgroups` proves that the non-split Cartan torus
`nonSplitCartanZMod p` has no bounded-index subgroup conjugate over `ZMod p` into
`TauCeti.SL2Borel (ZMod p)`, while `ZMod p` admits no proper subfields.

## Main declarations

* `Matrix.SpecialLinearGroup.exists_subgroup_index_le_sixty_borel_or_subfield`: sharp Dickson
  index-`≤ 60` dichotomy for proper subgroups `H < SL(2, k)` over finite fields `k` of odd
  characteristic (`SL(2, AlgebraicClosure k)` conjugation for the Borel alternative and `GL(2, k)`
  conjugation for the proper-subfield alternative).
* `Matrix.SpecialLinearGroup.exists_subgroup_index_le_sixty_conj_sl2_algClosure`: uniform version
  with conjugation inside `SL(2, AlgebraicClosure k)` in both alternatives.
-/

public section

open scoped MatrixGroups
open OnePoint

namespace Matrix.SpecialLinearGroup

section DicksonDichotomy

private lemma dickson_onePoint_map_fix_iff {k L : Type*} [Field k] [Field L]
    [DecidableEq k] [DecidableEq L] (f : k →+* L) (g : PSL(2, k)) (x : OnePoint k) :
    TauCeti.SpecialLinear.projectiveMap 2 f g • OnePoint.map f x = OnePoint.map f x ↔
      g • x = x := by
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
  rw [TauCeti.SpecialLinear.projectiveMap_mk]
  induction x using OnePoint.rec with
  | infty =>
    change (map f M : PSL(2, L)) • (∞ : OnePoint L) = ∞ ↔
      (M : PSL(2, k)) • (∞ : OnePoint k) = ∞
    rw [Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff,
      Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff]
    simp [map_apply_coe]
  | coe a =>
    change (map f M : PSL(2, L)) • (f a : OnePoint L) = (f a : OnePoint L) ↔
      (M : PSL(2, k)) • (a : OnePoint k) = (a : OnePoint k)
    rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite, OnePoint.pslMk_smul,
      OnePoint.smul_some_eq_ite]
    simp only [coe_GL_coe_matrix, map_apply_coe, Matrix.map_apply]
    by_cases hden : (M : Matrix (Fin 2) (Fin 2) k) 1 0 * a +
        (M : Matrix (Fin 2) (Fin 2) k) 1 1 = 0
    · have hdenL : f ((M : Matrix (Fin 2) (Fin 2) k) 1 0) * f a +
          f ((M : Matrix (Fin 2) (Fin 2) k) 1 1) = 0 := by
        rw [← map_mul, ← map_add, hden, map_zero]
      simp [hden, hdenL]
    · have hdenL : f ((M : Matrix (Fin 2) (Fin 2) k) 1 0) * f a +
          f ((M : Matrix (Fin 2) (Fin 2) k) 1 1) ≠ 0 := by
        rw [← map_mul, ← map_add]; exact (map_ne_zero f).mpr hden
      simp only [hdenL, hden, ↓reduceIte, OnePoint.coe_eq_coe]
      rw [← map_mul, ← map_add, ← map_mul, ← map_add, ← map_div₀]
      exact f.injective.eq_iff

private lemma dickson_done_le60 {k : Type*} [Field k]
    {H : Subgroup SL(2, k)}
    (hle60 : Nat.card (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))) ≤ 60) :
    ∃ H' : Subgroup SL(2, k), H' ≤ H ∧ H'.relIndex H ≤ 60 ∧
      ((∃ P : SL(2, AlgebraicClosure k),
          ∀ h ∈ H', P * map (algebraMap k (AlgebraicClosure k)) h * P⁻¹ ∈
            TauCeti.SL2Borel (AlgebraicClosure k)) ∨
        (∃ (k₀ : Subfield k) (P : GL (Fin 2) k), k₀ ≠ ⊤ ∧
          ∀ h ∈ H', ∀ i j : Fin 2,
            (conjGL P h : Matrix (Fin 2) (Fin 2) k) i j ∈ k₀)) := by
  let π := QuotientGroup.mk' (Subgroup.center SL(2, k))
  let H' : Subgroup SL(2, k) := H ⊓ Subgroup.center SL(2, k)
  refine ⟨H', inf_le_left, ?_, Or.inl ⟨1, fun h hh ↦ ?_⟩⟩
  · have hker : π.ker = Subgroup.center SL(2, k) := QuotientGroup.ker_mk' _
    have hrel : H'.relIndex H = (Subgroup.center SL(2, k)).relIndex H := by
      rw [Subgroup.relIndex, Subgroup.relIndex]
      congr 1; ext ⟨x, _⟩; simp [H']
    rw [hrel, ← hker, Subgroup.relIndex_ker]; exact hle60
  · rw [one_mul, inv_one, mul_one, TauCeti.SL2Borel.mem_iff]
    rcases mem_center_iff_eq_one_or_eq_neg_one.mp hh.2 with rfl | rfl <;> simp

private noncomputable abbrev dicksonAlgAction (k : Type*) [Field k]
    [DecidableEq (AlgebraicClosure k)] (H : Subgroup SL(2, k)) :
    MulAction (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))
      (OnePoint (AlgebraicClosure k)) :=
  MulAction.compHom (OnePoint (AlgebraicClosure k))
    ((TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k (AlgebraicClosure k))).comp
      (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))).subtype)

private lemma dickson_done_stab {k : Type*} [Field k]
    [DecidableEq (AlgebraicClosure k)] {H : Subgroup SL(2, k)}
    (x : OnePoint (AlgebraicClosure k))
    (hidx : (@MulAction.stabilizer _ _ _ (dicksonAlgAction k H) x).index ≤ 60) :
    ∃ H' : Subgroup SL(2, k), H' ≤ H ∧ H'.relIndex H ≤ 60 ∧
      ((∃ P : SL(2, AlgebraicClosure k),
          ∀ h ∈ H', P * map (algebraMap k (AlgebraicClosure k)) h * P⁻¹ ∈
            TauCeti.SL2Borel (AlgebraicClosure k)) ∨
        (∃ (k₀ : Subfield k) (P : GL (Fin 2) k), k₀ ≠ ⊤ ∧
          ∀ h ∈ H', ∀ i j : Fin 2,
            (conjGL P h : Matrix (Fin 2) (Fin 2) k) i j ∈ k₀)) := by
  let L := AlgebraicClosure k
  let π := QuotientGroup.mk' (Subgroup.center SL(2, k))
  let Hbar := H.map π
  let ιPSL := TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k L)
  let _ : MulAction Hbar (OnePoint L) := dicksonAlgAction k H
  have hpb := relIndex_pullback_from_psl H (MulAction.stabilizer Hbar x)
  refine ⟨_, hpb.1, hpb.2 ▸ hidx, Or.inl (exists_conj_borel_of_fix_onePoint (x := x) ?_)⟩
  intro h hh
  obtain ⟨⟨y, hyS, hy_eq⟩, _⟩ := hh
  have hfix : ιPSL ((H.map π).subtype y) • x = x := hyS
  rwa [hy_eq] at hfix

private lemma dickson_sylow_d_dvd {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    [DecidableEq k] {H : Subgroup SL(2, k)}
    (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    {m : ℕ} (hm_pos : 0 < m)
    (P₀ : Sylow p (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))))
    (fp : Sylow p (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))) → OnePoint k)
    (hfp : ∀ P : Sylow p (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))),
      ∀ g ∈ (P : Subgroup ↥(H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))),
        (g : PSL(2, k)) ≠ 1 →
        Matrix.ProjectiveSpecialLinearGroup.IsParabolic (g : PSL(2, k)) ∧
          Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint (g : PSL(2, k)) = fp P)
    (hSyl_card : ∀ P : Sylow p (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))),
      Nat.card P = p ^ m)
    (hfp_inj : Function.Injective fp)
    (hfp_smul : ∀ (g : H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))
      (P : Sylow p (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))),
      fp (g • P) = g.1 • fp P)
    (hstab_eq_norm : MulAction.stabilizer (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))
      (fp P₀) = Subgroup.normalizer
        ((P₀ : Subgroup ↥(H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))) :
          Set ↥(H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))))
    (hnp1 : Nat.card (Sylow p (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))) ≠ 1) :
    p ^ m + 1 ≤ Nat.card (Sylow p (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))) ∧
      ∃ d : ℕ,
        Nat.card (Subgroup.normalizer
          ((P₀ : Subgroup ↥(H.map (QuotientGroup.mk' (Subgroup.center SL(2, k))))) :
            Set ↥(H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))))) =
          p ^ m * d ∧
        0 < d ∧ d ∣ p ^ m - 1 := by
  classical
  let π := QuotientGroup.mk' (Subgroup.center SL(2, k))
  let Hbar := H.map π
  have _ : Fintype k := Fintype.ofFinite k
  have _ : Fintype Hbar := Fintype.ofFinite Hbar
  set Q := p ^ m
  set n_p := Nat.card (Sylow p Hbar)
  have hQ_pos : 0 < Q := pow_pos hp.1.pos m
  have hp_ne2 : p ≠ 2 := fun h ↦
    NeZero.ne (2 : k) (by simpa [h] using CharP.cast_eq_zero k p)
  have hp3 : 3 ≤ p := by have := hp.1.two_le; omega
  have hQ3 : 3 ≤ Q := le_trans hp3 (Nat.le_self_pow hm_pos.ne' p)
  have hP₀_conj : ∀ g : P₀, (g : Hbar) • P₀ = P₀ := fun g ↦ by
    apply Sylow.ext; ext x
    change x ∈ (((g : Hbar) • P₀ : Sylow p Hbar) : Set Hbar) ↔ x ∈ (P₀ : Set Hbar)
    rw [Sylow.coe_smul]
    simp only [Set.mem_smul_set, SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hxy' : (g : Hbar) * y * (g : Hbar)⁻¹ = x := hxy
      exact hxy' ▸ P₀.mul_mem (P₀.mul_mem g.2 hy) (P₀.inv_mem g.2)
    · intro hx
      refine ⟨(g : Hbar)⁻¹ * x * (g : Hbar),
        P₀.mul_mem (P₀.mul_mem (P₀.inv_mem g.2) hx) g.2, ?_⟩
      change MulAut.conj (g : Hbar) ((g : Hbar)⁻¹ * x * (g : Hbar)) = x
      rw [MulAut.conj_apply]; group
  have hnp_pos : 0 < n_p := by
    dsimp only [n_p]; rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hnp_ge_Q1 : Q + 1 ≤ n_p := by
    have hmod : n_p ≡ 1 [MOD Q] := by
      have hcard_sum : Fintype.card (Sylow p Hbar) =
          ∑ ω : Quotient (MulAction.orbitRel P₀ (Sylow p Hbar)),
            Fintype.card (MulAction.orbit P₀ ω.out) := by
        rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbits P₀ (Sylow p Hbar)),
          Fintype.card_sigma]
      have horb_size : ∀ P : Sylow p Hbar,
          P ≠ P₀ → Fintype.card (MulAction.orbit P₀ P) = Q := by
        intro P hne
        have hstab_bot : MulAction.stabilizer P₀ P = ⊥ := by
          refine eq_bot_iff.mpr fun g hg ↦ ?_
          rw [Subgroup.mem_bot]
          by_contra hg1
          have hgpsl : (g.1 : PSL(2, k)) ≠ 1 := fun h ↦ hg1 (Subtype.ext (Subtype.ext h))
          have hfixP : g.1.1 • fp P = fp P := by
            have h1 := hfp_smul g.1 P
            change (g.1 : Hbar) • P = P at hg
            rw [hg] at h1; exact h1.symm
          have hpar := hfp P₀ g.1 g.2 hgpsl
          have hfp_eq : fp P = fp P₀ := by
            rw [← hpar.2]; exact hpar.1.smul_eq_self_iff.mp hfixP
          exact hne (hfp_inj hfp_eq)
        have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group P₀ P
        rw [← Nat.card_eq_fintype_card (α := MulAction.stabilizer P₀ P), hstab_bot,
          Subgroup.card_bot, mul_one, ← Nat.card_eq_fintype_card (α := P₀), hSyl_card P₀] at hos
        exact hos
      let ω₀ : Quotient (MulAction.orbitRel P₀ (Sylow p Hbar)) := Quotient.mk'' P₀
      have hω₀_card : Fintype.card (MulAction.orbit P₀ ω₀.out) = 1 := by
        have hout : ω₀.out = P₀ := by
          obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq ω₀)
          have hfix : g • P₀ = P₀ := hP₀_conj g
          rw [← hg]; exact hfix
        rw [hout]
        have horb1 : MulAction.orbit P₀ P₀ = {P₀} := by
          ext P; simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ hP₀_conj g, fun hP ↦ ⟨1, hP ▸ one_smul _ _⟩⟩
        rw [← Nat.card_eq_fintype_card, horb1, Nat.card_coe_set_eq, Set.ncard_singleton]
      have hsum_split : Fintype.card (Sylow p Hbar) =
          1 + ∑ ω ∈ Finset.univ.erase ω₀, Fintype.card (MulAction.orbit P₀ ω.out) := by
        rw [hcard_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ ω₀), hω₀_card]
      have hsum_mul : ∑ ω ∈ Finset.univ.erase ω₀, Fintype.card (MulAction.orbit P₀ ω.out) =
          (Finset.univ.erase ω₀).card * Q := by
        calc _ = ∑ _ω ∈ Finset.univ.erase ω₀, Q := Finset.sum_congr rfl fun ω hω ↦ by
              refine horb_size ω.out fun hEq ↦ Finset.ne_of_mem_erase hω ?_
              rw [← Quotient.out_eq ω, hEq]
          _ = (Finset.univ.erase ω₀).card * Q := by simp
      dsimp only [n_p]
      rw [Nat.card_eq_fintype_card, hsum_split, hsum_mul]
      exact Nat.ModEq.symm (by
        rw [Nat.modEq_iff_dvd]
        exact ⟨(Finset.univ.erase ω₀).card, by push_cast; ring⟩)
    have hdvd : Q ∣ n_p - 1 := by
      have h1 : (1 : ℕ) ≤ n_p := by omega
      exact (Nat.modEq_iff_dvd' h1).mp hmod.symm
    obtain ⟨c, hc⟩ := hdvd
    have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hc; omega
    have hQc : Q ≤ Q * c := Nat.le_mul_of_pos_right Q (Nat.pos_of_ne_zero hc0)
    omega
  have hQ_dvd_N : Q ∣ Nat.card (Subgroup.normalizer ((P₀ : Subgroup Hbar) : Set Hbar)) := by
    rw [← hSyl_card P₀]
    let P₀N : Subgroup (Subgroup.normalizer ((P₀ : Subgroup Hbar) : Set Hbar)) :=
      (P₀ : Subgroup Hbar).subgroupOf (Subgroup.normalizer ((P₀ : Subgroup Hbar) : Set Hbar))
    have hcard_eq : Nat.card P₀N = Nat.card P₀ :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (Subgroup.le_normalizer (H := (P₀ : Subgroup Hbar)))).toEquiv
    rw [← hcard_eq]
    exact Subgroup.card_subgroup_dvd_card P₀N
  obtain ⟨d, hd_N⟩ := hQ_dvd_N
  have hd_pos : 0 < d := by
    have hN_pos : 0 < Nat.card (Subgroup.normalizer ((P₀ : Subgroup Hbar) : Set Hbar)) := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
    nlinarith
  have hd_dvd_Q1 : d ∣ Q - 1 := by
    let N₀ := Subgroup.normalizer ((P₀ : Subgroup Hbar) : Set Hbar)
    let P₀N : Subgroup N₀ := (P₀ : Subgroup Hbar).subgroupOf N₀
    have hP₀N_card : Nat.card P₀N = Q := by
      rw [← hSyl_card P₀]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (Subgroup.le_normalizer (H := (P₀ : Subgroup Hbar)))).toEquiv
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, k) (∞ : OnePoint k) (fp P₀)
    have hP₀_abel : ∀ a b : P₀, a * b = b * a := by
      intro a b
      have hmem_U : ∀ x : P₀, σ⁻¹ * x.1.1 * σ ∈
          Matrix.ProjectiveSpecialLinearGroup.upperUnipotent k := fun x ↦ by
        by_cases hx1 : (x.1.1 : PSL(2, k)) = 1
        · simp [hx1]
        · have hpar := hfp P₀ x.1 x.2 hx1
          have hconj_inf : (σ⁻¹ * x.1.1 * σ) • (∞ : OnePoint k) = ∞ := by
            rw [mul_smul, mul_smul, hσ, ← hpar.2, hpar.1.smul_parabolicFixedPoint, hpar.2,
              ← hσ, inv_smul_smul]
          obtain ⟨c, _, hc⟩ :=
            (Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_eq_upperRightHom
              hconj_inf).mp
              ((Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' σ x.1.1).mpr hpar.1)
          exact Matrix.ProjectiveSpecialLinearGroup.mem_upperUnipotent_iff.mpr ⟨c, hc.symm⟩
      obtain ⟨ca, hca⟩ := Matrix.ProjectiveSpecialLinearGroup.mem_upperUnipotent_iff.mp (hmem_U a)
      obtain ⟨cb, hcb⟩ := Matrix.ProjectiveSpecialLinearGroup.mem_upperUnipotent_iff.mp (hmem_U b)
      apply Subtype.ext; apply Subtype.ext
      have h1 : σ⁻¹ * (a.1.1 * b.1.1) * σ = σ⁻¹ * (b.1.1 * a.1.1) * σ := by
        calc σ⁻¹ * (a.1.1 * b.1.1) * σ
            = (σ⁻¹ * a.1.1 * σ) * (σ⁻¹ * b.1.1 * σ) := by group
          _ = Matrix.ProjectiveSpecialLinearGroup.upperRightHom ca *
              Matrix.ProjectiveSpecialLinearGroup.upperRightHom cb := by rw [hca, hcb]
          _ = Matrix.ProjectiveSpecialLinearGroup.upperRightHom cb *
              Matrix.ProjectiveSpecialLinearGroup.upperRightHom ca := by
              rw [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply,
                Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply,
                ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← transvection_add,
                ← transvection_add, add_comm]
          _ = (σ⁻¹ * b.1.1 * σ) * (σ⁻¹ * a.1.1 * σ) := by rw [hca, hcb]
          _ = σ⁻¹ * (b.1.1 * a.1.1) * σ := by group
      exact mul_left_cancel (mul_right_cancel h1)
    let X : Type _ := { x : P₀ // x ≠ 1 }
    have hX_card : Fintype.card X = Q - 1 := by
      have h1_card : Fintype.card { x : P₀ // x = 1 } = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨1, rfl⟩, fun y ↦ Subtype.ext y.2⟩
      rw [Fintype.card_subtype_compl, h1_card]
      congr 1; rw [← Nat.card_eq_fintype_card]; exact hSyl_card P₀
    let _ : MulAction N₀ X :=
      { smul := fun g x ↦ ⟨⟨g.1 * x.1.1 * g.1⁻¹, (g.2 x.1.1).mp x.1.2⟩, fun h1 ↦ x.2 (by
          have h2 : g.1 * x.1.1 * g.1⁻¹ = 1 := congrArg Subtype.val h1
          apply Subtype.ext
          calc x.1.1 = g.1⁻¹ * (g.1 * x.1.1 * g.1⁻¹) * g.1 := by group
            _ = 1 := by rw [h2]; group)⟩
        one_smul := fun x ↦ Subtype.ext (Subtype.ext (by
          change (1 : N₀).1 * x.1.1 * (1 : N₀).1⁻¹ = x.1.1; simp))
        mul_smul := fun g₁ g₂ x ↦ Subtype.ext (Subtype.ext (by
          dsimp only [HSMul.hSMul, SMul.smul]
          simp only [Subgroup.coe_mul]; group)) }
    have hstab_eq_P₀N : ∀ x : X, MulAction.stabilizer N₀ x = P₀N := by
      intro x; ext g; constructor
      · intro hg
        have hcomm : g.1 * x.1.1 * g.1⁻¹ = x.1.1 := congrArg (fun y : X ↦ y.1.1) hg
        have hx_ne : (x.1.1.1 : PSL(2, k)) ≠ 1 := fun h ↦ x.2 (Subtype.ext (Subtype.ext h))
        have hpar := hfp P₀ x.1.1 x.1.2 hx_ne
        have hconj_inf : (σ⁻¹ * x.1.1.1 * σ) • (∞ : OnePoint k) = ∞ := by
          rw [mul_smul, mul_smul, hσ, ← hpar.2, hpar.1.smul_parabolicFixedPoint, hpar.2,
            ← hσ, inv_smul_smul]
        obtain ⟨c, hc0, hc⟩ :=
          (Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_eq_upperRightHom
            hconj_inf).mp
            ((Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' σ x.1.1.1).mpr hpar.1)
        have hg_fix : g.1.1 • fp P₀ = fp P₀ := by
          have : g.1 ∈ MulAction.stabilizer Hbar (fp P₀) := by rw [hstab_eq_norm]; exact g.2
          exact this
        have hg_conj_inf : (σ⁻¹ * g.1.1 * σ) • (∞ : OnePoint k) = ∞ := by
          rw [mul_smul, mul_smul, hσ, hg_fix, ← hσ, inv_smul_smul]
        have hg_comm_c : (σ⁻¹ * g.1.1 * σ) *
            Matrix.ProjectiveSpecialLinearGroup.upperRightHom c * (σ⁻¹ * g.1.1 * σ)⁻¹ =
            Matrix.ProjectiveSpecialLinearGroup.upperRightHom c := by
          rw [← hc]
          have h1 : g.1.1 * x.1.1.1 * g.1.1⁻¹ = x.1.1.1 := congrArg Subtype.val hcomm
          calc (σ⁻¹ * g.1.1 * σ) * (σ⁻¹ * x.1.1.1 * σ) * (σ⁻¹ * g.1.1 * σ)⁻¹
              = σ⁻¹ * (g.1.1 * x.1.1.1 * g.1.1⁻¹) * σ := by group
            _ = σ⁻¹ * x.1.1.1 * σ := by rw [h1]
        have hg_U := mem_upperUnipotent_of_smul_infty_and_sq_eq_one hg_conj_inf ⟨c, hc0, hg_comm_c⟩
        by_cases hg1 : g.1 = 1
        · rw [Subgroup.mem_subgroupOf, hg1]; exact one_mem _
        · have hgpsl : (g.1 : PSL(2, k)) ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
          have hg_par := conj_upperUnipotent_fixedPoint_eq hgpsl hg_U
          have hgp : g.1 ^ p = 1 := Subtype.ext (orderOf_parabolic_eq_char p hg_par.1)
          have hcyc_p : IsPGroup p (Subgroup.zpowers g.1) := by
            refine IsPGroup.of_card (n := 1) ?_
            rw [Nat.card_zpowers, pow_one]
            exact (Nat.Prime.dvd_iff_eq hp.1 (mt orderOf_eq_one_iff.mp hg1)).mp
              (orderOf_dvd_of_pow_eq_one hgp) |>.symm
          obtain ⟨P', hP'⟩ := hcyc_p.exists_le_sylow
          have hg_in_P' : g.1 ∈ (P' : Subgroup Hbar) := hP' (Subgroup.mem_zpowers g.1)
          have hfp_P' : fp P' = fp P₀ := by
            rw [← (hfp P' g.1 hg_in_P' hgpsl).2, hg_par.2, hσ]
          have hP'_eq : P' = P₀ := hfp_inj hfp_P'
          rw [Subgroup.mem_subgroupOf, ← hP'_eq]; exact hg_in_P'
      · intro hgP
        apply Subtype.ext; apply Subtype.ext
        have hcomm := hP₀_abel ⟨g.1, hgP⟩ x.1
        have h1 : g.1 * x.1.1 = x.1.1 * g.1 := congrArg Subtype.val hcomm
        change g.1 * x.1.1 * g.1⁻¹ = x.1.1
        rw [h1, mul_inv_cancel_right]
    have horb_d : ∀ x : X, Nat.card (MulAction.orbit N₀ x) = d := by
      intro x
      have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N₀ x
      rw [← Nat.card_eq_fintype_card (α := MulAction.orbit N₀ x),
        ← Nat.card_eq_fintype_card (α := MulAction.stabilizer N₀ x),
        hstab_eq_P₀N x, hP₀N_card, ← Nat.card_eq_fintype_card (α := N₀), hd_N] at hos
      exact Nat.eq_of_mul_eq_mul_right hQ_pos (hos.trans (mul_comm Q d))
    have hX_nat : Nat.card X = Q - 1 := by
      rw [Nat.card_eq_fintype_card]
      exact hX_card
    have _ : Fintype N₀ := Fintype.ofFinite N₀
    have _ : Fintype X := Fintype.ofFinite X
    have _ : ∀ ω : Quotient (MulAction.orbitRel N₀ X), Fintype (MulAction.orbit N₀ ω.out) :=
      fun _ ↦ Fintype.ofFinite _
    have hsum_X : Nat.card X =
        ∑ ω : Quotient (MulAction.orbitRel N₀ X), Nat.card (MulAction.orbit N₀ ω.out) := by
      rw [Nat.card_eq_fintype_card,
        Fintype.card_congr (MulAction.selfEquivSigmaOrbits N₀ X), Fintype.card_sigma]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      exact (Nat.card_eq_fintype_card (α := MulAction.orbit N₀ ω.out)).symm
    rw [hX_nat] at hsum_X
    refine ⟨Fintype.card (Quotient (MulAction.orbitRel N₀ X)), ?_⟩
    rw [hsum_X, Finset.sum_congr rfl fun ω _ ↦ horb_d ω.out, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
  exact ⟨hnp_ge_Q1, d, hd_N, hd_pos, hd_dvd_Q1⟩

private lemma dickson_case_p_dvd {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    {H : Subgroup SL(2, k)} (hH : H ≠ ⊤)
    (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hp_dvd : p ∣ Nat.card (H.map (QuotientGroup.mk' (Subgroup.center SL(2, k)))))
    (hpar_iff_alg : ∀ g : PSL(2, k),
      Matrix.ProjectiveSpecialLinearGroup.IsParabolic
        (TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k (AlgebraicClosure k)) g) ↔
        Matrix.ProjectiveSpecialLinearGroup.IsParabolic g) :
    ∃ H' : Subgroup SL(2, k), H' ≤ H ∧ H'.relIndex H ≤ 60 ∧
      ((∃ P : SL(2, AlgebraicClosure k),
          ∀ h ∈ H', P * map (algebraMap k (AlgebraicClosure k)) h * P⁻¹ ∈
            TauCeti.SL2Borel (AlgebraicClosure k)) ∨
        (∃ (k₀ : Subfield k) (P : GL (Fin 2) k), k₀ ≠ ⊤ ∧
          ∀ h ∈ H', ∀ i j : Fin 2,
            (conjGL P h : Matrix (Fin 2) (Fin 2) k) i j ∈ k₀)) := by
  classical
  let L := AlgebraicClosure k
  let ιPSL := TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k L)
  have hιPSL_inj : Function.Injective ιPSL := projectiveMap_injective_of_field (algebraMap k L)
  let π := QuotientGroup.mk' (Subgroup.center SL(2, k))
  let Hbar : Subgroup PSL(2, k) := H.map π
  have _ : Fintype k := Fintype.ofFinite k
  have _ : Fintype Hbar := Fintype.ofFinite Hbar
  have h2L : NeZero (2 : L) := ⟨by
    intro h0
    have : algebraMap k L (2 : k) = algebraMap k L 0 := by rw [map_ofNat, map_zero]; exact h0
    exact NeZero.ne (2 : k) ((algebraMap k L).injective this)⟩
  let _ : MulAction Hbar (OnePoint L) := dicksonAlgAction k H
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow p Hbar))
  set m := (Nat.card Hbar).factorization p
  have hm_pos : 0 < m := hp.1.factorization_pos_of_dvd
    (by rw [Nat.card_eq_fintype_card]; exact Fintype.card_ne_zero) hp_dvd
  set Q := p ^ m
  have hp_ne2 : p ≠ 2 := fun h ↦
    NeZero.ne (2 : k) (by simpa [h] using CharP.cast_eq_zero k p)
  have hp3 : 3 ≤ p := by have := hp.1.two_le; omega
  have hQ3 : 3 ≤ Q := le_trans hp3 (Nat.le_self_pow hm_pos.ne' p)
  have hSyl_fp : ∀ P : Sylow p Hbar, ∃ x : OnePoint k,
      ∀ g ∈ (P : Subgroup Hbar), (g : PSL(2, k)) ≠ 1 →
        Matrix.ProjectiveSpecialLinearGroup.IsParabolic (g : PSL(2, k)) ∧
          Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint (g : PSL(2, k)) = x := by
    intro P
    have hP_psl : IsPGroup p ((P : Subgroup Hbar).map Hbar.subtype) :=
      P.isPGroup.map Hbar.subtype
    obtain ⟨σ, hσ⟩ :=
      Matrix.ProjectiveSpecialLinearGroup.exists_conj_le_upperUnipotent_of_isPGroup p hP_psl
    refine ⟨σ • (∞ : OnePoint k), fun g hgP hg1 ↦ ?_⟩
    have hmem : σ⁻¹ * (g : PSL(2, k)) * σ ∈
        Matrix.ProjectiveSpecialLinearGroup.upperUnipotent k := by
      have h1 : (MulAut.conj σ⁻¹) (g : PSL(2, k)) ∈
          ((P : Subgroup Hbar).map Hbar.subtype).map (MulAut.conj σ⁻¹).toMonoidHom :=
        Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ hgP)
      simpa [MulAut.conj_apply] using hσ h1
    exact conj_upperUnipotent_fixedPoint_eq hg1 hmem
  choose fp hfp using hSyl_fp
  have hSyl_card : ∀ P : Sylow p Hbar, Nat.card P = Q := fun P ↦ P.card_eq_multiplicity
  have hSyl_nt : ∀ P : Sylow p Hbar, Nontrivial P := fun P ↦ by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, hSyl_card P]; omega
  have hfp_inj : Function.Injective fp := by
    intro P₁ P₂ hEq
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, k) (∞ : OnePoint k) (fp P₁)
    have hle_U : ∀ P : Sylow p Hbar, fp P = fp P₁ →
        ((P : Subgroup Hbar).map Hbar.subtype).map (MulAut.conj σ⁻¹).toMonoidHom ≤
          Matrix.ProjectiveSpecialLinearGroup.upperUnipotent k := by
      intro P hPfp
      rintro _ ⟨_, ⟨g, hgP, rfl⟩, rfl⟩
      by_cases hg1 : (g : PSL(2, k)) = 1
      · simp [hg1]
      · have hpar := hfp P g hgP hg1
        have hconj_par : Matrix.ProjectiveSpecialLinearGroup.IsParabolic (σ⁻¹ * g.1 * σ) :=
          (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' σ g.1).mpr hpar.1
        have hconj_inf : (σ⁻¹ * g.1 * σ) • (∞ : OnePoint k) = ∞ := by
          rw [mul_smul, mul_smul, hσ, ← hPfp, ← hpar.2, hpar.1.smul_parabolicFixedPoint,
            hpar.2, hPfp, ← hσ, inv_smul_smul]
        obtain ⟨c, _, hc⟩ :=
          (Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_eq_upperRightHom
            hconj_inf).mp hconj_par
        simpa [MulAut.conj_apply] using
          Matrix.ProjectiveSpecialLinearGroup.mem_upperUnipotent_iff.mpr ⟨c, hc.symm⟩
    have hsup_le : (((P₁ : Subgroup Hbar) ⊔ (P₂ : Subgroup Hbar) : Subgroup Hbar).map
        Hbar.subtype).map (MulAut.conj σ⁻¹).toMonoidHom ≤
        Matrix.ProjectiveSpecialLinearGroup.upperUnipotent k := by
      rw [Subgroup.map_sup, Subgroup.map_sup]
      exact sup_le (hle_U P₁ rfl) (hle_U P₂ hEq.symm)
    have hU_p : IsPGroup p (Matrix.ProjectiveSpecialLinearGroup.upperUnipotent k) := by
      obtain ⟨n', _, hn'⟩ := FiniteField.card k p
      refine IsPGroup.of_card (n := n') ?_
      rw [Matrix.ProjectiveSpecialLinearGroup.natCard_upperUnipotent,
        Nat.card_eq_fintype_card, hn']
    have hsup_p : IsPGroup p ((P₁ : Subgroup Hbar) ⊔ (P₂ : Subgroup Hbar) : Subgroup Hbar) := by
      let φ : ↥((P₁ : Subgroup Hbar) ⊔ (P₂ : Subgroup Hbar) : Subgroup Hbar) →*
          Matrix.ProjectiveSpecialLinearGroup.upperUnipotent k :=
        { toFun := fun x ↦ ⟨(MulAut.conj σ⁻¹) x.1.1, hsup_le
            (Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ x.2))⟩
          map_one' := by apply Subtype.ext; simp
          map_mul' := fun a b ↦ by apply Subtype.ext; simp [mul_assoc] }
      have hφ_inj : Function.Injective φ := fun a b h ↦
        Subtype.ext (Subtype.ext ((MulAut.conj σ⁻¹).injective (congrArg Subtype.val h)))
      exact hU_p.of_injective φ hφ_inj
    have hP₁_eq : (P₁ : Subgroup Hbar) = (P₁ : Subgroup Hbar) ⊔ (P₂ : Subgroup Hbar) :=
      P₁.maximal_isPGroup.eq_of_le hsup_p le_sup_left
    have hP₂_le : (P₂ : Subgroup Hbar) ≤ (P₁ : Subgroup Hbar) := by
      rw [hP₁_eq]; exact le_sup_right
    exact Sylow.ext (Subgroup.eq_of_le_of_card_ge hP₂_le
      (by rw [hSyl_card P₁, hSyl_card P₂])).symm
  have hSyl_disj : ∀ P₁ P₂ : Sylow p Hbar, P₁ ≠ P₂ →
      Disjoint (P₁ : Subgroup Hbar) (P₂ : Subgroup Hbar) := by
    intro P₁ P₂ hne
    rw [Subgroup.disjoint_def]
    intro g hg₁ hg₂
    by_contra hg1
    have hgpsl : (g : PSL(2, k)) ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
    have h1 := (hfp P₁ g hg₁ hgpsl).2
    have h2 := (hfp P₂ g hg₂ hgpsl).2
    exact hne (hfp_inj (h1.symm.trans h2))
  have hfp_smul : ∀ (g : Hbar) (P : Sylow p Hbar), fp (g • P) = g.1 • fp P := by
    intro g P
    have hnt := hSyl_nt P
    obtain ⟨⟨z, hzP⟩, hz1⟩ := exists_ne (1 : P)
    have hz_ne : (z : PSL(2, k)) ≠ 1 := fun h ↦ hz1 (Subtype.ext (Subtype.ext h))
    have hconj_mem : g * z * g⁻¹ ∈ (g • P : Sylow p Hbar) := by
      change g * z * g⁻¹ ∈ Subgroup.map (MulAut.conj g).toMonoidHom (P : Subgroup Hbar)
      exact Subgroup.mem_map_of_mem _ hzP
    have hconj_ne : ((g * z * g⁻¹ : Hbar) : PSL(2, k)) ≠ 1 := fun h ↦ by
      have h1 : g.1 * z.1 * g.1⁻¹ = 1 := h
      exact hz_ne (by calc z.1 = g.1⁻¹ * (g.1 * z.1 * g.1⁻¹) * g.1 := by group
        _ = 1 := by rw [h1]; group)
    have h1 := (hfp (g • P) (g * z * g⁻¹) hconj_mem hconj_ne).2
    have h2 := (hfp P z hzP hz_ne)
    rw [← h1]
    change Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint (g.1 * z.1 * g.1⁻¹) = _
    rw [h2.1.parabolicFixedPoint_conj g.1, h2.2]
  have hstab_eq_norm : MulAction.stabilizer Hbar (fp P₀) =
      Subgroup.normalizer ((P₀ : Subgroup Hbar) : Set Hbar) := by
    ext g
    change g • fp P₀ = fp P₀ ↔ g ∈ Subgroup.normalizer ((P₀ : Subgroup Hbar) : Set Hbar)
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro hfix h
      have hP_eq : g • P₀ = P₀ := hfp_inj ((hfp_smul g P₀).trans hfix)
      have hmap : (P₀ : Subgroup Hbar).map (MulAut.conj g).toMonoidHom =
          (P₀ : Subgroup Hbar) := by
        ext x
        have hset := congrArg (fun T : Sylow p Hbar ↦ x ∈ (T : Set Hbar)) hP_eq
        rw [Sylow.coe_smul] at hset
        simp only [Set.mem_smul_set, SetLike.mem_coe] at hset
        rw [Subgroup.mem_map]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hset.mp ⟨y, hy, rfl⟩
        · intro hx
          obtain ⟨y, hy, hyx⟩ := hset.mpr hx
          exact ⟨y, hy, hyx⟩
      constructor
      · intro hh
        rw [← hmap]; exact Subgroup.mem_map_of_mem _ hh
      · intro hh
        rw [← hmap] at hh
        obtain ⟨y, hy, hyh⟩ := Subgroup.mem_map.mp hh
        have : y = h := mul_left_cancel (mul_right_cancel (by exact hyh))
        rwa [← this]
    · intro hnorm
      have hP_eq : g • P₀ = P₀ := by
        apply Sylow.ext; ext x
        change x ∈ ((g • P₀ : Sylow p Hbar) : Set Hbar) ↔ x ∈ (P₀ : Set Hbar)
        rw [Sylow.coe_smul]
        simp only [Set.mem_smul_set, SetLike.mem_coe]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hy' : (y : Hbar) ∈ (P₀ : Subgroup Hbar) := hy
          change g * y * g⁻¹ ∈ (P₀ : Subgroup Hbar)
          exact (hnorm y).mp hy'
        · intro hx
          have hx' : x ∈ (P₀ : Subgroup Hbar) := hx
          refine ⟨g⁻¹ * x * g, (hnorm (g⁻¹ * x * g)).mpr ?_, ?_⟩
          · change g * (g⁻¹ * x * g) * g⁻¹ ∈ (P₀ : Subgroup Hbar)
            have : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
            rwa [this]
          · change MulAut.conj g (g⁻¹ * x * g) = x
            rw [MulAut.conj_apply]; group
      change g.1 • fp P₀ = fp P₀
      rw [← hfp_smul g P₀, hP_eq]
  set n_p := Nat.card (Sylow p Hbar)
  have hnp_eq_idx : n_p = (Subgroup.normalizer ((P₀ : Subgroup Hbar) : Set Hbar)).index :=
    P₀.card_eq_index_normalizer
  by_cases hnp1 : n_p = 1
  · have hnorm_top : MulAction.stabilizer Hbar (fp P₀) = ⊤ := by
      rw [hstab_eq_norm]
      exact Subgroup.index_eq_one.mp (hnp_eq_idx ▸ hnp1)
    let xL : OnePoint L := OnePoint.map (algebraMap k L) (fp P₀)
    have hfixL : (MulAction.stabilizer Hbar xL).index ≤ 60 := by
      have htopL : MulAction.stabilizer Hbar xL = ⊤ := by
        refine eq_top_iff.mpr fun g _ ↦ ?_
        have hg_fix : g.1 • fp P₀ = fp P₀ := by
          have : g ∈ MulAction.stabilizer Hbar (fp P₀) := by rw [hnorm_top]; trivial
          exact this
        change ιPSL g.1 • OnePoint.map (algebraMap k L) (fp P₀) = _
        exact (dickson_onePoint_map_fix_iff (algebraMap k L) g.1 (fp P₀)).mpr hg_fix
      rw [htopL, Subgroup.index_top]; omega
    exact dickson_done_stab xL hfixL
  obtain ⟨hnp_ge_Q1, d, hd_N, hd_pos, hd_dvd_Q1⟩ :=
    dickson_sylow_d_dvd p hm_pos P₀ fp hfp hSyl_card hfp_inj hfp_smul hstab_eq_norm hnp1
  have hnp_ge_Q1' : Q + 1 ≤ n_p := hnp_ge_Q1
  have hnp_ge2 : 2 ≤ n_p := by omega
  have hHbar_card_eq : Nat.card Hbar = n_p * d * Q := by
    have hmul := Subgroup.card_mul_index (Subgroup.normalizer ((P₀ : Subgroup Hbar) : Set Hbar))
    rw [hd_N, ← hnp_eq_idx] at hmul
    calc Nat.card Hbar = p ^ m * d * n_p := hmul.symm
      _ = n_p * d * Q := by dsimp only [Q]; ring
  let S : Set (OnePoint L) := { x : OnePoint L | ∃ g : Hbar, g ≠ 1 ∧ ιPSL g.1 • x = x }
  have hS_fin : S.Finite := by
    have hsub : S ⊆ ⋃ g ∈ ({ g : Hbar | g ≠ 1 } : Set Hbar),
        MulAction.fixedBy (OnePoint L) g := by
      intro x ⟨g, hg1, hgx⟩; exact Set.mem_biUnion hg1 hgx
    refine Set.Finite.subset (Set.Finite.biUnion (Set.toFinite _) fun g hg ↦ ?_) hsub
    have hιg_ne1 : ιPSL g.1 ≠ 1 := fun h ↦
      hg (Subtype.ext (hιPSL_inj (h.trans (map_one ιPSL).symm)))
    have hpair := natCard_fixedBy_eq_one_or_two_algClosed hιg_ne1
    have hcard_pos : 0 < Nat.card (MulAction.fixedBy (OnePoint L) (ιPSL g.1)) := by
      by_cases hp : Matrix.ProjectiveSpecialLinearGroup.IsParabolic (ιPSL g.1)
      · rw [hpair.1 hp]; omega
      · rw [hpair.2 hp]; omega
    exact Set.finite_of_ncard_pos (by rwa [← Nat.card_coe_set_eq])
  let _ : Finite S := hS_fin.to_subtype
  let _ : MulAction Hbar S :=
    { smul := fun g x ↦ ⟨ιPSL g.1 • x.1, by
        obtain ⟨h, hh1, hhx⟩ := x.2
        refine ⟨g * h * g⁻¹, fun h1 ↦ hh1 (by
          calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
            _ = 1 := by rw [h1]; group), ?_⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_smul,
          inv_smul_smul, hhx]⟩
      one_smul := fun x ↦ Subtype.ext (by change ιPSL (1 : Hbar).1 • x.1 = x.1; simp)
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (by
        change ιPSL (g₁ * g₂ : Hbar).1 • x.1 = ιPSL g₁.1 • ιPSL g₂.1 • x.1
        simp [mul_smul]) }
  have hS_fixedBy_card : ∀ g : Hbar, g ≠ 1 →
      Nat.card (MulAction.fixedBy S g) = Nat.card (MulAction.fixedBy (OnePoint L) (ιPSL g.1)) := by
    intro g hg1
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : MulAction.fixedBy S g ↦
        (⟨x.1.1, congrArg Subtype.val x.2⟩ : MulAction.fixedBy (OnePoint L) (ιPSL g.1)))
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg
        (fun z : MulAction.fixedBy (OnePoint L) (ιPSL g.1) ↦ z.1) h)),
       fun ⟨x, hx⟩ ↦ ⟨⟨⟨x, g, hg1, hx⟩, Subtype.ext hx⟩, rfl⟩⟩)
  let S_par : Finset Hbar := Finset.univ.filter fun g : Hbar ↦
    Matrix.ProjectiveSpecialLinearGroup.IsParabolic (g : PSL(2, k))
  have h1_not_par : (1 : Hbar) ∉ S_par := by simp [S_par]
  have hSpar_card : S_par.card = n_p * (Q - 1) := by
    let f : (Σ P : Sylow p Hbar, { x : P // x ≠ 1 }) → Hbar := fun ⟨_, x⟩ ↦ x.1.1
    have hf_inj : Function.Injective f := by
      rintro ⟨P₁, ⟨x₁, hx₁⟩⟩ ⟨P₂, ⟨x₂, hx₂⟩⟩ hEq
      have hEq' : x₁.1 = x₂.1 := hEq
      have hP_eq : P₁ = P₂ := by
        by_contra hne
        have h1 := (Subgroup.disjoint_def.mp (hSyl_disj P₁ P₂ hne)) x₁.2 (hEq' ▸ x₂.2)
        exact hx₁ (Subtype.ext h1)
      subst hP_eq; congr 1; exact Subtype.ext (Subtype.ext hEq')
    have hf_range : Finset.univ.image f = S_par := by
      ext g
      simp only [Finset.mem_image, Finset.mem_univ, true_and, S_par, Finset.mem_filter]
      constructor
      · rintro ⟨⟨P, ⟨x, hx1⟩⟩, rfl⟩
        exact (hfp P x.1 x.2 fun h ↦ hx1 (Subtype.ext (Subtype.ext h))).1
      · intro hpar
        have hg1 : g ≠ 1 := fun h ↦ hpar.ne_one (congrArg Subtype.val h)
        have hgp : g ^ p = 1 := Subtype.ext (orderOf_parabolic_eq_char p hpar)
        have hcyc_p : IsPGroup p (Subgroup.zpowers g) := by
          refine IsPGroup.of_card (n := 1) ?_
          rw [Nat.card_zpowers, pow_one]
          exact ((Nat.Prime.dvd_iff_eq hp.1 (mt orderOf_eq_one_iff.mp hg1)).mp
            (orderOf_dvd_of_pow_eq_one hgp)).symm
        obtain ⟨P, hP⟩ := hcyc_p.exists_le_sylow
        exact ⟨⟨P, ⟨⟨g, hP (Subgroup.mem_zpowers g)⟩, fun h ↦ hg1 (congrArg Subtype.val h)⟩⟩, rfl⟩
    rw [← hf_range, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_sigma]
    have hterm : ∀ P : Sylow p Hbar, Fintype.card { x : P // x ≠ 1 } = Q - 1 := fun P ↦ by
      have h1_card : Fintype.card { x : P // x = 1 } = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨1, rfl⟩, fun y ↦ Subtype.ext y.2⟩
      rw [Fintype.card_subtype_compl, h1_card]
      congr 1; rw [← Nat.card_eq_fintype_card]; exact hSyl_card P
    simp [hterm, n_p, Nat.card_eq_fintype_card]
  let Ω := Quotient (MulAction.orbitRel Hbar S)
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hform := burnside_generalized_orbit_formula (G := Hbar) (X := S) S_par h1_not_par
    (fun g hg ↦ by
      rw [Finset.mem_filter] at hg
      have hg1 : g ≠ 1 := fun h ↦ hg.2.ne_one (congrArg Subtype.val h)
      rw [hS_fixedBy_card g hg1]
      have hι_ne : ιPSL g.1 ≠ 1 := fun h ↦
        hg1 (Subtype.ext (hιPSL_inj (h.trans (map_one ιPSL).symm)))
      exact (natCard_fixedBy_eq_one_or_two_algClosed hι_ne).1 ((hpar_iff_alg g.1).mpr hg.2))
    (fun g hg1 hg_not ↦ by
      rw [Finset.mem_filter] at hg_not
      have hnpar : ¬ Matrix.ProjectiveSpecialLinearGroup.IsParabolic g.1 := fun h ↦
        hg_not ⟨Finset.mem_univ g, h⟩
      rw [hS_fixedBy_card g hg1]
      have hι_ne : ιPSL g.1 ≠ 1 := fun h ↦
        hg1 (Subtype.ext (hιPSL_inj (h.trans (map_one ιPSL).symm)))
      exact (natCard_fixedBy_eq_one_or_two_algClosed hι_ne).2
        (mt (hpar_iff_alg g.1).mp hnpar))
  have hx₀_in_S : OnePoint.map (algebraMap k L) (fp P₀) ∈ S := by
    have hnt := hSyl_nt P₀
    obtain ⟨⟨z, hzP⟩, hz1⟩ := exists_ne (1 : P₀)
    have hz_ne : (z : PSL(2, k)) ≠ 1 := fun h ↦ hz1 (Subtype.ext (Subtype.ext h))
    refine ⟨z, fun h ↦ hz1 (Subtype.ext h), ?_⟩
    have hpar := hfp P₀ z hzP hz_ne
    have hfixk : z.1 • fp P₀ = fp P₀ := by rw [← hpar.2]; exact hpar.1.smul_parabolicFixedPoint
    exact (dickson_onePoint_map_fix_iff (algebraMap k L) z.1 (fp P₀)).mpr hfixk
  let x₀S : S := ⟨OnePoint.map (algebraMap k L) (fp P₀), hx₀_in_S⟩
  let ω₀ : Ω := Quotient.mk'' x₀S
  have hω₀_stab_card : Nat.card (MulAction.stabilizer Hbar ω₀.out) = d * Q := by
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq ω₀)
    have heq_orb : Nat.card (MulAction.stabilizer Hbar ω₀.out) =
        Nat.card (MulAction.stabilizer Hbar x₀S) := by
      have h1 : MulAction.stabilizer Hbar (g • x₀S) =
          (MulAction.stabilizer Hbar x₀S).map (MulAut.conj g).toMonoidHom := by
        ext h
        simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
          MulAut.conj_apply]
        constructor
        · intro hh
          refine ⟨g⁻¹ * h * g, ?_, by group⟩
          rw [mul_smul, mul_smul, hh, inv_smul_smul]
        · rintro ⟨y, hy, rfl⟩
          rw [mul_smul, mul_smul, inv_smul_smul, hy]
      rw [← hg, h1]
      exact (Nat.card_congr (Equiv.ofBijective
        (fun y : MulAction.stabilizer Hbar x₀S ↦
          (⟨(MulAut.conj g) y.1, Subgroup.mem_map_of_mem _ y.2⟩ :
            (MulAction.stabilizer Hbar x₀S).map (MulAut.conj g).toMonoidHom))
        ⟨fun _ _ h ↦ Subtype.ext ((MulAut.conj g).injective (congrArg Subtype.val h)),
         fun ⟨_, y, hy, h⟩ ↦ ⟨⟨y, hy⟩, Subtype.ext h⟩⟩)).symm
    rw [heq_orb]
    have hstab_x₀ : MulAction.stabilizer Hbar x₀S = MulAction.stabilizer Hbar (fp P₀) := by
      ext h
      rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff]
      dsimp only [x₀S]
      exact dickson_onePoint_map_fix_iff (algebraMap k L) h.1 (fp P₀)
    rw [hstab_x₀, hstab_eq_norm, hd_N]; ring
  have hrem : ∑ ω ∈ Finset.univ.erase ω₀,
      (1 - 1 / (Nat.card (MulAction.stabilizer Hbar ω.out) : ℚ)) =
      1 - ((Q : ℚ) - 2 + 2 / (n_p : ℚ)) / ((d : ℚ) * (Q : ℚ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω₀), hω₀_stab_card] at hform
    rw [← Nat.card_eq_fintype_card, hHbar_card_eq, hSpar_card] at hform
    have hnp_q : (n_p : ℚ) ≠ 0 := by positivity
    have hd_q : (d : ℚ) ≠ 0 := by positivity
    have hQ_q : (Q : ℚ) ≠ 0 := by positivity
    have hQ1 : ((Q - 1 : ℕ) : ℚ) = (Q : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
    push_cast [hQ1] at hform
    field_simp [hnp_q, hd_q, hQ_q] at hform ⊢
    linarith
  have hstab_ge2 : ∀ ω : Ω, 2 ≤ Nat.card (MulAction.stabilizer Hbar ω.out) := by
    intro ω
    obtain ⟨g, hg1, hgx⟩ := ω.out.2
    have : Nontrivial (MulAction.stabilizer Hbar ω.out) :=
      ⟨⟨1, one_mem _⟩, ⟨g, Subtype.ext hgx⟩, fun h ↦ hg1 (congrArg Subtype.val h).symm⟩
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hrhs_lt1 : 1 - ((Q : ℚ) - 2 + 2 / (n_p : ℚ)) / ((d : ℚ) * (Q : ℚ)) < 1 := by
    have hnum : (0 : ℚ) < (Q : ℚ) - 2 + 2 / (n_p : ℚ) := by
      have hQ3q : (3 : ℚ) ≤ Q := by exact_mod_cast hQ3
      have : (0 : ℚ) < 2 / (n_p : ℚ) := by positivity
      linarith
    have hden : (0 : ℚ) < (d : ℚ) * (Q : ℚ) := by positivity
    linarith [div_pos hnum hden]
  have hrhs_pos : (0 : ℚ) < 1 - ((Q : ℚ) - 2 + 2 / (n_p : ℚ)) / ((d : ℚ) * (Q : ℚ)) := by
    have hden : (0 : ℚ) < (d : ℚ) * (Q : ℚ) := by positivity
    have hnum_lt : (Q : ℚ) - 2 + 2 / (n_p : ℚ) < (d : ℚ) * (Q : ℚ) := by
      have hd1 : (1 : ℚ) ≤ d := by exact_mod_cast hd_pos
      have h2np : (2 : ℚ) / (n_p : ℚ) ≤ 1 := by
        have : (2 : ℚ) ≤ n_p := by exact_mod_cast hnp_ge2
        exact (div_le_one (by positivity)).mpr this
      have hQpos : (0 : ℚ) < Q := by positivity
      nlinarith
    linarith [(div_lt_one hden).mpr hnum_lt]
  have herase_card : (Finset.univ.erase ω₀).card = 1 := by
    have hle1 : (Finset.univ.erase ω₀).card < 2 := by
      by_contra hge; push Not at hge
      have hge1 : (1 : ℚ) ≤ ∑ ω ∈ Finset.univ.erase ω₀,
          (1 - 1 / (Nat.card (MulAction.stabilizer Hbar ω.out) : ℚ)) := by
        have hhalf : ∀ ω : Ω, (1 / 2 : ℚ) ≤
            1 - 1 / (Nat.card (MulAction.stabilizer Hbar ω.out) : ℚ) := fun ω ↦ by
          have h2 : (2 : ℚ) ≤ Nat.card (MulAction.stabilizer Hbar ω.out) := by
            exact_mod_cast hstab_ge2 ω
          linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) h2]
        calc (1 : ℚ) ≤ ((Finset.univ.erase ω₀).card : ℚ) * (1 / 2) := by
              have : (2 : ℚ) ≤ (Finset.univ.erase ω₀).card := by exact_mod_cast hge
              linarith
          _ = ∑ _ω ∈ Finset.univ.erase ω₀, (1 / 2 : ℚ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun ω _ ↦ hhalf ω
      linarith
    have hne0 : (Finset.univ.erase ω₀).card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hrem
      linarith
    omega
  obtain ⟨ω₁, hω₁⟩ := Finset.card_eq_one.mp herase_card
  rw [hω₁, Finset.sum_singleton] at hrem
  set s := Nat.card (MulAction.stabilizer Hbar ω₁.out)
  have hs2 : 2 ≤ s := hstab_ge2 ω₁
  have hdioph : n_p * d * Q = s * (n_p * (Q - 2) + 2) := by
    have hnp_q : (n_p : ℚ) ≠ 0 := by positivity
    have hd_q : (d : ℚ) ≠ 0 := by positivity
    have hQ_q : (Q : ℚ) ≠ 0 := by positivity
    have hs_q : (s : ℚ) ≠ 0 := by positivity
    have hq : (n_p : ℚ) * (d : ℚ) * (Q : ℚ) = (s : ℚ) * ((n_p : ℚ) * ((Q : ℚ) - 2) + 2) := by
      field_simp [hnp_q, hd_q, hQ_q, hs_q] at hrem
      linarith
    have hQ2 : ((Q - 2 : ℕ) : ℚ) = (Q : ℚ) - 2 := by exact_mod_cast Nat.cast_sub (by omega)
    exact_mod_cast (by
      push_cast [hQ2]
      exact hq : ((n_p * d * Q : ℕ) : ℚ) = ((s * (n_p * (Q - 2) + 2) : ℕ) : ℚ))
  rcases diophantine_parabolic_burnside hQ3 hd_pos hd_dvd_Q1 hnp_ge_Q1 hs2 hdioph with
      hle60 | ⟨hnp_eq, hd_cases⟩
  · exact dickson_done_le60 (hHbar_card_eq.symm ▸ hle60)
  · have hSyl_two : ∃ P₂ : Sylow p Hbar, P₂ ≠ P₀ := by
      by_contra hall; push Not at hall
      have h1 : n_p ≤ 1 := by
        dsimp only [n_p]
        rw [Nat.card_eq_fintype_card]
        have : Subsingleton (Sylow p Hbar) := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
        exact Fintype.card_le_one_iff_subsingleton.mpr this
      omega
    obtain ⟨P₂, hP₂_ne⟩ := hSyl_two
    have hx_ne : fp P₂ ≠ fp P₀ := fun h ↦ hP₂_ne (hfp_inj h)
    have hN_card_eq : Nat.card (MulAction.stabilizer Hbar (fp P₀)) = d * Q := by
      rw [hstab_eq_norm, hd_N]; ring
    have hnp_eq' : n_p = Q + 1 := hnp_eq
    have horb_card_eq : Nat.card (MulAction.orbit Hbar (fp P₀)) = Q + 1 := by
      have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Hbar (fp P₀)
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        hN_card_eq, hHbar_card_eq, hnp_eq'] at hos
      have hdQ_pos : 0 < d * Q := by positivity
      have hprod : Nat.card (MulAction.orbit Hbar (fp P₀)) * (d * Q) = (Q + 1) * (d * Q) := by
        calc Nat.card (MulAction.orbit Hbar (fp P₀)) * (d * Q) = (Q + 1) * d * Q := hos
          _ = (Q + 1) * (d * Q) := by ring
      exact Nat.eq_of_mul_eq_mul_right hdQ_pos hprod
    have hx₂_orb : fp P₂ ∈ MulAction.orbit Hbar (fp P₀) := by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Hbar P₀ P₂
      exact ⟨g, by change g.1 • fp P₀ = fp P₂; rw [← hfp_smul g P₀, hg]⟩
    obtain ⟨H', hH'le, hH'idx, k₀, P_gl, hk₀_ne, hconj_k₀⟩ :=
      exists_subfield_conj_of_parabolic_params p hH hx_ne (hfp P₀) (hfp P₂) hm_pos
        (hSyl_card P₀) (hSyl_card P₂) hd_pos hd_cases (hnp_eq' ▸ hHbar_card_eq)
        hN_card_eq horb_card_eq hx₂_orb
    exact ⟨H', hH'le, hH'idx, Or.inr ⟨k₀, P_gl, hk₀_ne, hconj_k₀⟩⟩

/-- **Dickson / Larsen–Pink index-`≤ 60` dichotomy for `SL(2, k)`**: over any finite field `k`
of odd characteristic, every proper subgroup `H < SL(2, k)` admits a subgroup `H' ≤ H` of index
`H'.relIndex H ≤ 60` such that either:
1. `H'` is conjugate in `SL(2, AlgebraicClosure k)` to a subgroup of `TauCeti.SL2Borel`; or
2. `H'` is conjugate in `GL(2, k)` to a subgroup of `SL(2, k₀)` for a proper subfield `k₀ < k`. -/
theorem exists_subgroup_index_le_sixty_borel_or_subfield {k : Type*} [Field k] [Finite k]
    [NeZero (2 : k)] {H : Subgroup SL(2, k)} (hH : H ≠ ⊤) :
    ∃ H' : Subgroup SL(2, k), H' ≤ H ∧ H'.relIndex H ≤ 60 ∧
      ((∃ P : SL(2, AlgebraicClosure k),
          ∀ h ∈ H', P * map (algebraMap k (AlgebraicClosure k)) h * P⁻¹ ∈
            TauCeti.SL2Borel (AlgebraicClosure k)) ∨
        (∃ (k₀ : Subfield k) (P : GL (Fin 2) k), k₀ ≠ ⊤ ∧
          ∀ h ∈ H', ∀ i j : Fin 2,
            (conjGL P h : Matrix (Fin 2) (Fin 2) k) i j ∈ k₀)) := by
  classical
  let L := AlgebraicClosure k
  let ιPSL : PSL(2, k) →* PSL(2, L) := TauCeti.SpecialLinear.projectiveMap 2 (algebraMap k L)
  have hιPSL_inj : Function.Injective ιPSL := projectiveMap_injective_of_field (algebraMap k L)
  let π := QuotientGroup.mk' (Subgroup.center SL(2, k))
  let Hbar : Subgroup PSL(2, k) := H.map π
  have _ : Fintype k := Fintype.ofFinite k
  have _ : Fintype Hbar := Fintype.ofFinite Hbar
  have h2L : NeZero (2 : L) := ⟨by
    intro h0
    have : algebraMap k L (2 : k) = algebraMap k L 0 := by rw [map_ofNat, map_zero]; exact h0
    exact NeZero.ne (2 : k) ((algebraMap k L).injective this)⟩
  by_cases hHbar_le60 : Nat.card Hbar ≤ 60
  · exact dickson_done_le60 hHbar_le60
  have hpar_iff_alg : ∀ g : PSL(2, k),
      Matrix.ProjectiveSpecialLinearGroup.IsParabolic (ιPSL g) ↔
        Matrix.ProjectiveSpecialLinearGroup.IsParabolic g := by
    intro g
    obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
    rw [TauCeti.SpecialLinear.projectiveMap_mk]
    by_cases hM1 : (M : PSL(2, k)) = 1
    · have hι1 : (map (algebraMap k L) M : PSL(2, L)) = 1 := by
        rw [← TauCeti.SpecialLinear.projectiveMap_mk, hM1, map_one]
      rw [hM1, hι1]
      exact ⟨fun h ↦ (h.ne_one rfl).elim, fun h ↦ (h.ne_one rfl).elim⟩
    · have hι1 : (map (algebraMap k L) M : PSL(2, L)) ≠ 1 := fun h ↦
        hM1 (hιPSL_inj (by rw [TauCeti.SpecialLinear.projectiveMap_mk, map_one]; exact h))
      have htr_map : ((map (algebraMap k L) M : SL(2, L)) : Matrix (Fin 2) (Fin 2) L).trace =
          algebraMap k L (M : Matrix (Fin 2) (Fin 2) k).trace := by
        simp [Matrix.trace_fin_two, map_apply_coe]
      constructor
      · intro hp
        have hsq : ((map (algebraMap k L) M : SL(2, L)) :
            Matrix (Fin 2) (Fin 2) L).trace ^ 2 = 4 := by
          have h := (Matrix.ProjectiveSpecialLinearGroup.isParabolic_mk_iff _).mp hp
          rw [Matrix.GeneralLinearGroup.IsParabolic, Matrix.IsParabolic,
            Matrix.discr_fin_two] at h
          simp only [coe_GL_coe_matrix] at h
          linear_combination h.2 + 4 * (map (algebraMap k L) M).det_coe
        rw [htr_map, ← map_pow, show (4 : L) = algebraMap k L 4 by rw [map_ofNat]] at hsq
        exact (Matrix.ProjectiveSpecialLinearGroup.eq_one_or_isParabolic_of_trace_sq_eq_four
          ((algebraMap k L).injective hsq)).resolve_left hM1
      · intro hp
        have hsq : (M : Matrix (Fin 2) (Fin 2) k).trace ^ 2 = 4 := by
          have h := (Matrix.ProjectiveSpecialLinearGroup.isParabolic_mk_iff _).mp hp
          rw [Matrix.GeneralLinearGroup.IsParabolic, Matrix.IsParabolic,
            Matrix.discr_fin_two] at h
          simp only [coe_GL_coe_matrix] at h
          linear_combination h.2 + 4 * M.det_coe
        have hsqL : ((map (algebraMap k L) M : SL(2, L)) :
            Matrix (Fin 2) (Fin 2) L).trace ^ 2 = 4 := by
          rw [htr_map, ← map_pow, hsq, map_ofNat]
        exact (Matrix.ProjectiveSpecialLinearGroup.eq_one_or_isParabolic_of_trace_sq_eq_four
          hsqL).resolve_left hι1
  set p := ringChar k
  have hp : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have _ : CharP k p := ringChar.charP k
  by_cases hp_dvd : p ∣ Nat.card Hbar
  · exact dickson_case_p_dvd hH p hp_dvd hpar_iff_alg
  · let S : Set (OnePoint L) := { x : OnePoint L | ∃ g : Hbar, g ≠ 1 ∧ ιPSL g.1 • x = x }
    have hS_fin : S.Finite := by
      let _ : MulAction Hbar (OnePoint L) := dicksonAlgAction k H
      have hsub : S ⊆ ⋃ g ∈ ({ g : Hbar | g ≠ 1 } : Set Hbar),
          MulAction.fixedBy (OnePoint L) g := by
        intro x ⟨g, hg1, hgx⟩; exact Set.mem_biUnion hg1 hgx
      refine Set.Finite.subset (Set.Finite.biUnion (Set.toFinite _) fun g hg ↦ ?_) hsub
      have hιg_ne1 : ιPSL g.1 ≠ 1 := fun h ↦
        hg (Subtype.ext (hιPSL_inj (h.trans (map_one ιPSL).symm)))
      have hpair := natCard_fixedBy_eq_one_or_two_algClosed hιg_ne1
      have hcard_pos : 0 < Nat.card (MulAction.fixedBy (OnePoint L) (ιPSL g.1)) := by
        by_cases hp : Matrix.ProjectiveSpecialLinearGroup.IsParabolic (ιPSL g.1)
        · rw [hpair.1 hp]; omega
        · rw [hpair.2 hp]; omega
      exact Set.finite_of_ncard_pos (by rwa [← Nat.card_coe_set_eq])
    let _ : Finite S := hS_fin.to_subtype
    let _ : MulAction Hbar S :=
      { smul := fun g x ↦ ⟨ιPSL g.1 • x.1, by
          obtain ⟨h, hh1, hhx⟩ := x.2
          refine ⟨g * h * g⁻¹, fun h1 ↦ hh1 (by
            calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
              _ = 1 := by rw [h1]; group), ?_⟩
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_smul,
            inv_smul_smul, hhx]⟩
        one_smul := fun x ↦ Subtype.ext (by change ιPSL (1 : Hbar).1 • x.1 = x.1; simp)
        mul_smul := fun g₁ g₂ x ↦ Subtype.ext (by
          change ιPSL (g₁ * g₂ : Hbar).1 • x.1 = ιPSL g₁.1 • ιPSL g₂.1 • x.1
          simp [mul_smul]) }
    have hS_fixedBy_card : ∀ g : Hbar, g ≠ 1 →
        Nat.card (MulAction.fixedBy S g) =
          Nat.card (MulAction.fixedBy (OnePoint L) (ιPSL g.1)) := by
      intro g hg1
      refine Nat.card_congr (Equiv.ofBijective
        (fun x : MulAction.fixedBy S g ↦
          (⟨x.1.1, congrArg Subtype.val x.2⟩ : MulAction.fixedBy (OnePoint L) (ιPSL g.1)))
        ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg
          (fun z : MulAction.fixedBy (OnePoint L) (ιPSL g.1) ↦ z.1) h)),
         fun ⟨x, hx⟩ ↦ ⟨⟨⟨x, g, hg1, hx⟩, Subtype.ext hx⟩, rfl⟩⟩)
    have hno_par : ∀ g : Hbar, g ≠ 1 → ¬ Matrix.ProjectiveSpecialLinearGroup.IsParabolic g.1 := by
      intro g hg1 hpar
      have hgp : g ^ p = 1 := Subtype.ext (orderOf_parabolic_eq_char p hpar)
      have hord : orderOf g = p :=
        (Nat.Prime.dvd_iff_eq hp.1 (mt orderOf_eq_one_iff.mp hg1)).mp
          (orderOf_dvd_of_pow_eq_one hgp) |>.symm
      have hdvd : p ∣ Nat.card Hbar := by
        rw [← hord, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      exact hp_dvd hdvd
    have hS_fix2 : ∀ g : Hbar, g ≠ 1 → Nat.card (MulAction.fixedBy S g) = 2 := by
      intro g hg1
      rw [hS_fixedBy_card g hg1]
      have hι_ne : ιPSL g.1 ≠ 1 := fun h ↦
        hg1 (Subtype.ext (hιPSL_inj (h.trans (map_one ιPSL).symm)))
      exact (natCard_fixedBy_eq_one_or_two_algClosed hι_ne).2
        (mt (hpar_iff_alg g.1).mp (hno_par g hg1))
    have hS_act : ∀ x : S, ∃ g : Hbar, g ≠ 1 ∧ g • x = x := fun x ↦ by
      obtain ⟨g, hg1, hgx⟩ := x.2
      exact ⟨g, hg1, Subtype.ext hgx⟩
    rcases exists_stab_index_le_two_or_card_le_sixty_of_fixedBy_two hS_fix2 hS_act with
        hle60 | ⟨x, hidx2⟩
    · exact dickson_done_le60 (by rw [Nat.card_eq_fintype_card]; exact hle60)
    · let _ : MulAction Hbar (OnePoint L) := dicksonAlgAction k H
      have hstab_eq : MulAction.stabilizer Hbar x = MulAction.stabilizer Hbar x.1 := by
        ext g; exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
      rw [hstab_eq] at hidx2
      exact dickson_done_stab x.1 (hidx2.trans (by decide))

/-- Uniform `SL(2, AlgebraicClosure k)`-conjugation form of the Dickson / Larsen–Pink dichotomy:
every proper subgroup `H < SL(2, k)` over a finite field `k` of odd characteristic contains a
subgroup `H' ≤ H` of index `H'.relIndex H ≤ 60` such that there exists
`P ∈ SL(2, AlgebraicClosure k)` conjugating `H'` either into `TauCeti.SL2Borel (AlgebraicClosure k)`
or into matrices with entries in the image of a proper subfield `k₀ < k`. -/
theorem exists_subgroup_index_le_sixty_conj_sl2_algClosure {k : Type*} [Field k] [Finite k]
    [NeZero (2 : k)] {H : Subgroup SL(2, k)} (hH : H ≠ ⊤) :
    ∃ H' : Subgroup SL(2, k), H' ≤ H ∧ H'.relIndex H ≤ 60 ∧
      ∃ P : SL(2, AlgebraicClosure k),
        (∀ h ∈ H', P * map (algebraMap k (AlgebraicClosure k)) h * P⁻¹ ∈
          TauCeti.SL2Borel (AlgebraicClosure k)) ∨
        (∃ k₀ : Subfield k, k₀ ≠ ⊤ ∧
          ∀ h ∈ H', ∀ i j : Fin 2,
            ((P * map (algebraMap k (AlgebraicClosure k)) h * P⁻¹ :
              SL(2, AlgebraicClosure k)) :
              Matrix (Fin 2) (Fin 2) (AlgebraicClosure k)) i j ∈
              k₀.map (algebraMap k (AlgebraicClosure k))) := by
  let L := AlgebraicClosure k
  obtain ⟨H', hH'le, hH'idx, hdisj⟩ := exists_subgroup_index_le_sixty_borel_or_subfield hH
  refine ⟨H', hH'le, hH'idx, ?_⟩
  rcases hdisj with ⟨P, hBorel⟩ | ⟨k₀, P_gl, hk₀_ne, hSubf⟩
  · exact ⟨P, Or.inl hBorel⟩
  · set d : L := algebraMap k L (P_gl : Matrix (Fin 2) (Fin 2) k).det
    have hd_ne : d ≠ 0 := by
      have hne : (P_gl : Matrix (Fin 2) (Fin 2) k).det ≠ 0 :=
        (Matrix.isUnit_iff_isUnit_det _).mp P_gl.isUnit |>.ne_zero
      exact (map_ne_zero (algebraMap k L)).mpr hne
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq d zero_lt_two
    have hr_ne : r ≠ 0 := fun h0 ↦ hd_ne (by rw [← hr, h0, zero_pow (by decide)])
    let P_mat : Matrix (Fin 2) (Fin 2) L :=
      r⁻¹ • (algebraMap k L).mapMatrix (P_gl : Matrix (Fin 2) (Fin 2) k)
    have hP_det : P_mat.det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det, inv_pow, hr]
      exact inv_mul_cancel₀ hd_ne
    let P : SL(2, L) := ⟨P_mat, hP_det⟩
    have hP_inv_mat : ((P⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) =
        r • (algebraMap k L).mapMatrix
          (((P_gl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)) := by
      have hmul : P_mat * (r • (algebraMap k L).mapMatrix
          (((P_gl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k))) = 1 := by
        dsimp only [P_mat]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr_ne, one_smul,
          ← map_mul ((algebraMap k L).mapMatrix), Units.mul_inv P_gl, map_one]
      have h1 : ((P⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) * P_mat = 1 := by
        change ((P⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) *
          ((P : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) = 1
        rw [← coe_mul, inv_mul_cancel, coe_one]
      calc ((P⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L)
          = ((P⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) * 1 := (Matrix.mul_one _).symm
        _ = ((P⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) * (P_mat * _) := by rw [hmul]
        _ = (((P⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) * P_mat) * _ :=
            (Matrix.mul_assoc _ _ _).symm
        _ = _ := by rw [h1, Matrix.one_mul]
    refine ⟨P, Or.inr ⟨k₀, hk₀_ne, fun h hh i j ↦ ?_⟩⟩
    have hconj_eq : ((P * map (algebraMap k L) h * P⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) =
        (algebraMap k L).mapMatrix (conjGL P_gl h : Matrix (Fin 2) (Fin 2) k) := by
      rw [coe_mul, coe_mul, hP_inv_mat]
      change P_mat * (algebraMap k L).mapMatrix (h : Matrix (Fin 2) (Fin 2) k) *
          (r • (algebraMap k L).mapMatrix
            (((P_gl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k))) = _
      dsimp only [P_mat]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hr_ne,
        one_smul, ← map_mul ((algebraMap k L).mapMatrix), ← map_mul ((algebraMap k L).mapMatrix),
        coe_conjGL]
    rw [hconj_eq]
    exact ⟨(conjGL P_gl h : Matrix (Fin 2) (Fin 2) k) i j, hSubf h hh i j, rfl⟩

end DicksonDichotomy

end Matrix.SpecialLinearGroup

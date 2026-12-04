/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.FlattenedChart
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.LocalW4sPatch
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ChartSeqPullback
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables

import PaperLib.Analysis.PDE.MongeAmpere.Sb.DiffeoShift
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Boundary-Chart Schur `W^{4,s}` Patch (`exists_boundary_w4s_patch`)

This module establishes the boundary local `W^{4,s}` compactness/Cauchy patch around any
boundary point `x₀ ∈ frontier Ω` of a uniformly convex `C⁵` domain `Ω ⊆ ℝ^{m+1}`:

1. Pulls back `(u_seq k)` and `g_k` to the flattened half-ball `W_flat = halfBallOpen m (c.R / 4)`
   via a `C⁵` `GraphBoundaryChart`, transferring `W^{2,s}(W_amb)` bounds and Cauchy convergence of
   `g_k` and tangential shifts `shiftDir2 (S_t q).X (S_t p).X (u_seq k)` via `Wkp.compL`.
2. Recovers `Dir2Seq W_flat s σ P₁` for all non-`(0, 0)` second partials via order-4 symmetry,
   then solves for `∂_{00} (u_seq k ∘ c.Φ)` via the Schur identity `entry_zero_zero_eq_schur`
   on `P₁`, upgrades off-diagonal `(0, j.succ)` / `(i.succ, 0)` partials to `Set.univ`, and
   re-applies Schur on `Set.univ` to place ALL `(p, q)` in `Dir2Seq W_flat s σ Set.univ`.
3. Assembles `W^{4,s}(W_flat)` via `exists_wkp4_of_dir2Seq` and pushes forward to
   `W_amb = (c.Φ '' ball 0 (c.R / 4)) ∩ Ω` via `Wkp.compL`.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass det_mongeAmpereHessian
  exists_shift_deriv_bound mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_isSymm
  shiftDir1 shiftDir1_def shiftDir2 shiftDir2_def shiftDir2Ext shiftDir2Ext_deriv_bound
  shiftDir2Ext_eqOn_open)
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.MongeAmpere

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))


section BoundaryPatch

private lemma upgrade_dir2Seq_P1_to_univ {m : ℕ} {W_flat : Opens (Euc m)}
    {s : ℝ≥0∞} [Fact (1 ≤ s)] {σ : ℕ → ℕ} {v_seq : ℕ → Euc m → ℝ}
    (hv_cd : ∀ k, ContDiffOn ℝ 4 (v_seq k) W_flat)
    {M_v3 C_sh_flat M_v_P1 C_v_P1 M_v00_P1 C_v00_P1 M_v_U1 C_v_U1 : ℝ}
    (hMvU1_nn : 0 ≤ M_v_U1) (hCvU1_nn : 0 ≤ C_v_U1)
    (hMv3_P1 : M_v3 ≤ M_v_P1) (hMv_P1_U1 : M_v_P1 ≤ M_v_U1)
    (hCsh_P1 : C_sh_flat ≤ C_v_P1) (hCv_P1_U1 : C_v_P1 ≤ C_v_U1)
    (hCv00_U1 : C_v00_P1 ≤ C_v_U1)
    (hv_P1 : ∀ p q : Fin (m + 1),
      (p, q) ∈ ({pq : Fin (m + 1) × Fin (m + 1) | pq.1 ≠ 0 ∨ pq.2 ≠ 0}) →
        Dir2Seq W_flat s σ {pq : Fin (m + 1) × Fin (m + 1) | pq.1 ≠ 0 ∨ pq.2 ≠ 0}
          M_v_P1 C_v_P1
          (fun k z ↦ iteratedFDeriv ℝ 2 (v_seq k) z ![eBasis m p, eBasis m q]))
    (hv00_P1 : Dir2Seq W_flat s σ
      {pq : Fin (m + 1) × Fin (m + 1) | pq.1 ≠ 0 ∨ pq.2 ≠ 0} M_v00_P1 C_v00_P1
      (fun k z ↦ iteratedFDeriv ℝ 2 (v_seq k) z ![eBasis m 0, eBasis m 0]))
    (hsh_dir : ∀ p q : Fin m, Dir2Seq W_flat s σ Set.univ M_v3 C_sh_flat
      (fun k z ↦ iteratedFDeriv ℝ 2 (v_seq k) z ![eBasis m p.succ, eBasis m q.succ])) :
    ∀ p q : Fin (m + 1),
      (p, q) ∈ ({pq : Fin (m + 1) × Fin (m + 1) | pq.1 ≠ 0 ∨ pq.2 ≠ 0}) →
        Dir2Seq W_flat s σ Set.univ M_v_U1 C_v_U1
          (fun k z ↦ iteratedFDeriv ℝ 2 (v_seq k) z ![eBasis m p, eBasis m q]) := by
  intro p q hpq
  rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨q', rfl⟩
  · rcases hpq with h | h <;> exact absurd rfl h
  · refine
      { c1_nonneg := hMvU1_nn
        c2_nonneg := hCvU1_nn
        contDiff := (hv_P1 0 q'.succ hpq).contDiff
        c1_bound := fun k i hi z hz ↦
          ((hv_P1 0 q'.succ hpq).c1_bound k i hi z hz).trans hMv_P1_U1
        c1_cauchy := (hv_P1 0 q'.succ hpq).c1_cauchy
        lp_dir := fun cd _ ↦ ?_ }
    rcases eq_or_ne (cd.1, cd.2) (0, 0) with hcd0 | hcd1
    · obtain ⟨F, hF_ae, hF_n, hF_c⟩ := hv00_P1.lp_dir (0, q'.succ) (Or.inr (Fin.succ_ne_zero q'))
      refine ⟨F, fun k ↦ ?_, fun k ↦ (hF_n k).trans hCv00_U1, hF_c⟩
      filter_upwards [hF_ae k, ae_restrict_mem W_flat.isOpen.measurableSet] with z hzF hz
      rw [hzF, ← iteratedFDeriv_four_eq_two_iterated W_flat.isOpen (hv_cd k) hz,
        ← iteratedFDeriv_four_eq_two_iterated W_flat.isOpen (hv_cd k) hz]
      have hc0 : cd.1 = 0 := congrArg Prod.fst hcd0
      have hd0 : cd.2 = 0 := congrArg Prod.snd hcd0
      rw [hc0, hd0]
      exact iteratedFDeriv_four_swap_pair W_flat.isOpen (hv_cd k) hz _ _ _ _
    · have hmemP1 : cd ∈ ({pq : Fin (m + 1) × Fin (m + 1) | pq.1 ≠ 0 ∨ pq.2 ≠ 0}) := by
        by_contra hnot
        apply hcd1
        exact Prod.ext (not_not.1 (not_or.1 hnot).1) (not_not.1 (not_or.1 hnot).2)
      obtain ⟨F, hF_ae, hF_n, hF_c⟩ := (hv_P1 0 q'.succ hpq).lp_dir cd hmemP1
      exact ⟨F, hF_ae, fun k ↦ (hF_n k).trans hCv_P1_U1, hF_c⟩
  · refine
      { c1_nonneg := hMvU1_nn
        c2_nonneg := hCvU1_nn
        contDiff := (hv_P1 p'.succ 0 hpq).contDiff
        c1_bound := fun k i hi z hz ↦
          ((hv_P1 p'.succ 0 hpq).c1_bound k i hi z hz).trans hMv_P1_U1
        c1_cauchy := (hv_P1 p'.succ 0 hpq).c1_cauchy
        lp_dir := fun cd _ ↦ ?_ }
    rcases eq_or_ne (cd.1, cd.2) (0, 0) with hcd0 | hcd1
    · obtain ⟨F, hF_ae, hF_n, hF_c⟩ := hv00_P1.lp_dir (p'.succ, 0) (Or.inl (Fin.succ_ne_zero p'))
      refine ⟨F, fun k ↦ ?_, fun k ↦ (hF_n k).trans hCv00_U1, hF_c⟩
      filter_upwards [hF_ae k, ae_restrict_mem W_flat.isOpen.measurableSet] with z hzF hz
      rw [hzF, ← iteratedFDeriv_four_eq_two_iterated W_flat.isOpen (hv_cd k) hz,
        ← iteratedFDeriv_four_eq_two_iterated W_flat.isOpen (hv_cd k) hz]
      have hc0 : cd.1 = 0 := congrArg Prod.fst hcd0
      have hd0 : cd.2 = 0 := congrArg Prod.snd hcd0
      rw [hc0, hd0]
      exact iteratedFDeriv_four_swap_pair W_flat.isOpen (hv_cd k) hz _ _ _ _
    · have hmemP1 : cd ∈ ({pq : Fin (m + 1) × Fin (m + 1) | pq.1 ≠ 0 ∨ pq.2 ≠ 0}) := by
        by_contra hnot
        apply hcd1
        exact Prod.ext (not_not.1 (not_or.1 hnot).1) (not_not.1 (not_or.1 hnot).2)
      obtain ⟨F, hF_ae, hF_n, hF_c⟩ := (hv_P1 p'.succ 0 hpq).lp_dir cd hmemP1
      exact ⟨F, hF_ae, fun k ↦ (hF_n k).trans hCv_P1_U1, hF_c⟩
  · exact (hsh_dir p' q').weaken (hMv3_P1.trans hMv_P1_U1) (hCsh_P1.trans hCv_P1_U1)

private lemma boundary_schur_w4s_step {m : ℕ} {W_flat : Opens (Euc m)}
    (hWf_bdd : Bornology.IsBounded (W_flat : Set (Euc m)))
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {M_v3 C_sh_flat M_L C_L M_det C_det c_bt : ℝ}
    (hMv3_nn : 0 ≤ M_v3) (hCsh_flat_nn : 0 ≤ C_sh_flat)
    (hML_nn : 0 ≤ M_L) (hCL_nn : 0 ≤ C_L)
    (hMdet_nn : 0 ≤ M_det) (hCdet_nn : 0 ≤ C_det) (hc_bt_pos : 0 < c_bt) :
    ∃ C_v4 : ℝ, 0 < C_v4 ∧
      ∀ {σ : ℕ → ℕ} {v_seq : ℕ → Euc m → ℝ}
        {M_k : ℕ → Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {L_seq : Fin (m + 1) → Fin (m + 1) → ℕ → Euc m → ℝ},
        (∀ k, ContDiffOn ℝ 4 (v_seq k) W_flat) →
        (∀ k, ∀ j ≤ 3, ∀ z ∈ (W_flat : Set (Euc m)),
          ‖iteratedFDeriv ℝ j (v_seq k) z‖ ≤ M_v3) →
        (∀ j ≤ 3, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j' ≥ N,
          ∀ z ∈ (W_flat : Set (Euc m)),
            ‖iteratedFDeriv ℝ j (v_seq (σ k)) z - iteratedFDeriv ℝ j (v_seq (σ j')) z‖ ≤ ε) →
        Dir2Seq W_flat s σ Set.univ M_det C_det (fun k z ↦ (M_k k z).det) →
        (∀ p q : Fin (m + 1), Dir2Seq W_flat s σ Set.univ M_L C_L (L_seq p q)) →
        (∀ p q : Fin m, Dir2Seq W_flat s σ Set.univ M_v3 C_sh_flat
          (fun k z ↦ iteratedFDeriv ℝ 2 (v_seq k) z ![eBasis m p.succ, eBasis m q.succ])) →
        (∀ k a b z, z ∈ (W_flat : Set (Euc m)) →
          M_k k z a b = iteratedFDeriv ℝ 2 (v_seq k) z ![eBasis m a, eBasis m b] -
            L_seq a b k z) →
        (∀ k z, z ∈ (W_flat : Set (Euc m)) → (M_k k z).IsSymm) →
        (∀ k z, z ∈ (W_flat : Set (Euc m)) → c_bt ≤ (blockTan (M_k k z)).det) →
        ∃ v_lp : ℕ → Wkp volume W_flat s 4,
          (∀ k, (Wkp.value 4 (v_lp k) : Euc m → ℝ)
            =ᵐ[volume.restrict (W_flat : Set (Euc m))] v_seq k) ∧
          (∀ k, ‖v_lp k‖ ≤ C_v4) ∧
          CauchySeq (fun k ↦ v_lp (σ k)) := by
  let M_tan : ℝ := M_v3 + M_L
  let C_tan : ℝ := C_sh_flat + C_L
  let P₁ : Set (Fin (m + 1) × Fin (m + 1)) := {pq | pq.1 ≠ 0 ∨ pq.2 ≠ 0}
  let M_v_P1 : ℝ := max M_v3 M_tan
  let C_v_P1 : ℝ := max C_sh_flat C_tan
  have hMvP1_nn : 0 ≤ M_v_P1 := le_max_of_le_left hMv3_nn
  have hCvP1_nn : 0 ≤ C_v_P1 := le_max_of_le_left hCsh_flat_nn
  let M_M_P1 : ℝ := M_v_P1 + M_L
  let C_M_P1 : ℝ := C_v_P1 + C_L
  have hMM_P1_nn : 0 ≤ M_M_P1 := add_nonneg hMvP1_nn hML_nn
  have hCM_P1_nn : 0 ≤ C_M_P1 := add_nonneg hCvP1_nn hCL_nn
  obtain ⟨M_bt_det_P1, C_bt_det_P1, hMbtd_P1, hCbtd_P1, hbtd_P1⟩ :=
    Dir2Seq.matrixDet hWf_bdd hs_top P₁ (fun _ _ ↦ hMM_P1_nn) (fun _ _ ↦ hCM_P1_nn)
  have hex_adj_P1 : ∀ i j : Fin m, ∃ Ma Ca : ℝ, 0 ≤ Ma ∧ 0 ≤ Ca ∧
      ∀ {σ' : ℕ → ℕ} {A : ℕ → Euc m → Matrix (Fin m) (Fin m) ℝ},
        (∀ r c' : Fin m, Dir2Seq W_flat s σ' P₁ M_M_P1 C_M_P1 (fun k x ↦ A k x r c')) →
        Dir2Seq W_flat s σ' P₁ Ma Ca (fun k x ↦ (A k x).adjugate i j) := fun i j ↦
    Dir2Seq.matrixAdjugate hWf_bdd hs_top P₁ (fun _ _ ↦ hMM_P1_nn) (fun _ _ ↦ hCM_P1_nn) i j
  choose Ma_P1 Ca_P1 hMa_P1 hCa_P1 hadj_entry_P1 using hex_adj_P1
  let M_adjS_P1 : ℝ := ∑ i : Fin m, ∑ j : Fin m, Ma_P1 i j
  let C_adjS_P1 : ℝ := ∑ i : Fin m, ∑ j : Fin m, Ca_P1 i j
  have hMadjS_P1 : 0 ≤ M_adjS_P1 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hMa_P1 i j
  have hCadjS_P1 : 0 ≤ C_adjS_P1 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCa_P1 i j
  obtain ⟨M_bo1_P1, C_bo1_P1, hMbo1_P1, hCbo1_P1, hbo1_P1⟩ := Dir2Seq.mul hWf_bdd hs_top P₁
    hMM_P1_nn hCM_P1_nn hMadjS_P1 hCadjS_P1
  obtain ⟨M_bo2_P1, C_bo2_P1, hMbo2_P1, hCbo2_P1, hbo2_P1⟩ := Dir2Seq.mul hWf_bdd hs_top P₁
    hMbo1_P1 hCbo1_P1 hMM_P1_nn hCM_P1_nn
  let M_num_P1 : ℝ := M_det + ((m : ℝ) * (m : ℝ)) * M_bo2_P1
  let C_num_P1 : ℝ := C_det + ((m : ℝ) * (m : ℝ)) * C_bo2_P1
  have hMnum_P1 : 0 ≤ M_num_P1 := add_nonneg hMdet_nn (by positivity)
  have hCnum_P1 : 0 ≤ C_num_P1 := add_nonneg hCdet_nn (by positivity)
  obtain ⟨M_M00_P1, C_M00_P1, hMM00_P1, hCM00_P1, hdiv_P1⟩ := Dir2Seq.div hWf_bdd hs_top P₁
    hMnum_P1 hCnum_P1 hMbtd_P1 hCbtd_P1 hc_bt_pos
  let M_v00_P1 : ℝ := M_M00_P1 + M_L
  let C_v00_P1 : ℝ := C_M00_P1 + C_L
  let M_v_U1 : ℝ := max M_v_P1 M_v00_P1
  let C_v_U1 : ℝ := max C_v_P1 C_v00_P1
  have hMvU1_nn : 0 ≤ M_v_U1 := le_max_of_le_left hMvP1_nn
  have hCvU1_nn : 0 ≤ C_v_U1 := le_max_of_le_left hCvP1_nn
  let M_M_U : ℝ := M_v_U1 + M_L
  let C_M_U : ℝ := C_v_U1 + C_L
  have hMM_U_nn : 0 ≤ M_M_U := add_nonneg hMvU1_nn hML_nn
  have hCM_U_nn : 0 ≤ C_M_U := add_nonneg hCvU1_nn hCL_nn
  obtain ⟨M_bt_det_U, C_bt_det_U, hMbtd_U, hCbtd_U, hbtd_U⟩ :=
    Dir2Seq.matrixDet hWf_bdd hs_top Set.univ (fun _ _ ↦ hMM_U_nn) (fun _ _ ↦ hCM_U_nn)
  have hex_adj_U : ∀ i j : Fin m, ∃ Ma Ca : ℝ, 0 ≤ Ma ∧ 0 ≤ Ca ∧
      ∀ {σ' : ℕ → ℕ} {A : ℕ → Euc m → Matrix (Fin m) (Fin m) ℝ},
        (∀ r c' : Fin m, Dir2Seq W_flat s σ' Set.univ M_M_U C_M_U (fun k x ↦ A k x r c')) →
        Dir2Seq W_flat s σ' Set.univ Ma Ca (fun k x ↦ (A k x).adjugate i j) := fun i j ↦
    Dir2Seq.matrixAdjugate hWf_bdd hs_top Set.univ (fun _ _ ↦ hMM_U_nn)
      (fun _ _ ↦ hCM_U_nn) i j
  choose Ma_U Ca_U hMa_U hCa_U hadj_entry_U using hex_adj_U
  let M_adjS_U : ℝ := ∑ i : Fin m, ∑ j : Fin m, Ma_U i j
  let C_adjS_U : ℝ := ∑ i : Fin m, ∑ j : Fin m, Ca_U i j
  have hMadjS_U : 0 ≤ M_adjS_U :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hMa_U i j
  have hCadjS_U : 0 ≤ C_adjS_U :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCa_U i j
  obtain ⟨M_bo1_U, C_bo1_U, hMbo1_U, hCbo1_U, hbo1_U⟩ := Dir2Seq.mul hWf_bdd hs_top Set.univ
    hMM_U_nn hCM_U_nn hMadjS_U hCadjS_U
  obtain ⟨M_bo2_U, C_bo2_U, hMbo2_U, hCbo2_U, hbo2_U⟩ := Dir2Seq.mul hWf_bdd hs_top Set.univ
    hMbo1_U hCbo1_U hMM_U_nn hCM_U_nn
  let M_num_U : ℝ := M_det + ((m : ℝ) * (m : ℝ)) * M_bo2_U
  let C_num_U : ℝ := C_det + ((m : ℝ) * (m : ℝ)) * C_bo2_U
  have hMnum_U : 0 ≤ M_num_U := add_nonneg hMdet_nn (by positivity)
  have hCnum_U : 0 ≤ C_num_U := add_nonneg hCdet_nn (by positivity)
  obtain ⟨M_M00_U, C_M00_U, hMM00_U, hCM00_U, hdiv_U⟩ := Dir2Seq.div hWf_bdd hs_top Set.univ
    hMnum_U hCnum_U hMbtd_U hCbtd_U hc_bt_pos
  let M_v00_U : ℝ := M_M00_U + M_L
  let C_v00_U : ℝ := C_M00_U + C_L
  let M_all : ℝ := max M_v_U1 M_v00_U
  let C_all : ℝ := max C_v_U1 C_v00_U
  have hMall_nn : 0 ≤ M_all := le_max_of_le_left hMvU1_nn
  have hCall_nn : 0 ≤ C_all := le_max_of_le_left hCvU1_nn
  obtain ⟨C_v4, hCv4_pos, hw4⟩ :=
    exists_wkp4_of_dir2Seq hWf_bdd hs_top hMv3_nn hMall_nn hCall_nn
  refine ⟨C_v4, hCv4_pos, fun {σ v_seq M_k L_seq} hv_cd hv_b3 hv_c3 hdet_dir hL_dir hsh_dir
      hM_eq hM_symm hbt_low ↦ ?_⟩
  have hv_P1 : ∀ p q : Fin (m + 1), (p, q) ∈ P₁ → Dir2Seq W_flat s σ P₁ M_v_P1 C_v_P1
      (fun k z ↦ iteratedFDeriv ℝ 2 (v_seq k) z ![eBasis m p, eBasis m q]) := by
    intro p q hpq
    refine
      { c1_nonneg := hMvP1_nn
        c2_nonneg := hCvP1_nn
        contDiff := fun k z hz ↦ ?_
        c1_bound := fun k i hi z hz ↦ ?_
        c1_cauchy := fun i hi ε hε ↦ ?_
        lp_dir := fun cd hcd ↦ ?_ }
    · let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc m) ℝ
        ![eBasis m p, eBasis m q]
      exact (ev.contDiff.contDiffAt.comp z (((hv_cd k).contDiffAt
        (W_flat.isOpen.mem_nhds hz)).iteratedFDeriv_right (m := 2) (by norm_num))).contDiffWithinAt
    · let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc m) ℝ
        ![eBasis m p, eBasis m q]
      have hcd2 : ContDiffAt ℝ i (iteratedFDeriv ℝ 2 (v_seq k)) z :=
        ((hv_cd k).contDiffAt (W_flat.isOpen.mem_nhds hz)).iteratedFDeriv_right
          (by exact_mod_cast (by omega : i + 2 ≤ 4))
      change ‖iteratedFDeriv ℝ i (⇑ev ∘ iteratedFDeriv ℝ 2 (v_seq k)) z‖ ≤ M_v_P1
      rw [ev.iteratedFDeriv_comp_left hcd2 le_rfl]
      have hev_n : ‖ev‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
        have hle := T.le_opNorm ![eBasis m p, eBasis m q]
        refine hle.trans_eq ?_; simp [Fin.prod_univ_two, eBasis_def, PiLp.norm_single, mul_comm]
      calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq k)) z)‖
          ≤ ‖ev‖ * ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq k)) z‖ :=
              ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 2) (v_seq k) z‖ := by
              refine mul_le_mul hev_n ?_ (norm_nonneg _) zero_le_one
              rw [norm_iteratedFDeriv_iteratedFDeriv]
        _ = ‖iteratedFDeriv ℝ (i + 2) (v_seq k) z‖ := one_mul _
        _ ≤ M_v3 := hv_b3 k (i + 2) (by omega) z hz
        _ ≤ M_v_P1 := le_max_left _ _
    · obtain ⟨N, hN⟩ := hv_c3 (i + 2) (by omega) ε hε
      refine ⟨N, fun k hk j hj z hz ↦ ?_⟩
      let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc m) ℝ
        ![eBasis m p, eBasis m q]
      have hcd_k : ContDiffAt ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ k))) z :=
        ((hv_cd (σ k)).contDiffAt (W_flat.isOpen.mem_nhds hz)).iteratedFDeriv_right
          (by exact_mod_cast (by omega : i + 2 ≤ 4))
      have hcd_j : ContDiffAt ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ j))) z :=
        ((hv_cd (σ j)).contDiffAt (W_flat.isOpen.mem_nhds hz)).iteratedFDeriv_right
          (by exact_mod_cast (by omega : i + 2 ≤ 4))
      change ‖iteratedFDeriv ℝ i (⇑ev ∘ iteratedFDeriv ℝ 2 (v_seq (σ k))) z -
        iteratedFDeriv ℝ i (⇑ev ∘ iteratedFDeriv ℝ 2 (v_seq (σ j))) z‖ ≤ ε
      rw [ev.iteratedFDeriv_comp_left hcd_k le_rfl, ev.iteratedFDeriv_comp_left hcd_j le_rfl]
      have hsub_if : iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ k))) z -
          iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ j))) z =
          iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ k) - v_seq (σ j))) z := by
        have hif2 : iteratedFDeriv ℝ 2 (v_seq (σ k) - v_seq (σ j)) =ᶠ[𝓝 z]
            iteratedFDeriv ℝ 2 (v_seq (σ k)) - iteratedFDeriv ℝ 2 (v_seq (σ j)) := by
          filter_upwards [W_flat.isOpen.mem_nhds hz] with w hw
          exact iteratedFDeriv_sub_apply
            (((hv_cd (σ k)).of_le (by norm_num)).contDiffAt (W_flat.isOpen.mem_nhds hw))
            (((hv_cd (σ j)).of_le (by norm_num)).contDiffAt (W_flat.isOpen.mem_nhds hw))
        rw [(hif2.iteratedFDeriv ℝ i).eq_of_nhds, ← iteratedFDeriv_sub_apply hcd_k hcd_j]
      have hlin :
          ev.compContinuousMultilinearMap
              (iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ k))) z) -
          ev.compContinuousMultilinearMap
              (iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ j))) z) =
          ev.compContinuousMultilinearMap
            (iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ k) - v_seq (σ j))) z) := by
        ext w; simp [← hsub_if]
      rw [hlin]
      have hev_n : ‖ev‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
        have hle := T.le_opNorm ![eBasis m p, eBasis m q]
        refine hle.trans_eq ?_; simp [Fin.prod_univ_two, eBasis_def, PiLp.norm_single, mul_comm]
      have hsub_tot : iteratedFDeriv ℝ (i + 2) (v_seq (σ k) - v_seq (σ j)) z =
          iteratedFDeriv ℝ (i + 2) (v_seq (σ k)) z - iteratedFDeriv ℝ (i + 2) (v_seq (σ j)) z :=
        iteratedFDeriv_sub_apply
          (((hv_cd (σ k)).of_le (by exact_mod_cast (by omega : i + 2 ≤ 4))).contDiffAt
            (W_flat.isOpen.mem_nhds hz))
          (((hv_cd (σ j)).of_le (by exact_mod_cast (by omega : i + 2 ≤ 4))).contDiffAt
            (W_flat.isOpen.mem_nhds hz))
      calc ‖ev.compContinuousMultilinearMap
              (iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ k) - v_seq (σ j))) z)‖
          ≤ ‖ev‖ * ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ k) - v_seq (σ j))) z‖ :=
              ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 2) (v_seq (σ k) - v_seq (σ j)) z‖ := by
              refine mul_le_mul hev_n ?_ (norm_nonneg _) zero_le_one
              rw [norm_iteratedFDeriv_iteratedFDeriv]
        _ = ‖iteratedFDeriv ℝ (i + 2) (v_seq (σ k)) z -
              iteratedFDeriv ℝ (i + 2) (v_seq (σ j)) z‖ := by rw [one_mul, hsub_tot]
        _ ≤ ε := hN k hk j hj z hz
    · rcases Fin.eq_zero_or_eq_succ cd.1 with hc0 | ⟨c', hc'⟩ <;>
          rcases Fin.eq_zero_or_eq_succ cd.2 with hd0 | ⟨d', hd'⟩
      · rcases hcd with h | h <;> [exact absurd hc0 h; exact absurd hd0 h]
      · rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨q', rfl⟩
        · obtain ⟨p', hp'⟩ := Fin.eq_succ_of_ne_zero (hpq.resolve_right (not_not.2 rfl))
          subst hp'
          obtain ⟨F, hF_ae, hF_n, hF_c⟩ := (hsh_dir p' d').lp_dir (0, 0) (Set.mem_univ _)
          refine ⟨F, fun k ↦ ?_, fun k ↦ (hF_n k).trans (le_max_left _ _), hF_c⟩
          filter_upwards [hF_ae k, ae_restrict_mem W_flat.isOpen.measurableSet] with z hzF hz
          rw [hzF, ← iteratedFDeriv_four_eq_two_iterated W_flat.isOpen (hv_cd k) hz,
            ← iteratedFDeriv_four_eq_two_iterated W_flat.isOpen (hv_cd k) hz, hc0, hd']
          rw [iteratedFDeriv_four_swap12 W_flat.isOpen (hv_cd k) hz,
            iteratedFDeriv_four_swap23 W_flat.isOpen (hv_cd k) hz,
            iteratedFDeriv_four_swap12 W_flat.isOpen (hv_cd k) hz]
        · obtain ⟨F, hF_ae, hF_n, hF_c⟩ := (hsh_dir q' d').lp_dir (p, 0) (Set.mem_univ _)
          refine ⟨F, fun k ↦ ?_, fun k ↦ (hF_n k).trans (le_max_left _ _), hF_c⟩
          filter_upwards [hF_ae k, ae_restrict_mem W_flat.isOpen.measurableSet] with z hzF hz
          rw [hzF, ← iteratedFDeriv_four_eq_two_iterated W_flat.isOpen (hv_cd k) hz,
            ← iteratedFDeriv_four_eq_two_iterated W_flat.isOpen (hv_cd k) hz, hc0, hd']
          rw [iteratedFDeriv_four_swap01 W_flat.isOpen (hv_cd k) hz,
            iteratedFDeriv_four_swap23 W_flat.isOpen (hv_cd k) hz,
            iteratedFDeriv_four_swap12 W_flat.isOpen (hv_cd k) hz]
      · rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨q', rfl⟩
        · obtain ⟨p', hp'⟩ := Fin.eq_succ_of_ne_zero (hpq.resolve_right (not_not.2 rfl))
          subst hp'
          obtain ⟨F, hF_ae, hF_n, hF_c⟩ := (hsh_dir p' c').lp_dir (0, 0) (Set.mem_univ _)
          refine ⟨F, fun k ↦ ?_, fun k ↦ (hF_n k).trans (le_max_left _ _), hF_c⟩
          filter_upwards [hF_ae k, ae_restrict_mem W_flat.isOpen.measurableSet] with z hzF hz
          rw [hzF, ← iteratedFDeriv_four_eq_two_iterated W_flat.isOpen (hv_cd k) hz,
            ← iteratedFDeriv_four_eq_two_iterated W_flat.isOpen (hv_cd k) hz, hd0, hc']
          rw [iteratedFDeriv_four_swap12 W_flat.isOpen (hv_cd k) hz,
            iteratedFDeriv_four_swap23 W_flat.isOpen (hv_cd k) hz,
            iteratedFDeriv_four_swap12 W_flat.isOpen (hv_cd k) hz,
            iteratedFDeriv_four_swap01 W_flat.isOpen (hv_cd k) hz]
        · obtain ⟨F, hF_ae, hF_n, hF_c⟩ := (hsh_dir q' c').lp_dir (p, 0) (Set.mem_univ _)
          refine ⟨F, fun k ↦ ?_, fun k ↦ (hF_n k).trans (le_max_left _ _), hF_c⟩
          filter_upwards [hF_ae k, ae_restrict_mem W_flat.isOpen.measurableSet] with z hzF hz
          rw [hzF, ← iteratedFDeriv_four_eq_two_iterated W_flat.isOpen (hv_cd k) hz,
            ← iteratedFDeriv_four_eq_two_iterated W_flat.isOpen (hv_cd k) hz, hd0, hc']
          rw [iteratedFDeriv_four_swap23 W_flat.isOpen (hv_cd k) hz,
            iteratedFDeriv_four_swap12 W_flat.isOpen (hv_cd k) hz,
            iteratedFDeriv_four_swap01 W_flat.isOpen (hv_cd k) hz,
            iteratedFDeriv_four_swap12 W_flat.isOpen (hv_cd k) hz]
      · obtain ⟨F, hF_ae, hF_n, hF_c⟩ := (hsh_dir c' d').lp_dir (p, q) (Set.mem_univ _)
        refine ⟨F, fun k ↦ ?_, fun k ↦ (hF_n k).trans (le_max_left _ _), hF_c⟩
        filter_upwards [hF_ae k, ae_restrict_mem W_flat.isOpen.measurableSet] with z hzF hz
        rw [hzF, ← iteratedFDeriv_four_eq_two_iterated W_flat.isOpen (hv_cd k) hz,
          ← iteratedFDeriv_four_eq_two_iterated W_flat.isOpen (hv_cd k) hz, hc', hd']
        exact iteratedFDeriv_four_swap_pair W_flat.isOpen (hv_cd k) hz _ _ _ _
  have hM_P1 : ∀ a b : Fin (m + 1), (a, b) ∈ P₁ →
      Dir2Seq W_flat s σ P₁ M_M_P1 C_M_P1 (fun k z ↦ M_k k z a b) := fun a b hab ↦
    ((hv_P1 a b hab).sub ((hL_dir a b).mono (Set.subset_univ _))).congr
      (fun k z hz ↦ (hM_eq k a b z hz).symm)
  have hM00_P1 : Dir2Seq W_flat s σ P₁ M_M00_P1 C_M00_P1 (fun k z ↦ M_k k z 0 0) := by
    have hbt_P1 : ∀ i j : Fin m, Dir2Seq W_flat s σ P₁ M_M_P1 C_M_P1
        (fun k z ↦ blockTan (M_k k z) i j) := fun i j ↦
      hM_P1 i.succ j.succ (Or.inl (Fin.succ_ne_zero i))
    have hbtd_P1 : Dir2Seq W_flat s σ P₁ M_bt_det_P1 C_bt_det_P1
        (fun k z ↦ (blockTan (M_k k z)).det) := hbtd_P1 hbt_P1
    have hadj_P1 : ∀ i j : Fin m, Dir2Seq W_flat s σ P₁ (Ma_P1 i j) (Ca_P1 i j)
        (fun k z ↦ (blockTan (M_k k z)).adjugate i j) := fun i j ↦ hadj_entry_P1 i j hbt_P1
    have hbo_term_P1 : ∀ i j : Fin m, Dir2Seq W_flat s σ P₁ M_bo2_P1 C_bo2_P1
        (fun k z ↦ blockOff (M_k k z) i * (blockTan (M_k k z)).adjugate i j *
          blockOff (M_k k z) j) := fun i j ↦
      hbo2_P1 (hbo1_P1 (hM_P1 0 i.succ (Or.inr (Fin.succ_ne_zero i)))
        ((hadj_P1 i j).weaken (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s' _ ↦
          hMa_P1 r s') (Finset.mem_univ i) |>.trans' (Finset.single_le_sum (fun s' _ ↦
          hMa_P1 i s') (Finset.mem_univ j)))
          (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s' _ ↦
            hCa_P1 r s') (Finset.mem_univ i) |>.trans' (Finset.single_le_sum (fun s' _ ↦
            hCa_P1 i s') (Finset.mem_univ j)))))
        (hM_P1 0 j.succ (Or.inr (Fin.succ_ne_zero j)))
    have hbo_sum_P1 : Dir2Seq W_flat s σ P₁ (((m : ℝ) * (m : ℝ)) * M_bo2_P1)
        (((m : ℝ) * (m : ℝ)) * C_bo2_P1)
        (fun k z ↦ ∑ i : Fin m, ∑ j : Fin m,
          blockOff (M_k k z) i * (blockTan (M_k k z)).adjugate i j * blockOff (M_k k z) j) := by
      have h1 : ∀ i : Fin m, Dir2Seq W_flat s σ P₁ ((m : ℝ) * M_bo2_P1) ((m : ℝ) * C_bo2_P1)
          (fun k z ↦ ∑ j : Fin m,
            blockOff (M_k k z) i * (blockTan (M_k k z)).adjugate i j * blockOff (M_k k z) j) :=
        fun i ↦ by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          using Dir2Seq.sum Finset.univ (fun j _ ↦ hbo_term_P1 i j)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        using Dir2Seq.sum Finset.univ (fun i _ ↦ h1 i)
    have hnum_P1 := (hdet_dir.mono (Set.subset_univ _)).add hbo_sum_P1
    have hdiv := hdiv_P1 hnum_P1 hbtd_P1 (fun k z hz ↦ by
      rw [abs_of_nonneg (hc_bt_pos.le.trans (hbt_low k z hz))]
      exact hbt_low k z hz)
    refine hdiv.congr (fun k z hz ↦ ?_)
    have hne : (blockTan (M_k k z)).det ≠ 0 := (hc_bt_pos.trans_le (hbt_low k z hz)).ne'
    exact (entry_zero_zero_eq_schur (hM_symm k z hz) hne).symm
  have hv00_P1 : Dir2Seq W_flat s σ P₁ M_v00_P1 C_v00_P1
      (fun k z ↦ iteratedFDeriv ℝ 2 (v_seq k) z ![eBasis m 0, eBasis m 0]) :=
    (hM00_P1.add ((hL_dir 0 0).mono (Set.subset_univ _))).congr
      (fun k z hz ↦ by dsimp only; rw [hM_eq k 0 0 z hz]; ring)
  have hv_all_U1 : ∀ p q : Fin (m + 1), (p, q) ∈ P₁ → Dir2Seq W_flat s σ Set.univ M_v_U1 C_v_U1
      (fun k z ↦ iteratedFDeriv ℝ 2 (v_seq k) z ![eBasis m p, eBasis m q]) :=
    upgrade_dir2Seq_P1_to_univ hv_cd hMvU1_nn hCvU1_nn (le_max_left M_v3 M_tan)
      (le_max_left M_v_P1 M_v00_P1) (le_max_left C_sh_flat C_tan)
      (le_max_left C_v_P1 C_v00_P1) (le_max_right C_v_P1 C_v00_P1) hv_P1 hv00_P1 hsh_dir
  have hM_U : ∀ a b : Fin (m + 1), (a, b) ∈ P₁ →
      Dir2Seq W_flat s σ Set.univ M_M_U C_M_U (fun k z ↦ M_k k z a b) := fun a b hab ↦
    ((hv_all_U1 a b hab).sub (hL_dir a b)).congr (fun k z hz ↦ (hM_eq k a b z hz).symm)
  have hM00_U : Dir2Seq W_flat s σ Set.univ M_M00_U C_M00_U (fun k z ↦ M_k k z 0 0) := by
    have hbt_U : ∀ i j : Fin m, Dir2Seq W_flat s σ Set.univ M_M_U C_M_U
        (fun k z ↦ blockTan (M_k k z) i j) := fun i j ↦
      hM_U i.succ j.succ (Or.inl (Fin.succ_ne_zero i))
    have hbtd_U : Dir2Seq W_flat s σ Set.univ M_bt_det_U C_bt_det_U
        (fun k z ↦ (blockTan (M_k k z)).det) := hbtd_U hbt_U
    have hadj_U : ∀ i j : Fin m, Dir2Seq W_flat s σ Set.univ (Ma_U i j) (Ca_U i j)
        (fun k z ↦ (blockTan (M_k k z)).adjugate i j) := fun i j ↦ hadj_entry_U i j hbt_U
    have hbo_term_U : ∀ i j : Fin m, Dir2Seq W_flat s σ Set.univ M_bo2_U C_bo2_U
        (fun k z ↦ blockOff (M_k k z) i * (blockTan (M_k k z)).adjugate i j *
          blockOff (M_k k z) j) := fun i j ↦
      hbo2_U (hbo1_U (hM_U 0 i.succ (Or.inr (Fin.succ_ne_zero i)))
        ((hadj_U i j).weaken (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s' _ ↦
          hMa_U r s') (Finset.mem_univ i) |>.trans' (Finset.single_le_sum (fun s' _ ↦
          hMa_U i s') (Finset.mem_univ j)))
          (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s' _ ↦
            hCa_U r s') (Finset.mem_univ i) |>.trans' (Finset.single_le_sum (fun s' _ ↦
            hCa_U i s') (Finset.mem_univ j)))))
        (hM_U 0 j.succ (Or.inr (Fin.succ_ne_zero j)))
    have hbo_sum_U : Dir2Seq W_flat s σ Set.univ (((m : ℝ) * (m : ℝ)) * M_bo2_U)
        (((m : ℝ) * (m : ℝ)) * C_bo2_U)
        (fun k z ↦ ∑ i : Fin m, ∑ j : Fin m,
          blockOff (M_k k z) i * (blockTan (M_k k z)).adjugate i j * blockOff (M_k k z) j) := by
      have h1 : ∀ i : Fin m, Dir2Seq W_flat s σ Set.univ ((m : ℝ) * M_bo2_U) ((m : ℝ) * C_bo2_U)
          (fun k z ↦ ∑ j : Fin m,
            blockOff (M_k k z) i * (blockTan (M_k k z)).adjugate i j * blockOff (M_k k z) j) :=
        fun i ↦ by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          using Dir2Seq.sum Finset.univ (fun j _ ↦ hbo_term_U i j)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        using Dir2Seq.sum Finset.univ (fun i _ ↦ h1 i)
    have hnum_U := hdet_dir.add hbo_sum_U
    have hdiv := hdiv_U hnum_U hbtd_U (fun k z hz ↦ by
      rw [abs_of_nonneg (hc_bt_pos.le.trans (hbt_low k z hz))]
      exact hbt_low k z hz)
    refine hdiv.congr (fun k z hz ↦ ?_)
    have hne : (blockTan (M_k k z)).det ≠ 0 := (hc_bt_pos.trans_le (hbt_low k z hz)).ne'
    exact (entry_zero_zero_eq_schur (hM_symm k z hz) hne).symm
  have hv00_U : Dir2Seq W_flat s σ Set.univ M_v00_U C_v00_U
      (fun k z ↦ iteratedFDeriv ℝ 2 (v_seq k) z ![eBasis m 0, eBasis m 0]) :=
    (hM00_U.add (hL_dir 0 0)).congr (fun k z hz ↦ by dsimp only; rw [hM_eq k 0 0 z hz]; ring)
  have hv_all_U : ∀ p q : Fin (m + 1), Dir2Seq W_flat s σ Set.univ M_all C_all
      (fun k z ↦ iteratedFDeriv ℝ 2 (v_seq k) z ![eBasis m p, eBasis m q]) := fun p q ↦ by
    by_cases hpq : (p, q) ∈ P₁
    · exact (hv_all_U1 p q hpq).weaken (le_max_left M_v_U1 M_v00_U) (le_max_left C_v_U1 C_v00_U)
    · have hp0 : p = 0 := not_not.1 (not_or.1 hpq).1
      have hq0 : q = 0 := not_not.1 (not_or.1 hpq).2
      rw [hp0, hq0]
      exact hv00_U.weaken (le_max_right M_v_U1 M_v00_U) (le_max_right C_v_U1 C_v00_U)
  exact hw4 hv_cd hv_b3 hv_c3 hv_all_U

private lemma boundary_tangential_dir2Seq {m : ℕ} {Ω : Set (Euc m)}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {θ' : ℝ≥0} (hθ'1 : θ' < 1)
    {x₀ : Euc m} (c : GraphBoundaryChart m 5 Ω x₀)
    {W_amb : Opens (Euc m)} (hWΩ : W_amb ≤ ⟨Ω, hΩ.isOpen⟩)
    (hWa_bdd : Bornology.IsBounded (W_amb : Set (Euc m)))
    {C_Φ4 : ℝ}
    (hΦ_cov : Wkp.IsChangeOfVariables 2 (halfBallOpen m (c.R / 4)) W_amb c.Φ C_Φ4 c.c₀)
    (hΦ4_cd : ContDiffOn ℝ 4 c.Φ (halfBallOpen m (c.R / 4)))
    {p q : Fin m} (S_p S_q : DomainShiftFamily m Ω)
    (hSp : ∀ z ∈ ball (0 : Euc m) (c.R / 4), S_p.X (c.Φ z) = fderiv ℝ c.Φ z (eBasis m p.succ))
    (hSq : ∀ z ∈ ball (0 : Euc m) (c.R / 4), S_q.X (c.Φ z) = fderiv ℝ c.Φ z (eBasis m q.succ))
    {B_p B_q M₃ M_v3 C_sh_pq : ℝ}
    (hBp_nn : 0 ≤ B_p) (hBq_nn : 0 ≤ B_q) (hM₃ : 0 ≤ M₃)
    (hMv3_nn : 0 ≤ M_v3) (hCsh_nn : 0 ≤ C_sh_pq)
    (hBp_le : ∀ j ≤ 4, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ j S_p.X x‖ ≤ B_p)
    (hBq_le : ∀ j ≤ 4, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ j S_q.X x‖ ≤ B_q)
    {u_seq : ℕ → DomainCkHolderSpace 4 θ' ⟨Ω, hΩ.isOpen⟩ ℝ}
    {u : Euc m → ℝ} {σ : ℕ → ℕ}
    (hv_b3 : ∀ k, ∀ j ≤ 3, ∀ z ∈ (halfBallOpen m (c.R / 4) : Set (Euc m)),
      ‖iteratedFDeriv ℝ j ((u_seq k).toAmbientFun ∘ c.Φ) z‖ ≤ M_v3)
    (hv_c3 : ∀ j ≤ 3, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j' ≥ N,
      ∀ z ∈ (halfBallOpen m (c.R / 4) : Set (Euc m)),
        ‖iteratedFDeriv ℝ j ((u_seq (σ k)).toAmbientFun ∘ c.Φ) z -
          iteratedFDeriv ℝ j ((u_seq (σ j')).toAmbientFun ∘ c.Φ) z‖ ≤ ε)
    (hu_b3 : ∀ k, ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j (u_seq k).toAmbientFun x‖ ≤ M₃)
    (hu_conv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≤ 3, ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ j (u_seq (σ k)).toAmbientFun x - iteratedFDeriv ℝ j u x‖ ≤ ε)
    (hsh_w2s :
      (∀ k, lpNorm (iteratedFDeriv ℝ 2 (shiftDir2 S_q.X S_p.X (u_seq k).toAmbientFun)) s
          (volume.restrict Ω) ≤ C_sh_pq) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
        lpNorm (iteratedFDeriv ℝ 2 (shiftDir2 S_q.X S_p.X (u_seq (σ k)).toAmbientFun -
          shiftDir2 S_q.X S_p.X (u_seq (σ j)).toAmbientFun)) s (volume.restrict Ω) ≤ ε)) :
    Dir2Seq (halfBallOpen m (c.R / 4)) s σ Set.univ M_v3
      (Wkp.compLBound s 2 C_Φ4 c.c₀ *
        (2 * (8 * M₃ * B_q * B_p) *
          ((volume.restrict (W_amb : Set (Euc m))) Set.univ ^ (1 / s.toReal)).toReal +
          C_sh_pq))
      (fun k z ↦ iteratedFDeriv ℝ 2 ((u_seq k).toAmbientFun ∘ c.Φ) z
        ![eBasis m p.succ, eBasis m q.succ]) := by
  let W_flat : Opens (Euc m) := halfBallOpen m (c.R / 4)
  have hr₀_R : c.R / 4 ≤ c.R := by linarith [c.R_pos]
  have hmaps_Wf : MapsTo c.Φ W_flat Ω := fun z hz ↦
    (c.mem_Ω_iff z (ball_subset_ball hr₀_R hz.1)).2 hz.2
  let v_seq : ℕ → Euc m → ℝ := fun k ↦ (u_seq k).toAmbientFun ∘ c.Φ
  have hv_cd : ∀ k, ContDiffOn ℝ 4 (v_seq k) W_flat := fun k ↦
    (u_seq k).contDiffOn.comp hΦ4_cd hmaps_Wf
  let _ : IsFiniteMeasure (volume.restrict (W_amb : Set (Euc m))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hWa_bdd.measure_lt_top⟩
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hΩ.isBounded.measure_lt_top⟩
  let vWa : ℝ := ((volume.restrict (W_amb : Set (Euc m))) univ ^ (1 / s.toReal)).toReal
  have hvWa_nn : 0 ≤ vWa := ENNReal.toReal_nonneg
  let K_Φ2 : ℝ := Wkp.compLBound s 2 C_Φ4 c.c₀
  have hKΦ2_nn : 0 ≤ K_Φ2 := Wkp.compLBound_nonneg s 2 C_Φ4 hΦ_cov.pos
  let M_pq : ℝ := 8 * M₃ * B_q * B_p
  let C_pq : ℝ := K_Φ2 * (2 * M_pq * vWa + C_sh_pq)
  have hMpq_nn : 0 ≤ M_pq := by
    dsimp only [M_pq]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM₃) hBq_nn) hBp_nn
  have hCpq_nn : 0 ≤ C_pq :=
    mul_nonneg hKΦ2_nn (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMpq_nn) hvWa_nn) hCsh_nn)
  let sh_seq : ℕ → Euc m → ℝ := fun k ↦ shiftDir2 S_q.X S_p.X (u_seq k).toAmbientFun
  have hsh_cd : ∀ k, ContDiffOn ℝ 2 (sh_seq k) W_amb := fun k ↦ by
    have hcd1 : ContDiffOn ℝ 3 (shiftDir1 S_q.X (u_seq k).toAmbientFun) Ω :=
      ((u_seq k).contDiffOn.fderiv_of_isOpen hΩ.isOpen (m := 3) (by norm_num)).clm_apply
        ((S_q.contDiff_X.of_le (by norm_num)).contDiffOn)
    exact ((hcd1.fderiv_of_isOpen hΩ.isOpen (m := 2) (by norm_num)).clm_apply
      ((S_p.contDiff_X.of_le (by norm_num)).contDiffOn)).mono hWΩ
  have hsh_b1 : ∀ k, ∀ i ≤ 1, ∀ x ∈ (W_amb : Set (Euc m)),
      ‖iteratedFDeriv ℝ i (sh_seq k) x‖ ≤ M_pq := fun k i hi x hx ↦
    norm_iteratedFDeriv_shiftDir2_le hΩ.isOpen S_q S_p hBq_nn hBp_nn hM₃
      (fun j hj y hy ↦ hBq_le j (hj.trans (by omega)) y (subset_closure hy))
      (fun j hj y hy ↦ hBp_le j (hj.trans (by omega)) y (subset_closure hy))
      ((u_seq k).contDiffOn.of_le (by norm_num))
      (fun j hj y hy ↦ hu_b3 k j hj y hy) hi (hWΩ hx)
  have hsh_c1 : ∀ i ≤ 1, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
      ∀ x ∈ (W_amb : Set (Euc m)),
        ‖iteratedFDeriv ℝ i (sh_seq (σ k)) x - iteratedFDeriv ℝ i (sh_seq (σ j)) x‖ ≤
          ε := by
    intro i hi ε hε
    let den : ℝ := 8 * B_q * B_p + 1
    have hden_pos : 0 < den := by
      dsimp only [den]
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hBq_nn) hBp_nn
      linarith
    obtain ⟨N, hN⟩ := hu_conv (ε / (2 * den)) (by positivity)
    refine ⟨N, fun k hk j hj x hx ↦ ?_⟩
    have hcd_k : ContDiffAt ℝ i (sh_seq (σ k)) x :=
      ((hsh_cd (σ k)).of_le (by exact_mod_cast (hi.trans (by omega : 1 ≤ 2)))).contDiffAt
        (W_amb.isOpen.mem_nhds hx)
    have hcd_j : ContDiffAt ℝ i (sh_seq (σ j)) x :=
      ((hsh_cd (σ j)).of_le (by exact_mod_cast (hi.trans (by omega : 1 ≤ 2)))).contDiffAt
        (W_amb.isOpen.mem_nhds hx)
    rw [← iteratedFDeriv_sub_apply hcd_k hcd_j]
    have hsh_sub_eq : (sh_seq (σ k) - sh_seq (σ j)) =ᶠ[𝓝 x]
        shiftDir2 S_q.X S_p.X ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun) := by
      filter_upwards [W_amb.isOpen.mem_nhds hx] with y hy
      have hyΩ := hWΩ hy
      have hd_k1 : ContDiffOn ℝ 3 (u_seq (σ k)).toAmbientFun Ω :=
        (u_seq (σ k)).contDiffOn.of_le (by norm_num)
      have hd_j1 : ContDiffOn ℝ 3 (u_seq (σ j)).toAmbientFun Ω :=
        (u_seq (σ j)).contDiffOn.of_le (by norm_num)
      have hev1 : shiftDir1 S_q.X
          ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun) =ᶠ[𝓝 y]
          shiftDir1 S_q.X (u_seq (σ k)).toAmbientFun -
            shiftDir1 S_q.X (u_seq (σ j)).toAmbientFun := by
        filter_upwards [hΩ.isOpen.mem_nhds hyΩ] with w hw
        have hdk : DifferentiableAt ℝ (u_seq (σ k)).toAmbientFun w :=
          (hd_k1.contDiffAt (hΩ.isOpen.mem_nhds hw)).differentiableAt (by norm_num)
        have hdj : DifferentiableAt ℝ (u_seq (σ j)).toAmbientFun w :=
          (hd_j1.contDiffAt (hΩ.isOpen.mem_nhds hw)).differentiableAt (by norm_num)
        simp only [shiftDir1_def, Pi.sub_apply]
        rw [fderiv_sub hdk hdj]
        simp
      have hd_shk : DifferentiableAt ℝ (shiftDir1 S_q.X (u_seq (σ k)).toAmbientFun) y :=
        (((hd_k1.fderiv_of_isOpen hΩ.isOpen (m := 2) (by norm_num)).clm_apply
          (S_q.contDiff_X.of_le (by norm_num)).contDiffOn).contDiffAt
          (hΩ.isOpen.mem_nhds hyΩ)).differentiableAt (by norm_num)
      have hd_shj : DifferentiableAt ℝ (shiftDir1 S_q.X (u_seq (σ j)).toAmbientFun) y :=
        (((hd_j1.fderiv_of_isOpen hΩ.isOpen (m := 2) (by norm_num)).clm_apply
          (S_q.contDiff_X.of_le (by norm_num)).contDiffOn).contDiffAt
          (hΩ.isOpen.mem_nhds hyΩ)).differentiableAt (by norm_num)
      simp only [Pi.sub_apply, sh_seq, shiftDir2_def]
      rw [hev1.fderiv_eq, fderiv_sub hd_shk hd_shj]
      simp
    rw [(hsh_sub_eq.iteratedFDeriv ℝ i).eq_of_nhds]
    have hsub_bd : ∀ l ≤ 3, ∀ y ∈ Ω,
        ‖iteratedFDeriv ℝ l ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun) y‖ ≤
          ε / den := fun l hl y hy ↦ by
      have hck : ContDiffAt ℝ l (u_seq (σ k)).toAmbientFun y :=
        ((u_seq (σ k)).contDiffOn.of_le
          (Nat.cast_le.2 (hl.trans (by omega : 3 ≤ 4)))).contDiffAt (hΩ.isOpen.mem_nhds hy)
      have hcj : ContDiffAt ℝ l (u_seq (σ j)).toAmbientFun y :=
        ((u_seq (σ j)).contDiffOn.of_le
          (Nat.cast_le.2 (hl.trans (by omega : 3 ≤ 4)))).contDiffAt (hΩ.isOpen.mem_nhds hy)
      rw [iteratedFDeriv_sub_apply hck hcj]
      calc ‖iteratedFDeriv ℝ l (u_seq (σ k)).toAmbientFun y -
              iteratedFDeriv ℝ l (u_seq (σ j)).toAmbientFun y‖
          ≤ ‖iteratedFDeriv ℝ l (u_seq (σ k)).toAmbientFun y - iteratedFDeriv ℝ l u y‖ +
            ‖iteratedFDeriv ℝ l (u_seq (σ j)).toAmbientFun y - iteratedFDeriv ℝ l u y‖ := by
              rw [norm_sub_rev (iteratedFDeriv ℝ l (u_seq (σ j)).toAmbientFun y)]
              exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε / (2 * den) + ε / (2 * den) := add_le_add (hN k hk l hl y hy) (hN j hj l hl y hy)
        _ = ε / den := by
              have : den ≠ 0 := hden_pos.ne'
              field_simp
              ring
    have hle := norm_iteratedFDeriv_shiftDir2_le hΩ.isOpen S_q S_p
      hBq_nn hBp_nn (div_nonneg hε.le hden_pos.le)
      (fun l hl y hy ↦ hBq_le l (hl.trans (by omega)) y (subset_closure hy))
      (fun l hl y hy ↦ hBp_le l (hl.trans (by omega)) y (subset_closure hy))
      (((u_seq (σ k)).contDiffOn.sub (u_seq (σ j)).contDiffOn).of_le (by norm_num))
      hsub_bd hi (hWΩ hx)
    refine hle.trans ?_
    calc 8 * (ε / den) * B_q * B_p = (8 * B_q * B_p) * (ε / den) := by ring
      _ ≤ den * (ε / den) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (div_nonneg hε.le hden_pos.le)
      _ = ε := mul_div_cancel₀ ε hden_pos.ne'
  have hsh_mem_Ω : ∀ k, MemLp (iteratedFDeriv ℝ 2 (sh_seq k)) s (volume.restrict Ω) := fun k ↦ by
    let ext_k := shiftDir2Ext hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le S_q.X S_p.X (u_seq k)
    have hev : ∀ x ∈ Ω, iteratedFDeriv ℝ 2 (sh_seq k) x = iteratedFDeriv ℝ 2 ext_k x := fun x hx ↦
      (Filter.EventuallyEq.iteratedFDeriv ℝ (by
        filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
        exact (shiftDir2Ext_eqOn_open hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le
          (S_q.contDiff_X.of_le (by norm_num)).contDiffOn S_p.X
          (u_seq k) hy).symm) 2).eq_of_nhds
    have hcd_Ω : ContDiffOn ℝ 2 (sh_seq k) Ω := by
      have hcd1 : ContDiffOn ℝ 3 (shiftDir1 S_q.X (u_seq k).toAmbientFun) Ω :=
        ((u_seq k).contDiffOn.fderiv_of_isOpen hΩ.isOpen (m := 3) (by norm_num)).clm_apply
          ((S_q.contDiff_X.of_le (by norm_num)).contDiffOn)
      exact (hcd1.fderiv_of_isOpen hΩ.isOpen (m := 2) (by norm_num)).clm_apply
        ((S_p.contDiff_X.of_le (by norm_num)).contDiffOn)
    have hbd := shiftDir2Ext_deriv_bound hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le
      (S_q.contDiff_X.of_le (by norm_num)).contDiffOn
      (S_p.contDiff_X.of_le (by norm_num)).contDiffOn hBq_nn hBp_nn
      (fun j hj x hx ↦ hBq_le j (hj.trans (by norm_num)) x (subset_closure hx))
      (fun j hj x hx ↦ hBp_le j (hj.trans (by norm_num)) x (subset_closure hx)) (u_seq k)
    exact MemLp.of_bound
      ((ContinuousOn.continuousOn_iteratedFDeriv hcd_Ω hΩ.isOpen
        (by norm_num)).aestronglyMeasurable hΩ.isOpen.measurableSet)
      (32 * B_q * B_p * ‖u_seq k‖)
      ((ae_restrict_mem hΩ.isOpen.measurableSet).mono fun x hx ↦ by
        rw [hev x hx]; exact hbd 2 le_rfl x hx)
  have hsh_mem2 : ∀ k, MemLp (iteratedFDeriv ℝ 2 (sh_seq k)) s (volume.restrict W_amb) :=
    fun k ↦ (hsh_mem_Ω k).mono_measure (Measure.restrict_mono hWΩ le_rfl)
  have hsh_b2 : ∀ k, lpNorm (iteratedFDeriv ℝ 2 (sh_seq k)) s (volume.restrict W_amb) ≤
      C_sh_pq := fun k ↦
    (ENNReal.toReal_mono (hsh_mem_Ω k).eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ (Measure.restrict_mono hWΩ le_rfl))).trans (hsh_w2s.1 k)
  have hsh_c2 : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
      lpNorm (iteratedFDeriv ℝ 2 (sh_seq (σ k) - sh_seq (σ j))) s (volume.restrict W_amb) ≤
        ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hsh_w2s.2 ε hε
    refine ⟨N, fun k hk j hj ↦ ?_⟩
    have hmem_sub : MemLp (iteratedFDeriv ℝ 2 (sh_seq (σ k) - sh_seq (σ j))) s
        (volume.restrict Ω) := by
      refine ((hsh_mem_Ω (σ k)).sub (hsh_mem_Ω (σ j))).ae_eq ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      have hck : ContDiffAt ℝ 2 (sh_seq (σ k)) x := by
        have hcd1 : ContDiffOn ℝ 3 (shiftDir1 S_q.X (u_seq (σ k)).toAmbientFun) Ω :=
          ((u_seq (σ k)).contDiffOn.fderiv_of_isOpen hΩ.isOpen (m := 3)
            (by norm_num)).clm_apply ((S_q.contDiff_X.of_le (by norm_num)).contDiffOn)
        exact ((hcd1.fderiv_of_isOpen hΩ.isOpen (m := 2) (by norm_num)).clm_apply
          ((S_p.contDiff_X.of_le (by norm_num)).contDiffOn)).contDiffAt
          (hΩ.isOpen.mem_nhds hx)
      have hcj : ContDiffAt ℝ 2 (sh_seq (σ j)) x := by
        have hcd1 : ContDiffOn ℝ 3 (shiftDir1 S_q.X (u_seq (σ j)).toAmbientFun) Ω :=
          ((u_seq (σ j)).contDiffOn.fderiv_of_isOpen hΩ.isOpen (m := 3)
            (by norm_num)).clm_apply ((S_q.contDiff_X.of_le (by norm_num)).contDiffOn)
        exact ((hcd1.fderiv_of_isOpen hΩ.isOpen (m := 2) (by norm_num)).clm_apply
          ((S_p.contDiff_X.of_le (by norm_num)).contDiffOn)).contDiffAt
          (hΩ.isOpen.mem_nhds hx)
      exact (iteratedFDeriv_sub_apply hck hcj).symm
    exact (ENNReal.toReal_mono hmem_sub.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ (Measure.restrict_mono hWΩ le_rfl))).trans (hN k hk j hj)
  have hshf_cd : ∀ k, ContDiffOn ℝ 2 (fun z ↦ sh_seq k (c.Φ z)) W_flat := fun k ↦
    (hsh_cd k).comp (hΦ4_cd.of_le (by norm_num)) hΦ_cov.mapsTo
  have hshf_b1 : ∀ k, ∀ i ≤ 1, ∀ z ∈ (W_flat : Set (Euc m)),
      ‖iteratedFDeriv ℝ i (fun z ↦ sh_seq k (c.Φ z)) z‖ ≤ M_v3 := fun k i hi z hz ↦ by
    have heq_nhd : (fun w ↦ sh_seq k (c.Φ w)) =ᶠ[𝓝 z]
        (fun w ↦ iteratedFDeriv ℝ 2 (v_seq k) w ![eBasis m p.succ, eBasis m q.succ]) := by
      filter_upwards [W_flat.isOpen.mem_nhds hz] with w hw
      exact (shiftDir2_eq_comp_chart hΩ.isOpen c hr₀_R hSp hSq
        ((u_seq k).contDiffOn.of_le (by norm_num)) hw).symm
    rw [(heq_nhd.iteratedFDeriv ℝ i).eq_of_nhds]
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc m) ℝ
      ![eBasis m p.succ, eBasis m q.succ]
    have hcd2 : ContDiffAt ℝ i (iteratedFDeriv ℝ 2 (v_seq k)) z :=
      ((hv_cd k).contDiffAt (W_flat.isOpen.mem_nhds hz)).iteratedFDeriv_right
        (by exact_mod_cast (by omega : i + 2 ≤ 4))
    change ‖iteratedFDeriv ℝ i (⇑ev ∘ iteratedFDeriv ℝ 2 (v_seq k)) z‖ ≤ M_v3
    rw [ev.iteratedFDeriv_comp_left hcd2 le_rfl]
    have hev_n : ‖ev‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
      have hle := T.le_opNorm ![eBasis m p.succ, eBasis m q.succ]
      refine hle.trans_eq ?_
      simp [Fin.prod_univ_two, eBasis_def, PiLp.norm_single, mul_comm]
    calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq k)) z)‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq k)) z‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 2) (v_seq k) z‖ := by
            refine mul_le_mul hev_n ?_ (norm_nonneg _) zero_le_one
            rw [norm_iteratedFDeriv_iteratedFDeriv]
      _ = ‖iteratedFDeriv ℝ (i + 2) (v_seq k) z‖ := one_mul _
      _ ≤ M_v3 := hv_b3 k (i + 2) (by omega) z hz
  have hshf_c1 : ∀ i ≤ 1, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
      ∀ z ∈ (W_flat : Set (Euc m)),
        ‖iteratedFDeriv ℝ i (fun z ↦ sh_seq (σ k) (c.Φ z)) z -
          iteratedFDeriv ℝ i (fun z ↦ sh_seq (σ j) (c.Φ z)) z‖ ≤ ε := by
    intro i hi ε hε
    obtain ⟨N, hN⟩ := hv_c3 (i + 2) (by omega) ε hε
    refine ⟨N, fun k hk j hj z hz ↦ ?_⟩
    have heqk : (fun w ↦ sh_seq (σ k) (c.Φ w)) =ᶠ[𝓝 z]
        (fun w ↦ iteratedFDeriv ℝ 2 (v_seq (σ k)) w ![eBasis m p.succ, eBasis m q.succ]) := by
      filter_upwards [W_flat.isOpen.mem_nhds hz] with w hw
      exact (shiftDir2_eq_comp_chart hΩ.isOpen c hr₀_R hSp hSq
        ((u_seq (σ k)).contDiffOn.of_le (by norm_num)) hw).symm
    have heqj : (fun w ↦ sh_seq (σ j) (c.Φ w)) =ᶠ[𝓝 z]
        (fun w ↦ iteratedFDeriv ℝ 2 (v_seq (σ j)) w ![eBasis m p.succ, eBasis m q.succ]) := by
      filter_upwards [W_flat.isOpen.mem_nhds hz] with w hw
      exact (shiftDir2_eq_comp_chart hΩ.isOpen c hr₀_R hSp hSq
        ((u_seq (σ j)).contDiffOn.of_le (by norm_num)) hw).symm
    rw [(heqk.iteratedFDeriv ℝ i).eq_of_nhds, (heqj.iteratedFDeriv ℝ i).eq_of_nhds]
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc m) ℝ
      ![eBasis m p.succ, eBasis m q.succ]
    have hcd_k : ContDiffAt ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ k))) z :=
      ((hv_cd (σ k)).contDiffAt (W_flat.isOpen.mem_nhds hz)).iteratedFDeriv_right
        (by exact_mod_cast (by omega : i + 2 ≤ 4))
    have hcd_j : ContDiffAt ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ j))) z :=
      ((hv_cd (σ j)).contDiffAt (W_flat.isOpen.mem_nhds hz)).iteratedFDeriv_right
        (by exact_mod_cast (by omega : i + 2 ≤ 4))
    change ‖iteratedFDeriv ℝ i (⇑ev ∘ iteratedFDeriv ℝ 2 (v_seq (σ k))) z -
      iteratedFDeriv ℝ i (⇑ev ∘ iteratedFDeriv ℝ 2 (v_seq (σ j))) z‖ ≤ ε
    rw [ev.iteratedFDeriv_comp_left hcd_k le_rfl, ev.iteratedFDeriv_comp_left hcd_j le_rfl]
    have hsub_if : iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ k))) z -
        iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ j))) z =
        iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ k) - v_seq (σ j))) z := by
      have hif2 : iteratedFDeriv ℝ 2 (v_seq (σ k) - v_seq (σ j)) =ᶠ[𝓝 z]
          iteratedFDeriv ℝ 2 (v_seq (σ k)) - iteratedFDeriv ℝ 2 (v_seq (σ j)) := by
        filter_upwards [W_flat.isOpen.mem_nhds hz] with w hw
        exact iteratedFDeriv_sub_apply
          (((hv_cd (σ k)).of_le (by norm_num)).contDiffAt (W_flat.isOpen.mem_nhds hw))
          (((hv_cd (σ j)).of_le (by norm_num)).contDiffAt (W_flat.isOpen.mem_nhds hw))
      rw [(hif2.iteratedFDeriv ℝ i).eq_of_nhds, ← iteratedFDeriv_sub_apply hcd_k hcd_j]
    have hlin :
        ev.compContinuousMultilinearMap (iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ k))) z) -
        ev.compContinuousMultilinearMap (iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ j))) z) =
        ev.compContinuousMultilinearMap
          (iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ k) - v_seq (σ j))) z) := by
      ext w; simp [← hsub_if]
    rw [hlin]
    have hev_n : ‖ev‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
      have hle := T.le_opNorm ![eBasis m p.succ, eBasis m q.succ]
      refine hle.trans_eq ?_
      simp [Fin.prod_univ_two, eBasis_def, PiLp.norm_single, mul_comm]
    have hsub_tot : iteratedFDeriv ℝ (i + 2) (v_seq (σ k) - v_seq (σ j)) z =
        iteratedFDeriv ℝ (i + 2) (v_seq (σ k)) z - iteratedFDeriv ℝ (i + 2) (v_seq (σ j)) z :=
      iteratedFDeriv_sub_apply
        (((hv_cd (σ k)).of_le (by exact_mod_cast (by omega : i + 2 ≤ 4))).contDiffAt
          (W_flat.isOpen.mem_nhds hz))
        (((hv_cd (σ j)).of_le (by exact_mod_cast (by omega : i + 2 ≤ 4))).contDiffAt
          (W_flat.isOpen.mem_nhds hz))
    calc ‖ev.compContinuousMultilinearMap
            (iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ k) - v_seq (σ j))) z)‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ 2 (v_seq (σ k) - v_seq (σ j))) z‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 2) (v_seq (σ k) - v_seq (σ j)) z‖ := by
            refine mul_le_mul hev_n ?_ (norm_nonneg _) zero_le_one
            rw [norm_iteratedFDeriv_iteratedFDeriv]
      _ = ‖iteratedFDeriv ℝ (i + 2) (v_seq (σ k)) z -
            iteratedFDeriv ℝ (i + 2) (v_seq (σ j)) z‖ := by rw [one_mul, hsub_tot]
      _ ≤ ε := hN k hk j hj z hz
  have hdir_sh := wkp2_comp_chart_dir2Seq hWa_bdd hs_top hΦ_cov hMpq_nn
    hCsh_nn hMv3_nn hCpq_nn le_rfl hsh_cd hsh_b1 hsh_c1 hsh_mem2 hsh_b2 hsh_c2
    hshf_cd hshf_b1 hshf_c1
  exact hdir_sh.congr (fun k z hz ↦ (shiftDir2_eq_comp_chart hΩ.isOpen c hr₀_R hSp hSq
    ((u_seq k).contDiffOn.of_le (by norm_num)) hz).symm)

/-- **Boundary local `W^{4,s}` patch**: around any `x₀ ∈ frontier Ω`, there exist an open
neighborhood `U_nhd` of `x₀` and boundary chart intersection `W_amb = U_nhd ∩ Ω` together with a
uniform constant `C_bdry > 0` (independent of `u`, `φ`, `g`) such that any smooth Monge–Ampère
approximation sequence `u_seq` converging in `C³(Ω)` along `σ` admits a `W^{4,s}(W_amb)`
representation bounded by `C_bdry` and Cauchy along `σ`. -/
theorem exists_boundary_w4s_patch {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : ((m + 1 : ℕ) : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {θ' : ℝ≥0} (hθ' : 0 < θ') (hθ'1 : θ' < 1)
    {lam Lam M₃ lam_H Lam_H K_g1 K_g2Lp Mφ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM₃ : 0 ≤ M₃)
    (hlamH : 0 < lam_H) (hLamH : lam_H ≤ Lam_H)
    (hKg1 : 0 ≤ K_g1) (hKg2 : 0 ≤ K_g2Lp) (hMφ : 0 ≤ Mφ)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (U_nhd W_amb : Opens (EuclideanSpace ℝ (Fin (m + 1)))) (C_bdry : ℝ),
      W_amb ≤ ⟨Ω, hΩ.isOpen⟩ ∧
      (U_nhd : Set (EuclideanSpace ℝ (Fin (m + 1)))) ∩ Ω = W_amb ∧
      x₀ ∈ U_nhd ∧ 0 < C_bdry ∧
      ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {u_seq : ℕ → DomainCkHolderSpace 4 θ' ⟨Ω, hΩ.isOpen⟩ ℝ}
        {g : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {g_cl : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {Dg_cl : EuclideanSpace ℝ (Fin (m + 1)) →
          (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
        {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {σ : ℕ → ℕ},
        StrictMono σ →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 5 φ Ω →
        (∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) →
        (∀ k, ContDiff ℝ ∞ (g k)) →
        (∀ k, ∀ x ∈ closure Ω, lam / 2 ≤ g k x ∧ g k x ≤ Lam + lam / 2) →
        (∀ k, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ 1 (g k) x‖ ≤ K_g1) →
        (∀ k, lpNorm (iteratedFDeriv ℝ 2 (g k)) s (volume.restrict Ω) ≤ K_g2Lp) →
        (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x ∈ closure Ω,
          |g k x - g_cl x| ≤ ε ∧ ‖fderiv ℝ (g k) x - Dg_cl x‖ ≤ ε) →
        (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
          lpNorm (iteratedFDeriv ℝ 2 (g k - g j)) s (volume.restrict Ω) ≤ ε) →
        (∀ k, (∀ z (hz : z ∈ frontier Ω),
            (u_seq k) ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
          (∀ x ∈ Ω, mongeAmpereDet (u_seq k).toAmbientFun x = g k x) ∧
          (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j (u_seq k).toAmbientFun x‖ ≤ M₃) ∧
          UniformlyEllipticOn Ω (mongeAmpereHessian (u_seq k).toAmbientFun) lam_H Lam_H) →
        (∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≤ 3, ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ j (u_seq (σ k)).toAmbientFun x - iteratedFDeriv ℝ j u x‖ ≤ ε) →
        ∃ w_lp : ℕ → Wkp volume W_amb s 4,
          (∀ k, (Wkp.value 4 (w_lp k) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
            =ᵐ[volume.restrict (W_amb : Set (EuclideanSpace ℝ (Fin (m + 1))))]
            (u_seq k).toAmbientFun) ∧
          (∀ k, ‖w_lp k‖ ≤ C_bdry) ∧
          CauchySeq (fun k ↦ w_lp (σ k)) := by
  let c : GraphBoundaryChart m 5 Ω x₀ :=
    Classical.choice (exists_graphBoundaryChart hΩ (k := 5) (by norm_num) (by simp) hx₀)
  let r₀ : ℝ := c.R / 4
  have hr₀_pos : 0 < r₀ := by positivity [c.R_pos]
  have hr₀_lt : r₀ < c.R := by dsimp only [r₀]; linarith [c.R_pos]
  have hr₀_R : r₀ ≤ c.R := hr₀_lt.le
  let W_flat : Opens (Euc m) := halfBallOpen m r₀
  let U_nhd : Opens (Euc m) := ⟨c.Φ '' ball 0 r₀, c.isOpen_image_ball hr₀_R⟩
  let W_amb : Opens (Euc m) :=
    ⟨c.Φ '' W_flat, Sb.GraphBoundaryChart.isOpen_image_halfBallOpen hΩ.isOpen c hr₀_R⟩
  obtain ⟨C_Φ4, C_Ψ4, C_B2, C_J2, hCΦ4_nn, hCΨ4_nn, hCB2_nn, hCJ2_nn, hWΩ, hUΩ, hx₀U,
    hWf_bdd, hWa_bdd, hΦ_cov, hΨ_cov, hΦ4_bd, hB2_bd, hJ2_bd⟩ := exists_chart_cov_data hΩ c
  have hmaps_Wf : MapsTo c.Φ W_flat Ω := fun z hz ↦
    (c.mem_Ω_iff z (ball_subset_ball hr₀_R hz.1)).2 hz.2
  have hΦ4_cd : ContDiffOn ℝ 4 c.Φ W_flat :=
    (c.contDiffOn_Φ.of_le (by norm_num)).mono (fun z hz ↦ ball_subset_ball hr₀_R hz.1)
  choose S_t hS_t using fun p : Fin m ↦ exists_boundary_domainShiftFamily hΩ c (Fin.succ_ne_zero p)
  choose B_X hBX_nn hBX_le using fun p : Fin m ↦
    exists_shift_deriv_bound hΩ.isBounded 4 (S_t p).contDiff_X
  choose C_sh_pq hCsh_pq_pos hCsh_pq using fun pq : Fin m × Fin m ↦
    exists_tangential_shift_w2s_bounds hΩ hs hs_top hθ' hθ'1 hlam hlamLam hM₃ hlamH hLamH
      hKg1 hKg2 hMφ (S_t pq.2) (S_t pq.1)
  let _ : IsFiniteMeasure (volume.restrict (W_flat : Set (Euc m))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hWf_bdd.measure_lt_top⟩
  let _ : IsFiniteMeasure (volume.restrict (W_amb : Set (Euc m))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hWa_bdd.measure_lt_top⟩
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hΩ.isBounded.measure_lt_top⟩
  let vWa : ℝ := ((volume.restrict (W_amb : Set (Euc m))) univ ^ (1 / s.toReal)).toReal
  let vWf : ℝ := ((volume.restrict (W_flat : Set (Euc m))) univ ^ (1 / s.toReal)).toReal
  have hvWa_nn : 0 ≤ vWa := ENNReal.toReal_nonneg
  have hvWf_nn : 0 ≤ vWf := ENNReal.toReal_nonneg
  let K_Φ2 : ℝ := Wkp.compLBound s 2 C_Φ4 c.c₀
  have hKΦ2_nn : 0 ≤ K_Φ2 := Wkp.compLBound_nonneg s 2 C_Φ4 hΦ_cov.pos
  let K_Ψ4 : ℝ := Wkp.compLBound s 4 C_Ψ4 c.c₁
  have hKΨ4_nn : 0 ≤ K_Ψ4 := Wkp.compLBound_nonneg s 4 C_Ψ4 hΨ_cov.pos
  let M_v3 : ℝ := compDerivFactor 3 C_Φ4 * M₃
  have hMv3_nn : 0 ≤ M_v3 := mul_nonneg (compDerivFactor_nonneg 3 C_Φ4) hM₃
  let C_g_w2 : ℝ := 2 * ((Lam + lam / 2) + K_g1) * vWa + K_g2Lp
  have hCg_w2_nn : 0 ≤ C_g_w2 := by
    have : 0 ≤ Lam + lam / 2 := by linarith
    positivity
  let M_g_c1 : ℝ := compDerivFactor 1 C_Φ4 * ((Lam + lam / 2) + K_g1)
  have hMg_c1_nn : 0 ≤ M_g_c1 := by
    have : 0 ≤ Lam + lam / 2 := by linarith
    exact mul_nonneg (compDerivFactor_nonneg 1 C_Φ4) (add_nonneg this hKg1)
  let C_g_flat : ℝ := K_Φ2 * C_g_w2
  have hCg_flat_nn : 0 ≤ C_g_flat := mul_nonneg hKΦ2_nn hCg_w2_nn
  let M_F2 : ℝ := compDerivFactor 2 C_Φ4 * M₃
  have hMF2_nn : 0 ≤ M_F2 := mul_nonneg (compDerivFactor_nonneg 2 C_Φ4) hM₃
  obtain ⟨M_LF, C_LF, hMLF_nn, hCLF_nn, hLF_mul⟩ := Dir2Seq.mul hWf_bdd hs_top Set.univ
    hMF2_nn (mul_nonneg hMF2_nn hvWf_nn) hCB2_nn (mul_nonneg hCB2_nn hvWf_nn)
  let M_L : ℝ := ((m + 1 : ℕ) : ℝ) * M_LF
  let C_L : ℝ := ((m + 1 : ℕ) : ℝ) * C_LF
  have hML_nn : 0 ≤ M_L := by positivity
  have hCL_nn : 0 ≤ C_L := by positivity
  let C_sh_flat : ℝ := ∑ pq : Fin m × Fin m,
    K_Φ2 * (2 * (8 * M₃ * B_X pq.2 * B_X pq.1) * vWa + C_sh_pq pq)
  have hCsh_flat_nn : 0 ≤ C_sh_flat := Finset.sum_nonneg fun pq _ ↦
    mul_nonneg hKΦ2_nn (add_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM₃) (hBX_nn pq.2)) (hBX_nn pq.1)))
      hvWa_nn) (hCsh_pq_pos pq).le)
  obtain ⟨M_det, C_det, hMdet_nn, hCdet_nn, hdet_mul⟩ := Dir2Seq.mul hWf_bdd hs_top Set.univ
    hCJ2_nn (mul_nonneg hCJ2_nn hvWf_nn) hMg_c1_nn hCg_flat_nn
  have hL'_pos : 0 < c.L' := (c.L_pos_and_L'_pos).2
  let c_bt : ℝ := (lam_H / c.L' ^ 2) ^ m
  have hc_bt_pos : 0 < c_bt := pow_pos (div_pos hlamH (sq_pos_of_pos hL'_pos)) m
  obtain ⟨C_v4, hCv4_pos, hschur_w4s⟩ := boundary_schur_w4s_step hWf_bdd hs_top hMv3_nn
    hCsh_flat_nn hML_nn hCL_nn hMdet_nn hCdet_nn hc_bt_pos
  let C_bdry : ℝ := K_Ψ4 * C_v4 + 1
  have hCbdry_pos : 0 < C_bdry := by positivity
  refine ⟨U_nhd, W_amb, C_bdry, hWΩ, hUΩ, hx₀U, hCbdry_pos,
    fun {φ u_seq g g_cl Dg_cl u σ} hσ hφ_cont hφ_cd hφ_bdd hg_cd hg_bnd hg_d1 hg_lp2 hg_unif
      hg_cauchy hu_props hu_conv ↦ ?_⟩
  let v_seq : ℕ → Euc m → ℝ := fun k ↦ (u_seq k).toAmbientFun ∘ c.Φ
  have hv_cd : ∀ k, ContDiffOn ℝ 4 (v_seq k) W_flat := fun k ↦
    (u_seq k).contDiffOn.comp hΦ4_cd hmaps_Wf
  have hv_b3 : ∀ k, ∀ j ≤ 3, ∀ z ∈ (W_flat : Set (Euc m)),
      ‖iteratedFDeriv ℝ j (v_seq k) z‖ ≤ M_v3 := fun k j hj z hz ↦
    norm_iteratedFDeriv_comp_bound (hj.trans (by norm_num : 3 ≤ 3)) W_flat.isOpen hΩ.isOpen hz
      (hmaps_Wf hz) ((u_seq k).contDiffOn.of_le (by norm_num)) (hΦ4_cd.of_le (by norm_num))
      (fun i hi1 hi3 ↦ hΦ4_bd i hi1 (hi3.trans (by norm_num)) z hz) hM₃
      (fun i hi ↦ (hu_props k).2.2.1 i (hi.trans hj) (c.Φ z) (hmaps_Wf hz))
  have hv_c3 : ∀ j ≤ 3, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j' ≥ N,
      ∀ z ∈ (W_flat : Set (Euc m)),
        ‖iteratedFDeriv ℝ j (v_seq (σ k)) z - iteratedFDeriv ℝ j (v_seq (σ j')) z‖ ≤ ε := by
    intro j hj ε hε
    let den : ℝ := compDerivFactor 3 C_Φ4 + 1
    have hden_pos : 0 < den := add_pos_of_nonneg_of_pos (compDerivFactor_nonneg 3 C_Φ4) zero_lt_one
    obtain ⟨N, hN⟩ := hu_conv (ε / (2 * den)) (by positivity)
    refine ⟨N, fun k hk j' hj' z hz ↦ ?_⟩
    have hzW : z ∈ (W_flat : Set (Euc m)) := hz
    have hdiff_eq : iteratedFDeriv ℝ j (v_seq (σ k)) z - iteratedFDeriv ℝ j (v_seq (σ j')) z =
        iteratedFDeriv ℝ j (((u_seq (σ k)).toAmbientFun - (u_seq (σ j')).toAmbientFun) ∘ c.Φ)
          z := by
      have hk4 : ContDiffAt ℝ j (v_seq (σ k)) z :=
        ((hv_cd (σ k)).of_le (by exact_mod_cast (hj.trans (by omega : 3 ≤ 4)))).contDiffAt
          (W_flat.isOpen.mem_nhds hzW)
      have hj4 : ContDiffAt ℝ j (v_seq (σ j')) z :=
        ((hv_cd (σ j')).of_le (by exact_mod_cast (hj.trans (by omega : 3 ≤ 4)))).contDiffAt
          (W_flat.isOpen.mem_nhds hzW)
      exact (iteratedFDeriv_sub_apply hk4 hj4).symm
    rw [hdiff_eq]
    have hsub_cd : ContDiffOn ℝ 3
        ((u_seq (σ k)).toAmbientFun - (u_seq (σ j')).toAmbientFun) Ω :=
      ((u_seq (σ k)).contDiffOn.of_le (by norm_num)).sub
        ((u_seq (σ j')).contDiffOn.of_le (by norm_num))
    have hsub_bd : ∀ i ≤ j,
        ‖iteratedFDeriv ℝ i ((u_seq (σ k)).toAmbientFun - (u_seq (σ j')).toAmbientFun)
          (c.Φ z)‖ ≤ ε / den := fun i hi ↦ by
      have hk3 : ContDiffAt ℝ i (u_seq (σ k)).toAmbientFun (c.Φ z) :=
        ((u_seq (σ k)).contDiffOn.of_le (by exact_mod_cast (hi.trans (hj.trans
          (by omega : 3 ≤ 4))))).contDiffAt (hΩ.isOpen.mem_nhds (hmaps_Wf hzW))
      have hj3 : ContDiffAt ℝ i (u_seq (σ j')).toAmbientFun (c.Φ z) :=
        ((u_seq (σ j')).contDiffOn.of_le (by exact_mod_cast (hi.trans (hj.trans
          (by omega : 3 ≤ 4))))).contDiffAt (hΩ.isOpen.mem_nhds (hmaps_Wf hzW))
      rw [iteratedFDeriv_sub_apply hk3 hj3]
      calc ‖iteratedFDeriv ℝ i (u_seq (σ k)).toAmbientFun (c.Φ z) -
              iteratedFDeriv ℝ i (u_seq (σ j')).toAmbientFun (c.Φ z)‖
          ≤ ‖iteratedFDeriv ℝ i (u_seq (σ k)).toAmbientFun (c.Φ z) -
              iteratedFDeriv ℝ i u (c.Φ z)‖ +
            ‖iteratedFDeriv ℝ i (u_seq (σ j')).toAmbientFun (c.Φ z) -
              iteratedFDeriv ℝ i u (c.Φ z)‖ := by
            rw [norm_sub_rev (iteratedFDeriv ℝ i (u_seq (σ j')).toAmbientFun (c.Φ z))]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε / (2 * den) + ε / (2 * den) :=
            add_le_add (hN k hk i (hi.trans hj) (c.Φ z) (hmaps_Wf hzW))
              (hN j' hj' i (hi.trans hj) (c.Φ z) (hmaps_Wf hzW))
        _ = ε / den := by
            have : den ≠ 0 := hden_pos.ne'
            field_simp
            ring
    refine (norm_iteratedFDeriv_comp_bound hj W_flat.isOpen hΩ.isOpen hzW (hmaps_Wf hzW)
      hsub_cd (hΦ4_cd.of_le (by norm_num))
      (fun i hi1 hi3 ↦ hΦ4_bd i hi1 (hi3.trans (by norm_num)) z hzW)
      (div_nonneg hε.le hden_pos.le) hsub_bd).trans ?_
    calc compDerivFactor 3 C_Φ4 * (ε / den)
        ≤ den * (ε / den) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (div_nonneg hε.le hden_pos.le)
      _ = ε := mul_div_cancel₀ ε hden_pos.ne'
  -- Helper: pull `W^{2,s}(W_amb)` + `C¹` sequences back to `Dir2Seq W_flat s σ Set.univ`!
  have hgk_dir : Dir2Seq W_flat s σ Set.univ M_g_c1 C_g_flat (fun k z ↦ g k (c.Φ z)) := by
    have hg_cd2 : ∀ k, ContDiffOn ℝ 2 (g k) W_amb := fun k ↦
      (hg_cd k).contDiffOn.of_le (by norm_num)
    have hg_b1 : ∀ k, ∀ i ≤ 1, ∀ x ∈ (W_amb : Set (Euc m)),
        ‖iteratedFDeriv ℝ i (g k) x‖ ≤ (Lam + lam / 2) + K_g1 := fun k i hi x hx ↦ by
      have hx_cl : x ∈ closure Ω := subset_closure (hWΩ hx)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        have hb := hg_bnd k x hx_cl
        rw [abs_of_nonneg (by linarith [hb.1])]
        linarith [hb.2]
      · exact (hg_d1 k x hx_cl).trans (le_add_of_nonneg_left (by linarith))
    have hg_c1 : ∀ i ≤ 1, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
        ∀ x ∈ (W_amb : Set (Euc m)),
          ‖iteratedFDeriv ℝ i (g (σ k)) x - iteratedFDeriv ℝ i (g (σ j)) x‖ ≤ ε := by
      intro i hi ε hε
      obtain ⟨N, hN⟩ := hg_unif (ε / 2) (half_pos hε)
      refine ⟨N, fun k hk j hj x hx ↦ ?_⟩
      have hx_cl : x ∈ closure Ω := subset_closure (hWΩ hx)
      have hsk : N ≤ σ k := hk.trans (hσ.id_le k)
      have hsj : N ≤ σ j := hj.trans (hσ.id_le j)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
      · have hk0 : ContDiffAt ℝ 0 (g (σ k)) x :=
          ((hg_cd (σ k)).contDiffAt.of_le (by norm_num))
        have hj0 : ContDiffAt ℝ 0 (g (σ j)) x :=
          ((hg_cd (σ j)).contDiffAt.of_le (by norm_num))
        rw [← iteratedFDeriv_sub_apply hk0 hj0, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
          Pi.sub_apply]
        calc |g (σ k) x - g (σ j) x|
            ≤ |g (σ k) x - g_cl x| + |g (σ j) x - g_cl x| := by
                rw [abs_sub_comm (g (σ j) x) (g_cl x)]
                exact abs_sub_le _ _ _
          _ ≤ ε / 2 + ε / 2 := add_le_add (hN (σ k) hsk x hx_cl).1 (hN (σ j) hsj x hx_cl).1
          _ = ε := add_halves ε
      · have heq_sub : ‖iteratedFDeriv ℝ 1 (g (σ k)) x - iteratedFDeriv ℝ 1 (g (σ j)) x‖ =
            ‖fderiv ℝ (g (σ k)) x - fderiv ℝ (g (σ j)) x‖ := by
          rw [← ((continuousMultilinearCurryFin1 ℝ (Euc m) ℝ).symm).norm_map
            (fderiv ℝ (g (σ k)) x - fderiv ℝ (g (σ j)) x)]
          congr 1; ext v; simp [continuousMultilinearCurryFin1]
        rw [heq_sub]
        calc ‖fderiv ℝ (g (σ k)) x - fderiv ℝ (g (σ j)) x‖
            ≤ ‖fderiv ℝ (g (σ k)) x - Dg_cl x‖ + ‖fderiv ℝ (g (σ j)) x - Dg_cl x‖ := by
                rw [norm_sub_rev (fderiv ℝ (g (σ j)) x)]
                exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ε / 2 + ε / 2 := add_le_add (hN (σ k) hsk x hx_cl).2 (hN (σ j) hsj x hx_cl).2
          _ = ε := add_halves ε
    have hmem_Ω_diff : ∀ k j, MemLp (iteratedFDeriv ℝ 2 (g k - g j)) s (volume.restrict Ω) :=
      fun k j ↦ by
        have hc2 : ContinuousOn (iteratedFDeriv ℝ 2 (g k - g j)) (closure Ω) :=
          (((hg_cd k).sub (hg_cd j)).continuous_iteratedFDeriv (by norm_num)).continuousOn
        obtain ⟨M₂, hM₂⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hc2
        exact MemLp.of_bound
          ((hc2.mono subset_closure).aestronglyMeasurable hΩ.isOpen.measurableSet)
          M₂ ((ae_restrict_mem hΩ.isOpen.measurableSet).mono fun x hx ↦ hM₂ x (subset_closure hx))
    have hg_mem2 : ∀ k, MemLp (iteratedFDeriv ℝ 2 (g k)) s (volume.restrict W_amb) := fun k ↦ by
      have hc2 : ContinuousOn (iteratedFDeriv ℝ 2 (g k)) (closure (W_amb : Set (Euc m))) :=
        ((hg_cd k).continuous_iteratedFDeriv (by norm_num)).continuousOn
      obtain ⟨M₂, hM₂⟩ := hWa_bdd.isCompact_closure.exists_bound_of_continuousOn hc2
      exact MemLp.of_bound
        ((hc2.mono subset_closure).aestronglyMeasurable W_amb.isOpen.measurableSet)
        M₂ ((ae_restrict_mem W_amb.isOpen.measurableSet).mono fun x hx ↦ hM₂ x (subset_closure hx))
    have hg_b2 : ∀ k, lpNorm (iteratedFDeriv ℝ 2 (g k)) s (volume.restrict W_amb) ≤ K_g2Lp :=
      fun k ↦ by
        have hc2 : ContinuousOn (iteratedFDeriv ℝ 2 (g k)) (closure Ω) :=
          ((hg_cd k).continuous_iteratedFDeriv (by norm_num)).continuousOn
        obtain ⟨M₂, hM₂⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hc2
        have hmem_Ω : MemLp (iteratedFDeriv ℝ 2 (g k)) s (volume.restrict Ω) :=
          MemLp.of_bound
            ((hc2.mono subset_closure).aestronglyMeasurable hΩ.isOpen.measurableSet)
            M₂ ((ae_restrict_mem hΩ.isOpen.measurableSet).mono fun x hx ↦
              hM₂ x (subset_closure hx))
        have hle : lpNorm (iteratedFDeriv ℝ 2 (g k)) s (volume.restrict W_amb) ≤
            lpNorm (iteratedFDeriv ℝ 2 (g k)) s (volume.restrict Ω) :=
          ENNReal.toReal_mono hmem_Ω.eLpNorm_lt_top.ne
            (eLpNorm_mono_measure _ (Measure.restrict_mono hWΩ le_rfl))
        exact hle.trans (hg_lp2 k)
    have hg_c2 : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
        lpNorm (iteratedFDeriv ℝ 2 (g (σ k) - g (σ j))) s (volume.restrict W_amb) ≤ ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hg_cauchy ε hε
      refine ⟨N, fun k hk j hj ↦ ?_⟩
      have hle : lpNorm (iteratedFDeriv ℝ 2 (g (σ k) - g (σ j))) s (volume.restrict W_amb) ≤
          lpNorm (iteratedFDeriv ℝ 2 (g (σ k) - g (σ j))) s (volume.restrict Ω) :=
        ENNReal.toReal_mono (hmem_Ω_diff (σ k) (σ j)).eLpNorm_lt_top.ne
          (eLpNorm_mono_measure _ (Measure.restrict_mono hWΩ le_rfl))
      exact hle.trans (hN (σ k) (hk.trans (hσ.id_le k)) (σ j) (hj.trans (hσ.id_le j)))
    have hgf_cd : ∀ k, ContDiffOn ℝ 2 (fun z ↦ g k (c.Φ z)) W_flat := fun k ↦
      (hg_cd2 k).comp (hΦ4_cd.of_le (by norm_num)) hΦ_cov.mapsTo
    have hgf_b1 : ∀ k, ∀ i ≤ 1, ∀ z ∈ (W_flat : Set (Euc m)),
        ‖iteratedFDeriv ℝ i (fun z ↦ g k (c.Φ z)) z‖ ≤ M_g_c1 := fun k i hi z hz ↦
      norm_iteratedFDeriv_comp_bound (hi.trans (by norm_num : 1 ≤ 1)) W_flat.isOpen W_amb.isOpen
        hz (hΦ_cov.mapsTo hz) ((hg_cd2 k).of_le (by norm_num)) (hΦ4_cd.of_le (by norm_num))
        (fun l hl1 hl ↦ hΦ4_bd l hl1 (hl.trans (by norm_num)) z hz)
        (by linarith [hg_bnd k (c.Φ z) (subset_closure (hWΩ (hΦ_cov.mapsTo hz)))])
        (fun l hl ↦ hg_b1 k l (hl.trans hi) (c.Φ z) (hΦ_cov.mapsTo hz))
    have hgf_c1 : ∀ i ≤ 1, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
        ∀ z ∈ (W_flat : Set (Euc m)),
          ‖iteratedFDeriv ℝ i (fun z ↦ g (σ k) (c.Φ z)) z -
            iteratedFDeriv ℝ i (fun z ↦ g (σ j) (c.Φ z)) z‖ ≤ ε := by
      intro i hi ε hε
      let den : ℝ := compDerivFactor 1 C_Φ4 + 1
      have hden_pos : 0 < den :=
        add_pos_of_nonneg_of_pos (compDerivFactor_nonneg 1 C_Φ4) zero_lt_one
      obtain ⟨N, hN⟩ := hg_c1 0 (by omega) (ε / (2 * den))
        (div_pos hε (mul_pos zero_lt_two hden_pos))
      obtain ⟨N1, hN1⟩ := hg_c1 1 le_rfl (ε / (2 * den))
        (div_pos hε (mul_pos zero_lt_two hden_pos))
      refine ⟨max N N1, fun k hk j hj z hz ↦ ?_⟩
      have hcd_k : ContDiffAt ℝ i (fun z ↦ g (σ k) (c.Φ z)) z :=
        ((hgf_cd (σ k)).of_le (by exact_mod_cast (hi.trans (by omega : 1 ≤ 2)))).contDiffAt
          (W_flat.isOpen.mem_nhds hz)
      have hcd_j : ContDiffAt ℝ i (fun z ↦ g (σ j) (c.Φ z)) z :=
        ((hgf_cd (σ j)).of_le (by exact_mod_cast (hi.trans (by omega : 1 ≤ 2)))).contDiffAt
          (W_flat.isOpen.mem_nhds hz)
      rw [← iteratedFDeriv_sub_apply hcd_k hcd_j]
      refine (norm_iteratedFDeriv_comp_bound (hi.trans (by norm_num : 1 ≤ 1)) W_flat.isOpen
        W_amb.isOpen hz (hΦ_cov.mapsTo hz) (((hg_cd2 (σ k)).sub (hg_cd2 (σ j))).of_le
          (by norm_num)) (hΦ4_cd.of_le (by norm_num))
        (fun l hl1 hl ↦ hΦ4_bd l hl1 (hl.trans (by norm_num)) z hz)
        (div_nonneg hε.le hden_pos.le) (fun l hl ↦ ?_)).trans ?_
      · have hk1 : ContDiffAt ℝ l (g (σ k)) (c.Φ z) :=
          ((hg_cd2 (σ k)).of_le (by exact_mod_cast (hl.trans (hi.trans
            (by omega : 1 ≤ 2))))).contDiffAt (W_amb.isOpen.mem_nhds (hΦ_cov.mapsTo hz))
        have hj1 : ContDiffAt ℝ l (g (σ j)) (c.Φ z) :=
          ((hg_cd2 (σ j)).of_le (by exact_mod_cast (hl.trans (hi.trans
            (by omega : 1 ≤ 2))))).contDiffAt (W_amb.isOpen.mem_nhds (hΦ_cov.mapsTo hz))
        change ‖iteratedFDeriv ℝ l (g (σ k) - g (σ j)) (c.Φ z)‖ ≤ ε / den
        rw [iteratedFDeriv_sub_apply hk1 hj1]
        have hhalf : ε / (2 * den) ≤ ε / den :=
          div_le_div_of_nonneg_left hε.le hden_pos (by linarith [hden_pos])
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hl.trans hi) with rfl | rfl
        · exact (hN k ((le_max_left _ _).trans hk) j ((le_max_left _ _).trans hj)
            (c.Φ z) (hΦ_cov.mapsTo hz)).trans hhalf
        · exact (hN1 k ((le_max_right _ _).trans hk) j ((le_max_right _ _).trans hj)
            (c.Φ z) (hΦ_cov.mapsTo hz)).trans hhalf
      · calc compDerivFactor 1 C_Φ4 * (ε / den)
            ≤ den * (ε / den) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                (div_nonneg hε.le hden_pos.le)
          _ = ε := mul_div_cancel₀ ε hden_pos.ne'
    exact wkp2_comp_chart_dir2Seq hWa_bdd hs_top hΦ_cov
      (by linarith [hlam, hlamLam, hKg1]) hKg2 hMg_c1_nn hCg_flat_nn le_rfl
      hg_cd2 hg_b1 hg_c1 hg_mem2 hg_b2 hg_c2 hgf_cd hgf_b1 hgf_c1
  have hJ_dir : Dir2Seq W_flat s σ Set.univ C_J2 (C_J2 * vWf)
      (fun _ z ↦ (fderiv ℝ c.Φ z).det ^ 2) := by
    have hJ_cd : ContDiffOn ℝ 2 (fun z ↦ (fderiv ℝ c.Φ z).det ^ 2) W_flat := by
      have hd1 : ContDiffOn ℝ 4 (fderiv ℝ c.Φ) W_flat :=
        (c.contDiffOn_Φ.mono (fun (z : Euc m) (hz : z ∈ (W_flat : Set (Euc m))) ↦
          ball_subset_ball hr₀_R hz.1)).fderiv_of_isOpen W_flat.isOpen (m := 4) (by norm_num)
      exact (((ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := Euc m)).comp_contDiffOn
        hd1).pow 2).of_le (by norm_num)
    exact Dir2Seq.of_c2_uniform hWf_bdd hs_top hCJ2_nn (fun _ ↦ hJ_cd)
      (fun _ i hi z hz ↦ hJ2_bd i hi z hz)
      (fun i hi ε hε ↦ ⟨0, fun k _ j _ z _ ↦ by simpa using hε.le⟩)
  let M_k : ℕ → Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun k z ↦
    chartHessian (mongeAmpereHessian (u_seq k).toAmbientFun) c.Φ z
  have hdet_dir : Dir2Seq W_flat s σ Set.univ M_det C_det (fun k z ↦ (M_k k z).det) := by
    refine (hdet_mul hJ_dir hgk_dir).congr (fun k z hz ↦ ?_)
    dsimp only [M_k]
    rw [det_chartHessian, det_mongeAmpereHessian, (hu_props k).2.1 (c.Φ z) (hmaps_Wf hz)]
  let F_seq : Fin (m + 1) → ℕ → Euc m → ℝ := fun r k z ↦
    fderiv ℝ (u_seq k).toAmbientFun (c.Φ z) (eBasis m r)
  have hF_dir : ∀ r : Fin (m + 1), Dir2Seq W_flat s σ Set.univ M_F2 (M_F2 * vWf) (F_seq r) :=
    fun r ↦ by
      let evr : (Euc m →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (eBasis m r)
      have hF_cd : ∀ k, ContDiffOn ℝ 2 (F_seq r k) W_flat := fun k ↦ by
        have hfd : ContDiffOn ℝ 2 (fderiv ℝ (u_seq k).toAmbientFun) Ω :=
          ((u_seq k).contDiffOn.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).fderiv_of_isOpen
            hΩ.isOpen (m := 2) (by norm_num)
        exact (evr.contDiff.comp_contDiffOn hfd).comp (hΦ4_cd.of_le (by norm_num)) hmaps_Wf
      have hF_b2 : ∀ k, ∀ i ≤ 2, ∀ z ∈ (W_flat : Set (Euc m)),
          ‖iteratedFDeriv ℝ i (F_seq r k) z‖ ≤ M_F2 := fun k i hi z hz ↦ by
        have hfd : ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (u_seq k).toAmbientFun x (eBasis m r)) Ω :=
          evr.contDiff.comp_contDiffOn
            (((u_seq k).contDiffOn.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).fderiv_of_isOpen
              hΩ.isOpen (m := 2) (by norm_num))
        refine norm_iteratedFDeriv_comp_bound hi W_flat.isOpen hΩ.isOpen hz (hmaps_Wf hz)
          hfd (hΦ4_cd.of_le (by norm_num))
          (fun l hl1 hl2 ↦ hΦ4_bd l hl1 (hl2.trans (by norm_num)) z hz) hM₃ (fun l hl ↦ ?_)
        have hcd3 : ContDiffAt ℝ 3 (u_seq k).toAmbientFun (c.Φ z) :=
          ((u_seq k).contDiffOn.of_le (by norm_num)).contDiffAt
            (hΩ.isOpen.mem_nhds (hmaps_Wf hz))
        have hli : l ≤ 2 := hl.trans hi
        have hev_eq : iteratedFDeriv ℝ l (fun x ↦ fderiv ℝ (u_seq k).toAmbientFun x (eBasis m r))
            (c.Φ z) = evr.compContinuousMultilinearMap
              (iteratedFDeriv ℝ l (fderiv ℝ (u_seq k).toAmbientFun) (c.Φ z)) :=
          evr.iteratedFDeriv_comp_left
            ((hcd3.fderiv_right (m := 2) (by norm_num)).of_le (Nat.cast_le.2 hli)) le_rfl
        rw [hev_eq]
        have hnorm_evr : ‖evr‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
          calc ‖L (eBasis m r)‖ ≤ ‖L‖ * ‖eBasis m r‖ := L.le_opNorm _
            _ = 1 * ‖L‖ := by simp [eBasis_def, PiLp.norm_single, mul_comm]
        calc ‖evr.compContinuousMultilinearMap
                (iteratedFDeriv ℝ l (fderiv ℝ (u_seq k).toAmbientFun) (c.Φ z))‖
            ≤ ‖evr‖ * ‖iteratedFDeriv ℝ l (fderiv ℝ (u_seq k).toAmbientFun) (c.Φ z)‖ :=
                ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
          _ ≤ 1 * ‖iteratedFDeriv ℝ (l + 1) (u_seq k).toAmbientFun (c.Φ z)‖ := by
                refine mul_le_mul hnorm_evr ?_ (norm_nonneg _) zero_le_one
                rw [norm_iteratedFDeriv_fderiv]
          _ = ‖iteratedFDeriv ℝ (l + 1) (u_seq k).toAmbientFun (c.Φ z)‖ := one_mul _
          _ ≤ M₃ := (hu_props k).2.2.1 (l + 1) (by omega) (c.Φ z) (hmaps_Wf hz)
      have hF_c2 : ∀ i ≤ 2, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
          ∀ z ∈ (W_flat : Set (Euc m)),
            ‖iteratedFDeriv ℝ i (F_seq r (σ k)) z - iteratedFDeriv ℝ i (F_seq r (σ j)) z‖ ≤
              ε := by
        intro i hi ε hε
        let den : ℝ := compDerivFactor 2 C_Φ4 + 1
        have hden_pos : 0 < den :=
          add_pos_of_nonneg_of_pos (compDerivFactor_nonneg 2 C_Φ4) zero_lt_one
        obtain ⟨N, hN⟩ := hu_conv (ε / (2 * den)) (by positivity)
        refine ⟨N, fun k hk j hj z hz ↦ ?_⟩
        have hk2 : ContDiffAt ℝ i (F_seq r (σ k)) z :=
          ((hF_cd (σ k)).of_le (by exact_mod_cast hi)).contDiffAt (W_flat.isOpen.mem_nhds hz)
        have hj2 : ContDiffAt ℝ i (F_seq r (σ j)) z :=
          ((hF_cd (σ j)).of_le (by exact_mod_cast hi)).contDiffAt (W_flat.isOpen.mem_nhds hz)
        rw [← iteratedFDeriv_sub_apply hk2 hj2]
        have heq_nhd : (F_seq r (σ k) - F_seq r (σ j)) =ᶠ[𝓝 z]
            ((fun x ↦ fderiv ℝ ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun) x
              (eBasis m r)) ∘ c.Φ) := by
          filter_upwards [W_flat.isOpen.mem_nhds hz] with w hw
          have hdk : DifferentiableAt ℝ (u_seq (σ k)).toAmbientFun (c.Φ w) :=
            (((u_seq (σ k)).contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).contDiffAt
              (hΩ.isOpen.mem_nhds (hmaps_Wf hw))).differentiableAt one_ne_zero
          have hdj : DifferentiableAt ℝ (u_seq (σ j)).toAmbientFun (c.Φ w) :=
            (((u_seq (σ j)).contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).contDiffAt
              (hΩ.isOpen.mem_nhds (hmaps_Wf hw))).differentiableAt one_ne_zero
          simp only [Pi.sub_apply, Function.comp_apply, F_seq]
          rw [fderiv_sub hdk hdj]
          rfl
        rw [(heq_nhd.iteratedFDeriv ℝ i).eq_of_nhds]
        have hfd : ContDiffOn ℝ 2
            (fun x ↦ fderiv ℝ ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun) x
              (eBasis m r)) Ω :=
          evr.contDiff.comp_contDiffOn
            ((((u_seq (σ k)).contDiffOn.sub (u_seq (σ j)).contDiffOn).of_le
              (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).fderiv_of_isOpen hΩ.isOpen (m := 2)
              (by norm_num))
        refine (norm_iteratedFDeriv_comp_bound hi W_flat.isOpen hΩ.isOpen hz (hmaps_Wf hz)
          hfd (hΦ4_cd.of_le (by norm_num))
          (fun l hl1 hl2 ↦ hΦ4_bd l hl1 (hl2.trans (by norm_num)) z hz)
          (div_nonneg hε.le hden_pos.le) (fun l hl ↦ ?_)).trans ?_
        · have hcd3k : ContDiffAt ℝ 3 (u_seq (σ k)).toAmbientFun (c.Φ z) :=
            ((u_seq (σ k)).contDiffOn.of_le (by norm_num)).contDiffAt
              (hΩ.isOpen.mem_nhds (hmaps_Wf hz))
          have hcd3j : ContDiffAt ℝ 3 (u_seq (σ j)).toAmbientFun (c.Φ z) :=
            ((u_seq (σ j)).contDiffOn.of_le (by norm_num)).contDiffAt
              (hΩ.isOpen.mem_nhds (hmaps_Wf hz))
          have hcd3s : ContDiffAt ℝ 3
              ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun) (c.Φ z) := hcd3k.sub hcd3j
          have hli : l ≤ 2 := hl.trans hi
          have hev_eq : iteratedFDeriv ℝ l
              (fun x ↦ fderiv ℝ ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun) x
                (eBasis m r)) (c.Φ z) =
              evr.compContinuousMultilinearMap (iteratedFDeriv ℝ l
                (fderiv ℝ ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun)) (c.Φ z)) :=
            evr.iteratedFDeriv_comp_left
              ((hcd3s.fderiv_right (m := 2) (by norm_num)).of_le (Nat.cast_le.2 hli)) le_rfl
          rw [hev_eq]
          have hnorm_evr : ‖evr‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
            calc ‖L (eBasis m r)‖ ≤ ‖L‖ * ‖eBasis m r‖ := L.le_opNorm _
              _ = 1 * ‖L‖ := by simp [eBasis_def, PiLp.norm_single, mul_comm]
          have hsub_lp1 : iteratedFDeriv ℝ (l + 1)
              ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun) (c.Φ z) =
              iteratedFDeriv ℝ (l + 1) (u_seq (σ k)).toAmbientFun (c.Φ z) -
                iteratedFDeriv ℝ (l + 1) (u_seq (σ j)).toAmbientFun (c.Φ z) :=
            iteratedFDeriv_sub_apply
              (hcd3k.of_le (by exact_mod_cast (by omega : l + 1 ≤ 3)))
              (hcd3j.of_le (by exact_mod_cast (by omega : l + 1 ≤ 3)))
          calc ‖evr.compContinuousMultilinearMap (iteratedFDeriv ℝ l
                  (fderiv ℝ ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun)) (c.Φ z))‖
              ≤ ‖evr‖ * ‖iteratedFDeriv ℝ l
                  (fderiv ℝ ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun)) (c.Φ z)‖ :=
                  ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
            _ ≤ 1 * ‖iteratedFDeriv ℝ (l + 1)
                  ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun) (c.Φ z)‖ := by
                  refine mul_le_mul hnorm_evr ?_ (norm_nonneg _) zero_le_one
                  rw [norm_iteratedFDeriv_fderiv]
            _ = ‖iteratedFDeriv ℝ (l + 1) (u_seq (σ k)).toAmbientFun (c.Φ z) -
                  iteratedFDeriv ℝ (l + 1) (u_seq (σ j)).toAmbientFun (c.Φ z)‖ := by
                  rw [one_mul, hsub_lp1]
            _ ≤ ‖iteratedFDeriv ℝ (l + 1) (u_seq (σ k)).toAmbientFun (c.Φ z) -
                  iteratedFDeriv ℝ (l + 1) u (c.Φ z)‖ +
                ‖iteratedFDeriv ℝ (l + 1) (u_seq (σ j)).toAmbientFun (c.Φ z) -
                  iteratedFDeriv ℝ (l + 1) u (c.Φ z)‖ := by
                  rw [norm_sub_rev (iteratedFDeriv ℝ (l + 1) (u_seq (σ j)).toAmbientFun (c.Φ z))]
                  exact norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ ε / (2 * den) + ε / (2 * den) := add_le_add
                  (hN k hk (l + 1) (by omega) (c.Φ z) (hmaps_Wf hz))
                  (hN j hj (l + 1) (by omega) (c.Φ z) (hmaps_Wf hz))
            _ = ε / den := by
                  have : den ≠ 0 := hden_pos.ne'
                  field_simp
                  ring
        · calc compDerivFactor 2 C_Φ4 * (ε / den)
              ≤ den * (ε / den) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                  (div_nonneg hε.le hden_pos.le)
            _ = ε := mul_div_cancel₀ ε hden_pos.ne'
      exact Dir2Seq.of_c2_uniform hWf_bdd hs_top hMF2_nn hF_cd hF_b2 hF_c2
  let L_seq : Fin (m + 1) → Fin (m + 1) → ℕ → Euc m → ℝ := fun p q k z ↦
    ∑ r : Fin (m + 1), F_seq r k z *
      fderiv ℝ (fderiv ℝ c.Φ) z (eBasis m p) (eBasis m q) r
  have hL_dir : ∀ p q : Fin (m + 1), Dir2Seq W_flat s σ Set.univ M_L C_L (L_seq p q) :=
    fun p q ↦ by
      have hB_dir : ∀ r : Fin (m + 1), Dir2Seq W_flat s σ Set.univ C_B2 (C_B2 * vWf)
          (fun _ z ↦ fderiv ℝ (fderiv ℝ c.Φ) z (eBasis m p) (eBasis m q) r) := fun r ↦ by
        have hcd : ContDiffOn ℝ 2
            (fun z ↦ fderiv ℝ (fderiv ℝ c.Φ) z (eBasis m p) (eBasis m q) r) W_flat := by
          have hd2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ c.Φ)) W_flat :=
            ((c.contDiffOn_Φ.mono (fun (z : Euc m) (hz : z ∈ (W_flat : Set (Euc m))) ↦
              ball_subset_ball hr₀_R hz.1)).fderiv_of_isOpen
              W_flat.isOpen (m := 4) (by norm_num)).fderiv_of_isOpen W_flat.isOpen (m := 2)
              (by norm_num)
          let ev1 : (Euc m →L[ℝ] Euc m →L[ℝ] Euc m) →L[ℝ] (Euc m →L[ℝ] Euc m) :=
            ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] Euc m) (eBasis m p)
          let ev2 : (Euc m →L[ℝ] Euc m) →L[ℝ] Euc m :=
            ContinuousLinearMap.apply ℝ (Euc m) (eBasis m q)
          let ev3 : Euc m →L[ℝ] ℝ := EuclideanSpace.proj r
          exact (ev3.comp (ev2.comp ev1)).contDiff.comp_contDiffOn hd2
        exact Dir2Seq.of_c2_uniform hWf_bdd hs_top hCB2_nn (fun _ ↦ hcd)
          (fun _ i hi z hz ↦ hB2_bd p q r i hi z hz)
          (fun i hi ε hε ↦ ⟨0, fun k _ j _ z _ ↦ by simpa using hε.le⟩)
      have hterm : ∀ r : Fin (m + 1), Dir2Seq W_flat s σ Set.univ M_LF C_LF
          (fun k z ↦ F_seq r k z * fderiv ℝ (fderiv ℝ c.Φ) z (eBasis m p) (eBasis m q) r) :=
        fun r ↦ hLF_mul (hF_dir r) (hB_dir r)
      simpa only [M_L, C_L, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using Dir2Seq.sum Finset.univ (fun r _ ↦ hterm r)
  have hsh_dir : ∀ p q : Fin m, Dir2Seq W_flat s σ Set.univ M_v3 C_sh_flat
      (fun k z ↦ iteratedFDeriv ℝ 2 (v_seq k) z ![eBasis m p.succ, eBasis m q.succ]) := by
    intro p q
    let pq : Fin m × Fin m := (p, q)
    let C_pq : ℝ := K_Φ2 * (2 * (8 * M₃ * B_X q * B_X p) * vWa + C_sh_pq pq)
    have hdir := boundary_tangential_dir2Seq hΩ hs_top hθ'1 c hWΩ hWa_bdd hΦ_cov hΦ4_cd
      (S_t p) (S_t q) (hS_t p).1 (hS_t q).1 (hBX_nn p) (hBX_nn q) hM₃ hMv3_nn
      (hCsh_pq_pos pq).le (hBX_le p) (hBX_le q) hv_b3 hv_c3
      (fun k j hj x hx ↦ (hu_props k).2.2.1 j hj x hx) hu_conv
      (hCsh_pq pq hσ hφ_cont hφ_cd hφ_bdd hg_cd hg_bnd hg_d1 hg_lp2 hg_unif hg_cauchy
        hu_props hu_conv)
    have hC_le : C_pq ≤ C_sh_flat :=
      Finset.single_le_sum (fun r _ ↦ mul_nonneg hKΦ2_nn (add_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          hM₃) (hBX_nn r.2)) (hBX_nn r.1))) hvWa_nn) (hCsh_pq_pos r).le)) (Finset.mem_univ pq)
    exact hdir.weaken le_rfl hC_le
  have hM_eq : ∀ k a b z, z ∈ (W_flat : Set (Euc m)) →
      M_k k z a b = iteratedFDeriv ℝ 2 (v_seq k) z ![eBasis m a, eBasis m b] - L_seq a b k z :=
    fun k a b z hz ↦ by
      dsimp only [M_k]
      rw [chartHessian_mongeAmpere_eq hΩ.isOpen c ((u_seq k).contDiffOn.of_le (by norm_num))
        (mem_halfBall.2 ⟨ball_subset_ball hr₀_R hz.1, hz.2⟩) a b]
      have hfd2 : fderiv ℝ (fderiv ℝ (v_seq k)) z (EuclideanSpace.single a 1)
          (EuclideanSpace.single b 1) =
          iteratedFDeriv ℝ 2 (v_seq k) z ![eBasis m a, eBasis m b] := by
        rw [iteratedFDeriv_two_apply]; rfl
      rw [hfd2]
      congr 1
      let w : Euc m := fderiv ℝ (fderiv ℝ c.Φ) z (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1)
      have hw_sum : w = ∑ r : Fin (m + 1), w r • eBasis m r := by
        ext i
        have hsum : (∑ r : Fin (m + 1), w r • eBasis m r) i =
            ∑ r : Fin (m + 1), w r * (if r = i then (1 : ℝ) else 0) := by
          simp_rw [eBasis_def]
          simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, eq_comm]
        rw [hsum, Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      change (fderiv ℝ (u_seq k).toAmbientFun (c.Φ z)) w = _
      rw [hw_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
  have hM_symm : ∀ k z, z ∈ (W_flat : Set (Euc m)) → (M_k k z).IsSymm := fun k z hz ↦
    chartHessian_isSymm c.Φ (mongeAmpereHessian_isSymm
      (((u_seq k).contDiffOn.of_le (by norm_num)).contDiffAt
        (hΩ.isOpen.mem_nhds (hmaps_Wf hz))))
  have hbt_low : ∀ k z, z ∈ (W_flat : Set (Euc m)) →
      c_bt ≤ (blockTan (M_k k z)).det := fun k z hz ↦ by
    have hch_ell := chartHessian_uniformlyElliptic (k := 5) (by norm_num) c
      (S := (W_flat : Set (Euc m))) (fun w hw ↦ ball_subset_ball hr₀_R hw.1) hlamH hLamH
      ((hu_props k).2.2.2.mono_set (mapsTo_iff_image_subset.1 hmaps_Wf))
    have hco : ∀ v : Euc m, (lam_H / c.L' ^ 2) * ‖v‖ ^ 2 ≤ (M_k k z).toQuadraticForm' v :=
      fun v ↦ ((uniformlyEllipticOn_iff.1 hch_ell).2.2 hz).1 v
    exact det_blockTan_ge_of_lower_bound (div_pos hlamH (sq_pos_of_pos hL'_pos))
      (hM_symm k z hz) hco
  obtain ⟨v_lp, hv_ae, hv_norm, hv_cau⟩ :=
    hschur_w4s hv_cd hv_b3 hv_c3 hdet_dir hL_dir hsh_dir hM_eq hM_symm hbt_low
  let w_lp : ℕ → Wkp volume W_amb s 4 := fun k ↦ Wkp.compL hΨ_cov hs_top (v_lp k)
  refine ⟨w_lp, fun k ↦ ?_, fun k ↦ ?_,
    (Wkp.compL hΨ_cov hs_top).uniformContinuous.comp_cauchySeq hv_cau⟩
  · filter_upwards [Wkp.value_compL_ae hΨ_cov hs_top (v_lp k), hΨ_cov.ae_comp (hv_ae k),
      ae_restrict_mem W_amb.isOpen.measurableSet] with y h1 h2 hy
    rcases hy with ⟨z, hz, rfl⟩
    have hleft : c.Ψ (c.Φ z) = z := c.leftInvOn (ball_subset_ball hr₀_R hz.1)
    rw [h1, h2, hleft]
    rfl
  · calc ‖w_lp k‖ ≤ K_Ψ4 * ‖v_lp k‖ := Wkp.norm_compL_le hΨ_cov hs_top (v_lp k)
      _ ≤ K_Ψ4 * C_v4 := mul_le_mul_of_nonneg_left (hv_norm k) hKΨ4_nn
      _ ≤ C_bdry := le_add_of_nonneg_right zero_le_one

end BoundaryPatch

end TauCeti.PDE

end

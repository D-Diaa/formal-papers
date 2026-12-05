/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.Dir2Seq
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ShiftSobolevBound
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables

import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Local `W^{4,s}` Patches from `Dir2Seq` and Monge–Ampère Schur Recovery

Constructs uniform local `W^{4,s}` bounds and Cauchy subsequences on interior balls and boundary
flattening neighborhoods for smooth Monge–Ampère approximations:

1. `dir2Seq_of_lpNorm2_c1`: embeds `L^s` Hessian bounds + `C¹` bounds/Cauchy directly into
   `Dir2Seq`.
2. `exists_wkp4_of_dir2Seq`: upgrades `C³` bounds/Cauchy + full `Dir2Seq` on a bounded open set
   `W` into uniform `W^{4,s}(W)` bounds and Cauchy convergence.
3. `exists_interior_w4s_patch` and `exists_boundary_w4s_patch`: interior and boundary-chart Schur
   `W^{4,s}` patches with constants independent of `(u, φ, gW)`.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass exists_shift_deriv_bound
  mongeAmpereDet mongeAmpereHessian shiftDir2 shiftDir2Ext shiftDir2Ext_contDiffOn
  shiftDir2Ext_deriv_bound shiftDir2Ext_eqOn_open)
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal Topology

namespace TauCeti.PDE

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Section 1: Lifting `Dir2Seq` and `L^s` Hessian Bounds to `W^{4,s}(W)` -/

section W4sFromDir2Seq

/-- Embed a `C²` sequence with uniform `C¹` bounds/Cauchy and `L^s` second-derivative bounds/Cauchy
on a bounded open set `W` directly into `Dir2Seq W s σ Set.univ M₁ C₂ seq`. -/
theorem dir2Seq_of_lpNorm2_c1 {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ} {M₁ C₂ : ℝ} (hM₁ : 0 ≤ M₁) (hC₂ : 0 ≤ C₂)
    {seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h_cd : ∀ k, ContDiffOn ℝ 2 (seq k) W)
    (h_c1 : ∀ k, ∀ i ≤ 1, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ‖iteratedFDeriv ℝ i (seq k) x‖ ≤ M₁)
    (h_c1c : ∀ i ≤ 1, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
      ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ‖iteratedFDeriv ℝ i (seq (σ k)) x - iteratedFDeriv ℝ i (seq (σ j)) x‖ ≤ ε)
    (h_mem : ∀ k, MemLp (iteratedFDeriv ℝ 2 (seq k)) s
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (h_lp2 : ∀ k, lpNorm (iteratedFDeriv ℝ 2 (seq k)) s
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤ C₂)
    (h_lp2c : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
      lpNorm (iteratedFDeriv ℝ 2 (seq (σ k) - seq (σ j))) s
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤ ε) :
    Dir2Seq W s σ Set.univ M₁ C₂ seq where
  c1_nonneg := hM₁
  c2_nonneg := hC₂
  contDiff := h_cd
  c1_bound := h_c1
  c1_cauchy := h_c1c
  lp_dir pq _ := by
    let dir : ℕ → Euc m → ℝ := fun k x ↦
      iteratedFDeriv ℝ 2 (seq k) x ![eBasis m pq.1, eBasis m pq.2]
    have hdir_m : ∀ k, AEStronglyMeasurable (dir k) (volume.restrict (W : Set (Euc m))) :=
      fun k ↦ by
        have hc2 : ContinuousOn (iteratedFDeriv ℝ 2 (seq k)) W :=
          ContinuousOn.continuousOn_iteratedFDeriv (h_cd k) W.isOpen (by norm_num)
        let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc m) ℝ
          ![eBasis m pq.1, eBasis m pq.2]
        exact (ev.continuous.comp_continuousOn hc2).aestronglyMeasurable W.isOpen.measurableSet
    have hdir_le : ∀ (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Euc m) ℝ),
        ‖A ![eBasis m pq.1, eBasis m pq.2]‖ ≤ ‖A‖ := fun A ↦ by
      have hle := A.le_opNorm ![eBasis m pq.1, eBasis m pq.2]
      refine hle.trans_eq ?_
      simp [Fin.prod_univ_two, eBasis_def, PiLp.norm_single]
    have hdir_mem : ∀ k, MemLp (dir k) s (volume.restrict (W : Set (Euc m))) := fun k ↦
      (h_mem k).of_le (hdir_m k) (.of_forall fun x ↦ hdir_le _)
    let F : ℕ → Lp ℝ s (volume.restrict (W : Set (Euc m))) :=
      fun k ↦ (hdir_mem k).toLp (dir k)
    refine ⟨F, fun k ↦ (hdir_mem k).coeFn_toLp, fun k ↦ ?_, ?_⟩
    · have hnorm_le : ‖F k‖ ≤
          lpNorm (iteratedFDeriv ℝ 2 (seq k)) s (volume.restrict (W : Set (Euc m))) := by
        rw [Lp.norm_def, lpNorm]
        refine ENNReal.toReal_mono (h_mem k).eLpNorm_lt_top.ne ?_
        refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
        filter_upwards [(hdir_mem k).coeFn_toLp] with x hx
        rw [hx]
        exact hdir_le _
      exact hnorm_le.trans (h_lp2 k)
    · rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := h_lp2c (ε / 2) (half_pos hε)
      refine ⟨N, fun k hk j hj ↦ ?_⟩
      have hsub_ae : (fun x ↦ (F (σ k) - F (σ j) : Euc m → ℝ) x)
          =ᵐ[volume.restrict (W : Set (Euc m))]
          (fun x ↦ (iteratedFDeriv ℝ 2 (seq (σ k) - seq (σ j)) x)
            ![eBasis m pq.1, eBasis m pq.2]) := by
        filter_upwards [(hdir_mem (σ k)).coeFn_toLp,
          (hdir_mem (σ j)).coeFn_toLp, ae_restrict_mem W.isOpen.measurableSet]
          with x h2 h3 hxW
        rw [Pi.sub_apply, h2, h3]
        have hck := ((h_cd (σ k)).contDiffAt (W.isOpen.mem_nhds hxW))
        have hcj := ((h_cd (σ j)).contDiffAt (W.isOpen.mem_nhds hxW))
        dsimp only [dir]
        rw [iteratedFDeriv_sub_apply hck hcj]
        rfl
      have hmem_sub : MemLp (iteratedFDeriv ℝ 2 (seq (σ k) - seq (σ j))) s
          (volume.restrict (W : Set (Euc m))) := by
        refine ((h_mem (σ k)).sub (h_mem (σ j))).ae_eq ?_
        filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hxW
        exact (iteratedFDeriv_sub_apply
          ((h_cd (σ k)).contDiffAt (W.isOpen.mem_nhds hxW))
          ((h_cd (σ j)).contDiffAt (W.isOpen.mem_nhds hxW))).symm
      have hdist_le : dist (F (σ k)) (F (σ j)) ≤
          lpNorm (iteratedFDeriv ℝ 2 (seq (σ k) - seq (σ j))) s
            (volume.restrict (W : Set (Euc m))) := by
        rw [dist_eq_norm, Lp.norm_def, lpNorm]
        refine ENNReal.toReal_mono hmem_sub.eLpNorm_lt_top.ne
          (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
        filter_upwards [Lp.coeFn_sub (F (σ k)) (F (σ j)), hsub_ae] with x h1 hx
        rw [h1, hx]
        exact hdir_le _
      exact (hdist_le.trans (hN k hk j hj)).trans_lt (half_lt_self hε)

/-- Upgrade uniform `C³` bounds/Cauchy and full `Dir2Seq` regularity on a bounded open set `W`
to uniform `W^{4,s}(W)` bounds and `W^{4,s}(W)` Cauchy convergence. -/
theorem exists_wkp4_of_dir2Seq {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hWb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤) {M₃ M_h C_h : ℝ}
    (hM₃ : 0 ≤ M₃) (_hMh : 0 ≤ M_h) (hCh : 0 ≤ C_h) :
    ∃ C_v4 : ℝ, 0 < C_v4 ∧
      ∀ {σ : ℕ → ℕ} {v_seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        (∀ k, ContDiffOn ℝ 4 (v_seq k) W) →
        (∀ k, ∀ j ≤ 3, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          ‖iteratedFDeriv ℝ j (v_seq k) x‖ ≤ M₃) →
        (∀ j ≤ 3, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j' ≥ N,
          ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
            ‖iteratedFDeriv ℝ j (v_seq (σ k)) x - iteratedFDeriv ℝ j (v_seq (σ j')) x‖ ≤ ε) →
        (∀ p q : Fin (m + 1), Dir2Seq W s σ Set.univ M_h C_h
          (fun k x ↦ iteratedFDeriv ℝ 2 (v_seq k) x ![eBasis m p, eBasis m q])) →
        ∃ w_lp : ℕ → Wkp volume W s 4,
          (∀ k, (Wkp.value 4 (w_lp k) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
            =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))] v_seq k) ∧
          (∀ k, ‖w_lp k‖ ≤ C_v4) ∧
          CauchySeq (fun k ↦ w_lp (σ k)) := by
  have hfin : IsFiniteMeasure (volume.restrict (W : Set (Euc m))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hWb.measure_lt_top⟩
  let vp : ℝ := ((volume.restrict (W : Set (Euc m))) univ ^ (1 / s.toReal)).toReal
  let N₄ : ℝ := ((m + 1 : ℕ) : ℝ) ^ 4
  let C_v4 : ℝ := 4 * (M₃ * vp) + N₄ * C_h + 1
  refine ⟨C_v4, by positivity [ENNReal.toReal_nonneg (a := (volume.restrict (W : Set (Euc m)))
    univ ^ (1 / s.toReal))], fun {σ v_seq} hv_cd hv_b3 hv_c3 hdir ↦ ?_⟩
  choose F hF_ae hF_norm hF_cauchy using fun c d a b : Fin (m + 1) ↦
    (hdir c d).lp_dir (a, b) (Set.mem_univ _)
  have hmem_low : ∀ k, ∀ j ≤ 3,
      MemLp (iteratedFDeriv ℝ j (v_seq k)) s (volume.restrict (W : Set (Euc m))) := fun k j hj ↦
    MemLp.of_bound
      ((ContinuousOn.continuousOn_iteratedFDeriv (hv_cd k) W.isOpen
        (by exact_mod_cast (hj.trans (by omega : 3 ≤ 4)))).aestronglyMeasurable
        W.isOpen.measurableSet) M₃ ((ae_restrict_mem W.isOpen.measurableSet).mono (hv_b3 k j hj))
  have hlp_low : ∀ k, ∀ j ≤ 3,
      lpNorm (iteratedFDeriv ℝ j (v_seq k)) s (volume.restrict (W : Set (Euc m))) ≤ M₃ * vp :=
    fun k j hj ↦ by
      obtain ⟨v, hv_ae, hv_n⟩ := lp_const_bound_of_ae_lp hs_top hWb (iteratedFDeriv ℝ j (v_seq k))
        hM₃ (hmem_low k j hj).aestronglyMeasurable
        ((ae_restrict_mem W.isOpen.measurableSet).mono (hv_b3 k j hj))
      rw [Lp.norm_def, eLpNorm_congr_ae hv_ae] at hv_n
      exact hv_n
  have h4_ae : ∀ k, ∀ᵐ x ∂volume.restrict (W : Set (Euc m)),
      ‖iteratedFDeriv ℝ 4 (v_seq k) x‖ ≤
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1), ∑ d : Fin (m + 1),
          ‖(F c d a b k : Euc m → ℝ) x‖ := fun k ↦ by
    have hae : ∀ᵐ x ∂volume.restrict (W : Set (Euc m)), ∀ a b c d : Fin (m + 1),
        (F c d a b k : Euc m → ℝ) x =
          iteratedFDeriv ℝ 2 (fun y ↦ iteratedFDeriv ℝ 2 (v_seq k) y ![eBasis m c, eBasis m d])
            x ![eBasis m a, eBasis m b] :=
      ae_all_iff.2 fun a ↦ ae_all_iff.2 fun b ↦ ae_all_iff.2 fun c ↦ ae_all_iff.2 fun d ↦
        hF_ae c d a b k
    filter_upwards [hae, ae_restrict_mem W.isOpen.measurableSet] with x hx hxW
    refine (norm_cmm4_le_sum_basis _).trans_eq ?_
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [iteratedFDeriv_four_eq_two_iterated W.isOpen (hv_cd k) hxW, ← hx a b c d,
      Real.norm_eq_abs]
  have h4_m : ∀ k, AEStronglyMeasurable (iteratedFDeriv ℝ 4 (v_seq k))
      (volume.restrict (W : Set (Euc m))) := fun k ↦
    (ContinuousOn.continuousOn_iteratedFDeriv (hv_cd k) W.isOpen (by norm_num)).aestronglyMeasurable
      W.isOpen.measurableSet
  have h4_sum_mem : ∀ k, MemLp (fun x ↦
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1), ∑ d : Fin (m + 1),
        ‖(F c d a b k : Euc m → ℝ) x‖) s (volume.restrict (W : Set (Euc m))) := fun k ↦
    memLp_finsetSum _ fun a _ ↦ memLp_finsetSum _ fun b _ ↦
      memLp_finsetSum _ fun c _ ↦ memLp_finsetSum _ fun d _ ↦ (Lp.memLp _).norm
  have hmem4 : ∀ k,
      MemLp (iteratedFDeriv ℝ 4 (v_seq k)) s (volume.restrict (W : Set (Euc m))) := fun k ↦
    (h4_sum_mem k).of_le (h4_m k)
      ((h4_ae k).mono fun x hx ↦ hx.trans_eq
        (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).symm)
  have hmem_all : ∀ k, ∀ i ≤ 4,
      MemLp (iteratedFDeriv ℝ i (v_seq k)) s (volume.restrict (W : Set (Euc m))) := fun k i hi ↦ by
    by_cases hi3 : i ≤ 3
    · exact hmem_low k i hi3
    · obtain rfl : i = 4 := by omega
      exact hmem4 k
  choose w_lp hw_ae using fun k ↦
    Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := W) (p := s) 4 (hv_cd k)
      (hmem_all k)
  have hlp4_bound : ∀ k,
      lpNorm (iteratedFDeriv ℝ 4 (v_seq k)) s (volume.restrict (W : Set (Euc m))) ≤ N₄ * C_h := by
    intro k
    have hsum_e : eLpNorm (fun x ↦
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1), ∑ d : Fin (m + 1),
          ‖(F c d a b k : Euc m → ℝ) x‖) s (volume.restrict (W : Set (Euc m))) ≤
        ENNReal.ofReal (N₄ * C_h) := by
      have htri : eLpNorm (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1),
          ∑ d : Fin (m + 1), fun x ↦ ‖(F c d a b k : Euc m → ℝ) x‖)
          s (volume.restrict (W : Set (Euc m))) ≤
          ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1), ∑ d : Fin (m + 1),
            eLpNorm (fun x ↦ ‖(F c d a b k : Euc m → ℝ) x‖)
              s (volume.restrict (W : Set (Euc m))) := by
        exact (eLpNorm_sum_le Fact.out).trans (Finset.sum_le_sum fun a _ ↦
          (eLpNorm_sum_le Fact.out).trans (Finset.sum_le_sum fun b _ ↦
            (eLpNorm_sum_le Fact.out).trans (Finset.sum_le_sum fun c _ ↦
              eLpNorm_sum_le Fact.out)))
      have hsim : (fun x ↦ ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1),
          ∑ d : Fin (m + 1), ‖(F c d a b k : Euc m → ℝ) x‖) =
          ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1), ∑ d : Fin (m + 1),
            fun x ↦ ‖(F c d a b k : Euc m → ℝ) x‖ := by
        ext x; simp only [Finset.sum_apply]
      rw [hsim]
      refine htri.trans ?_
      have hterm : ∀ a b c d : Fin (m + 1),
          eLpNorm (fun x ↦ ‖(F c d a b k : Euc m → ℝ) x‖) s (volume.restrict (W : Set (Euc m))) ≤
            ENNReal.ofReal C_h := fun a b c d ↦ by
        rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
        have hb := hF_norm c d a b k
        rw [Lp.norm_def] at hb
        exact (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal hb)
      calc ∑ a, ∑ b, ∑ c, ∑ d,
              eLpNorm (fun x ↦ ‖(F c d a b k : Euc m → ℝ) x‖)
                s (volume.restrict (W : Set (Euc m)))
          ≤ ∑ _a : Fin (m + 1), ∑ _b : Fin (m + 1), ∑ _c : Fin (m + 1), ∑ _d : Fin (m + 1),
              ENNReal.ofReal C_h :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
              Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ hterm a b c d
        _ = ((m + 1 : ℕ) ^ 4 : ℕ) • ENNReal.ofReal C_h := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_succ, mul_assoc]
        _ = ENNReal.ofReal (N₄ * C_h) := by
            rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            push_cast [N₄]; rfl
    rw [lpNorm]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    exact (eLpNorm_mono_ae (h4_m k) (by
      filter_upwards [h4_ae k] with x hx
      exact hx.trans_eq (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).symm)).trans hsum_e
  refine ⟨w_lp, hw_ae, fun k ↦ ?_, ?_⟩
  · have hsum_b := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 4 (w_lp k) (hv_cd k)
      (hw_ae k)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hsum_b
    have h0 := hlp_low k 0 (by omega)
    have h1 := hlp_low k 1 (by omega)
    have h2 := hlp_low k 2 (by omega)
    have h3 := hlp_low k 3 (by omega)
    have h4 := hlp4_bound k
    linarith
  · rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (5 * (vp + 1))
    have hδ : 0 < δ := by
      positivity [ENNReal.toReal_nonneg
        (a := (volume.restrict (W : Set (Euc m))) univ ^ (1 / s.toReal))]
    choose Nc hNc using fun i : Fin 4 ↦ hv_c3 i.1 (Nat.le_of_lt_succ i.2) δ hδ
    let η : ℝ := ε / (5 * (N₄ + 1))
    have hη : 0 < η := by positivity
    choose Nf hNf using fun c d a b : Fin (m + 1) ↦
      Metric.cauchySeq_iff.1 (hF_cauchy c d a b) η hη
    let N_low := Finset.univ.sup Nc
    let N_high := Finset.univ.sup fun p : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1) ↦
      Nf p.1 p.2.1 p.2.2.1 p.2.2.2
    refine ⟨max N_low N_high, fun k hk j hj ↦ ?_⟩
    have hval_sub : (Wkp.value 4 (w_lp (σ k) - w_lp (σ j)) : Euc m → ℝ)
        =ᵐ[volume.restrict (W : Set (Euc m))] v_seq (σ k) - v_seq (σ j) := by
      have hv : Wkp.value 4 (w_lp (σ k) - w_lp (σ j)) =
          Wkp.value 4 (w_lp (σ k)) - Wkp.value 4 (w_lp (σ j)) := by
        rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
      filter_upwards [hv ▸ Lp.coeFn_sub (Wkp.value 4 (w_lp (σ k))) (Wkp.value 4 (w_lp (σ j))),
        hw_ae (σ k), hw_ae (σ j)] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; rfl
    have hcd_sub : ContDiffOn ℝ 4 (v_seq (σ k) - v_seq (σ j)) W :=
      (hv_cd (σ k)).sub (hv_cd (σ j))
    have hnorm_sub := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 4
      (w_lp (σ k) - w_lp (σ j)) hcd_sub hval_sub
    have hlow_term : ∀ i : Fin 4,
        lpNorm (iteratedFDeriv ℝ i.1 (v_seq (σ k) - v_seq (σ j))) s
          (volume.restrict (W : Set (Euc m))) ≤ ε / 5 := fun i ↦ by
      have hk_i : Nc i ≤ k := (Finset.le_sup (Finset.mem_univ i)).trans ((le_max_left _ _).trans hk)
      have hj_i : Nc i ≤ j := (Finset.le_sup (Finset.mem_univ i)).trans ((le_max_left _ _).trans hj)
      have hm_sub : AEStronglyMeasurable (iteratedFDeriv ℝ i.1 (v_seq (σ k) - v_seq (σ j)))
          (volume.restrict (W : Set (Euc m))) :=
        (ContinuousOn.continuousOn_iteratedFDeriv hcd_sub W.isOpen
          (by exact_mod_cast (by omega : i.1 ≤ 4))).aestronglyMeasurable W.isOpen.measurableSet
      obtain ⟨v, hv_ae, hv_n⟩ := lp_const_bound_of_ae_lp hs_top hWb
        (iteratedFDeriv ℝ i.1 (v_seq (σ k) - v_seq (σ j))) hδ.le hm_sub (by
          filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hxW
          rw [iteratedFDeriv_sub_apply
            ((hv_cd (σ k)).contDiffAt (W.isOpen.mem_nhds hxW) |>.of_le
              (by exact_mod_cast (by omega : i.1 ≤ 4)))
            ((hv_cd (σ j)).contDiffAt (W.isOpen.mem_nhds hxW) |>.of_le
              (by exact_mod_cast (by omega : i.1 ≤ 4)))]
          exact hNc i k hk_i j hj_i x hxW)
      rw [Lp.norm_def, eLpNorm_congr_ae hv_ae] at hv_n
      refine hv_n.trans ?_
      have hvp_ne : vp + 1 ≠ 0 := by positivity
      calc δ * vp ≤ δ * (vp + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
            hδ.le
        _ = ε / 5 := by dsimp only [δ]; field_simp [hvp_ne]
    have h4_sub_le :
        lpNorm (iteratedFDeriv ℝ 4 (v_seq (σ k) - v_seq (σ j))) s
          (volume.restrict (W : Set (Euc m))) ≤ N₄ * η := by
      have hae_sub : ∀ᵐ x ∂volume.restrict (W : Set (Euc m)),
          ‖iteratedFDeriv ℝ 4 (v_seq (σ k) - v_seq (σ j)) x‖ ≤
            ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1), ∑ d : Fin (m + 1),
              ‖((F c d a b (σ k) - F c d a b (σ j)) : Euc m → ℝ) x‖ := by
        have hae : ∀ᵐ x ∂volume.restrict (W : Set (Euc m)), ∀ a b c d : Fin (m + 1),
            ((F c d a b (σ k) - F c d a b (σ j)) : Euc m → ℝ) x =
              iteratedFDeriv ℝ 2
                (fun y ↦ iteratedFDeriv ℝ 2 (v_seq (σ k)) y ![eBasis m c, eBasis m d])
                x ![eBasis m a, eBasis m b] -
              iteratedFDeriv ℝ 2
                (fun y ↦ iteratedFDeriv ℝ 2 (v_seq (σ j)) y ![eBasis m c, eBasis m d])
                x ![eBasis m a, eBasis m b] :=
          ae_all_iff.2 fun a ↦ ae_all_iff.2 fun b ↦ ae_all_iff.2 fun c ↦ ae_all_iff.2 fun d ↦ by
            filter_upwards [hF_ae c d a b (σ k), hF_ae c d a b (σ j)] with x h2 h3
            rw [Pi.sub_apply, h2, h3]
        filter_upwards [hae, ae_restrict_mem W.isOpen.measurableSet] with x hx hxW
        rw [iteratedFDeriv_sub_apply ((hv_cd (σ k)).contDiffAt (W.isOpen.mem_nhds hxW))
          ((hv_cd (σ j)).contDiffAt (W.isOpen.mem_nhds hxW))]
        refine (norm_cmm4_le_sum_basis _).trans_eq ?_
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        rw [sub_apply,
          iteratedFDeriv_four_eq_two_iterated W.isOpen (hv_cd (σ k)) hxW,
          iteratedFDeriv_four_eq_two_iterated W.isOpen (hv_cd (σ j)) hxW, ← hx a b c d,
          Real.norm_eq_abs]
      have hsum_e : eLpNorm (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1),
          ∑ d : Fin (m + 1), fun x ↦
            ‖((F c d a b (σ k) - F c d a b (σ j)) : Euc m → ℝ) x‖)
          s (volume.restrict (W : Set (Euc m))) ≤ ENNReal.ofReal (N₄ * η) := by
        have htri : eLpNorm (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1),
            ∑ d : Fin (m + 1), fun x ↦
              ‖((F c d a b (σ k) - F c d a b (σ j)) : Euc m → ℝ) x‖)
            s (volume.restrict (W : Set (Euc m))) ≤
            ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1), ∑ d : Fin (m + 1),
              eLpNorm (fun x ↦ ‖((F c d a b (σ k) - F c d a b (σ j)) : Euc m → ℝ) x‖)
                s (volume.restrict (W : Set (Euc m))) := by
          exact (eLpNorm_sum_le Fact.out).trans (Finset.sum_le_sum fun a _ ↦
            (eLpNorm_sum_le Fact.out).trans (Finset.sum_le_sum fun b _ ↦
              (eLpNorm_sum_le Fact.out).trans (Finset.sum_le_sum fun c _ ↦
                eLpNorm_sum_le Fact.out)))
        refine htri.trans ?_
        have hterm : ∀ a b c d : Fin (m + 1),
            eLpNorm (fun x ↦ ‖((F c d a b (σ k) - F c d a b (σ j)) : Euc m → ℝ) x‖)
              s (volume.restrict (W : Set (Euc m))) ≤ ENNReal.ofReal η := fun a b c d ↦ by
          have hk_h : Nf c d a b ≤ k :=
            (Finset.le_sup (f := fun p : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1) ↦
              Nf p.1 p.2.1 p.2.2.1 p.2.2.2) (Finset.mem_univ (c, d, a, b))).trans
              ((le_max_right _ _).trans hk)
          have hj_h : Nf c d a b ≤ j :=
            (Finset.le_sup (f := fun p : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1) ↦
              Nf p.1 p.2.1 p.2.2.1 p.2.2.2) (Finset.mem_univ (c, d, a, b))).trans
              ((le_max_right _ _).trans hj)
          have hdist := (hNf c d a b k hk_h j hj_h).le
          rw [dist_eq_norm] at hdist
          rw [eLpNorm_norm _ ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
          refine (eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm).trans_le ?_
          rw [Lp.norm_def] at hdist
          exact (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)).symm.trans_le
            (ENNReal.ofReal_le_ofReal hdist)
        calc ∑ a, ∑ b, ∑ c, ∑ d,
                eLpNorm (fun x ↦ ‖((F c d a b (σ k) - F c d a b (σ j)) : Euc m → ℝ) x‖)
                  s (volume.restrict (W : Set (Euc m)))
            ≤ ∑ _a : Fin (m + 1), ∑ _b : Fin (m + 1), ∑ _c : Fin (m + 1), ∑ _d : Fin (m + 1),
                ENNReal.ofReal η :=
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
                Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ hterm a b c d
          _ = ((m + 1 : ℕ) ^ 4 : ℕ) • ENNReal.ofReal η := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_succ, mul_assoc]
          _ = ENNReal.ofReal (N₄ * η) := by
              rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
              push_cast [N₄]; rfl
      rw [lpNorm]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      have hae_le : ∀ᵐ x ∂volume.restrict (W : Set (Euc m)),
          ‖iteratedFDeriv ℝ 4 (v_seq (σ k) - v_seq (σ j)) x‖ ≤
            ‖(∑ a : Fin (m + 1), ∑ b : Fin (m + 1), ∑ c : Fin (m + 1),
              ∑ d : Fin (m + 1), fun x ↦
                ‖((F c d a b (σ k) - F c d a b (σ j)) : Euc m → ℝ) x‖) x‖ := by
        filter_upwards [hae_sub] with x hx
        simpa only [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] using hx
      have hae_asm : AEStronglyMeasurable
          (iteratedFDeriv ℝ 4 (v_seq (σ k) - v_seq (σ j)))
          (volume.restrict (W : Set (Euc m))) :=
        (ContinuousOn.continuousOn_iteratedFDeriv ((hv_cd (σ k)).sub (hv_cd (σ j)))
          W.isOpen (by norm_num)).aestronglyMeasurable W.isOpen.measurableSet
      exact (eLpNorm_mono_ae hae_asm hae_le).trans hsum_e
    have h4_eps :
        lpNorm (iteratedFDeriv ℝ 4 (v_seq (σ k) - v_seq (σ j))) s
          (volume.restrict (W : Set (Euc m))) < ε / 5 := by
      have hN4_ne : N₄ + 1 ≠ 0 := by positivity
      exact h4_sub_le.trans_lt (calc N₄ * η
          < (N₄ + 1) * η := mul_lt_mul_of_pos_right (lt_add_one _) hη
        _ = ε / 5 := by dsimp only [η]; field_simp [hN4_ne])
    rw [dist_eq_norm]
    refine hnorm_sub.trans_lt ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have ht0 := hlow_term ⟨0, by norm_num⟩
    have ht1 := hlow_term ⟨1, by norm_num⟩
    have ht2 := hlow_term ⟨2, by norm_num⟩
    have ht3 := hlow_term ⟨3, by norm_num⟩
    linarith

end W4sFromDir2Seq

private lemma shiftDir2_eq_basis_on_ball {m : ℕ} {Ω : Set (Euc m)}
    (hΩo : IsOpen Ω) {x₀ : Euc m} {r : ℝ} (hVΩ : ball x₀ r ⊆ Ω)
    (S₁ S₂ : DomainShiftFamily m Ω) {p q : Fin (m + 1)}
    (hS₁ : ∀ x ∈ ball x₀ r, S₁.X x = eBasis m q)
    (hS₂ : ∀ x ∈ ball x₀ r, S₂.X x = eBasis m p)
    {v : Euc m → ℝ} (hv : ContDiffOn ℝ 2 v Ω) :
    EqOn (shiftDir2 S₁.X S₂.X v)
      (fun x ↦ iteratedFDeriv ℝ 2 v x ![eBasis m p, eBasis m q]) (ball x₀ r) := by
  intro x hx
  have hq_ev : (fun y ↦ fderiv ℝ v y (S₁.X y)) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ v y (eBasis m q)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [hS₁ y hy]
  have hdv : DifferentiableAt ℝ (fderiv ℝ v) x :=
    ((hv.contDiffAt (hΩo.mem_nhds (hVΩ hx))).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  change fderiv ℝ (fun y ↦ fderiv ℝ v y (S₁.X y)) x (S₂.X x) =
    iteratedFDeriv ℝ 2 v x ![eBasis m p, eBasis m q]
  rw [hq_ev.fderiv_eq, hS₂ x hx]
  let evq : (Euc m →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (eBasis m q)
  have hclm := (evq.hasFDerivAt.comp x hdv.hasFDerivAt).fderiv
  exact (congrArg (fun L : Euc m →L[ℝ] ℝ ↦ L (eBasis m p)) hclm).trans
    (iteratedFDeriv_two_apply v x ![eBasis m p, eBasis m q]).symm

/-- **Interior local `W^{4,s}` patch**: around any `x₀ ∈ Ω`, there exists an open neighborhood
`V ⊆ Ω` of `x₀` and a constant `C_int > 0` (independent of `(u, φ, gW)`) such that any smooth
Monge–Ampère approximation sequence `u_seq` converging along `σ` in `C³(Ω)` admits a `W^{4,s}(V)`
representation bounded by `C_int` and Cauchy along `σ`. -/
theorem exists_interior_w4s_patch {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : ((m + 1 : ℕ) : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {θ' : ℝ≥0} (hθ' : 0 < θ') (hθ'1 : θ' < 1)
    {lam Lam M₃ lam_H Lam_H K_g1 K_g2Lp Mφ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM₃ : 0 ≤ M₃)
    (hlamH : 0 < lam_H) (hLamH : lam_H ≤ Lam_H)
    (hKg1 : 0 ≤ K_g1) (hKg2 : 0 ≤ K_g2Lp) (hMφ : 0 ≤ Mφ)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ Ω) :
    ∃ (V : Opens (EuclideanSpace ℝ (Fin (m + 1)))) (C_int : ℝ),
      V ≤ ⟨Ω, hΩ.isOpen⟩ ∧ x₀ ∈ V ∧ 0 < C_int ∧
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
        ∃ w_lp : ℕ → Wkp volume V s 4,
          (∀ k, (Wkp.value 4 (w_lp k) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
            =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin (m + 1))))]
            (u_seq k).toAmbientFun) ∧
          (∀ k, ‖w_lp k‖ ≤ C_int) ∧
          CauchySeq (fun k ↦ w_lp (σ k)) := by
  obtain ⟨r_op, hr_op, hball⟩ := Metric.isOpen_iff.1 hΩ.isOpen x₀ hx₀
  let r : ℝ := r_op / 4
  have hr : 0 < r := by positivity
  have hcb_sub : closedBall x₀ (2 * r) ⊆ Ω :=
    (closedBall_subset_ball (by dsimp only [r]; linarith)).trans hball
  let V : Opens (Euc m) := ⟨ball x₀ r, isOpen_ball⟩
  have hVΩ : V ≤ ⟨Ω, hΩ.isOpen⟩ :=
    fun _ hx ↦ hcb_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
  have hx₀V : x₀ ∈ V := mem_ball_self hr
  have hVb : Bornology.IsBounded (V : Set (Euc m)) := isBounded_ball
  choose S_x hS_x using fun p : Fin (m + 1) ↦
    exists_interior_domainShiftFamily hΩ.isOpen hr hcb_sub p
  choose B_X hBX_nn hBX_le using fun p : Fin (m + 1) ↦
    exists_shift_deriv_bound hΩ.isBounded 4 (S_x p).contDiff_X
  choose C_sh_pq hCsh_pq_pos hCsh_pq using fun pq : Fin (m + 1) × Fin (m + 1) ↦
    exists_tangential_shift_w2s_bounds hΩ hs hs_top hθ' hθ'1 hlam hlamLam hM₃ hlamH hLamH
      hKg1 hKg2 hMφ (S_x pq.2) (S_x pq.1)
  let C_sh : ℝ := Finset.univ.sup' Finset.univ_nonempty C_sh_pq
  have hCsh_nn : 0 ≤ C_sh :=
    (hCsh_pq_pos (0, 0)).le.trans
      (Finset.le_sup' C_sh_pq (Finset.mem_univ ((0 : Fin (m + 1)), 0)))
  let _ : IsFiniteMeasure (volume.restrict (V : Set (Euc m))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hVb.measure_lt_top⟩
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hΩ.isBounded.measure_lt_top⟩
  obtain ⟨C_int, hCint_pos, hw4⟩ := exists_wkp4_of_dir2Seq hVb hs_top hM₃ hM₃ hCsh_nn
  refine ⟨V, C_int, hVΩ, hx₀V, hCint_pos, fun {φ u_seq g g_cl Dg_cl u σ} hσ hφ_cont hφ_cd
      hφ_bdd hg_cd hg_bnd hg_d1 hg_lp2 hg_unif hg_cauchy hu_props hu_conv ↦ ?_⟩
  have hdir : ∀ p q : Fin (m + 1),
      Dir2Seq V s σ Set.univ M₃ C_sh
        (fun k x ↦ iteratedFDeriv ℝ 2 (u_seq k).toAmbientFun x ![eBasis m p, eBasis m q]) := by
    intro p q
    obtain ⟨hbd_pq, hcau_pq⟩ := hCsh_pq (p, q) hσ hφ_cont hφ_cd hφ_bdd hg_cd hg_bnd hg_d1 hg_lp2
      hg_unif hg_cauchy hu_props hu_conv
    let seq_pq : ℕ → Euc m → ℝ := fun k x ↦
      iteratedFDeriv ℝ 2 (u_seq k).toAmbientFun x ![eBasis m p, eBasis m q]
    let sh_ext : ℕ → Euc m → ℝ := fun k ↦
      shiftDir2Ext hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le (S_x q).X (S_x p).X (u_seq k)
    let sh_op : ℕ → Euc m → ℝ := fun k ↦ shiftDir2 (S_x q).X (S_x p).X (u_seq k).toAmbientFun
    have hsh_eq_ext : ∀ k, EqOn (sh_ext k) (sh_op k) Ω := fun k ↦
      shiftDir2Ext_eqOn_open hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le
        ((S_x q).contDiff_X.of_le (by norm_num)).contDiffOn (S_x p).X (u_seq k)
    have hsh_eq_V : ∀ k, EqOn (sh_op k) (seq_pq k) V := fun k ↦
      shiftDir2_eq_basis_on_ball hΩ.isOpen hVΩ (S_x q) (S_x p)
        (fun x hx ↦ by simpa [eBasis_def] using hS_x q x hx)
        (fun x hx ↦ by simpa [eBasis_def] using hS_x p x hx)
        ((u_seq k).contDiffOn.of_le (by norm_num))
    have hsh_cd_Ω : ∀ k, ContDiffOn ℝ 2 (sh_op k) Ω := fun k ↦
      (shiftDir2Ext_contDiffOn hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le
        ((S_x q).contDiff_X.of_le (by norm_num)).contDiffOn
        ((S_x p).contDiff_X.of_le (by norm_num)).contDiffOn (u_seq k)).congr
        (fun x hx ↦ (hsh_eq_ext k hx).symm)
    have hsh_mem_Ω : ∀ k, MemLp (iteratedFDeriv ℝ 2 (sh_op k)) s (volume.restrict Ω) := by
      intro k
      have hm : AEStronglyMeasurable (iteratedFDeriv ℝ 2 (sh_op k)) (volume.restrict Ω) :=
        (ContinuousOn.continuousOn_iteratedFDeriv (hsh_cd_Ω k) hΩ.isOpen
          (by norm_num)).aestronglyMeasurable hΩ.isOpen.measurableSet
      refine MemLp.of_bound hm (32 * B_X q * B_X p * ‖u_seq k‖) ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      have hev : sh_op k =ᶠ[𝓝 x] sh_ext k :=
        Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ (hsh_eq_ext k hy).symm
      rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds]
      exact shiftDir2Ext_deriv_bound hΩ.isOpen hΩ.isBounded hΩ.convex hθ'1.le
        ((S_x q).contDiff_X.of_le (by norm_num)).contDiffOn
        ((S_x p).contDiff_X.of_le (by norm_num)).contDiffOn
        (hBX_nn q) (hBX_nn p)
        (fun j hj y hy ↦ hBX_le q j (hj.trans (by norm_num)) y (subset_closure hy))
        (fun j hj y hy ↦ hBX_le p j (hj.trans (by norm_num)) y (subset_closure hy))
        (u_seq k) 2 le_rfl x hx
    let ev2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Euc m) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc m) ℝ ![eBasis m p, eBasis m q]
    have hev2_norm : ‖ev2‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
      rw [one_mul]
      calc ‖ev2 A‖ = ‖A ![eBasis m p, eBasis m q]‖ := rfl
        _ ≤ ‖A‖ * ∏ _i : Fin 2, (1 : ℝ) := by
            have hle := A.le_opNorm ![eBasis m p, eBasis m q]
            refine hle.trans_eq ?_
            simp [Fin.prod_univ_two, eBasis_def, PiLp.norm_single]
        _ = ‖A‖ := by simp
    have hseq_cd_Ω : ∀ k, ContDiffOn ℝ 2 (seq_pq k) Ω := fun k x hx ↦
      (ev2.contDiff.contDiffAt.comp x
        (((u_seq k).contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hx)).iteratedFDeriv_right
          (m := 2) (by norm_num))).contDiffWithinAt
    refine dir2Seq_of_lpNorm2_c1 hM₃ hCsh_nn (fun k ↦ (hseq_cd_Ω k).mono hVΩ) ?_ ?_ ?_ ?_ ?_
    · intro k i hi x hxV
      have hxΩ : x ∈ Ω := hVΩ hxV
      rcases i with _ | _ | i
      · rw [norm_iteratedFDeriv_zero]
        calc ‖ev2 (iteratedFDeriv ℝ 2 (u_seq k).toAmbientFun x)‖
            ≤ ‖ev2‖ * ‖iteratedFDeriv ℝ 2 (u_seq k).toAmbientFun x‖ := ev2.le_opNorm _
          _ ≤ 1 * M₃ := mul_le_mul hev2_norm ((hu_props k).2.2.1 2 (by norm_num) x hxΩ)
              (norm_nonneg _) zero_le_one
          _ = M₃ := one_mul _
      · rw [norm_iteratedFDeriv_one]
        have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (u_seq k).toAmbientFun) x :=
          (((u_seq k).contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hxΩ)).iteratedFDeriv_right
            (m := 2) (by norm_num)).differentiableAt (by norm_num)
        have hfd : fderiv ℝ (seq_pq k) x =
            ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (u_seq k).toAmbientFun) x) :=
          (ev2.hasFDerivAt.comp x hd2.hasFDerivAt).fderiv
        rw [hfd]
        calc ‖ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (u_seq k).toAmbientFun) x)‖
            ≤ ‖ev2‖ * ‖fderiv ℝ (iteratedFDeriv ℝ 2 (u_seq k).toAmbientFun) x‖ :=
              ev2.opNorm_comp_le _
          _ = ‖ev2‖ * ‖iteratedFDeriv ℝ 3 (u_seq k).toAmbientFun x‖ := by
              rw [norm_fderiv_iteratedFDeriv]
          _ ≤ 1 * M₃ := mul_le_mul hev2_norm ((hu_props k).2.2.1 3 (by norm_num) x hxΩ)
              (norm_nonneg _) zero_le_one
          _ = M₃ := one_mul _
      · omega
    · intro i hi ε hε
      obtain ⟨N, hN⟩ := hu_conv (ε / 2) (half_pos hε)
      refine ⟨N, fun k hk j hj x hxV ↦ ?_⟩
      have hxΩ : x ∈ Ω := hVΩ hxV
      have hk0 : ContDiffAt ℝ 2 (seq_pq (σ k)) x :=
        (hseq_cd_Ω (σ k)).contDiffAt (hΩ.isOpen.mem_nhds hxΩ)
      have hj0 : ContDiffAt ℝ 2 (seq_pq (σ j)) x :=
        (hseq_cd_Ω (σ j)).contDiffAt (hΩ.isOpen.mem_nhds hxΩ)
      rcases i with _ | _ | i
      · rw [← iteratedFDeriv_sub_apply (hk0.of_le (by norm_num)) (hj0.of_le (by norm_num)),
          norm_iteratedFDeriv_zero]
        have heq : (seq_pq (σ k) - seq_pq (σ j)) x =
            ev2 (iteratedFDeriv ℝ 2 (u_seq (σ k)).toAmbientFun x -
              iteratedFDeriv ℝ 2 (u_seq (σ j)).toAmbientFun x) := by
          simp [seq_pq, ev2]
        rw [heq]
        calc ‖ev2 (iteratedFDeriv ℝ 2 (u_seq (σ k)).toAmbientFun x -
                iteratedFDeriv ℝ 2 (u_seq (σ j)).toAmbientFun x)‖
            ≤ ‖ev2‖ * ‖iteratedFDeriv ℝ 2 (u_seq (σ k)).toAmbientFun x -
                iteratedFDeriv ℝ 2 (u_seq (σ j)).toAmbientFun x‖ := ev2.le_opNorm _
          _ ≤ 1 * (‖iteratedFDeriv ℝ 2 (u_seq (σ k)).toAmbientFun x -
                iteratedFDeriv ℝ 2 u x‖ +
                ‖iteratedFDeriv ℝ 2 (u_seq (σ j)).toAmbientFun x -
                iteratedFDeriv ℝ 2 u x‖) := by
              refine mul_le_mul hev2_norm ?_ (norm_nonneg _) zero_le_one
              rw [norm_sub_rev (iteratedFDeriv ℝ 2 (u_seq (σ j)).toAmbientFun x)]
              exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 1 * (ε / 2 + ε / 2) := mul_le_mul_of_nonneg_left
              (add_le_add (hN k hk 2 (by norm_num) x hxΩ) (hN j hj 2 (by norm_num) x hxΩ))
              zero_le_one
          _ = ε := by ring
      · change ‖iteratedFDeriv ℝ 1 (seq_pq (σ k)) x -
          iteratedFDeriv ℝ 1 (seq_pq (σ j)) x‖ ≤ ε
        rw [← iteratedFDeriv_sub_apply (hk0.of_le (by norm_num)) (hj0.of_le (by norm_num)),
          norm_iteratedFDeriv_one,
          fderiv_sub (hk0.differentiableAt (by norm_num)) (hj0.differentiableAt (by norm_num))]
        have hdk : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (u_seq (σ k)).toAmbientFun) x :=
          (((u_seq (σ k)).contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hxΩ)).iteratedFDeriv_right
            (m := 2) (by norm_num)).differentiableAt (by norm_num)
        have hdj : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (u_seq (σ j)).toAmbientFun) x :=
          (((u_seq (σ j)).contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hxΩ)).iteratedFDeriv_right
            (m := 2) (by norm_num)).differentiableAt (by norm_num)
        have hfk : fderiv ℝ (seq_pq (σ k)) x =
            ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (u_seq (σ k)).toAmbientFun) x) :=
          (ev2.hasFDerivAt.comp x hdk.hasFDerivAt).fderiv
        have hfj : fderiv ℝ (seq_pq (σ j)) x =
            ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (u_seq (σ j)).toAmbientFun) x) :=
          (ev2.hasFDerivAt.comp x hdj.hasFDerivAt).fderiv
        rw [hfk, hfj, ← ContinuousLinearMap.comp_sub]
        have hcd3k : ContDiffAt ℝ 3 (u_seq (σ k)).toAmbientFun x :=
          ((u_seq (σ k)).contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hxΩ)).of_le (by norm_num)
        have hcd3j : ContDiffAt ℝ 3 (u_seq (σ j)).toAmbientFun x :=
          ((u_seq (σ j)).contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hxΩ)).of_le (by norm_num)
        have hfd3 : fderiv ℝ (iteratedFDeriv ℝ 2 (u_seq (σ k)).toAmbientFun) x -
            fderiv ℝ (iteratedFDeriv ℝ 2 (u_seq (σ j)).toAmbientFun) x =
            fderiv ℝ (iteratedFDeriv ℝ 2
              ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun)) x := by
          have hev : iteratedFDeriv ℝ 2
              ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun) =ᶠ[𝓝 x]
              fun y ↦ iteratedFDeriv ℝ 2 (u_seq (σ k)).toAmbientFun y -
                iteratedFDeriv ℝ 2 (u_seq (σ j)).toAmbientFun y :=
            Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hxΩ) fun y hy ↦
              iteratedFDeriv_sub_apply
                (((u_seq (σ k)).contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hy)).of_le
                  (by norm_num))
                (((u_seq (σ j)).contDiffOn.contDiffAt (hΩ.isOpen.mem_nhds hy)).of_le
                  (by norm_num))
          rw [hev.fderiv_eq]
          exact (hdk.hasFDerivAt.sub hdj.hasFDerivAt).fderiv.symm
        have hsub3 : iteratedFDeriv ℝ 3
            ((u_seq (σ k)).toAmbientFun - (u_seq (σ j)).toAmbientFun) x =
            iteratedFDeriv ℝ 3 (u_seq (σ k)).toAmbientFun x -
              iteratedFDeriv ℝ 3 (u_seq (σ j)).toAmbientFun x :=
          iteratedFDeriv_sub_apply hcd3k hcd3j
        calc ‖ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (u_seq (σ k)).toAmbientFun) x -
                fderiv ℝ (iteratedFDeriv ℝ 2 (u_seq (σ j)).toAmbientFun) x)‖
            ≤ ‖ev2‖ * ‖fderiv ℝ (iteratedFDeriv ℝ 2 (u_seq (σ k)).toAmbientFun) x -
                fderiv ℝ (iteratedFDeriv ℝ 2 (u_seq (σ j)).toAmbientFun) x‖ :=
              ev2.opNorm_comp_le _
          _ = ‖ev2‖ * ‖iteratedFDeriv ℝ 3 (u_seq (σ k)).toAmbientFun x -
                iteratedFDeriv ℝ 3 (u_seq (σ j)).toAmbientFun x‖ := by
              rw [hfd3, norm_fderiv_iteratedFDeriv, ← hsub3]
          _ ≤ 1 * (‖iteratedFDeriv ℝ 3 (u_seq (σ k)).toAmbientFun x -
                iteratedFDeriv ℝ 3 u x‖ +
                ‖iteratedFDeriv ℝ 3 (u_seq (σ j)).toAmbientFun x -
                iteratedFDeriv ℝ 3 u x‖) := by
              refine mul_le_mul hev2_norm ?_ (norm_nonneg _) zero_le_one
              rw [norm_sub_rev (iteratedFDeriv ℝ 3 (u_seq (σ j)).toAmbientFun x)]
              exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 1 * (ε / 2 + ε / 2) := mul_le_mul_of_nonneg_left
              (add_le_add (hN k hk 3 (by norm_num) x hxΩ) (hN j hj 3 (by norm_num) x hxΩ))
              zero_le_one
          _ = ε := by ring
      · omega
    · intro k
      refine ((hsh_mem_Ω k).mono_measure (Measure.restrict_mono hVΩ le_rfl)).ae_eq ?_
      filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hxV
      have hev : sh_op k =ᶠ[𝓝 x] seq_pq k :=
        Filter.eventually_of_mem (V.isOpen.mem_nhds hxV) fun y hy ↦ hsh_eq_V k hy
      exact (hev.iteratedFDeriv ℝ 2).eq_of_nhds
    · intro k
      have hae : iteratedFDeriv ℝ 2 (seq_pq k) =ᵐ[volume.restrict (V : Set (Euc m))]
          iteratedFDeriv ℝ 2 (sh_op k) := by
        filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hxV
        have hev : seq_pq k =ᶠ[𝓝 x] sh_op k :=
          Filter.eventually_of_mem (V.isOpen.mem_nhds hxV) fun y hy ↦ (hsh_eq_V k hy).symm
        exact (hev.iteratedFDeriv ℝ 2).eq_of_nhds
      rw [lpNorm, eLpNorm_congr_ae hae]
      exact (ENNReal.toReal_mono (hsh_mem_Ω k).eLpNorm_lt_top.ne
        (eLpNorm_mono_measure _ (Measure.restrict_mono hVΩ le_rfl))).trans
        ((hbd_pq k).trans (Finset.le_sup' C_sh_pq (Finset.mem_univ (p, q))))
    · intro ε hε
      obtain ⟨N, hN⟩ := hcau_pq ε hε
      refine ⟨N, fun k hk j hj ↦ ?_⟩
      have hae : iteratedFDeriv ℝ 2 (seq_pq (σ k) - seq_pq (σ j))
          =ᵐ[volume.restrict (V : Set (Euc m))]
          iteratedFDeriv ℝ 2 (sh_op (σ k) - sh_op (σ j)) := by
        filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hxV
        have hev : seq_pq (σ k) - seq_pq (σ j) =ᶠ[𝓝 x] sh_op (σ k) - sh_op (σ j) :=
          Filter.eventually_of_mem (V.isOpen.mem_nhds hxV) fun y hy ↦ by
            simp only [Pi.sub_apply, hsh_eq_V (σ k) hy, hsh_eq_V (σ j) hy]
        exact (hev.iteratedFDeriv ℝ 2).eq_of_nhds
      have hmem_sub : MemLp (iteratedFDeriv ℝ 2 (sh_op (σ k) - sh_op (σ j))) s
          (volume.restrict Ω) := by
        refine ((hsh_mem_Ω (σ k)).sub (hsh_mem_Ω (σ j))).ae_eq ?_
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
        exact (iteratedFDeriv_sub_apply
          ((hsh_cd_Ω (σ k)).contDiffAt (hΩ.isOpen.mem_nhds hxΩ))
          ((hsh_cd_Ω (σ j)).contDiffAt (hΩ.isOpen.mem_nhds hxΩ))).symm
      rw [lpNorm, eLpNorm_congr_ae hae]
      exact (ENNReal.toReal_mono hmem_sub.eLpNorm_lt_top.ne
        (eLpNorm_mono_measure _ (Measure.restrict_mono hVΩ le_rfl))).trans (hN k hk j hj)
  exact hw4
    (fun k ↦ (u_seq k).contDiffOn.mono hVΩ)
    (fun k j hj x hxV ↦ (hu_props k).2.2.1 j hj x (hVΩ hxV))
    (fun j hj ε hε ↦ by
      obtain ⟨N, hN⟩ := hu_conv (ε / 2) (half_pos hε)
      refine ⟨N, fun k hk m' hm' x hxV ↦ ?_⟩
      calc ‖iteratedFDeriv ℝ j (u_seq (σ k)).toAmbientFun x -
              iteratedFDeriv ℝ j (u_seq (σ m')).toAmbientFun x‖
          ≤ ‖iteratedFDeriv ℝ j (u_seq (σ k)).toAmbientFun x - iteratedFDeriv ℝ j u x‖ +
              ‖iteratedFDeriv ℝ j (u_seq (σ m')).toAmbientFun x - iteratedFDeriv ℝ j u x‖ := by
            rw [norm_sub_rev (iteratedFDeriv ℝ j (u_seq (σ m')).toAmbientFun x)]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (hN k hk j hj x (hVΩ hxV))
            (hN m' hm' j hj x (hVΩ hxV))
        _ = ε := add_halves ε)
    hdir

end TauCeti.PDE

end

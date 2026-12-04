module

public import PaperLib.Dynamics.Flow.Fenichel.GraphRegularity

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Flow-Invariance of the Fenichel $C^r$ Center-Stable Graph

Starting from the $C^r$ graph-transform fixed point `u_star` produced by
`PaperLib.Dynamics.exists_smooth_graphOp_fixedPoint`, this module establishes exact time-`T_step`
invariance and local continuous-time `D.flow`-invariance of the center-stable graph over
`tubeOpen T U_M (ρ / 2)`.

## Main declarations

* `PaperLib.Dynamics.exists_centerStableGraph`: existence of a $C^r$ center-stable graph map
  `u : E → E` on `tubeOpen T U_M ρ` satisfying uniform $C^0$ and $C^1$ bounds, unstable-projection
  and `projCS`-invariance, and local flow-invariance under `D.flow`.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53–98, §IV–V, Theorem 9.1.
* C. Kuehn, *Multiple Time Scale Dynamics*, Applied Mathematical Sciences **191**,
  Springer, 2015, Chapter 3, Theorem 3.1.4.
-/

public section

namespace PaperLib.Dynamics

open Set Filter Topology Metric ContinuousLinearMap

section CenterStableInvariance

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Exact Time-`T_step` and Local `D.flow`-Invariance -/

/-- Exact forward invariance of `graph u_star` under the time-`T_step` map `D.flow T_step`,
together with contraction of the stable coordinate into `tubeOpen T U_M (ρ / 2)`. -/
private theorem graph_timeT_invariant {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    {u_star : E → E}
    (hu_C0 : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖u_star y‖ ≤ fiberRadius M ρ T_step)
    (hu_fix : ∀ y ∈ closure (tubeOpen T U_M ρ), u_star y = graphOp D u_star y)
    (hu_Pu : ∀ y ∈ closure (tubeOpen T U_M ρ), S.Pu (T.π y) (u_star y) = u_star y)
    (hu_proj : ∀ y ∈ closure (tubeOpen T U_M ρ), u_star (projCS T y) = u_star y)
    {y : E} (hy : y ∈ tubeOpen T U_M (ρ / 2)) :
    let z := projCS T y + u_star y
    let gz := D.flow T_step z
    z ∈ tubeOpen T U_M (ρ / 2) ∧
    ‖u_star y‖ ≤ fiberRadius M ρ T_step / 4 ∧
    gz ∈ tubeOpen T U_M (ρ / 2) ∧
    coordU T gz = u_star gz ∧
    gz = projCS T gz + u_star gz := by
  let U : Set E := tubeOpen T U_M ρ
  let K : Set E := closure U
  let r_w : ℝ := fiberRadius M ρ T_step
  have hder := P.derived
  have hK_sub : K ⊆ tubeClosed T U_M ρ :=
    closure_tubeOpen_subset_tubeClosed T D.hK₀_comp D.hK₀_sub D.hM₀_clUM D.h2ρ_lt_δ
  have hy_U : y ∈ U := ⟨hy.1, hy.2.1, by linarith [hy.2.2.1, D.hρ], by linarith [hy.2.2.2, D.hρ]⟩
  have hyK : y ∈ K := subset_closure hy_U
  have hrw_pos : 0 < r_w := fiberRadius_pos D.hM D.hρ
  have hfr := mul_fiberRadius_le D.hM D.hρ D.hT_step
  have hM_ge : 1 ≤ M := D.hM
  have hrw_lt_half : r_w < ρ / 2 := by nlinarith only [hfr.1, hM_ge, hrw_pos, D.hρ]
  have hPu_y : S.Pu (T.π y) (u_star y) = u_star y := hu_Pu y hyK
  let z : E := projCS T y + u_star y
  have hz_eq : z = projCS T y + S.Pu (T.π y) (u_star y) := by rw [hPu_y]
  have hz_ret := liftPt_retract D (hK_sub hyK) (w := u_star y) (by
    rw [hPu_y]; exact (hu_C0 y hyK).trans (by linarith only [hrw_lt_half, D.hρ]))
  rw [← hz_eq] at hz_ret
  have hz_half : z ∈ tubeOpen T U_M (ρ / 2) := by
    refine ⟨hz_ret.1, ?_, ?_, ?_⟩
    · rw [hz_ret.2.1]; exact hy.2.1
    · rw [hz_ret.2.2.1]; exact hy.2.2.1
    · rw [hz_ret.2.2.2.1, hPu_y]; exact (hu_C0 y hyK).trans_lt hrw_lt_half
  -- Bound `‖u_star y‖ ≤ r_w / 4` directly from the fixed-point equation
  have hu_quarter : ‖u_star y‖ ≤ r_w / 4 := by
    have hψ_U : basePush D (y, u_star y) ∈ U :=
      ((liftFlow_mem_tube_and_unstableRem_le D P (hK_sub hyK) (hu_C0 y hyK)).2.2.1 hy_U).2
    have hrem : ‖unstableRem D (y, u_star y)‖ ≤ r_w / 4 :=
      (liftFlow_mem_tube_and_unstableRem_le D P (hK_sub hyK) (hu_C0 y hyK)).2.2.2.trans
        hder.2.2.2.2.2.2.2.1
    have hdiff : ‖u_star (basePush D (y, u_star y)) - unstableRem D (y, u_star y)‖ ≤
        r_w + r_w / 4 :=
      (norm_sub_le _ _).trans (add_le_add (hu_C0 _ (subset_closure hψ_U)) hrem)
    rw [hu_fix y hyK, graphOp_eq]
    have hlin := (linUnstableInv_norm_le D (hK_sub hyK)).trans hder.2.2.2.1
    calc ‖linUnstableInv T T_step y (u_star (basePush D (y, u_star y)) -
            unstableRem D (y, u_star y))‖
        ≤ ‖linUnstableInv T T_step y‖ *
            ‖u_star (basePush D (y, u_star y)) - unstableRem D (y, u_star y)‖ := le_opNorm _ _
      _ ≤ (1 / 64) * (r_w + r_w / 4) := mul_le_mul hlin hdiff (norm_nonneg _) (by norm_num)
      _ ≤ r_w / 4 := by linarith only [hrw_pos]
  let gz : E := D.flow T_step z
  have hgz_lf : gz = liftFlow D (y, u_star y) := by
    rw [liftFlow_eq, ← hz_eq]
  have hlf_info := liftFlow_mem_tube_and_unstableRem_le D P (hK_sub hyK) (hu_C0 y hyK)
  have hgz_U : gz ∈ U := by rw [hgz_lf]; exact (hlf_info.2.2.1 hy_U).1
  have hgz_K : gz ∈ K := subset_closure hgz_U
  -- Exact graph identity `coordU T gz = u_star gz` via `linUnstableInv` injectivity on `Pu`
  have hcoordU_eq : coordU T gz = u_star gz := by
    have hbp_eq : basePush D (y, u_star y) = projCS T gz := by
      rw [basePush_eq, ← hgz_lf]
    have hfx := hu_fix y hyK
    rw [graphOp_eq, hbp_eq, hu_proj gz hgz_K, unstableRem_eq, ← hgz_lf] at hfx
    have hexp_app : linUnstableInv T T_step y (NormedSpace.exp (T_step • S.A₀ (T.π y))
        (S.Pu (T.π y) (u_star y))) = u_star y := by
      rw [linUnstableInv_exp_apply T T_step (hK_sub hyK).1, hPu_y]
    let v : E := u_star gz - coordU T gz
    have hlin_v : linUnstableInv T T_step y v = 0 := by
      have h1 : linUnstableInv T T_step y (u_star gz - (coordU T gz -
          NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) (u_star y)))) =
          linUnstableInv T T_step y v + u_star y := by
        have hsp : u_star gz - (coordU T gz -
            NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) (u_star y))) =
            v + NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) (u_star y)) := by
          dsimp only [v]; abel
        rw [hsp, map_add, hexp_app]
      rw [h1] at hfx
      have : linUnstableInv T T_step y v = u_star y - u_star y := by
        calc linUnstableInv T T_step y v
            = (linUnstableInv T T_step y v + u_star y) - u_star y := by abel
          _ = u_star y - u_star y := by rw [← hfx]
      simpa using this
    -- Multiply on the left by `exp (T_step • A₀ (T.π y))` to get `S.Pu (T.π y) v = 0`
    have hPu_y_v : S.Pu (T.π y) v = 0 := by
      have hcomm : Commute (T_step • S.A₀ (T.π y)) ((-T_step) • S.A₀ (T.π y)) := by
        simp [neg_smul]
      have hmul : NormedSpace.exp (T_step • S.A₀ (T.π y)) *
          NormedSpace.exp ((-T_step) • S.A₀ (T.π y)) = 1 := by
        let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
        rw [← NormedSpace.exp_add_of_commute hcomm]
        simp [neg_smul]
      have h0 : NormedSpace.exp (T_step • S.A₀ (T.π y)) (linUnstableInv T T_step y v) = 0 := by
        rw [hlin_v, map_zero]
      rw [linUnstableInv_eq, comp_apply] at h0
      have h1 : (NormedSpace.exp (T_step • S.A₀ (T.π y)) *
          NormedSpace.exp ((-T_step) • S.A₀ (T.π y))) (S.Pu (T.π y) v) = 0 := h0
      rwa [hmul, one_apply_eq_self] at h1
    -- Meanwhile `S.Pu (T.π gz) v = v`, and `‖S.Pu (T.π gz) - S.Pu (T.π y)‖ ≤ δ_flow < 1`
    have hPu_gz_v : S.Pu (T.π gz) v = v := by
      have hgzW : T.π gz ∈ S.W := T.V_subset_W (T.mapsTo_M₀ gz hgz_U.1).2
      have h1 : S.Pu (T.π gz) (u_star gz) = u_star gz := hu_Pu gz hgz_K
      have h2 : S.Pu (T.π gz) (coordU T gz) = coordU T gz := by
        rw [coordU_eq]
        have hid := congrFun (congrArg DFunLike.coe (S.idem_Pu (T.π gz) hgzW)) (gz - T.π gz)
        simpa [mul_def, comp_apply] using hid
      simp only [v, map_sub, h1, h2]
    have hproj_cl := D.hflow_proj_close z hz_ret.2.2.2.2 T_step ⟨by linarith [D.hT_step], le_rfl⟩
    rw [hz_ret.2.1, ← CutoffFlowSpec.flow_eq] at hproj_cl
    have hPu_diff : ‖S.Pu (T.π gz) - S.Pu (T.π y)‖ ≤ δ_flow := by
      have h1 : 0 ≤ ‖S.Pc (T.π gz) - S.Pc (T.π y)‖ := norm_nonneg _
      have h2 : 0 ≤ ‖S.Ps (T.π gz) - S.Ps (T.π y)‖ := norm_nonneg _
      linarith only [hproj_cl, h1, h2]
    have hv_eq : v = (S.Pu (T.π gz) - S.Pu (T.π y)) v := by
      simp only [sub_apply, hPu_gz_v, hPu_y_v, sub_zero]
    have hv_le : ‖v‖ ≤ δ_flow * ‖v‖ := by
      calc ‖v‖ = ‖(S.Pu (T.π gz) - S.Pu (T.π y)) v‖ := by rw [← hv_eq]
        _ ≤ ‖S.Pu (T.π gz) - S.Pu (T.π y)‖ * ‖v‖ := le_opNorm _ _
        _ ≤ δ_flow * ‖v‖ := mul_le_mul_of_nonneg_right hPu_diff (norm_nonneg v)
    have hv_zero : v = 0 := norm_le_zero_iff.mp (by
      have hδ := hder.2.2.2.2.2.2.2.2.2
      nlinarith only [hv_le, hδ, norm_nonneg v])
    exact (sub_eq_zero.mp hv_zero).symm
  -- Reconstruct `gz = projCS T gz + u_star gz` from `T.proj_eq_zero` and `S.sum_projs`
  have hgz_decomp : gz = projCS T gz + u_star gz := by
    have hgzW : T.π gz ∈ S.W := T.V_subset_W (T.mapsTo_M₀ gz hgz_U.1).2
    have hsum := congrFun (congrArg DFunLike.coe (S.sum_projs (T.π gz) hgzW)) (gz - T.π gz)
    simp only [add_apply, one_apply_eq_self, T.proj_eq_zero gz hgz_U.1,
      zero_add] at hsum
    rw [← hcoordU_eq, projCS_eq, coordU_eq]
    calc gz = T.π gz + (gz - T.π gz) := by abel
      _ = T.π gz + (S.Ps (T.π gz) (gz - T.π gz) + S.Pu (T.π gz) (gz - T.π gz)) := by
        exact congrArg (T.π gz + ·) hsum.symm
      _ = (T.π gz + S.Ps (T.π gz) (gz - T.π gz)) + S.Pu (T.π gz) (gz - T.π gz) := by abel
  -- Show `gz ∈ tubeOpen T U_M (ρ / 2)` (stable coordinate `< ρ / 2`, unstable `≤ r_w`)
  have hgz_half : gz ∈ tubeOpen T U_M (ρ / 2) := by
    refine ⟨hgz_U.1, hgz_U.2.1, ?_, ?_⟩
    · -- Bound `‖S.Ps (T.π gz) (gz - T.π gz)‖ < ρ / 2`
      have hxK : T.π y ∈ K₀ := D.hM₀_clUM ⟨(T.mapsTo_M₀ y hy.1).1, (hK_sub hyK).2.1⟩
      have hxW : T.π y ∈ S.W := T.V_subset_W (T.mapsTo_M₀ y hy.1).2
      have hgzK₀ : T.π gz ∈ K₀ := D.hM₀_clUM ⟨(T.mapsTo_M₀ gz hgz_U.1).1, (hK_sub hgz_K).2.1⟩
      have hPs_gz_bd : ‖S.Ps (T.π gz)‖ ≤ M := (D.hK₀_bounds _ hgzK₀).2.1
      have ht_mem : T_step ∈ Icc (-T_step) T_step := ⟨by linarith [D.hT_step], le_rfl⟩
      have hfl_C0 := D.hflow_C0 z hz_ret.2.2.2.2 T_step ht_mem
      have hfl_π := D.hflow_π_C0 z hz_ret.2.2.2.2 T_step ht_mem
      have hfl_p := D.hflow_proj_close z hz_ret.2.2.2.2 T_step ht_mem
      rw [← CutoffFlowSpec.flow_eq] at hfl_C0 hfl_π hfl_p
      rw [hz_ret.2.1] at hfl_π hfl_p
      let v_lin : E := linModelFlow T T_step z - T.π y
      have hv_lin_eq : v_lin = NormedSpace.exp (T_step • S.A₀ (T.π y))
          (S.Ps (T.π y) (y - T.π y)) +
          NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) (u_star y)) := by
        dsimp only [v_lin]
        rw [linModelFlow_eq, sub_pi_eq_Ps_add_Pu T hz_ret.1, hz_ret.2.2.1, hz_ret.2.2.2.1,
          hz_ret.2.1, add_sub_cancel_left, map_add]
      have hcomm_s : Commute (S.Ps (T.π y)) (NormedSpace.exp (T_step • S.A₀ (T.π y))) :=
        ((S.comm_A₀_Ps (T.π y) hxW).symm.smul_right T_step).exp_right
      have hcomm_u : Commute (S.Pu (T.π y)) (NormedSpace.exp (T_step • S.A₀ (T.π y))) :=
        ((S.comm_A₀_Pu (T.π y) hxW).symm.smul_right T_step).exp_right
      have hPs_vlin : S.Ps (T.π y) v_lin =
          NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Ps (T.π y) (y - T.π y)) := by
        rw [hv_lin_eq, map_add]
        have h1 : S.Ps (T.π y) (NormedSpace.exp (T_step • S.A₀ (T.π y))
            (S.Ps (T.π y) (y - T.π y))) =
            (S.Ps (T.π y) * NormedSpace.exp (T_step • S.A₀ (T.π y)) *
              S.Ps (T.π y)) (y - T.π y) := rfl
        have h2 : S.Ps (T.π y) (NormedSpace.exp (T_step • S.A₀ (T.π y))
            (S.Pu (T.π y) (u_star y))) =
            (S.Ps (T.π y) * NormedSpace.exp (T_step • S.A₀ (T.π y)) *
              S.Pu (T.π y)) (u_star y) := rfl
        rw [h1, h2, hcomm_s.eq, mul_assoc, S.idem_Ps (T.π y) hxW, mul_assoc,
          S.mul_Ps_Pu (T.π y) hxW, mul_zero]
        simp
      have hs_lin : ‖NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Ps (T.π y) (y - T.π y))‖ ≤
          (1 / 64) * ρ := by
        have hd := S.decay_s (T.π y) hxW T_step D.hT_step.le (S.Ps (T.π y) (y - T.π y))
        have hid := congrFun (congrArg DFunLike.coe (S.idem_Ps (T.π y) hxW)) (y - T.π y)
        simp only [mul_def, comp_apply] at hid
        rw [hid] at hd
        calc _ ≤ S.Kh * Real.exp (-S.α * T_step) * ‖S.Ps (T.π y) (y - T.π y)‖ := hd
          _ ≤ (1 / 64) * ρ := mul_le_mul hder.2.2.2.1 (by linarith [hy.2.2.1, D.hρ])
              (norm_nonneg _) (by norm_num)
      have hu_lin : ‖NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Pu (T.π y) (u_star y))‖ ≤
          (1 / 16) * ρ := by
        have hA := (D.hK₀_bounds _ hxK).2.2.2
        have hexp : ‖NormedSpace.exp (T_step • S.A₀ (T.π y))‖ ≤ Real.exp (T_step * M) := by
          refine (norm_exp_clm_le _).trans (Real.exp_le_exp.mpr ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos D.hT_step]
          exact mul_le_mul_of_nonneg_left hA D.hT_step.le
        rw [hPu_y]
        calc _ ≤ Real.exp (T_step * M) * r_w :=
              (le_opNorm _ _).trans (mul_le_mul hexp (hu_C0 y hyK) (norm_nonneg _)
                (Real.exp_nonneg _))
          _ ≤ (1 / 16) * ρ := by
              have hM_nn : 0 ≤ Real.exp (T_step * M) * r_w := by positivity
              have h1 : Real.exp (T_step * M) * r_w ≤ M * Real.exp (T_step * M) * r_w := by
                nlinarith only [D.hM, hM_nn]
              linarith only [h1, hfr.2]
      have hv_lin_bd : ‖v_lin‖ ≤ ρ := by
        rw [hv_lin_eq]
        exact (norm_add_le _ _).trans (by linarith only [hs_lin, hu_lin, D.hρ])
      have herr_sub : ‖(gz - T.π gz) - v_lin‖ ≤ (M + 3) * δ_flow * ρ := by
        have hsp : (gz - T.π gz) - v_lin = (gz - linModelFlow T T_step z) - (T.π gz - T.π y) := by
          dsimp only [v_lin]; abel
        rw [hsp]
        linarith only [norm_sub_le (gz - linModelFlow T T_step z) (T.π gz - T.π y), hfl_C0, hfl_π]
      have hPs_diff : ‖S.Ps (T.π gz) - S.Ps (T.π y)‖ ≤ δ_flow := by
        have h1 : 0 ≤ ‖S.Pc (T.π gz) - S.Pc (T.π y)‖ := norm_nonneg _
        have h2 : 0 ≤ ‖S.Pu (T.π gz) - S.Pu (T.π y)‖ := norm_nonneg _
        linarith only [hfl_p, h1, h2]
      have hsp : S.Ps (T.π gz) (gz - T.π gz) =
          S.Ps (T.π y) v_lin + S.Ps (T.π gz) ((gz - T.π gz) - v_lin) +
            (S.Ps (T.π gz) - S.Ps (T.π y)) v_lin := by
        simp only [map_sub, sub_apply]; abel
      rw [hsp, hPs_vlin]
      have h1 : ‖S.Ps (T.π gz) ((gz - T.π gz) - v_lin)‖ ≤ M * ((M + 3) * δ_flow * ρ) :=
        (le_opNorm _ _).trans (mul_le_mul hPs_gz_bd herr_sub (norm_nonneg _) (by linarith [D.hM]))
      have h2 : ‖(S.Ps (T.π gz) - S.Ps (T.π y)) v_lin‖ ≤ δ_flow * ρ :=
        (le_opNorm _ _).trans (mul_le_mul hPs_diff hv_lin_bd (norm_nonneg _) D.hδ_flow.le)
      have hpoly : M * (M + 3) + 1 ≤ (M + 2) ^ 2 := by nlinarith only [D.hM]
      have hrem_fr := hder.2.2.2.2.2.2.2.1
      have hrem_le : (M + 2) ^ 2 * δ_flow * ρ ≤ ρ / 4 := by
        have : r_w / 4 ≤ ρ / 4 := by linarith only [hrw_lt_half, D.hρ]
        linarith only [hrem_fr, this]
      have hnn : 0 ≤ δ_flow * ρ := by have := D.hδ_flow; have := D.hρ; positivity
      have ht1 := norm_add_le
        (NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Ps (T.π y) (y - T.π y)) +
          S.Ps (T.π gz) ((gz - T.π gz) - v_lin))
        ((S.Ps (T.π gz) - S.Ps (T.π y)) v_lin)
      have ht2 := norm_add_le
        (NormedSpace.exp (T_step • S.A₀ (T.π y)) (S.Ps (T.π y) (y - T.π y)))
        (S.Ps (T.π gz) ((gz - T.π gz) - v_lin))
      nlinarith only [ht1, ht2, hs_lin, h1, h2, hpoly, hrem_le, hnn, D.hρ]
    · -- Unstable coordinate equals `u_star gz`, norm `≤ r_w < ρ / 2`
      rw [← coordU_eq, hcoordU_eq]
      exact (hu_C0 gz hgz_K).trans_lt hrw_lt_half
  exact ⟨hz_half, hu_quarter, hgz_half, hcoordU_eq, hgz_decomp⟩

/-- Local flow-invariance of the Fenichel center-stable graph under `D.flow`. -/
private theorem graph_localFlow_invariant {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    {u_star : E → E}
    (hu_cd : ContDiffExtOn (closure (tubeOpen T U_M ρ)) (tubeOpen T U_M ρ) 1 u_star)
    (hu_C0 : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖u_star y‖ ≤ fiberRadius M ρ T_step)
    (hu_C1 : ∀ y ∈ tubeOpen T U_M ρ, ‖fderiv ℝ u_star y‖ ≤ min (1 / 8) ε_cs)
    (hu_fix : ∀ y ∈ closure (tubeOpen T U_M ρ), u_star y = graphOp D u_star y)
    (hu_Pu : ∀ y ∈ closure (tubeOpen T U_M ρ), S.Pu (T.π y) (u_star y) = u_star y)
    (hu_proj : ∀ y ∈ closure (tubeOpen T U_M ρ), u_star (projCS T y) = u_star y) :
    ∀ y ∈ tubeOpen T U_M (ρ / 2), ∃ τ > (0 : ℝ),
      ∀ s ∈ Ioo (-τ) τ,
        let z := projCS T y + u_star y
        D.flow s z ∈ tubeOpen T U_M ρ ∧ coordU T (D.flow s z) = u_star (D.flow s z) := by
  let U : Set E := tubeOpen T U_M ρ
  let K : Set E := closure U
  let r_w : ℝ := fiberRadius M ρ T_step
  let L₀ : ℝ := min (1 / 8) ε_cs
  have hder := P.derived
  have hU_open : IsOpen U := isOpen_tubeOpen T D.hUM_open ρ
  have hUK : U ⊆ K := subset_closure
  have hK_sub : K ⊆ tubeClosed T U_M ρ :=
    closure_tubeOpen_subset_tubeClosed T D.hK₀_comp D.hK₀_sub D.hM₀_clUM D.h2ρ_lt_δ
  have hrw_pos : 0 < r_w := fiberRadius_pos D.hM D.hρ
  have hfr := mul_fiberRadius_le D.hM D.hρ D.hT_step
  have hrw_lt_ρ : r_w < ρ := by nlinarith only [hfr.1, D.hM, hrw_pos, D.hρ]
  -- Choose uniform small `τ ∈ (0, T_step]` via compactness of `[-T_step, T_step] × K_half`
  let K_half : Set E := tubeClosed T U_M (ρ / 2)
  have hKh_comp : IsCompact K_half :=
    isCompact_tubeClosed T D.hK₀_comp D.hK₀_sub D.hM₀_clUM
      (by linarith [D.h2ρ_lt_δ, D.hρ])
  let Dom : Set (ℝ × E) := Icc (-T_step) T_step ×ˢ K_half
  have hDom_comp : IsCompact Dom := isCompact_Icc.prod hKh_comp
  have hKh_sub : K_half ⊆ tubeClosed T U_M ρ := fun w hw ↦
    ⟨hw.1, hw.2.1, by linarith [hw.2.2.1, D.hρ], by linarith [hw.2.2.2, D.hρ]⟩
  let Φ : Flow ℝ E := TauCeti.flowOfLipschitz D.modVF D.hLip
  have hΦ_cont : Continuous (fun p : ℝ × E ↦ D.flow p.1 p.2) := by
    have heq : (fun p : ℝ × E ↦ D.flow p.1 p.2) = fun p ↦ Φ p.1 p.2 :=
      funext fun p ↦ CutoffFlowSpec.flow_eq D p.1 p.2
    rw [heq]
    exact Φ.continuous continuous_fst continuous_snd
  have hDom_V : MapsTo (fun p : ℝ × E ↦ D.flow p.1 p.2) Dom T.V := fun p hp ↦ by
    dsimp only
    rw [CutoffFlowSpec.flow_eq]
    exact D.hflow_mem_V p.2 (hKh_sub hp.2) p.1 hp.1
  let coordS : E → E := fun w ↦ S.Ps (T.π w) (w - T.π w)
  have hcoordS_c : ContinuousOn coordS T.V :=
    (S.contDiff_Ps.continuousOn.comp T.contDiff_π.continuousOn
      fun w hw ↦ T.V_subset_W (T.mapsTo_M₀ w hw).2).clm_apply
      (continuousOn_id.sub T.contDiff_π.continuousOn)
  have hmap_uc : UniformContinuousOn
      (fun p : ℝ × E ↦ (coordS (D.flow p.1 p.2), coordU T (D.flow p.1 p.2))) Dom :=
    hDom_comp.uniformContinuousOn_of_continuous
      ((hcoordS_c.comp hΦ_cont.continuousOn hDom_V).prodMk
        ((coordU_contDiffOn T).continuousOn.comp hΦ_cont.continuousOn hDom_V))
  let ε_m : ℝ := min (ρ / 4) (r_w / 2)
  have hεm_pos : 0 < ε_m := lt_min (by linarith [D.hρ]) (by linarith [hrw_pos])
  obtain ⟨δ_t, hδt_pos, huc_t⟩ := Metric.uniformContinuousOn_iff.mp hmap_uc ε_m hεm_pos
  let τ : ℝ := min T_step δ_t
  have hτ_pos : 0 < τ := lt_min D.hT_step hδt_pos
  intro y hy
  refine ⟨τ, hτ_pos, fun s hs ↦ ?_⟩
  let z : E := projCS T y + u_star y
  -- Define forward iterates `z_n = D.flow (n * T_step) z` on `graph u_star`
  let z_seq : ℕ → E := fun n ↦ D.flow ((n : ℝ) * T_step) z
  have hz_inv : ∀ n, z_seq n ∈ tubeOpen T U_M (ρ / 2) ∧
      coordU T (z_seq n) = u_star (z_seq n) ∧
      ‖u_star (z_seq n)‖ ≤ r_w / 4 ∧
      z_seq n = projCS T (z_seq n) + u_star (z_seq n) := by
    intro n
    induction n with
    | zero =>
      have h0 := graph_timeT_invariant D P hu_C0 hu_fix hu_Pu hu_proj hy
      have hz0 : z_seq 0 = z := by
        simp only [z_seq, Nat.cast_zero, zero_mul, CutoffFlowSpec.flow_eq]
        exact congrFun Φ.map_zero z
      rw [hz0]
      have hy_U : y ∈ U :=
        ⟨hy.1, hy.2.1, by linarith [hy.2.2.1, D.hρ], by linarith [hy.2.2.2, D.hρ]⟩
      have hPu_y := hu_Pu y (hUK hy_U)
      have hz_ret := liftPt_retract D (hK_sub (hUK hy_U)) (w := u_star y)
        (by rw [hPu_y]; exact (hu_C0 y (hUK hy_U)).trans hrw_lt_ρ.le)
      have hz_eq : z = projCS T y + S.Pu (T.π y) (u_star y) := by rw [hPu_y]
      rw [← hz_eq] at hz_ret
      have hproj_z : projCS T z = projCS T y := by
        rw [projCS_eq, projCS_eq, hz_ret.2.2.1, hz_ret.2.1]
      have hz_U : z ∈ U := ⟨h0.1.1, h0.1.2.1, by linarith [h0.1.2.2.1, D.hρ],
        by linarith [h0.1.2.2.2, D.hρ]⟩
      have hu_z : u_star z = u_star y := by
        rw [← hu_proj z (hUK hz_U), hproj_z, hu_proj y (hUK hy_U)]
      have hcu_z : coordU T z = u_star z := by
        rw [coordU_eq, hz_ret.2.2.2.1, hPu_y, hu_z]
      refine ⟨h0.1, hcu_z, ?_, ?_⟩
      · rw [hu_z]; exact h0.2.1
      · rw [hproj_z, hu_z]
    | succ n ih =>
      have hstep := graph_timeT_invariant D P hu_C0 hu_fix hu_Pu hu_proj ih.1
      have hzn1 : z_seq (n + 1) = D.flow T_step (z_seq n) := by
        simp only [z_seq, Nat.cast_add, Nat.cast_one, add_mul, one_mul, CutoffFlowSpec.flow_eq]
        rw [add_comm, Φ.map_add]
      have hzn_eq : projCS T (z_seq n) + u_star (z_seq n) = z_seq n := ih.2.2.2.symm
      rw [hzn1, ← hzn_eq]
      have hU_next : D.flow T_step (projCS T (z_seq n) + u_star (z_seq n)) ∈ U :=
        ⟨hstep.2.2.1.1, hstep.2.2.1.2.1, by linarith [hstep.2.2.1.2.2.1, D.hρ],
          by linarith [hstep.2.2.1.2.2.2, D.hρ]⟩
      have hq_next : ‖u_star (D.flow T_step (projCS T (z_seq n) + u_star (z_seq n)))‖ ≤ r_w / 4 :=
        (graph_timeT_invariant D P hu_C0 hu_fix hu_Pu hu_proj hstep.2.2.1).2.1
      exact ⟨hstep.2.2.1, hstep.2.2.2.1, hq_next, hstep.2.2.2.2⟩
  -- Perturbed orbit `w_seq n = D.flow s (z_seq n)` stays in `U` with `‖coordU T (w_seq n)‖ ≤ r_w`
  let w_seq : ℕ → E := fun n ↦ D.flow s (z_seq n)
  have hs_Icc : s ∈ Icc (-T_step) T_step :=
    ⟨by linarith [hs.1, min_le_left T_step δ_t], by linarith [hs.2, min_le_left T_step δ_t]⟩
  have hs_dist : dist (s, (0 : E)) (0, (0 : E)) < δ_t := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hs.1, min_le_right T_step δ_t], by linarith [hs.2, min_le_right T_step δ_t]⟩
  have hw_props : ∀ n, w_seq n ∈ U ∧ ‖coordU T (w_seq n)‖ ≤ r_w ∧
      w_seq (n + 1) = liftFlow D (w_seq n, coordU T (w_seq n)) := by
    intro n
    have hzn := hz_inv n
    have hzn_Kh : z_seq n ∈ K_half :=
      ⟨hzn.1.1, subset_closure hzn.1.2.1, hzn.1.2.2.1.le, hzn.1.2.2.2.le⟩
    have hzn_U : z_seq n ∈ U := ⟨hzn.1.1, hzn.1.2.1, by linarith [hzn.1.2.2.1, D.hρ],
      by linarith [hzn.1.2.2.2, D.hρ]⟩
    have h0_mem : (0, z_seq n) ∈ Dom := ⟨⟨by linarith [D.hT_step], D.hT_step.le⟩, hzn_Kh⟩
    have hs_mem : (s, z_seq n) ∈ Dom := ⟨hs_Icc, hzn_Kh⟩
    have hpair_dist : dist (s, z_seq n) (0, z_seq n) < δ_t := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1, min_le_right T_step δ_t],
        by linarith [hs.2, min_le_right T_step δ_t]⟩
    have hclose := huc_t (s, z_seq n) hs_mem (0, z_seq n) h0_mem hpair_dist
    rw [Prod.dist_eq, max_lt_iff] at hclose
    have hfl0 : D.flow 0 (z_seq n) = z_seq n := by
      rw [CutoffFlowSpec.flow_eq]
      exact congrFun Φ.map_zero (z_seq n)
    rw [hfl0] at hclose
    have hS_lt : ‖coordS (w_seq n)‖ < ρ := by
      have hd : ‖coordS (w_seq n) - coordS (z_seq n)‖ < ρ / 4 := by
        have h1 := hclose.1
        rw [dist_eq_norm] at h1
        exact h1.trans_le (min_le_left _ _)
      have htri := norm_sub_norm_le (coordS (w_seq n)) (coordS (z_seq n))
      linarith only [htri, hd, hzn.1.2.2.1, D.hρ]
    have hU_le : ‖coordU T (w_seq n)‖ ≤ r_w := by
      have hd : ‖coordU T (w_seq n) - coordU T (z_seq n)‖ < r_w / 2 := by
        have h2 := hclose.2
        rw [dist_eq_norm] at h2
        exact h2.trans_le (min_le_right _ _)
      have htri := norm_sub_norm_le (coordU T (w_seq n)) (coordU T (z_seq n))
      rw [hzn.2.1] at hd htri
      linarith only [htri, hd, hzn.2.2.1, hrw_pos]
    have hw_V : w_seq n ∈ T.V := by
      rw [show w_seq n = D.flow s (z_seq n) from rfl, CutoffFlowSpec.flow_eq]
      exact D.hflow_mem_V (z_seq n) (hKh_sub hzn_Kh) s hs_Icc
    have hw_UM : T.π (w_seq n) ∈ U_M := by
      rw [show w_seq n = D.flow s (z_seq n) from rfl, CutoffFlowSpec.flow_eq]
      exact D.hflow_π_mem_open (z_seq n) hzn_U s hs_Icc
    have hw_U : w_seq n ∈ U :=
      ⟨hw_V, hw_UM, hS_lt, by rw [← coordU_eq]; exact hU_le.trans_lt hrw_lt_ρ⟩
    have hw_decomp : projCS T (w_seq n) + S.Pu (T.π (w_seq n)) (coordU T (w_seq n)) = w_seq n := by
      have hW : T.π (w_seq n) ∈ S.W := T.V_subset_W (T.mapsTo_M₀ _ hw_V).2
      have hsum := congrFun (congrArg DFunLike.coe (S.sum_projs (T.π (w_seq n)) hW))
        (w_seq n - T.π (w_seq n))
      simp only [add_apply, one_apply_eq_self, T.proj_eq_zero _ hw_V,
        zero_add] at hsum
      have hid := congrFun (congrArg DFunLike.coe (S.idem_Pu (T.π (w_seq n)) hW))
        (w_seq n - T.π (w_seq n))
      simp only [mul_def, comp_apply] at hid
      rw [projCS_eq, coordU_eq, hid]
      calc (T.π (w_seq n) + S.Ps (T.π (w_seq n)) (w_seq n - T.π (w_seq n))) +
            S.Pu (T.π (w_seq n)) (w_seq n - T.π (w_seq n))
          = T.π (w_seq n) + (S.Ps (T.π (w_seq n)) (w_seq n - T.π (w_seq n)) +
              S.Pu (T.π (w_seq n)) (w_seq n - T.π (w_seq n))) := by abel
        _ = T.π (w_seq n) + (w_seq n - T.π (w_seq n)) := by rw [hsum]
        _ = w_seq n := by abel
    have hw_next : w_seq (n + 1) = liftFlow D (w_seq n, coordU T (w_seq n)) := by
      rw [liftFlow_eq, hw_decomp]
      simp only [w_seq, z_seq, Nat.cast_add, Nat.cast_one, add_mul, one_mul, CutoffFlowSpec.flow_eq]
      rw [← Φ.map_add, ← Φ.map_add, ← Φ.map_add]
      congr 1; ring
    exact ⟨hw_U, hU_le, hw_next⟩
  -- Backward contraction on `e n = ‖coordU T (w_seq n) - u_star (w_seq n)‖`
  let e : ℕ → ℝ := fun n ↦ ‖coordU T (w_seq n) - u_star (w_seq n)‖
  have he_step : ∀ n, e n ≤ (1 / 2 : ℝ) * e (n + 1) := by
    intro n
    have hwn := hw_props n
    have hwn1 := hw_props (n + 1)
    have hwnK : w_seq n ∈ K := hUK hwn.1
    have hwn1K : w_seq (n + 1) ∈ K := hUK hwn1.1
    have hcu_id : coordU T (w_seq n) = linUnstableInv T T_step (w_seq n)
        (coordU T (w_seq (n + 1)) - unstableRem D (w_seq n, coordU T (w_seq n))) := by
      have hW : T.π (w_seq n) ∈ S.W := T.V_subset_W (T.mapsTo_M₀ _ hwn.1.1).2
      have hid := congrFun (congrArg DFunLike.coe (S.idem_Pu (T.π (w_seq n)) hW))
        (w_seq n - T.π (w_seq n))
      simp only [mul_def, comp_apply] at hid
      rw [unstableRem_eq, ← hwn.2.2, sub_sub_cancel,
        linUnstableInv_exp_apply T T_step hwn.1.1, coordU_eq, hid]
    have hu_id : u_star (w_seq n) = linUnstableInv T T_step (w_seq n)
        (u_star (basePush D (w_seq n, u_star (w_seq n))) -
          unstableRem D (w_seq n, u_star (w_seq n))) := by
      nth_rw 1 [hu_fix (w_seq n) hwnK, graphOp_eq]
    have hbp_cu : u_star (basePush D (w_seq n, coordU T (w_seq n))) = u_star (w_seq (n + 1)) := by
      rw [basePush_eq, ← hwn.2.2, hu_proj (w_seq (n + 1)) hwn1K]
    -- 1D curve MVT along `γ τ = u_star (w_seq n) + τ • (coordU T (w_seq n) - u_star (w_seq n))`
    let Δw : E := coordU T (w_seq n) - u_star (w_seq n)
    let γ : ℝ → E := fun τ ↦ u_star (w_seq n) + τ • Δw
    have hγ_norm : ∀ τ ∈ Icc (0 : ℝ) 1, ‖γ τ‖ ≤ r_w := fun τ hτ ↦ by
      have heq : γ τ = (1 - τ) • u_star (w_seq n) + τ • coordU T (w_seq n) := by
        simp only [γ, Δw, sub_smul, smul_sub, one_smul]; abel
      rw [heq]
      have htri := norm_add_le ((1 - τ) • u_star (w_seq n)) (τ • coordU T (w_seq n))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hτ.2]), abs_of_nonneg hτ.1] at htri
      have h1 := mul_le_mul_of_nonneg_left (hu_C0 _ hwnK) (by linarith [hτ.2] : 0 ≤ 1 - τ)
      have h2 := mul_le_mul_of_nonneg_left hwn.2.1 hτ.1
      linarith only [htri, h1, h2]
    have hγ_d : ∀ τ : ℝ, HasDerivAt (fun t : ℝ ↦ (w_seq n, γ t)) ((0 : E), Δw) τ := fun τ ↦ by
      have h1 : HasDerivAt γ Δw τ := by
        simpa [γ, one_smul] using ((hasDerivAt_id τ).smul_const Δw).const_add (u_star (w_seq n))
      exact (hasDerivAt_const τ (w_seq n)).prodMk h1
    have hpair_mem : ∀ τ ∈ Icc (0 : ℝ) 1, (w_seq n, γ τ) ∈ gtDomain D := fun τ hτ ↦
      tubeClosed_prod_subset_gtDomain D P ⟨hK_sub hwnK, mem_closedBall_zero_iff.mpr (hγ_norm τ hτ)⟩
    have hbp_mem : ∀ τ ∈ Icc (0 : ℝ) 1, basePush D (w_seq n, γ τ) ∈ U := fun τ hτ ↦
      ((liftFlow_mem_tube_and_unstableRem_le D P (hK_sub hwnK) (hγ_norm τ hτ)).2.2.1 hwn.1).2
    have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast D.hr
    set C_err : ℝ := 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1)
    have hu_bp : ‖u_star (basePush D (w_seq n, coordU T (w_seq n))) -
        u_star (basePush D (w_seq n, u_star (w_seq n)))‖ ≤ L₀ * (C_err * δ_flow / 16) * e n := by
      let φ : ℝ → E := fun τ ↦ u_star (basePush D (w_seq n, γ τ))
      have hφ_d : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ
          (fderiv ℝ u_star (basePush D (w_seq n, γ τ))
            ((fderiv ℝ (basePush D) (w_seq n, γ τ)).comp (inr ℝ E E) Δw)) (Icc 0 1) τ := by
        intro τ hτ
        have hud : DifferentiableAt ℝ u_star (basePush D (w_seq n, γ τ)) :=
          ((hu_cd.contDiffOn hU_open hUK).contDiffAt
            (hU_open.mem_nhds (hbp_mem τ hτ))).differentiableAt one_ne_zero
        have hbpd : DifferentiableAt ℝ (basePush D) (w_seq n, γ τ) :=
          (((basePush_contDiffOn D).of_le hr1).contDiffAt
            ((isOpen_gtDomain D).mem_nhds (hpair_mem τ hτ))).differentiableAt one_ne_zero
        exact ((hud.hasFDerivAt.comp (w_seq n, γ τ) hbpd.hasFDerivAt).comp_hasDerivAt τ
          (hγ_d τ)).hasDerivWithinAt
      have hφ_bd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ u_star (basePush D (w_seq n, γ τ))
          ((fderiv ℝ (basePush D) (w_seq n, γ τ)).comp (inr ℝ E E) Δw)‖ ≤
          L₀ * (C_err * δ_flow / 16) * e n := fun τ hτ ↦ by
        have hpb := fderiv_basePush_unstableRem_bounds D P (hK_sub hwnK) (hγ_norm τ hτ)
        calc _ ≤ ‖fderiv ℝ u_star (basePush D (w_seq n, γ τ))‖ *
              ‖(fderiv ℝ (basePush D) (w_seq n, γ τ)).comp (inr ℝ E E) Δw‖ := le_opNorm _ _
          _ ≤ L₀ * ((C_err * δ_flow / 16) * e n) :=
              mul_le_mul (hu_C1 _ (hbp_mem τ hτ))
                ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hpb.2.1 (norm_nonneg _)))
                (norm_nonneg _) hder.1.le
          _ = _ := by ring
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        hφ_d hφ_bd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hφ0 : φ 0 = u_star (basePush D (w_seq n, u_star (w_seq n))) := by simp [φ, γ]
      have hφ1 : φ 1 = u_star (basePush D (w_seq n, coordU T (w_seq n))) := by simp [φ, γ, Δw]
      rw [hφ0, hφ1, sub_zero, norm_one, mul_one] at hmvt
      exact hmvt
    have hrem_d : ‖unstableRem D (w_seq n, coordU T (w_seq n)) -
        unstableRem D (w_seq n, u_star (w_seq n))‖ ≤ (C_err * δ_flow / 16) * e n := by
      let φ : ℝ → E := fun τ ↦ unstableRem D (w_seq n, γ τ)
      have hφ_d : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ
          ((fderiv ℝ (unstableRem D) (w_seq n, γ τ)).comp (inr ℝ E E) Δw) (Icc 0 1) τ := by
        intro τ hτ
        have hRd : DifferentiableAt ℝ (unstableRem D) (w_seq n, γ τ) :=
          (((unstableRem_contDiffOn D).of_le hr1).contDiffAt
            ((isOpen_gtDomain D).mem_nhds (hpair_mem τ hτ))).differentiableAt one_ne_zero
        exact (hRd.hasFDerivAt.comp_hasDerivAt τ (hγ_d τ)).hasDerivWithinAt
      have hφ_bd : ∀ τ ∈ Icc (0 : ℝ) 1,
          ‖(fderiv ℝ (unstableRem D) (w_seq n, γ τ)).comp (inr ℝ E E) Δw‖ ≤
            (C_err * δ_flow / 16) * e n := fun τ hτ ↦ by
        have hpb := fderiv_basePush_unstableRem_bounds D P (hK_sub hwnK) (hγ_norm τ hτ)
        exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hpb.2.2.2 (norm_nonneg _))
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        hφ_d hφ_bd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hφ0 : φ 0 = unstableRem D (w_seq n, u_star (w_seq n)) := by simp [φ, γ]
      have hφ1 : φ 1 = unstableRem D (w_seq n, coordU T (w_seq n)) := by simp [φ, γ, Δw]
      rw [hφ0, hφ1, sub_zero, norm_one, mul_one] at hmvt
      exact hmvt
    have hsplit : coordU T (w_seq n) - u_star (w_seq n) =
        linUnstableInv T T_step (w_seq n)
          ((coordU T (w_seq (n + 1)) - u_star (w_seq (n + 1))) +
           (u_star (basePush D (w_seq n, coordU T (w_seq n))) -
            u_star (basePush D (w_seq n, u_star (w_seq n)))) -
           (unstableRem D (w_seq n, coordU T (w_seq n)) -
            unstableRem D (w_seq n, u_star (w_seq n)))) := by
      conv_lhs => rw [hcu_id, hu_id]
      rw [← map_sub, hbp_cu]
      congr 1; abel
    have hinner : ‖(coordU T (w_seq (n + 1)) - u_star (w_seq (n + 1))) +
        (u_star (basePush D (w_seq n, coordU T (w_seq n))) -
          u_star (basePush D (w_seq n, u_star (w_seq n)))) -
        (unstableRem D (w_seq n, coordU T (w_seq n)) -
          unstableRem D (w_seq n, u_star (w_seq n)))‖ ≤ e (n + 1) + e n := by
      have ht1 := norm_sub_le
        ((coordU T (w_seq (n + 1)) - u_star (w_seq (n + 1))) +
         (u_star (basePush D (w_seq n, coordU T (w_seq n))) -
          u_star (basePush D (w_seq n, u_star (w_seq n)))))
        (unstableRem D (w_seq n, coordU T (w_seq n)) - unstableRem D (w_seq n, u_star (w_seq n)))
      have ht2 := norm_add_le
        (coordU T (w_seq (n + 1)) - u_star (w_seq (n + 1)))
        (u_star (basePush D (w_seq n, coordU T (w_seq n))) -
          u_star (basePush D (w_seq n, u_star (w_seq n))))
      have hCe_nn : 0 ≤ C_err * δ_flow / 16 := by
        have := D.hM; have := D.hT_step; have := D.hδ_flow; positivity
      have h4 : (L₀ + 1) * (C_err * δ_flow / 16) ≤ 1 := by
        nlinarith only [hder.1, hder.2.1, hder.2.2.2.2.2.2.1, hCe_nn]
      nlinarith only [ht1, ht2, hu_bp, hrem_d, h4, norm_nonneg Δw]
    have hlin := (linUnstableInv_norm_le D (hK_sub hwnK)).trans hder.2.2.2.1
    have hle : e n ≤ (1 / 64) * (e (n + 1) + e n) := by
      change ‖coordU T (w_seq n) - u_star (w_seq n)‖ ≤ _
      rw [hsplit]
      exact (le_opNorm _ _).trans (mul_le_mul hlin hinner (norm_nonneg _) (by norm_num))
    linarith only [hle, norm_nonneg (coordU T (w_seq n) - u_star (w_seq n))]
  have he_pow : ∀ n, e 0 ≤ (1 / 2 : ℝ) ^ n * (2 * r_w) := by
    intro n
    have hiter : e 0 ≤ (1 / 2 : ℝ) ^ n * e n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := mul_le_mul_of_nonneg_left (he_step n)
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)
        calc e 0 ≤ (1 / 2 : ℝ) ^ n * e n := ih
          _ ≤ (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) * e (n + 1)) := h1
          _ = (1 / 2 : ℝ) ^ (n + 1) * e (n + 1) := by ring
    have hen : e n ≤ 2 * r_w := by
      have h1 := (hw_props n).2.1
      have h2 := hu_C0 (w_seq n) (hUK (hw_props n).1)
      linarith only [norm_sub_le (coordU T (w_seq n)) (u_star (w_seq n)), h1, h2]
    exact hiter.trans (mul_le_mul_of_nonneg_left hen (by positivity))
  have he0_zero : e 0 = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (2 * r_w)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (2 * r_w)
    exact ge_of_tendsto' h0 he_pow
  have hw0 : w_seq 0 = D.flow s z := by
    simp only [w_seq, z_seq, Nat.cast_zero, zero_mul, CutoffFlowSpec.flow_eq]
    rw [show TauCeti.flowOfLipschitz D.modVF D.hLip 0 z = z from congrFun Φ.map_zero z]
  refine ⟨?_, ?_⟩
  · rw [← hw0]; exact (hw_props 0).1
  · rw [← hw0]; exact sub_eq_zero.mp (norm_eq_zero.mp he0_zero)

/-! ### Main Center-Stable Graph Existence Theorem -/

/-- **Fenichel $C^r$ Center-Stable Graph Theorem**: given cutoff-flow data `D` and non-circular
graph-transform parameters `P`, there exists a $C^r$ graph map `u : E → E` on `tubeOpen T U_M ρ`
extending continuously to `closure (tubeOpen T U_M ρ)` with uniform $C^0$ and $C^1$ bounds,
unstable-projection and `projCS`-invariance, and local flow-invariance under `D.flow`. -/
theorem exists_centerStableGraph {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs) :
    let U := tubeOpen T U_M ρ
    let K := closure U
    let r_w := fiberRadius M ρ T_step
    let L₀ := min (1 / 8) ε_cs
    ∃ u : E → E,
      ContDiffOn ℝ r u U ∧
      ContinuousOn u K ∧
      (∀ y ∈ K, ‖u y‖ ≤ r_w) ∧
      (∀ y ∈ U, ‖fderiv ℝ u y‖ ≤ L₀) ∧
      (∀ y ∈ K, S.Pu (T.π y) (u y) = u y) ∧
      (∀ y ∈ K, u (projCS T y) = u y) ∧
      (∀ y ∈ tubeOpen T U_M (ρ / 2), ∃ τ > (0 : ℝ),
        ∀ s ∈ Ioo (-τ) τ,
          let z := projCS T y + u y
          D.flow s z ∈ U ∧ coordU T (D.flow s z) = u (D.flow s z)) := by
  intro U K r_w L₀
  obtain ⟨u_star, hu_cd_r, hu_star_C0, hu_C1_star, hu_fix, hu_Pu, hu_proj⟩ :=
    exists_smooth_graphOp_fixedPoint D P
  have hU_open : IsOpen U := isOpen_tubeOpen T D.hUM_open ρ
  have hinv := graph_localFlow_invariant D P (hu_cd_r.of_le D.hr) hu_star_C0 hu_C1_star hu_fix
    hu_Pu hu_proj
  exact ⟨u_star, hu_cd_r.contDiffOn hU_open subset_closure, hu_cd_r.continuousOn, hu_star_C0,
    hu_C1_star, hu_Pu, hu_proj, hinv⟩

end CenterStableInvariance

end PaperLib.Dynamics

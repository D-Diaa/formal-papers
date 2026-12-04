module

public import PaperLib.Dynamics.Flow.Fenichel.CutoffFlow

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Construction of the Fenichel Cutoff Flow Data

This module proves `PaperLib.Dynamics.exists_cutoffFlowData`, constructing a globally Lipschitz
$C^r$ cutoff vector field `modVF` and its global flow `Φ` for any $C^1(\Lambda)$-close
perturbation `F'` of `F`, together with uniform `C^0` and `C^1` proximity estimates to the
exact vertical linear model `linModelFlow` on `tubeClosed T U_M ρ × [-T_step, T_step]`.

Crucially, the constants `(S, T, ρ, ϑ)` are chosen *before* `F'`, and the local Lipschitz
constant `K_loc = (M + 1) * (M + 3) + 2` and idealized derivative bound `C₀` depend only on
`(M, T_step)`, avoiding all circularity with the time step `T_step` and the cutoff radii.

## Main declarations

* `PaperLib.Dynamics.exists_cutoffFlowData`: existence of `CutoffFlowSpec` for all sufficiently
  $C^1(\Lambda)$-close perturbations `F'`, built using the comparison estimates from
  `PaperLib.Dynamics.Flow.Fenichel.CutoffFlow`.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53–98, §IV–V, Theorem 9.1.
* C. Kuehn, *Multiple Time Scale Dynamics*, Applied Mathematical Sciences **191**,
  Springer, 2015, Chapter 3, Theorem 3.1.4.
-/

namespace PaperLib.Dynamics

open Set Filter Topology Metric ContinuousLinearMap
open scoped NNReal

section LinearFlowDerivClose

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Operator-norm bound `‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖` for bounded linear operators. -/
private lemma norm_exp_clm_le (A : E →L[ℝ] E) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have hterm (n : ℕ) :
      ‖((n.factorial : ℝ)⁻¹) • A ^ n‖ ≤ ‖A‖ ^ n / (n.factorial : ℝ) := by
    rw [norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    cases n with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
    | succ k => exact norm_pow_le' A (Nat.succ_pos k)
  have hs_r := Real.summable_pow_div_factorial ‖A‖
  have hs_n := hs_r.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc
    ‖NormedSpace.exp A‖ = ‖∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • A ^ n‖ :=
      congrArg norm (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).tsum_eq.symm
    _ ≤ ∑' n : ℕ, ‖((n.factorial : ℝ)⁻¹) • A ^ n‖ := norm_tsum_le_tsum_norm hs_n
    _ ≤ ∑' n : ℕ, ‖A‖ ^ n / (n.factorial : ℝ) := hs_n.tsum_le_tsum hterm hs_r
    _ = Real.exp ‖A‖ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Fréchet-derivative proximity estimate between `linModelFlow T t` and `linModelFlowDeriv S t`
on `T.V` in terms of `‖fderiv ℝ T.π y - S.Pc (T.π y)‖` and fiber displacement `2 * ρ`. -/
private theorem norm_fderiv_linModelFlow_sub_deriv_le {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r) (hr : 1 ≤ r)
    {M T_step ε₁ C_exp C_A₀ ρ t : ℝ} (hT : 0 ≤ T_step) (hC_exp : 0 ≤ C_exp)
    (hC_A₀ : 0 ≤ C_A₀)
    (ht : t ∈ Icc (-T_step) T_step)
    {y : E} (hyV : y ∈ T.V)
    (hA_bd : ‖S.A₀ (T.π y)‖ ≤ M)
    (hπ_close : ‖fderiv ℝ T.π y - S.Pc (T.π y)‖ ≤ ε₁)
    (hexp_d_bd : ‖fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E))
      (t • S.A₀ (T.π y))‖ ≤ C_exp)
    (hA_d_bd : ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ ≤ C_A₀)
    (hy_fib : ‖y - T.π y‖ ≤ 2 * ρ) :
    ‖fderiv ℝ (linModelFlow T t) y - linModelFlowDeriv S t (T.π y)‖ ≤
      (1 + Real.exp (T_step * M)) * ε₁ + C_exp * T_step * C_A₀ * (2 * ρ) := by
  have hW : T.π y ∈ S.W := T.V_subset_W (T.mapsTo_M₀ y hyV).2
  have h1sub : ContinuousLinearMap.id ℝ E - S.Pc (T.π y) = S.Ps (T.π y) + S.Pu (T.π y) := by
    have hsum := S.sum_projs (T.π y) hW
    change (1 : E →L[ℝ] E) - S.Pc (T.π y) = S.Ps (T.π y) + S.Pu (T.π y)
    rw [← hsum]
    abel
  have ht_abs : |t| ≤ T_step := abs_le.mpr ht
  have hexp_norm : ‖NormedSpace.exp (t • S.A₀ (T.π y))‖ ≤ Real.exp (T_step * M) := by
    calc
      ‖NormedSpace.exp (t • S.A₀ (T.π y))‖ ≤ Real.exp ‖t • S.A₀ (T.π y)‖ :=
        norm_exp_clm_le _
      _ = Real.exp (|t| * ‖S.A₀ (T.π y)‖) := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Real.exp (T_step * M) :=
        Real.exp_le_exp.mpr (mul_le_mul ht_abs hA_bd (norm_nonneg _) hT)
  have hmid :
      (fderiv ℝ T.π y + NormedSpace.exp (t • S.A₀ (T.π y)) ∘L
          (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π y)) -
        linModelFlowDeriv S t (T.π y) =
      (fderiv ℝ T.π y - S.Pc (T.π y)) -
        NormedSpace.exp (t • S.A₀ (T.π y)) ∘L (fderiv ℝ T.π y - S.Pc (T.π y)) := by
    rw [linModelFlowDeriv_eq, ← h1sub]
    ext v
    simp only [sub_apply, add_apply, comp_apply, id_apply, map_sub]
    abel
  have hpart1 :
      ‖(fderiv ℝ T.π y + NormedSpace.exp (t • S.A₀ (T.π y)) ∘L
          (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π y)) -
        linModelFlowDeriv S t (T.π y)‖ ≤
      (1 + Real.exp (T_step * M)) * ε₁ := by
    rw [hmid]
    calc
      ‖(fderiv ℝ T.π y - S.Pc (T.π y)) -
          NormedSpace.exp (t • S.A₀ (T.π y)) ∘L (fderiv ℝ T.π y - S.Pc (T.π y))‖
          ≤ ‖fderiv ℝ T.π y - S.Pc (T.π y)‖ +
            ‖NormedSpace.exp (t • S.A₀ (T.π y)) ∘L (fderiv ℝ T.π y - S.Pc (T.π y))‖ :=
        norm_sub_le _ _
      _ ≤ ‖fderiv ℝ T.π y - S.Pc (T.π y)‖ +
            ‖NormedSpace.exp (t • S.A₀ (T.π y))‖ * ‖fderiv ℝ T.π y - S.Pc (T.π y)‖ :=
        add_le_add_right (opNorm_comp_le _ _) _
      _ = (1 + ‖NormedSpace.exp (t • S.A₀ (T.π y))‖) * ‖fderiv ℝ T.π y - S.Pc (T.π y)‖ := by ring
      _ ≤ (1 + Real.exp (T_step * M)) * ε₁ :=
        mul_le_mul (add_le_add_right hexp_norm 1) hπ_close (norm_nonneg _) (by positivity)
  have hpart2 :
      ‖fderiv ℝ (linModelFlow T t) y -
          (fderiv ℝ T.π y + NormedSpace.exp (t • S.A₀ (T.π y)) ∘L
            (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π y))‖ ≤
        C_exp * T_step * C_A₀ * (2 * ρ) := by
    calc
      _ ≤ ‖fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))‖ * |t| *
            ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ * ‖y - T.π y‖ :=
        fderiv_linModelFlow_norm_sub_le T hr t hyV
      _ ≤ C_exp * T_step * C_A₀ * (2 * ρ) := by
        have h1 : ‖fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))‖ *
            |t| ≤ C_exp * T_step :=
          mul_le_mul hexp_d_bd ht_abs (abs_nonneg _) hC_exp
        have h2 : _ * ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ ≤ C_exp * T_step * C_A₀ :=
          mul_le_mul h1 hA_d_bd (norm_nonneg _) (mul_nonneg hC_exp hT)
        exact mul_le_mul h2 hy_fib (norm_nonneg _) (mul_nonneg (mul_nonneg hC_exp hT) hC_A₀)
  calc
    ‖fderiv ℝ (linModelFlow T t) y - linModelFlowDeriv S t (T.π y)‖
        = ‖(fderiv ℝ (linModelFlow T t) y -
              (fderiv ℝ T.π y + NormedSpace.exp (t • S.A₀ (T.π y)) ∘L
                (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π y))) +
            ((fderiv ℝ T.π y + NormedSpace.exp (t • S.A₀ (T.π y)) ∘L
                (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π y)) -
              linModelFlowDeriv S t (T.π y))‖ := by abel_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ C_exp * T_step * C_A₀ * (2 * ρ) + (1 + Real.exp (T_step * M)) * ε₁ :=
      add_le_add hpart2 hpart1
    _ = (1 + Real.exp (T_step * M)) * ε₁ + C_exp * T_step * C_A₀ * (2 * ρ) := add_comm _ _

end LinearFlowDerivClose

section ExistsCutoffFlowSpec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise $C^0$ (`δ₀ * ρ`) and $C^1$ (`δ₁`) proximity bounds between the cutoff vector field
`modVF` and the linear model vector field `linModelVF T` / `F_lin_glob` on `U_loc`. -/
private lemma cutoff_F_mod_diff_bound
    {F F' modVF F_lin_glob : E → E} {Ω Λ M₀ K₀ U_M U_out U_loc : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r)
    {b : ContDiffBump (0 : E)} {χ_outer χ_M χ_ρ : E → ℝ}
    {M C_b C_A C_χM δ₀ δ₁ η ε_F ε_π r_min r_F r_π ρ ϑ : ℝ}
    (hr : 1 ≤ r) (hr1 : (1 : WithTop ℕ∞) ≤ r) (hM : 1 ≤ M) (hC_b_pos : 0 < C_b)
    (hC_A_pos : 0 < C_A) (hC_χM_pos : 0 < C_χM) (hδ₀_pos : 0 < δ₀) (hδ₁_pos : 0 < δ₁)
    (hη_pos : 0 < η) (hε_F_pos : 0 < ε_F) (hε_π_pos : 0 < ε_π) (hρ_pos : 0 < ρ) (hϑ_pos : 0 < ϑ)
    (hb_rOut : b.rOut = 3 / 4) (h3ρ_lt_rmin : 3 * ρ < r_min)
    (hr_min_F : r_min ≤ r_F) (hr_min_π : r_min ≤ r_π)
    (hΩ_open : IsOpen Ω) (hF_cd : ContDiffOn ℝ r F Ω) (hF_eq : ∀ x ∈ M₀, F x = 0)
    (hK₀_sub : K₀ ⊆ M₀) (hM₀_clUM : M₀ ∩ closure U_M ⊆ K₀)
    (hS_bd : ∀ x ∈ K₀, ‖S.Pc x‖ ≤ M ∧ ‖S.Ps x‖ ≤ M ∧ ‖S.Pu x‖ ≤ M ∧ ‖S.A₀ x‖ ≤ M)
    (hS_A₀ : ∀ x ∈ K₀, ‖S.A₀ x - fderiv ℝ F x‖ < η)
    (hC_b_bd : ∀ w : E, ‖fderiv ℝ b w‖ ≤ C_b)
    (hU_out_open : IsOpen U_out) (hU_out_intΛ : U_out ⊆ interior Λ)
    (hχ_out_one : ∀ x ∈ U_out, χ_outer x = 1)
    (hχ_M_mem : ∀ x, χ_M x ∈ Icc (0 : ℝ) 1) (hχ_M_tsupp : tsupport χ_M ⊆ U_M)
    (hχMπ_cd : ContDiffOn ℝ 1 (fun z ↦ χ_M (T.π z)) T.V)
    (hr_F : ∀ x ∈ K₀, ∀ y ∈ closedBall x r_F, y ∈ Ω ∧ ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ ε_F)
    (hr_π : ∀ x ∈ K₀, ∀ y ∈ closedBall x r_π, y ∈ T.V ∧ ‖fderiv ℝ T.π y - fderiv ℝ T.π x‖ ≤ ε_π)
    (hπ_K₀ : ∀ x ∈ K₀, ‖fderiv ℝ T.π x - S.Pc x‖ ≤ (2 * M + 2) * η)
    (hU_loc_sub_out : U_loc ⊆ U_out) (hU_loc_V : U_loc ⊆ T.V)
    (hU_loc_mem : ∀ z ∈ U_loc, ‖fderiv ℝ T.π z‖ ≤ M + 2 ∧
      ‖fderiv ℝ (fun w ↦ S.A₀ (T.π w)) z‖ ≤ C_A ∧
      ‖fderiv ℝ (fun w ↦ χ_M (T.π w)) z‖ ≤ C_χM)
    (hF_lin_glob_cd1 : ContDiff ℝ 1 F_lin_glob)
    (hF_lin_glob_eq_on : ∀ z ∈ U_loc, F_lin_glob z = linModelVF T z)
    (hF_lin_def : ∀ w, F_lin_glob w = χ_outer w • linModelVF T w)
    (hF'_cd : ContDiffOn ℝ r F' Λ)
    (hF'_C0 : ∀ x ∈ Λ, ‖F' x - F x‖ ≤ ϑ)
    (hF'_C1 : ∀ x ∈ Λ, ‖fderiv ℝ F' x - fderiv ℝ F x‖ ≤ ϑ)
    (hχ_ρ_def : ∀ y, χ_ρ y = χ_M (T.π y) * b ((4 * ρ)⁻¹ • (y - T.π y)))
    (hF_mod_def : ∀ y, modVF y = χ_outer y • (linModelVF T y + χ_ρ y • (F' y - linModelVF T y)))
    (hχ_ρ_cd : ContDiffOn ℝ r χ_ρ T.V) (hχ_ρ_mem : ∀ y, χ_ρ y ∈ Icc (0 : ℝ) 1)
    (hF_mod_cd1 : ContDiff ℝ 1 modVF)
    (hϑ_a : ϑ ≤ δ₁ / 16) (hϑ_b : ϑ ≤ δ₁ / (16 * C_χM))
    (hϑ_c : ϑ ≤ δ₁ * ρ / (4 * C_b * (M + 2) + 1)) (hϑ1 : ϑ ≤ δ₀ * ρ / 4)
    (hε1 : ε_F ≤ δ₀ / 12) (hη1 : η ≤ δ₀ / 12)
    (hε_F_δ1 : ε_F ≤ δ₁ / (16 * (1 + C_b * (M + 2))))
    (hε_π_δ1 : ε_π ≤ δ₁ / (16 * (M + 1)))
    (hη_δ1 : η ≤ δ₁ / (16 * (1 + M * (2 * M + 2) + 4 * C_b * (M + 2))))
    (hρ_δ1 : ρ ≤ δ₁ / (16 * (C_A * 3 + C_χM * (4 * η + 3 * ε_F) + 1))) :
    ∀ z ∈ U_loc,
      ‖modVF z - linModelVF T z‖ ≤ δ₀ * ρ ∧
      ‖fderiv ℝ modVF z - fderiv ℝ F_lin_glob z‖ ≤ δ₁ := by
  intro z hz
  have hF_mod_eq_loc : modVF =ᶠ[𝓝 z]
      fun w ↦ linModelVF T w + χ_ρ w • (F' w - linModelVF T w) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨U_out, hU_out_open.mem_nhds (hU_loc_sub_out hz),
        fun w hw ↦ by rw [hF_mod_def, hχ_out_one w hw, one_smul]⟩
  have hF_lin_eq_loc : F_lin_glob =ᶠ[𝓝 z] linModelVF T :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨U_out, hU_out_open.mem_nhds (hU_loc_sub_out hz),
        fun w hw ↦ by rw [hF_lin_def, hχ_out_one w hw, one_smul]⟩
  by_cases hout : 3 * ρ < ‖z - T.π z‖ ∨ T.π z ∉ tsupport χ_M
  · have hχ_zero_nhd : χ_ρ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      rcases hout with hgt | hnotM
      · have hcont : ContinuousAt (fun w ↦ ‖w - T.π w‖) z :=
          (continuousAt_id.sub
            (T.contDiff_π.continuousOn.continuousAt (T.isOpen_V.mem_nhds (hU_loc_V hz)))).norm
        filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with w hw
        have hb0 : b ((4 * ρ)⁻¹ • (w - T.π w)) = 0 := by
          apply b.zero_of_le_dist
          rw [hb_rOut, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (by positivity))]
          have h4 : 0 < 4 * ρ := by positivity
          rw [inv_mul_eq_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) h4]
          linarith
        rw [hχ_ρ_def, hb0, mul_zero]
      · have hπ_cont : ContinuousAt T.π z :=
          T.contDiff_π.continuousOn.continuousAt (T.isOpen_V.mem_nhds (hU_loc_V hz))
        filter_upwards [hπ_cont.eventually (notMem_tsupport_iff_eventuallyEq.mp hnotM)] with w hw
        simp [hχ_ρ_def, hw]
    have heq_nhd : modVF =ᶠ[𝓝 z] F_lin_glob := by
      filter_upwards [hF_mod_eq_loc, hF_lin_eq_loc, hχ_zero_nhd] with w h1 h2 h3
      simp [h1, h2, h3]
    refine ⟨?_, ?_⟩
    · rw [heq_nhd.self_of_nhds, hF_lin_glob_eq_on z hz, sub_self, norm_zero]
      positivity
    · rw [heq_nhd.fderiv_eq, sub_self, norm_zero]
      exact hδ₁_pos.le
  · push Not at hout
    obtain ⟨hfib_le, hπ_tsupp⟩ := hout
    let x : E := T.π z
    have hx_K₀ : x ∈ K₀ := hM₀_clUM ⟨(T.mapsTo_M₀ z (hU_loc_V hz)).1,
      subset_closure (hχ_M_tsupp hπ_tsupp)⟩
    have hx_M₀ : x ∈ M₀ := hK₀_sub hx_K₀
    have hzx_le : dist z x ≤ 3 * ρ := by rwa [dist_eq_norm]
    have hzx_rmin : dist z x ≤ r_min := hzx_le.trans h3ρ_lt_rmin.le
    -- Bound `‖F' z - linModelVF T z‖`
    have hF_mvt : ‖F z - F x - fderiv ℝ F x (z - x)‖ ≤ ε_F * ‖z - x‖ := by
      have hcb_Ω : closedBall x (3 * ρ) ⊆ Ω := fun w hw ↦
        (hr_F x hx_K₀ w (hw.trans (h3ρ_lt_rmin.le.trans hr_min_F))).1
      have hg_d : ∀ w ∈ closedBall x (3 * ρ),
          HasFDerivWithinAt (fun u ↦ F u - fderiv ℝ F x u)
            (fderiv ℝ F w - fderiv ℝ F x) (closedBall x (3 * ρ)) w := fun w hw ↦
        ((((hF_cd.of_le hr1).contDiffAt (hΩ_open.mem_nhds (hcb_Ω hw))).differentiableAt
          one_ne_zero).hasFDerivAt.sub (fderiv ℝ F x).hasFDerivAt).hasFDerivWithinAt
      have hg_bd : ∀ w ∈ closedBall x (3 * ρ), ‖fderiv ℝ F w - fderiv ℝ F x‖ ≤ ε_F :=
        fun w hw ↦ (hr_F x hx_K₀ w (hw.trans (h3ρ_lt_rmin.le.trans hr_min_F))).2
      have hmvt := (convex_closedBall x (3 * ρ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hg_d hg_bd (mem_closedBall_self (by positivity)) hzx_le
      simpa [map_sub, sub_sub_sub_comm] using hmvt
    have hdiff_pt : ‖F' z - linModelVF T z‖ ≤ ϑ + (ε_F + η) * (3 * ρ) := by
      have hFx0 : F x = 0 := hF_eq x hx_M₀
      have hF'z : ‖F' z - F z‖ ≤ ϑ := hF'_C0 z (interior_subset (hU_out_intΛ (hU_loc_sub_out hz)))
      have hA₀z : ‖(fderiv ℝ F x - S.A₀ x) (z - x)‖ ≤ η * ‖z - x‖ := by
        calc _ ≤ ‖fderiv ℝ F x - S.A₀ x‖ * ‖z - x‖ := le_opNorm _ _
          _ = ‖S.A₀ x - fderiv ℝ F x‖ * ‖z - x‖ := by rw [norm_sub_rev]
          _ ≤ η * ‖z - x‖ := mul_le_mul_of_nonneg_right (hS_A₀ x hx_K₀).le (norm_nonneg _)
      have hsplit : F' z - linModelVF T z =
          (F' z - F z) + (F z - F x - fderiv ℝ F x (z - x)) + (fderiv ℝ F x - S.A₀ x) (z - x) := by
        rw [linModelVF_eq, hFx0, sub_zero]
        change F' z - S.A₀ x (z - x) = _
        simp only [sub_apply]
        abel
      calc
        ‖F' z - linModelVF T z‖
            ≤ ‖(F' z - F z) + (F z - F x - fderiv ℝ F x (z - x))‖ +
              ‖(fderiv ℝ F x - S.A₀ x) (z - x)‖ := by rw [hsplit]; exact norm_add_le _ _
        _ ≤ ‖F' z - F z‖ + ‖F z - F x - fderiv ℝ F x (z - x)‖ +
              ‖(fderiv ℝ F x - S.A₀ x) (z - x)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ϑ + ε_F * ‖z - x‖ + η * ‖z - x‖ :=
          add_le_add (add_le_add hF'z hF_mvt) hA₀z
        _ = ϑ + (ε_F + η) * ‖z - x‖ := by ring
        _ ≤ ϑ + (ε_F + η) * (3 * ρ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hfib_le (by positivity))
    have hC0_pt : ‖modVF z - linModelVF T z‖ ≤ δ₀ * ρ := by
      rw [hF_mod_eq_loc.self_of_nhds, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hχ_ρ_mem z).1]
      calc χ_ρ z * ‖F' z - linModelVF T z‖
          ≤ 1 * (ϑ + (ε_F + η) * (3 * ρ)) :=
            mul_le_mul (hχ_ρ_mem z).2 hdiff_pt (norm_nonneg _) zero_le_one
        _ ≤ δ₀ * ρ := by nlinarith only [hϑ1, hε1, hη1, hρ_pos, hδ₀_pos]
    -- Bound `‖fderiv ℝ (F' - linModelVF T) z‖`
    obtain ⟨hπ_bd, hAd_bd, hχMd_bd⟩ := hU_loc_mem z hz
    have hπ_diff_z : ‖fderiv ℝ T.π z - S.Pc x‖ ≤ (2 * M + 2) * η + ε_π := by
      have h1 := (hr_π x hx_K₀ z (hzx_rmin.trans hr_min_π)).2
      have h0 := hπ_K₀ x hx_K₀
      calc ‖fderiv ℝ T.π z - S.Pc x‖
          = ‖(fderiv ℝ T.π z - fderiv ℝ T.π x) + (fderiv ℝ T.π x - S.Pc x)‖ := by abel_nf
        _ ≤ ‖fderiv ℝ T.π z - fderiv ℝ T.π x‖ + ‖fderiv ℝ T.π x - S.Pc x‖ := norm_add_le _ _
        _ ≤ ε_π + (2 * M + 2) * η := add_le_add h1 h0
        _ = (2 * M + 2) * η + ε_π := add_comm _ _
    have hDF_lin_diff : ‖S.A₀ x - fderiv ℝ (linModelVF T) z‖ ≤
        M * ((2 * M + 2) * η + ε_π) + C_A * (3 * ρ) := by
      have hAx_id : S.A₀ x = S.A₀ x ∘L (ContinuousLinearMap.id ℝ E - S.Pc x) := by
        ext v
        have h0 : S.A₀ x (S.Pc x v) = 0 := by
          have hmul := S.A₀_mul_Pc x (T.V_subset_W (T.U₀_subset_V (T.K₀_subset_U₀ hx_K₀)))
          have := congrFun (congrArg DFunLike.coe hmul) v
          simpa using this
        simp [h0]
      have hsplit : S.A₀ x - fderiv ℝ (linModelVF T) z =
          S.A₀ x ∘L (fderiv ℝ T.π z - S.Pc x) -
            (fderiv ℝ (linModelVF T) z -
              S.A₀ x ∘L (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z)) := by
        nth_rw 1 [hAx_id]
        ext v
        simp only [sub_apply, comp_apply, id_apply, map_sub]
        abel
      rw [hsplit]
      have hvf := fderiv_linModelVF_norm_sub_le T hr (hU_loc_V hz)
      calc
        ‖S.A₀ x ∘L (fderiv ℝ T.π z - S.Pc x) -
            (fderiv ℝ (linModelVF T) z - S.A₀ x ∘L (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z))‖
            ≤ ‖S.A₀ x ∘L (fderiv ℝ T.π z - S.Pc x)‖ +
              ‖fderiv ℝ (linModelVF T) z -
                S.A₀ x ∘L (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z)‖ :=
          norm_sub_le _ _
        _ ≤ ‖S.A₀ x‖ * ‖fderiv ℝ T.π z - S.Pc x‖ +
              ‖fderiv ℝ (fun w ↦ S.A₀ (T.π w)) z‖ * ‖z - T.π z‖ :=
          add_le_add (opNorm_comp_le _ _) hvf
        _ ≤ M * ((2 * M + 2) * η + ε_π) + C_A * (3 * ρ) :=
          add_le_add (mul_le_mul (hS_bd x hx_K₀).2.2.2 hπ_diff_z (norm_nonneg _) (by positivity))
            (mul_le_mul hAd_bd hfib_le (norm_nonneg _) hC_A_pos.le)
    have hD_diff_inner : ‖fderiv ℝ F' z - fderiv ℝ (linModelVF T) z‖ ≤
        ϑ + ε_F + η + M * ((2 * M + 2) * η + ε_π) + C_A * (3 * ρ) := by
      have h1 : ‖fderiv ℝ F' z - fderiv ℝ F z‖ ≤ ϑ :=
        hF'_C1 z (interior_subset (hU_out_intΛ (hU_loc_sub_out hz)))
      have h2 : ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ ε_F :=
        (hr_F x hx_K₀ z (hzx_rmin.trans hr_min_F)).2
      have h3 : ‖fderiv ℝ F x - S.A₀ x‖ ≤ η := by
        rw [norm_sub_rev]; exact (hS_A₀ x hx_K₀).le
      have hsplit : fderiv ℝ F' z - fderiv ℝ (linModelVF T) z =
          (fderiv ℝ F' z - fderiv ℝ F z) + (fderiv ℝ F z - fderiv ℝ F x) +
          (fderiv ℝ F x - S.A₀ x) + (S.A₀ x - fderiv ℝ (linModelVF T) z) := by abel
      rw [hsplit]
      linarith only [norm_add_le ((fderiv ℝ F' z - fderiv ℝ F z) + (fderiv ℝ F z - fderiv ℝ F x) +
        (fderiv ℝ F x - S.A₀ x)) (S.A₀ x - fderiv ℝ (linModelVF T) z),
        norm_add_le ((fderiv ℝ F' z - fderiv ℝ F z) + (fderiv ℝ F z - fderiv ℝ F x))
          (fderiv ℝ F x - S.A₀ x),
        norm_add_le (fderiv ℝ F' z - fderiv ℝ F z) (fderiv ℝ F z - fderiv ℝ F x),
        hDF_lin_diff, h1, h2, h3]
    -- Bound `‖fderiv ℝ χ_ρ z‖`
    have hD_χ_ρ : ‖fderiv ℝ χ_ρ z‖ ≤ C_χM + (4 * ρ)⁻¹ * C_b * (M + 3) := by
      have hχM_d : DifferentiableAt ℝ (fun w ↦ χ_M (T.π w)) z :=
        (hχMπ_cd.contDiffAt (T.isOpen_V.mem_nhds (hU_loc_V hz))).differentiableAt one_ne_zero
      have hπ_d : DifferentiableAt ℝ T.π z :=
        ((T.contDiff_π.of_le hr1).contDiffAt (T.isOpen_V.mem_nhds (hU_loc_V hz))).differentiableAt
          one_ne_zero
      have harg_d : HasFDerivAt (fun w ↦ (4 * ρ)⁻¹ • (w - T.π w))
          ((4 * ρ)⁻¹ • (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z)) z :=
        ((hasFDerivAt_id z).sub hπ_d.hasFDerivAt).const_smul (4 * ρ)⁻¹
      have hb_d : DifferentiableAt ℝ (b : E → ℝ) ((4 * ρ)⁻¹ • (z - T.π z)) :=
        ((b.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero) _
      have hcomp_d := hb_d.hasFDerivAt.comp z harg_d
      have hmul_d := hχM_d.hasFDerivAt.mul hcomp_d
      have hχ_ρ_fun : χ_ρ = fun w ↦ χ_M (T.π w) * b ((4 * ρ)⁻¹ • (w - T.π w)) :=
        funext hχ_ρ_def
      have hfderiv_χ : fderiv ℝ χ_ρ z =
          χ_M (T.π z) • (fderiv ℝ (b : E → ℝ) ((4 * ρ)⁻¹ • (z - T.π z)) ∘L
            ((4 * ρ)⁻¹ • (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z))) +
          b ((4 * ρ)⁻¹ • (z - T.π z)) • fderiv ℝ (fun w ↦ χ_M (T.π w)) z :=
        by rw [hχ_ρ_fun]; exact hmul_d.fderiv
      rw [hfderiv_χ]
      have hnorm1 : ‖χ_M (T.π z) • (fderiv ℝ (b : E → ℝ) ((4 * ρ)⁻¹ • (z - T.π z)) ∘L
          ((4 * ρ)⁻¹ • (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z)))‖ ≤
          (4 * ρ)⁻¹ * C_b * (M + 3) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_M_mem _).1]
        have hcomp_le : ‖fderiv ℝ (b : E → ℝ) ((4 * ρ)⁻¹ • (z - T.π z)) ∘L
            ((4 * ρ)⁻¹ • (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z))‖ ≤
            (4 * ρ)⁻¹ * C_b * (M + 3) := by
          calc _ ≤ ‖fderiv ℝ (b : E → ℝ) ((4 * ρ)⁻¹ • (z - T.π z))‖ *
                ‖(4 * ρ)⁻¹ • (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z)‖ := opNorm_comp_le _ _
            _ = ‖fderiv ℝ (b : E → ℝ) ((4 * ρ)⁻¹ • (z - T.π z))‖ *
                ((4 * ρ)⁻¹ * ‖ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z‖) := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
            _ ≤ C_b * ((4 * ρ)⁻¹ * (1 + (M + 2))) := by
              refine mul_le_mul (hC_b_bd _) (mul_le_mul_of_nonneg_left ?_ (by positivity))
                (by positivity) hC_b_pos.le
              calc ‖ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z‖
                  ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖fderiv ℝ T.π z‖ := norm_sub_le _ _
                _ ≤ 1 + (M + 2) := add_le_add norm_id_le hπ_bd
            _ = (4 * ρ)⁻¹ * C_b * (M + 3) := by ring
        calc χ_M (T.π z) * _ ≤ 1 * ((4 * ρ)⁻¹ * C_b * (M + 3)) :=
              mul_le_mul (hχ_M_mem _).2 hcomp_le (norm_nonneg _) zero_le_one
          _ = (4 * ρ)⁻¹ * C_b * (M + 3) := one_mul _
      have hnorm2 : ‖b ((4 * ρ)⁻¹ • (z - T.π z)) • fderiv ℝ (fun w ↦ χ_M (T.π w)) z‖ ≤ C_χM := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
        calc b _ * ‖fderiv ℝ (fun w ↦ χ_M (T.π w)) z‖ ≤ 1 * C_χM :=
              mul_le_mul b.le_one hχMd_bd (norm_nonneg _) zero_le_one
          _ = C_χM := one_mul _
      linarith only [hnorm1, hnorm2, norm_add_le
        (χ_M (T.π z) • (fderiv ℝ (b : E → ℝ) ((4 * ρ)⁻¹ • (z - T.π z)) ∘L
          ((4 * ρ)⁻¹ • (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z))))
        (b ((4 * ρ)⁻¹ • (z - T.π z)) • fderiv ℝ (fun w ↦ χ_M (T.π w)) z)]
    -- Combine via product rule for `modVF - F_lin_glob = χ_ρ • (F' - linModelVF T)` near `z`
    have hdiff_eq_loc : (fun w ↦ modVF w - F_lin_glob w) =ᶠ[𝓝 z]
        fun w ↦ χ_ρ w • (F' w - linModelVF T w) := by
      filter_upwards [hF_mod_eq_loc, hF_lin_eq_loc] with w h1 h2
      simp [h1, h2]
    have hχ_d : DifferentiableAt ℝ χ_ρ z :=
      ((hχ_ρ_cd.of_le hr1).contDiffAt (T.isOpen_V.mem_nhds (hU_loc_V hz))).differentiableAt
        one_ne_zero
    have hF'_d : DifferentiableAt ℝ F' z :=
      ((hF'_cd.of_le hr1).contDiffAt
        (mem_interior_iff_mem_nhds.mp (hU_out_intΛ (hU_loc_sub_out hz)))).differentiableAt
        one_ne_zero
    have hlin_d : DifferentiableAt ℝ (linModelVF T) z :=
      (((contDiffOn_linModelVF T).of_le hr1).contDiffAt
        (T.isOpen_V.mem_nhds (hU_loc_V hz))).differentiableAt one_ne_zero
    have hprod_d := hχ_d.hasFDerivAt.smul (hF'_d.hasFDerivAt.sub hlin_d.hasFDerivAt)
    have hsub_fderiv : fderiv ℝ modVF z - fderiv ℝ F_lin_glob z =
        χ_ρ z • (fderiv ℝ F' z - fderiv ℝ (linModelVF T) z) +
          (fderiv ℝ χ_ρ z).smulRight (F' z - linModelVF T z) := by
      have h1 : fderiv ℝ modVF z - fderiv ℝ F_lin_glob z =
          fderiv ℝ (fun w ↦ modVF w - F_lin_glob w) z := by
        have hfm := (hF_mod_cd1.differentiable one_ne_zero z).hasFDerivAt
        have hfl := (hF_lin_glob_cd1.differentiable one_ne_zero z).hasFDerivAt
        exact (hfm.sub hfl).fderiv.symm
      rw [h1, hdiff_eq_loc.fderiv_eq]
      exact hprod_d.fderiv.trans (by abel)
    refine ⟨hC0_pt, ?_⟩
    rw [hsub_fderiv]
    have hterm1 : ‖χ_ρ z • (fderiv ℝ F' z - fderiv ℝ (linModelVF T) z)‖ ≤
        ‖fderiv ℝ F' z - fderiv ℝ (linModelVF T) z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_ρ_mem z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_ρ_mem z).2
    have hterm2 : ‖(fderiv ℝ χ_ρ z).smulRight (F' z - linModelVF T z)‖ ≤
        (C_χM + (4 * ρ)⁻¹ * C_b * (M + 3)) * (ϑ + (ε_F + η) * (3 * ρ)) := by
      calc _ = ‖fderiv ℝ χ_ρ z‖ * ‖F' z - linModelVF T z‖ := norm_smulRight_apply _ _
        _ ≤ _ := mul_le_mul hD_χ_ρ hdiff_pt (norm_nonneg _) (by positivity)
    -- Simplify `(C_χM + (4 * ρ)⁻¹ * C_b * (M + 3)) * (ϑ + (ε_F + η) * (3 * ρ))`
    have hcancel : (4 * ρ)⁻¹ * C_b * (M + 3) * ((ε_F + η) * (3 * ρ)) =
        (3 / 4) * C_b * (M + 3) * (ε_F + η) := by
      have hne : ρ ≠ 0 := hρ_pos.ne'
      field_simp
    -- Check individual pieces sum to `≤ δ₁`
    have hpiece1 : C_χM * ϑ ≤ δ₁ / 16 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 16 * C_χM)).mp hϑ_b
      have h2 : 16 * (C_χM * ϑ) ≤ δ₁ := by linarith only [h1]
      linarith only [h2]
    have hpiece2 : (4 * ρ)⁻¹ * C_b * (M + 3) * ϑ ≤ δ₁ / 4 := by
      have hM3 : C_b * (M + 3) ≤ 4 * C_b * (M + 2) + 1 := by nlinarith only [hC_b_pos, hM]
      have h1 := (le_div_iff₀ (by positivity : 0 < 4 * C_b * (M + 2) + 1)).mp hϑ_c
      have hpos4 : 0 < 4 * ρ := by positivity
      rw [inv_mul_eq_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_div_iff₀ hpos4 (by norm_num)]
      have hmul : C_b * (M + 3) * ϑ ≤ (4 * C_b * (M + 2) + 1) * ϑ :=
        mul_le_mul_of_nonneg_right hM3 hϑ_pos.le
      nlinarith only [hmul, h1]
    have hpiece3 : (3 / 4) * C_b * (M + 3) * ε_F ≤ δ₁ / 8 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 16 * (1 + C_b * (M + 2)))).mp hε_F_δ1
      have hM3 : C_b * (M + 3) ≤ 2 * (1 + C_b * (M + 2)) := by nlinarith only [hC_b_pos, hM]
      have hmul : C_b * (M + 3) * ε_F ≤ 2 * (1 + C_b * (M + 2)) * ε_F :=
        mul_le_mul_of_nonneg_right hM3 hε_F_pos.le
      linarith only [h1, hmul, hδ₁_pos]
    have hpiece4 : ε_F ≤ δ₁ / 16 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 16 * (1 + C_b * (M + 2)))).mp hε_F_δ1
      have hcbm : 0 ≤ C_b * (M + 2) := by positivity
      nlinarith only [h1, hcbm, hε_F_pos]
    have hpiece5 : M * ε_π ≤ δ₁ / 16 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 16 * (M + 1))).mp hε_π_δ1
      nlinarith only [h1, hM, hε_π_pos]
    have hpiece6 : (1 + M * (2 * M + 2) + (3 / 4) * C_b * (M + 3)) * η ≤ δ₁ / 8 := by
      have h1 := (le_div_iff₀
        (by positivity : 0 < 16 * (1 + M * (2 * M + 2) + 4 * C_b * (M + 2)))).mp hη_δ1
      have hM3 : (3 / 4) * C_b * (M + 3) ≤ 4 * C_b * (M + 2) := by nlinarith only [hC_b_pos, hM]
      have hmul : (1 + M * (2 * M + 2) + (3 / 4) * C_b * (M + 3)) * η ≤
          (1 + M * (2 * M + 2) + 4 * C_b * (M + 2)) * η :=
        mul_le_mul_of_nonneg_right (by linarith only [hM3]) hη_pos.le
      linarith only [h1, hmul, hδ₁_pos]
    have hpiece7 : (C_A * 3 + C_χM * (3 * (ε_F + η))) * ρ ≤ δ₁ / 16 := by
      have h1 := (le_div_iff₀
        (by positivity : 0 < 16 * (C_A * 3 + C_χM * (4 * η + 3 * ε_F) + 1))).mp hρ_δ1
      have hle : C_A * 3 + C_χM * (3 * (ε_F + η)) ≤
          C_A * 3 + C_χM * (4 * η + 3 * ε_F) + 1 := by
        nlinarith only [hC_χM_pos, hη_pos]
      have hmul := mul_le_mul_of_nonneg_right hle hρ_pos.le
      linarith only [h1, hmul]
    have hexpand : (C_χM + (4 * ρ)⁻¹ * C_b * (M + 3)) * (ϑ + (ε_F + η) * (3 * ρ)) =
        C_χM * ϑ + C_χM * (3 * (ε_F + η)) * ρ + (4 * ρ)⁻¹ * C_b * (M + 3) * ϑ +
        (3 / 4) * C_b * (M + 3) * (ε_F + η) := by
      rw [← hcancel]; ring
    have htri := norm_add_le (χ_ρ z • (fderiv ℝ F' z - fderiv ℝ (linModelVF T) z))
      ((fderiv ℝ χ_ρ z).smulRight (F' z - linModelVF T z))
    linarith only [htri, hterm1, hterm2, hD_diff_inner, hexpand, hϑ_a, hpiece1, hpiece2,
      hpiece3, hpiece4, hpiece5, hpiece6, hpiece7, hδ₁_pos]

/-- Assemble a `CutoffFlowSpec` from pre-built global cutoffs, local $C^0$/$C^1$ closeness
bounds, and linear-model trajectory estimates on `tubeClosed T U_M ρ × [-T_step, T_step]`. -/
private lemma cutoff_assemble_data
    {F F' modVF F_lin_glob : E → E} {M₀ K₀ U₁ U₂ U_M U_out U_loc W_M : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r)
    {b : ContDiffBump (0 : E)} {χ_outer χ_M χ_ρ : E → ℝ}
    {globLip K_lin : ℝ≥0}
    {M T_step δ_flow δ_f δ₀ δ₁ K_loc E_TM E_KT C₀ C_exp C_A C_P r_bdy ρ : ℝ}
    (hr : 1 ≤ r) (hr1 : (1 : WithTop ℕ∞) ≤ r) (hM : 1 ≤ M) (hT_step : 0 < T_step)
    (hδ_flow : 0 < δ_flow) (hδ_f_pos : 0 < δ_f) (hδ_f_le : δ_f ≤ δ_flow) (hδ_f_q : δ_f ≤ 1 / 4)
    (hδ₀_pos : 0 < δ₀) (hδ₁_pos : 0 < δ₁) (hK_loc_pos : 0 < K_loc)
    (hE_TM_ge : 1 ≤ E_TM) (hE_KT_def : E_KT = Real.exp (K_loc * T_step))
    (hδ₀_def : δ₀ = δ_f / (2 * T_step * E_KT))
    (hδ₁_le : δ₁ ≤ δ_f / (8 * C₀ * T_step * E_KT))
    (hC₀_pos : 0 < C₀) (hC_exp_pos : 0 < C_exp) (hC_A_pos : 0 < C_A) (hC_P_pos : 0 < C_P)
    (hρ_pos : 0 < ρ) (h2ρ_lt_δ : 2 * ρ < T.δ) (hb_rIn : b.rIn = 1 / 4)
    (hρ_bdy : ρ ≤ r_bdy / (4 * (M + 2)))
    (hρ_df : (C_exp * T_step * C_A + C_P + C_A + 1) * (2 * ρ) ≤ δ_f / 4)
    (hU₁_open : IsOpen U₁) (hUM_open : IsOpen U_M)
    (hU₁_sub : closure U₁ ⊆ U₂) (hU₂_sub : closure U₂ ⊆ U_M)
    (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ M₀) (hM₀_clUM : M₀ ∩ closure U_M ⊆ K₀)
    (hS_bd : ∀ x ∈ K₀, ‖S.Pc x‖ ≤ M ∧ ‖S.Ps x‖ ≤ M ∧ ‖S.Pu x‖ ≤ M ∧ ‖S.A₀ x‖ ≤ M)
    (hχ_out_one : ∀ x ∈ U_out, χ_outer x = 1)
    (hclU₂_WM : closure U₂ ⊆ W_M) (hχ_M_one : ∀ x ∈ W_M, χ_M x = 1)
    (hr_bdy : ∀ x ∈ tsupport χ_M, closedBall x r_bdy ⊆ U_M)
    (hPcπ_cd : ContDiffOn ℝ 1 (fun z ↦ S.Pc (T.π z)) T.V)
    (hPsπ_cd : ContDiffOn ℝ 1 (fun z ↦ S.Ps (T.π z)) T.V)
    (hPuπ_cd : ContDiffOn ℝ 1 (fun z ↦ S.Pu (T.π z)) T.V)
    (hU_loc_open : IsOpen U_loc) (hU_loc_sub_out : U_loc ⊆ U_out) (hU_loc_V : U_loc ⊆ T.V)
    (hU_loc_mem : ∀ z ∈ U_loc, ‖fderiv ℝ T.π z‖ ≤ M + 2 ∧
      ‖fderiv ℝ (fun w ↦ S.A₀ (T.π w)) z‖ ≤ C_A ∧
      ‖fderiv ℝ (fun w ↦ S.Pc (T.π w)) z‖ + ‖fderiv ℝ (fun w ↦ S.Ps (T.π w)) z‖ +
        ‖fderiv ℝ (fun w ↦ S.Pu (T.π w)) z‖ ≤ C_P)
    (hLip : LipschitzWith globLip modVF) (hLip_lin : LipschitzWith K_lin F_lin_glob)
    (hF_mod_cd : ContDiff ℝ r modVF) (hF_mod_cd1 : ContDiff ℝ 1 modVF)
    (hF_lin_glob_cd1 : ContDiff ℝ 1 F_lin_glob)
    (hF_lin_glob_eq_on : ∀ z ∈ U_loc, F_lin_glob z = linModelVF T z)
    (hF_lin_glob_Kloc : ∀ z ∈ U_loc, ‖fderiv ℝ F_lin_glob z‖ ≤ K_loc - 1)
    (hF_mod_diff : ∀ z ∈ U_loc,
      ‖modVF z - linModelVF T z‖ ≤ δ₀ * ρ ∧
      ‖fderiv ℝ modVF z - fderiv ℝ F_lin_glob z‖ ≤ δ₁)
    (hF_mod_Kloc : ∀ z ∈ U_loc, ‖fderiv ℝ modVF z‖ ≤ K_loc)
    (hχ_ρ_def : ∀ y, χ_ρ y = χ_M (T.π y) * b ((4 * ρ)⁻¹ • (y - T.π y)))
    (hF_mod_def : ∀ y, modVF y = χ_outer y • (linModelVF T y + χ_ρ y • (F' y - linModelVF T y)))
    (htube_K₀ : ∀ y ∈ tubeClosed T U_M ρ, T.π y ∈ K₀)
    (htube_Uloc : ∀ y ∈ tubeClosed T U_M ρ, y ∈ U_loc)
    (hπ_fderiv_tube : ∀ y ∈ tubeClosed T U_M ρ,
      ‖fderiv ℝ T.π y - S.Pc (T.π y)‖ ≤ δ_f / (4 * (1 + E_TM)))
    (hlin_traj : ∀ y ∈ tubeClosed T U_M ρ, ∀ t ∈ Icc (-T_step) T_step,
      ‖NormedSpace.exp (t • S.A₀ (T.π y)) (y - T.π y)‖ < T.δ ∧
      closedBall (linModelFlow T t y) ρ ⊆ U_loc ∧
      (∀ z ∈ closedBall (linModelFlow T t y) ρ,
        ‖fderiv ℝ F_lin_glob z - fderiv ℝ F_lin_glob (linModelFlow T t y)‖ ≤ δ₁) ∧
      ‖fderiv ℝ (linModelFlow T t) y - linModelFlowDeriv S t (T.π y)‖ ≤ δ_f / 2 ∧
      ‖fderiv ℝ (linModelFlow T t) y‖ ≤ C₀) :
    Nonempty (CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') := by
  -- Two-sided flow comparison via `forward_flow_estimates` on `(modVF, T)` and `(-modVF, T.neg)`
  have hsmall_gr : (δ₀ * ρ) * T_step * Real.exp (K_loc * T_step) < ρ := by
    have h1 : δ₀ * T_step * E_KT = δ_f / 2 := by
      have hE_KT_pos : 0 < E_KT := by rw [hE_KT_def]; positivity
      rw [hδ₀_def]; field_simp
    have h2 : (δ₀ * ρ) * T_step * Real.exp (K_loc * T_step) = (δ_f / 2) * ρ := by
      calc _ = (δ₀ * T_step * E_KT) * ρ := by rw [hE_KT_def]; ring
        _ = (δ_f / 2) * ρ := by rw [h1]
    nlinarith only [h2, hδ_f_q, hρ_pos]
  have hflow_all : ∀ y ∈ tubeClosed T U_M ρ, ∀ t ∈ Icc (-T_step) T_step,
      TauCeti.flowOfLipschitz modVF hLip t y ∈ closedBall (linModelFlow T t y) ρ ∧
      ‖TauCeti.flowOfLipschitz modVF hLip t y - linModelFlow T t y‖ ≤ δ_flow * ρ ∧
      ‖fderiv ℝ (TauCeti.flowOfLipschitz modVF hLip t) y -
        linModelFlowDeriv S t (T.π y)‖ ≤ δ_flow := by
    intro y hy t ht
    have hδ0_mul : δ₀ * ρ * T_step * E_KT ≤ δ_flow * ρ := by
      have h1 : δ₀ * T_step * E_KT = δ_f / 2 := by
        have hE_KT_pos : 0 < E_KT := by rw [hE_KT_def]; positivity
        rw [hδ₀_def]; field_simp
      calc δ₀ * ρ * T_step * E_KT = (δ₀ * T_step * E_KT) * ρ := by ring
        _ = (δ_f / 2) * ρ := by rw [h1]
        _ ≤ δ_flow * ρ := by nlinarith only [hδ_f_le, hδ_f_pos, hρ_pos]
    have hδ1_mul : (2 * δ₁) * C₀ * T_step * E_KT ≤ δ_f / 4 := by
      have h1 : δ₁ ≤ δ_f / (8 * C₀ * T_step * E_KT) := hδ₁_le
      have hE_KT_pos : 0 < E_KT := by rw [hE_KT_def]; positivity
      have hpos : 0 < 8 * C₀ * T_step * E_KT := by positivity
      have h2 := (le_div_iff₀ hpos).mp h1
      linarith only [h2]
    by_cases ht0 : 0 ≤ t
    · have hfwd := forward_flow_estimates T hLip hF_mod_cd1 hLip_lin hF_lin_glob_cd1
        hU_loc_open hK_loc_pos.le hC₀_pos.le hδ₀_pos.le hδ₁_pos.le hρ_pos hT_step
        hF_lin_glob_eq_on hF_mod_Kloc (fun z hz ↦ by linarith [hF_lin_glob_Kloc z hz])
        (fun z hz ↦ (hF_mod_diff z hz).1) (fun z hz ↦ (hF_mod_diff z hz).2)
        hy.1 (T.K₀_subset_U₀ (htube_K₀ y hy))
        (fun s hs ↦ (hlin_traj y hy s ⟨by linarith [hs.1], hs.2⟩).1)
        (fun s hs ↦ (hlin_traj y hy s ⟨by linarith [hs.1], hs.2⟩).2.1)
        (fun s hs ↦ (hlin_traj y hy s ⟨by linarith [hs.1], hs.2⟩).2.2.1)
        (fun s hs ↦ (hlin_traj y hy s ⟨by linarith [hs.1], hs.2⟩).2.2.2.2)
        hsmall_gr t ⟨ht0, ht.2⟩
      have hlin_t := hlin_traj y hy t ht
      refine ⟨hfwd.1, ?_, ?_⟩
      · have hexp_m : Real.exp (K_loc * t) ≤ E_KT := by
          rw [hE_KT_def]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_loc_pos.le)
        have hmon : δ₀ * ρ * t * Real.exp (K_loc * t) ≤ δ₀ * ρ * T_step * E_KT :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (by positivity)) hexp_m
            (Real.exp_nonneg _) (by positivity)
        exact hfwd.2.1.trans (hmon.trans hδ0_mul)
      · have hexp_m : Real.exp (K_loc * t) ≤ E_KT := by
          rw [hE_KT_def]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_loc_pos.le)
        have hmon : (2 * δ₁) * C₀ * t * Real.exp (K_loc * t) ≤ (2 * δ₁) * C₀ * T_step * E_KT :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (by positivity)) hexp_m
            (Real.exp_nonneg _) (by positivity)
        have htri : ‖fderiv ℝ (TauCeti.flowOfLipschitz modVF hLip t) y -
            linModelFlowDeriv S t (T.π y)‖ ≤
            ‖fderiv ℝ (TauCeti.flowOfLipschitz modVF hLip t) y - fderiv ℝ (linModelFlow T t) y‖ +
            ‖fderiv ℝ (linModelFlow T t) y - linModelFlowDeriv S t (T.π y)‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le
            (fderiv ℝ (TauCeti.flowOfLipschitz modVF hLip t) y - fderiv ℝ (linModelFlow T t) y)
            (fderiv ℝ (linModelFlow T t) y - linModelFlowDeriv S t (T.π y))
        linarith [htri, hfwd.2.2, hmon, hδ1_mul, hlin_t.2.2.2.1]
    · have hs_mem : -t ∈ Icc 0 T_step := ⟨by linarith, by linarith [ht.1]⟩
      have hfwd := forward_flow_estimates T.neg hLip.neg hF_mod_cd1.neg hLip_lin.neg
        hF_lin_glob_cd1.neg hU_loc_open hK_loc_pos.le hC₀_pos.le hδ₀_pos.le hδ₁_pos.le
        hρ_pos hT_step
        (fun z hz ↦ by simp [linModelVF_neg, hF_lin_glob_eq_on z hz])
        (fun z hz ↦ by rw [fderiv_neg, norm_neg]; exact hF_mod_Kloc z hz)
        (fun z hz ↦ by rw [fderiv_neg, norm_neg]; linarith [hF_lin_glob_Kloc z hz])
        (fun z hz ↦ by
          change ‖-modVF z - linModelVF T.neg z‖ ≤ _
          rw [linModelVF_neg, sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev]
          exact (hF_mod_diff z hz).1)
        (fun z hz ↦ by
          rw [fderiv_neg, fderiv_neg, sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev]
          exact (hF_mod_diff z hz).2)
        (by simpa using hy.1) (by simpa using T.K₀_subset_U₀ (htube_K₀ y hy))
        (fun s hs ↦ by
          have h := (hlin_traj y hy (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1
          simpa [smul_neg, neg_smul] using h)
        (fun s hs ↦ by
          rw [linModelFlow_neg]
          exact (hlin_traj y hy (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2.1)
        (fun s hs z hz ↦ by
          rw [linModelFlow_neg] at hz ⊢
          rw [fderiv_neg, fderiv_neg, sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev]
          exact (hlin_traj y hy (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2.2.1 z hz)
        (fun s hs ↦ by
          have hfun : linModelFlow T.neg s = linModelFlow T (-s) := funext (linModelFlow_neg T s)
          rw [hfun]
          exact (hlin_traj y hy (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2.2.2.2)
        hsmall_gr (-t) hs_mem
      have hneg_pt : TauCeti.flowOfLipschitz (-modVF) hLip.neg (-t) y =
          TauCeti.flowOfLipschitz modVF hLip t y := by
        simpa using flowOfLipschitz_neg modVF hLip (-t) y
      have hneg_fn : TauCeti.flowOfLipschitz (-modVF) hLip.neg (-t) =
          TauCeti.flowOfLipschitz modVF hLip t :=
        funext fun w ↦ by simpa using flowOfLipschitz_neg modVF hLip (-t) w
      have hlin_neg_fn : linModelFlow T.neg (-t) = linModelFlow T t :=
        funext fun w ↦ by simpa using linModelFlow_neg T (-t) w
      rw [hneg_pt, hneg_fn, hlin_neg_fn] at hfwd
      have hlin_t := hlin_traj y hy t ht
      refine ⟨hfwd.1, ?_, ?_⟩
      · have hexp_m : Real.exp (K_loc * (-t)) ≤ E_KT := by
          rw [hE_KT_def]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_mem.2 hK_loc_pos.le)
        have hmon : δ₀ * ρ * (-t) * Real.exp (K_loc * (-t)) ≤ δ₀ * ρ * T_step * E_KT :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs_mem.2 (by positivity)) hexp_m
            (Real.exp_nonneg _) (by positivity)
        exact hfwd.2.1.trans (hmon.trans hδ0_mul)
      · have hexp_m : Real.exp (K_loc * (-t)) ≤ E_KT := by
          rw [hE_KT_def]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_mem.2 hK_loc_pos.le)
        have hmon : (2 * δ₁) * C₀ * (-t) * Real.exp (K_loc * (-t)) ≤
            (2 * δ₁) * C₀ * T_step * E_KT :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs_mem.2 (by positivity)) hexp_m
            (Real.exp_nonneg _) (by positivity)
        have htri : ‖fderiv ℝ (TauCeti.flowOfLipschitz modVF hLip t) y -
            linModelFlowDeriv S t (T.π y)‖ ≤
            ‖fderiv ℝ (TauCeti.flowOfLipschitz modVF hLip t) y - fderiv ℝ (linModelFlow T t) y‖ +
            ‖fderiv ℝ (linModelFlow T t) y - linModelFlowDeriv S t (T.π y)‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le
            (fderiv ℝ (TauCeti.flowOfLipschitz modVF hLip t) y - fderiv ℝ (linModelFlow T t) y)
            (fderiv ℝ (linModelFlow T t) y - linModelFlowDeriv S t (T.π y))
        linarith [htri, hfwd.2.2, hmon, hδ1_mul, hlin_t.2.2.2.1]
  -- Boundary preservation: `T.π (Φ t y) ∈ U_M` on `tubeOpen` and `∈ closure U_M` on `tubeClosed`
  have hflow_bdy_exact : ∀ y ∈ tubeClosed T U_M ρ, T.π y ∉ tsupport χ_M →
      ∀ t ∈ Icc (-T_step) T_step, TauCeti.flowOfLipschitz modVF hLip t y = linModelFlow T t y := by
    intro y hy hnotM t ht
    have hx := htube_K₀ y hy
    by_cases ht0 : 0 ≤ t
    · have hγ_d : ∀ s ∈ Icc 0 T_step,
          HasDerivAt (fun τ ↦ linModelFlow T τ y) (linModelVF T (linModelFlow T s y)) s :=
        fun s hs ↦ (hasDerivAt_linModelFlow T hy.1 (T.K₀_subset_U₀ hx) s
          (hlin_traj y hy s ⟨by linarith [hs.1], hs.2⟩).1).2.2
      have hv_cont : ContinuousOn (fun s ↦ linModelVF T (linModelFlow T s y)) (Icc 0 T_step) := by
        have h1 : ContinuousOn (fun s ↦ linModelFlow T s y) (Icc 0 T_step) :=
          fun s hs ↦ (hγ_d s hs).continuousAt.continuousWithinAt
        exact (contDiffOn_linModelVF T).continuousOn.comp h1
          fun s hs ↦ (hasDerivAt_linModelFlow T hy.1 (T.K₀_subset_U₀ hx) s
            (hlin_traj y hy s ⟨by linarith [hs.1], hs.2⟩).1).1
      have h0 := norm_flowOfLipschitz_sub_curve_le_of_nonneg hLip hU_loc_open hF_mod_cd1.contDiffOn
        hK_loc_pos.le le_rfl hρ_pos hT_step.le hF_mod_Kloc (linModelFlow_zero T y) hγ_d hv_cont
        (fun s hs ↦ (hlin_traj y hy s ⟨by linarith [hs.1], hs.2⟩).2.1)
        (fun s hs ↦ by
          have hmem := (hlin_traj y hy s ⟨by linarith [hs.1], hs.2⟩).2.1
            (mem_closedBall_self hρ_pos.le)
          have hπs := (hasDerivAt_linModelFlow T hy.1 (T.K₀_subset_U₀ hx) s
            (hlin_traj y hy s ⟨by linarith [hs.1], hs.2⟩).1).2.1
          have hχM0 : χ_M (T.π (linModelFlow T s y)) = 0 := by
            rw [hπs]; exact image_eq_zero_of_notMem_tsupport hnotM
          rw [hF_mod_def, hχ_out_one _ (hU_loc_sub_out hmem), hχ_ρ_def, hχM0]; simp)
        (by simp [hρ_pos])
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using (h0 t ⟨ht0, ht.2⟩).2))
    · have hs_mem : -t ∈ Icc 0 T_step := ⟨by linarith, by linarith [ht.1]⟩
      have hγ_d : ∀ s ∈ Icc 0 T_step,
          HasDerivAt (fun τ ↦ linModelFlow T.neg τ y)
            (linModelVF T.neg (linModelFlow T.neg s y)) s :=
        fun s hs ↦ (hasDerivAt_linModelFlow T.neg (by simpa using hy.1)
          (by simpa using T.K₀_subset_U₀ hx) s (by
            have h := (hlin_traj y hy (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1
            simpa [smul_neg, neg_smul] using h)).2.2
      have hv_cont : ContinuousOn
          (fun s ↦ linModelVF T.neg (linModelFlow T.neg s y)) (Icc 0 T_step) := by
        have h1 : ContinuousOn (fun s ↦ linModelFlow T.neg s y) (Icc 0 T_step) :=
          fun s hs ↦ (hγ_d s hs).continuousAt.continuousWithinAt
        exact (contDiffOn_linModelVF T.neg).continuousOn.comp h1
          fun s hs ↦ (hasDerivAt_linModelFlow T.neg (by simpa using hy.1)
            (by simpa using T.K₀_subset_U₀ hx) s (by
              have h := (hlin_traj y hy (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1
              simpa [smul_neg, neg_smul] using h)).1
      have h0 := norm_flowOfLipschitz_sub_curve_le_of_nonneg hLip.neg hU_loc_open
        hF_mod_cd1.neg.contDiffOn hK_loc_pos.le le_rfl hρ_pos hT_step.le
        (fun z hz ↦ by rw [fderiv_neg, norm_neg]; exact hF_mod_Kloc z hz)
        (linModelFlow_zero T.neg y) hγ_d hv_cont
        (fun s hs ↦ by
          rw [linModelFlow_neg]
          exact (hlin_traj y hy (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2.1)
        (fun s hs ↦ by
          have hmem := (hlin_traj y hy (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2.1
            (mem_closedBall_self hρ_pos.le)
          have hπs := (hasDerivAt_linModelFlow T hy.1 (T.K₀_subset_U₀ hx) (-s)
            (hlin_traj y hy (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1).2.1
          have hχM0 : χ_M (T.π (linModelFlow T (-s) y)) = 0 := by
            rw [hπs]; exact image_eq_zero_of_notMem_tsupport hnotM
          change ‖-modVF (linModelFlow T.neg s y) - linModelVF T.neg (linModelFlow T.neg s y)‖ ≤ 0
          rw [linModelFlow_neg, linModelVF_neg]
          rw [hF_mod_def, hχ_out_one _ (hU_loc_sub_out hmem), hχ_ρ_def, hχM0]; simp)
        (by simp [hρ_pos])
      have heq : TauCeti.flowOfLipschitz (-modVF) hLip.neg (-t) y = linModelFlow T.neg (-t) y := by
        have h0t := (h0 (-t) hs_mem).2
        rw [zero_mul, zero_mul] at h0t
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h0t)
      rw [flowOfLipschitz_neg, neg_neg, linModelFlow_neg, neg_neg] at heq
      exact heq
  have hflow_π_in_UM_of_tsupp : ∀ y ∈ tubeClosed T U_M ρ, T.π y ∈ tsupport χ_M →
      ∀ t ∈ Icc (-T_step) T_step, T.π (TauCeti.flowOfLipschitz modVF hLip t y) ∈ U_M := by
    intro y hy htsupp t ht
    have hcb_Uloc := (hlin_traj y hy t ht).2.1
    have hmem_cb := (hflow_all y hy t ht).1
    have hπ_lip_cb : ‖T.π (TauCeti.flowOfLipschitz modVF hLip t y) - T.π (linModelFlow T t y)‖ ≤
        (M + 2) * ‖TauCeti.flowOfLipschitz modVF hLip t y - linModelFlow T t y‖ :=
      (convex_closedBall (linModelFlow T t y) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w hw ↦ (((T.contDiff_π.of_le hr1).contDiffAt
          (T.isOpen_V.mem_nhds (hU_loc_V (hcb_Uloc hw)))).differentiableAt
          one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
        (fun w hw ↦ (hU_loc_mem w (hcb_Uloc hw)).1)
        (mem_closedBall_self hρ_pos.le) hmem_cb
    have hπ_lin := (hasDerivAt_linModelFlow T hy.1 (T.K₀_subset_U₀ (htube_K₀ y hy)) t
      (hlin_traj y hy t ht).1).2.1
    rw [hπ_lin] at hπ_lip_cb
    have hdist_le : dist (T.π (TauCeti.flowOfLipschitz modVF hLip t y)) (T.π y) ≤ r_bdy := by
      rw [dist_eq_norm]
      have h1 : ‖TauCeti.flowOfLipschitz modVF hLip t y - linModelFlow T t y‖ ≤ ρ := by
        have h := (hflow_all y hy t ht).1
        rwa [mem_closedBall, dist_eq_norm] at h
      have hpos : 0 < 4 * (M + 2) := by positivity
      have h2 := (le_div_iff₀ hpos).mp hρ_bdy
      nlinarith only [hπ_lip_cb, h1, h2, hρ_pos, hM]
    exact hr_bdy (T.π y) htsupp hdist_le
  -- Assemble `CutoffFlowSpec`
  refine ⟨{
    hr := hr
    hM := hM
    hρ := hρ_pos
    hT_step := hT_step
    hδ_flow := hδ_flow
    hU₁_open := hU₁_open
    hUM_open := hUM_open
    hU₁_sub := subset_closure.trans (hU₁_sub.trans (subset_closure.trans hU₂_sub))
    hK₀_comp := hK₀_comp
    hK₀_sub := hK₀_sub
    hM₀_clUM := hM₀_clUM
    h2ρ_lt_δ := h2ρ_lt_δ
    hK₀_bounds := hS_bd
    hπ_fderiv_bd := fun y hy ↦ (hπ_fderiv_tube y hy).trans (by
      have h1 : δ_f / (4 * (1 + E_TM)) ≤ δ_f := by
        rw [div_le_iff₀ (by positivity : 0 < 4 * (1 + E_TM))]
        nlinarith only [hδ_f_pos, hE_TM_ge]
      exact h1.trans hδ_f_le)
    hA₀_deriv_bd := fun y hy ↦ by
      have h1 := (hU_loc_mem y (htube_Uloc y hy)).2.1
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * ρ)
      have hCA : C_A * (2 * ρ) ≤ δ_f / 4 := by
        have h0 : 0 ≤ C_exp * T_step * C_A := by positivity
        nlinarith only [hρ_df, h0, hC_A_pos, hC_P_pos, hρ_pos]
      linarith only [hmul, hCA, hδ_f_le, hδ_f_pos]
    hP_deriv_bd := fun y hy ↦ by
      have h1 := (hU_loc_mem y (htube_Uloc y hy)).2.2
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * ρ)
      have hCP : C_P * (2 * ρ) ≤ δ_f / 4 := by
        have h0 : 0 ≤ C_exp * T_step * C_A := by positivity
        nlinarith only [hρ_df, h0, hC_A_pos, hC_P_pos, hρ_pos]
      linarith only [hmul, hCP, hδ_f_le, hδ_f_pos]
    modVF := modVF
    globLip := globLip
    hLip := hLip
    contDiff_F_mod := hF_mod_cd
    hF_mod_eq_F' := fun y hy ↦ by
      have hy_cl : y ∈ tubeClosed T U_M ρ :=
        ⟨hy.1, subset_closure (hU₂_sub (subset_closure (hU₁_sub (subset_closure hy.2.1)))),
          by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩
      have hUout : y ∈ U_out := hU_loc_sub_out (htube_Uloc y hy_cl)
      have hχM1 : χ_M (T.π y) = 1 :=
        hχ_M_one (T.π y) (hclU₂_WM (subset_closure (hU₁_sub (subset_closure hy.2.1))))
      have hfib : ‖y - T.π y‖ ≤ ρ := by
        rw [sub_pi_eq_Ps_add_Pu T hy.1]
        linarith [norm_add_le (S.Ps (T.π y) (y - T.π y)) (S.Pu (T.π y) (y - T.π y)),
          hy.2.2.1, hy.2.2.2]
      have hb1 : b ((4 * ρ)⁻¹ • (y - T.π y)) = 1 := by
        apply b.one_of_mem_closedBall
        rw [mem_closedBall, hb_rIn]
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
          inv_mul_eq_div, div_le_div_iff₀ (by positivity : 0 < 4 * ρ) (by norm_num : (0 : ℝ) < 4)]
        linarith
      rw [hF_mod_def, hχ_out_one y hUout, hχ_ρ_def, hχM1, hb1]; simp
    hflow_mem_V := fun y hy t ht ↦ hU_loc_V ((hlin_traj y hy t ht).2.1 (hflow_all y hy t ht).1)
    hflow_π_mem_open := fun y hy t ht ↦ by
      have hy_cl := tubeOpen_subset_tubeClosed T U_M ρ hy
      by_cases htsupp : T.π y ∈ tsupport χ_M
      · exact hflow_π_in_UM_of_tsupp y hy_cl htsupp t ht
      · rw [hflow_bdy_exact y hy_cl htsupp t ht,
          (hasDerivAt_linModelFlow T hy.1 (T.K₀_subset_U₀ (htube_K₀ y hy_cl)) t
            (hlin_traj y hy_cl t ht).1).2.1]
        exact hy.2.1
    hflow_π_mem_closed := fun y hy t ht ↦ by
      by_cases htsupp : T.π y ∈ tsupport χ_M
      · exact subset_closure (hflow_π_in_UM_of_tsupp y hy htsupp t ht)
      · rw [hflow_bdy_exact y hy htsupp t ht,
          (hasDerivAt_linModelFlow T hy.1 (T.K₀_subset_U₀ (htube_K₀ y hy)) t
            (hlin_traj y hy t ht).1).2.1]
        exact hy.2.1
    hflow_C0 := fun y hy t ht ↦ (hflow_all y hy t ht).2.1
    hflow_deriv_close := fun y hy t ht ↦ (hflow_all y hy t ht).2.2
    hflow_π_C0 := fun y hy t ht ↦ by
      have hcb_Uloc := (hlin_traj y hy t ht).2.1
      have hmem_cb := (hflow_all y hy t ht).1
      have hπ_lip :=
        (convex_closedBall (linModelFlow T t y) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun w hw ↦ (((T.contDiff_π.of_le hr1).contDiffAt
            (T.isOpen_V.mem_nhds (hU_loc_V (hcb_Uloc hw)))).differentiableAt
            one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
          (fun w hw ↦ (hU_loc_mem w (hcb_Uloc hw)).1)
          (mem_closedBall_self hρ_pos.le) hmem_cb
      have hπ_lin := (hasDerivAt_linModelFlow T hy.1 (T.K₀_subset_U₀ (htube_K₀ y hy)) t
        (hlin_traj y hy t ht).1).2.1
      rw [hπ_lin] at hπ_lip
      have hC0 := (hflow_all y hy t ht).2.1
      calc ‖T.π (TauCeti.flowOfLipschitz modVF hLip t y) - T.π y‖
          ≤ (M + 2) * ‖TauCeti.flowOfLipschitz modVF hLip t y - linModelFlow T t y‖ := hπ_lip
        _ ≤ (M + 2) * (δ_flow * ρ) :=
          mul_le_mul_of_nonneg_left hC0 (by positivity)
        _ = (M + 2) * δ_flow * ρ := by ring
    hflow_proj_close := fun y hy t ht ↦ by
      have hcb_Uloc := (hlin_traj y hy t ht).2.1
      have hmem_cb := (hflow_all y hy t ht).1
      have hπ_lin := (hasDerivAt_linModelFlow T hy.1 (T.K₀_subset_U₀ (htube_K₀ y hy)) t
        (hlin_traj y hy t ht).1).2.1
      have hdist_le : ‖TauCeti.flowOfLipschitz modVF hLip t y - linModelFlow T t y‖ ≤ ρ := by
        simpa [mem_closedBall, dist_eq_norm] using hmem_cb
      have hlip_bd (P : E → E →L[ℝ] E) (hP_cd : ContDiffOn ℝ 1 (fun z ↦ P (T.π z)) T.V)
          (hP_norm : ∀ w ∈ U_loc, ‖fderiv ℝ (fun z ↦ P (T.π z)) w‖ ≤ C_P) :
          ‖P (T.π (TauCeti.flowOfLipschitz modVF hLip t y)) - P (T.π y)‖ ≤ C_P * ρ := by
        rw [← hπ_lin]
        have h :=
          (convex_closedBall (linModelFlow T t y) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
            (fun w hw ↦ ((hP_cd.contDiffAt
              (T.isOpen_V.mem_nhds (hU_loc_V (hcb_Uloc hw)))).differentiableAt
              one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
            (fun w hw ↦ hP_norm w (hcb_Uloc hw)) (mem_closedBall_self hρ_pos.le) hmem_cb
        exact h.trans (mul_le_mul_of_nonneg_left hdist_le hC_P_pos.le)
      have hPc_lip := hlip_bd S.Pc hPcπ_cd fun w hw ↦ by
        linarith only [(hU_loc_mem w hw).2.2, norm_nonneg (fderiv ℝ (fun z ↦ S.Ps (T.π z)) w),
          norm_nonneg (fderiv ℝ (fun z ↦ S.Pu (T.π z)) w)]
      have hPs_lip := hlip_bd S.Ps hPsπ_cd fun w hw ↦ by
        linarith only [(hU_loc_mem w hw).2.2, norm_nonneg (fderiv ℝ (fun z ↦ S.Pc (T.π z)) w),
          norm_nonneg (fderiv ℝ (fun z ↦ S.Pu (T.π z)) w)]
      have hPu_lip := hlip_bd S.Pu hPuπ_cd fun w hw ↦ by
        linarith only [(hU_loc_mem w hw).2.2, norm_nonneg (fderiv ℝ (fun z ↦ S.Pc (T.π z)) w),
          norm_nonneg (fderiv ℝ (fun z ↦ S.Ps (T.π z)) w)]
      have hCP : C_P * (2 * ρ) ≤ δ_f / 4 := by
        have h0 : 0 ≤ C_exp * T_step * C_A := by positivity
        nlinarith only [hρ_df, h0, hC_A_pos, hC_P_pos, hρ_pos]
      linarith only [hPc_lip, hPs_lip, hPu_lip, hCP, hδ_f_le, hδ_f_pos]
  }⟩


/-- **Existence of Fenichel Cutoff Flow Data**: given nested submanifold neighborhoods
`U₁ ⊂ closure U₁ ⊆ U₂ ⊂ closure U₂ ⊆ U_M` with `closure U_M` compact and
`M₀ ∩ closure U_M ⊆ K₀`, a uniform `η`-family of smooth Fenichel splittings with constants
`(Kh, α, M)`, and prescribed time step `T_step > 0`, accuracy `δ_flow > 0`, and maximal fiber
radius `ρ_max > 0`, there exist a splitting `S`, tubular retraction `T`, fiber radius
`0 < ρ ≤ ρ_max`, and perturbation threshold `ϑ > 0` such that *every* `C^r` vector field `F'`
that is `ϑ`-`C^1`-close to `F` on `Λ` admits a `CutoffFlowSpec`. -/
public theorem exists_cutoffFlowData
    {F : E → E} {Ω Λ M₀ K₀ U₁ U₂ U_M : Set E} {d r : ℕ}
    (hr : 1 ≤ r) (hΩ_open : IsOpen Ω) (hF_cd : ContDiffOn ℝ r F Ω)
    (hM₀ : _root_.Dynamics.IsCkSubmanifold r Set.univ M₀ d)
    (hF_eq : ∀ x ∈ M₀, F x = 0)
    (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ M₀) (hK₀_Ω : K₀ ⊆ Ω) (hK₀_Λ : K₀ ⊆ interior Λ)
    (hU₁_open : IsOpen U₁) (_hU₂_open : IsOpen U₂) (hUM_open : IsOpen U_M)
    (hU₁_sub : closure U₁ ⊆ U₂) (hU₂_sub : closure U₂ ⊆ U_M)
    (hUM_comp : IsCompact (closure U_M)) (hM₀_clUM : M₀ ∩ closure U_M ⊆ K₀)
    {Kh α M : ℝ} (_hKh : 0 < Kh) (_hα : 0 < α) (hM : 1 ≤ M)
    (hsplit : ∀ {η : ℝ}, 0 < η →
      ∃ S : SmoothFenichelSplitting F M₀ K₀,
        S.Kh = Kh ∧ S.α = α ∧ S.tol = η ∧ S.W ⊆ Ω ∧
        (∀ x ∈ K₀, ‖S.Pc x‖ ≤ M ∧ ‖S.Ps x‖ ≤ M ∧ ‖S.Pu x‖ ≤ M ∧ ‖S.A₀ x‖ ≤ M) ∧
        (∀ x ∈ K₀, ‖S.A₀ x - fderiv ℝ F x‖ < η) ∧
        (∀ x ∈ K₀, ‖S.Pc x - S.exactPc x‖ < η))
    {T_step δ_flow ρ_max : ℝ}
    (hT_step : 0 < T_step) (hδ_flow : 0 < δ_flow) (hρ_max : 0 < ρ_max) :
    ∃ (S : SmoothFenichelSplitting F M₀ K₀) (T : TubularRetraction S r) (ρ ϑ : ℝ),
      S.Kh = Kh ∧ S.α = α ∧ 0 < ρ ∧ ρ ≤ ρ_max ∧ 0 < ϑ ∧
      ∀ F' : E → E, ContDiffOn ℝ r F' Λ →
        (∀ x ∈ Λ, ‖F' x - F x‖ ≤ ϑ) →
        (∀ x ∈ Λ, ‖fderiv ℝ F' x - fderiv ℝ F x‖ ≤ ϑ) →
        Nonempty (CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') := by
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast hr
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  -- 1. Canonical radial bump `b : ContDiffBump 0` with global `C^1` bound `C_b ≥ 1`
  let b : ContDiffBump (0 : E) :=
    { rIn := 1 / 4
      rOut := 3 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  obtain ⟨C_b0, hC_b0_nn, hC_b0⟩ := exists_norm_bound_on_compact b.hasCompactSupport
    ((b.contDiff (n := (1 : ℕ∞))).continuous_fderiv one_ne_zero).continuousOn
  let C_b : ℝ := C_b0 + 1
  have hC_b_pos : 0 < C_b := by linarith
  have hC_b_bd : ∀ w : E, ‖fderiv ℝ b w‖ ≤ C_b := fun w ↦ by
    by_cases hw : w ∈ tsupport b
    · linarith [hC_b0 w hw]
    · have hev : (b : E → ℝ) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hw
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hC_b_pos.le
  -- 2. Constants depending ONLY on `(M, T_step, δ_flow, C_b)`
  let δ_f : ℝ := min δ_flow (1 / 4)
  have hδ_f_pos : 0 < δ_f := lt_min hδ_flow (by norm_num)
  have hδ_f_le : δ_f ≤ δ_flow := min_le_left _ _
  have hδ_f_q : δ_f ≤ 1 / 4 := min_le_right _ _
  let K_loc : ℝ := (M + 1) * (M + 3) + 2
  have hK_loc_pos : 0 < K_loc := by positivity
  let E_TM : ℝ := Real.exp (T_step * M)
  have hE_TM_ge : 1 ≤ E_TM := Real.one_le_exp (by positivity)
  let E_KT : ℝ := Real.exp (K_loc * T_step)
  have hE_KT_ge : 1 ≤ E_KT := Real.one_le_exp (by positivity)
  let C₀ : ℝ := M + E_TM * (2 * M) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  let δ₀ : ℝ := δ_f / (2 * T_step * E_KT)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let δ₁ : ℝ := min 1 (δ_f / (8 * C₀ * T_step * E_KT))
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  have hδ₁_le_one : δ₁ ≤ 1 := min_le_left _ _
  -- 3. Choose `η > 0` depending only on `(M, E_TM, C_b, δ_f, δ₀, δ₁)`
  let η : ℝ := min (min (δ_f / (8 * (1 + E_TM) * (2 * M + 2))) (δ₀ / 12))
    (min (δ₁ / (16 * (1 + M * (2 * M + 2) + 4 * C_b * (M + 2)))) (1 / (4 * (2 * M + 2))))
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  -- 4. Construct splitting `S` and tubular retraction `T`
  obtain ⟨S, hSKh, hSα, _, hSW_Ω, hS_bd, hS_A₀, hS_Pc⟩ := hsplit hη_pos
  obtain ⟨T⟩ := exists_tubularRetraction hr hM₀ hK₀_comp hK₀_sub S
  -- 5. Smooth bumps `χ_outer` (on `K₀ ⊆ T.U₀ ∩ interior Λ`) and `χ_M` (on `closure U₂ ⊆ U_M`)
  have hK₀_sub_U₀Λ : K₀ ⊆ T.U₀ ∩ interior Λ := fun x hx ↦ ⟨T.K₀_subset_U₀ hx, hK₀_Λ hx⟩
  obtain ⟨χ_outer, hχ_out_cd, hχ_out_mem, ⟨U_out₀, hU_out₀_open, hK₀_Uout₀, hχ_out_one⟩,
      hχ_out_tsupp, hχ_out_comp⟩ :=
    exists_contDiff_bump_one_on_compact hK₀_comp (T.isOpen_U₀.inter isOpen_interior) hK₀_sub_U₀Λ
  let U_out : Set E := U_out₀ ∩ (T.U₀ ∩ interior Λ)
  have hU_out_open : IsOpen U_out := hU_out₀_open.inter (T.isOpen_U₀.inter isOpen_interior)
  have hK₀_Uout : K₀ ⊆ U_out := fun x hx ↦ ⟨hK₀_Uout₀ hx, hK₀_sub_U₀Λ hx⟩
  have hU_out_V : U_out ⊆ T.V := fun _ hz ↦ T.U₀_subset_V hz.2.1
  have hU_out_Ω : U_out ⊆ Ω := fun _ hz ↦ hSW_Ω (T.V_subset_W (hU_out_V hz))
  have hU_out_intΛ : U_out ⊆ interior Λ := fun _ hz ↦ hz.2.2
  have hclU₂_comp : IsCompact (closure U₂) :=
    hUM_comp.of_isClosed_subset isClosed_closure (hU₂_sub.trans subset_closure)
  obtain ⟨χ_M, hχ_M_cd, hχ_M_mem, ⟨W_M, hWM_open, hclU₂_WM, hχ_M_one⟩,
      hχ_M_tsupp, hχ_M_comp⟩ :=
    exists_contDiff_bump_one_on_compact hclU₂_comp hUM_open hU₂_sub
  -- 6. Globally Lipschitz `C^r` linear model extension `F_lin_glob`
  let F_lin_glob : E → E := fun y ↦ χ_outer y • linModelVF T y
  have hF_lin_glob_info := contDiff_smul_of_tsupport_subset T.isOpen_V hχ_out_cd
    (hχ_out_tsupp.trans fun _ hz ↦ T.U₀_subset_V hz.1) (contDiffOn_linModelVF T)
  have hF_lin_glob_cd : ContDiff ℝ r F_lin_glob := hF_lin_glob_info.1
  have hF_lin_glob_cd1 : ContDiff ℝ 1 F_lin_glob := hF_lin_glob_cd.of_le hr1
  have hF_lin_glob_supp : HasCompactSupport F_lin_glob :=
    hχ_out_comp.of_isClosed_subset isClosed_closure hF_lin_glob_info.2
  obtain ⟨K_lin, hLip_lin⟩ := lipschitzWith_of_contDiff_hasCompactSupport
    hF_lin_glob_cd1 hF_lin_glob_supp
  -- 7. Geometric buffers, moduli, and derivative bounds (before choosing `ρ`)
  obtain ⟨r_out, hr_out_pos, hr_out⟩ := exists_lebesgue_closedBall hK₀_comp hU_out_open hK₀_Uout
  obtain ⟨r_bdy, hr_bdy_pos, hr_bdy⟩ := exists_lebesgue_closedBall hχ_M_comp hUM_open hχ_M_tsupp
  let ε_F : ℝ := min (δ₀ / 12) (δ₁ / (16 * (1 + C_b * (M + 2))))
  have hε_F_pos : 0 < ε_F := lt_min (by positivity) (by positivity)
  let ε_π : ℝ := min (δ_f / (8 * (1 + E_TM))) (min (1 / 4) (δ₁ / (16 * (M + 1))))
  have hε_π_pos : 0 < ε_π := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  obtain ⟨r_F, hr_F_pos, hr_F⟩ := exists_uniform_modulus_on_compact hK₀_comp hΩ_open hK₀_Ω
    ((hF_cd.of_le hr1).continuousOn_fderiv_of_isOpen hΩ_open le_rfl) hε_F_pos
  have hKV : K₀ ⊆ T.V := fun _ hx ↦ T.U₀_subset_V (T.K₀_subset_U₀ hx)
  obtain ⟨r_π, hr_π_pos, hr_π⟩ := exists_uniform_modulus_on_compact hK₀_comp T.isOpen_V hKV
    ((T.contDiff_π.of_le hr1).continuousOn_fderiv_of_isOpen T.isOpen_V le_rfl) hε_π_pos
  have hAπ_cd : ContDiffOn ℝ 1 (fun z ↦ S.A₀ (T.π z)) T.V :=
    ((S.contDiff_A₀.of_le hr_top).comp T.contDiff_π
      fun z hz ↦ T.V_subset_W (T.mapsTo_M₀ z hz).2).of_le hr1
  have hPcπ_cd : ContDiffOn ℝ 1 (fun z ↦ S.Pc (T.π z)) T.V :=
    ((S.contDiff_Pc.of_le hr_top).comp T.contDiff_π
      fun z hz ↦ T.V_subset_W (T.mapsTo_M₀ z hz).2).of_le hr1
  have hPsπ_cd : ContDiffOn ℝ 1 (fun z ↦ S.Ps (T.π z)) T.V :=
    ((S.contDiff_Ps.of_le hr_top).comp T.contDiff_π
      fun z hz ↦ T.V_subset_W (T.mapsTo_M₀ z hz).2).of_le hr1
  have hPuπ_cd : ContDiffOn ℝ 1 (fun z ↦ S.Pu (T.π z)) T.V :=
    ((S.contDiff_Pu.of_le hr_top).comp T.contDiff_π
      fun z hz ↦ T.V_subset_W (T.mapsTo_M₀ z hz).2).of_le hr1
  have hχMπ_cd : ContDiffOn ℝ 1 (fun z ↦ χ_M (T.π z)) T.V :=
    ((hχ_M_cd.of_le hr_top).comp_contDiffOn T.contDiff_π).of_le hr1
  obtain ⟨r_A, hr_A_pos, hr_A⟩ := exists_uniform_modulus_on_compact hK₀_comp T.isOpen_V hKV
    hAπ_cd.continuousOn zero_lt_one
  obtain ⟨r_fl, hr_fl_pos, hr_fl⟩ := exists_uniform_modulus_on_compact hK₀_comp isOpen_univ
    (subset_univ K₀) (hF_lin_glob_cd1.continuous_fderiv one_ne_zero).continuousOn (half_pos hδ₁_pos)
  obtain ⟨r_Ad, hr_Ad_pos, hr_Ad⟩ := exists_uniform_modulus_on_compact hK₀_comp T.isOpen_V hKV
    (hAπ_cd.continuousOn_fderiv_of_isOpen T.isOpen_V le_rfl) zero_lt_one
  obtain ⟨r_Pcd, hr_Pcd_pos, hr_Pcd⟩ := exists_uniform_modulus_on_compact hK₀_comp T.isOpen_V hKV
    (hPcπ_cd.continuousOn_fderiv_of_isOpen T.isOpen_V le_rfl) zero_lt_one
  obtain ⟨r_Psd, hr_Psd_pos, hr_Psd⟩ := exists_uniform_modulus_on_compact hK₀_comp T.isOpen_V hKV
    (hPsπ_cd.continuousOn_fderiv_of_isOpen T.isOpen_V le_rfl) zero_lt_one
  obtain ⟨r_Pud, hr_Pud_pos, hr_Pud⟩ := exists_uniform_modulus_on_compact hK₀_comp T.isOpen_V hKV
    (hPuπ_cd.continuousOn_fderiv_of_isOpen T.isOpen_V le_rfl) zero_lt_one
  obtain ⟨r_χMd, hr_χMd_pos, hr_χMd⟩ := exists_uniform_modulus_on_compact hK₀_comp T.isOpen_V hKV
    (hχMπ_cd.continuousOn_fderiv_of_isOpen T.isOpen_V le_rfl) zero_lt_one
  obtain ⟨C_A0, hC_A0_nn, hC_A0⟩ := exists_norm_bound_on_compact hK₀_comp
    ((hAπ_cd.continuousOn_fderiv_of_isOpen T.isOpen_V le_rfl).mono hKV)
  obtain ⟨C_Pc0, hC_Pc0_nn, hC_Pc0⟩ := exists_norm_bound_on_compact hK₀_comp
    ((hPcπ_cd.continuousOn_fderiv_of_isOpen T.isOpen_V le_rfl).mono hKV)
  obtain ⟨C_Ps0, hC_Ps0_nn, hC_Ps0⟩ := exists_norm_bound_on_compact hK₀_comp
    ((hPsπ_cd.continuousOn_fderiv_of_isOpen T.isOpen_V le_rfl).mono hKV)
  obtain ⟨C_Pu0, hC_Pu0_nn, hC_Pu0⟩ := exists_norm_bound_on_compact hK₀_comp
    ((hPuπ_cd.continuousOn_fderiv_of_isOpen T.isOpen_V le_rfl).mono hKV)
  obtain ⟨C_χM0, hC_χM0_nn, hC_χM0⟩ := exists_norm_bound_on_compact hK₀_comp
    ((hχMπ_cd.continuousOn_fderiv_of_isOpen T.isOpen_V le_rfl).mono hKV)
  let C_A : ℝ := C_A0 + 1
  let C_P : ℝ := C_Pc0 + C_Ps0 + C_Pu0 + 3
  let C_χM : ℝ := C_χM0 + 1
  have hC_A_pos : 0 < C_A := by linarith
  have hC_P_pos : 0 < C_P := by linarith
  have hC_χM_pos : 0 < C_χM := by linarith
  have hexp_cd1 : ContDiff ℝ 1 (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) :=
    AnalyticOnNhd.contDiff (𝕜 := ℝ) (f := (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)))
      (fun x _ ↦ NormedSpace.exp_analytic x)
  obtain ⟨C_exp0, hC_exp0_nn, hC_exp0⟩ := exists_norm_bound_on_compact
    (isCompact_closedBall (0 : E →L[ℝ] E) (T_step * M))
    (hexp_cd1.continuous_fderiv one_ne_zero).continuousOn
  let C_exp : ℝ := C_exp0 + 1
  have hC_exp_pos : 0 < C_exp := by linarith
  -- 8. Choose `ρ > 0` and `ϑ > 0` (independent of `F'`)
  let R_exp : ℝ := 2 * E_TM + 4
  have hR_exp_pos : 0 < R_exp := by positivity
  let r_min : ℝ := min (min (min r_out T.δ) (min r_F r_π))
    (min (min (min r_A r_fl) (min r_Ad r_χMd)) (min r_Pcd (min r_Psd r_Pud)))
  have hr_min_pos : 0 < r_min :=
    lt_min (lt_min (lt_min hr_out_pos T.δ_pos) (lt_min hr_F_pos hr_π_pos))
      (lt_min (lt_min (lt_min hr_A_pos hr_fl_pos) (lt_min hr_Ad_pos hr_χMd_pos))
        (lt_min hr_Pcd_pos (lt_min hr_Psd_pos hr_Pud_pos)))
  let ρ : ℝ := min (min ρ_max (r_min / (2 * R_exp)))
    (min (min (r_bdy / (4 * (M + 2)))
      (δ_f / (8 * (C_exp * T_step * C_A + C_P + C_A + 1))))
      (min (δ₁ / (16 * (C_A * 3 + C_χM * (4 * η + 3 * ε_F) + 1)))
        (1 / (2 * C_A * (M + 3) * R_exp + 1))))
  have hρ_pos : 0 < ρ :=
    lt_min (lt_min hρ_max (by positivity))
      (lt_min (lt_min (by positivity) (by positivity))
        (lt_min (by positivity) (by positivity)))
  have hρ_le_max : ρ ≤ ρ_max := (min_le_left _ _).trans (min_le_left _ _)
  have hR_ρ_lt : R_exp * ρ < r_min := by
    have h1 : ρ ≤ r_min / (2 * R_exp) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : R_exp * ρ ≤ r_min / 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 hR_exp_pos.le
      have hne : R_exp ≠ 0 := hR_exp_pos.ne'
      field_simp at hmul ⊢
      exact hmul
    linarith only [h2, hr_min_pos]
  let ϑ : ℝ := min (min (η * ρ) (δ₀ * ρ / 4))
    (min (δ₁ / 16) (min (δ₁ * ρ / (4 * C_b * (M + 2) + 1)) (δ₁ / (16 * C_χM))))
  have hϑ_pos : 0 < ϑ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  -- Useful extracted bounds from `r_min` and `ρ`
  have h2ρ_lt_rmin : 2 * ρ < r_min := by nlinarith only [hR_ρ_lt, hρ_pos, hE_TM_ge]
  have h3ρ_lt_rmin : 3 * ρ < r_min := by nlinarith only [hR_ρ_lt, hρ_pos, hE_TM_ge]
  have hr_min_out : r_min ≤ r_out :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr_min_δ : r_min ≤ T.δ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr_min_F : r_min ≤ r_F :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr_min_π : r_min ≤ r_π :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hr_min_A : r_min ≤ r_A :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_min_fl : r_min ≤ r_fl :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_min_Ad : r_min ≤ r_Ad :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_min_χMd : r_min ≤ r_χMd :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr_min_Pcd : r_min ≤ r_Pcd :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_min_Psd : r_min ≤ r_Psd :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_min_Pud : r_min ≤ r_Pud :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hη_π : (2 * M + 2) * η ≤ δ_f / (8 * (1 + E_TM)) := by
    have h1 : η ≤ δ_f / (8 * (1 + E_TM) * (2 * M + 2)) :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hpos : 0 < 2 * M + 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    have hne : (2 * M + 2 : ℝ) ≠ 0 := hpos.ne'
    have hne2 : (1 + E_TM : ℝ) ≠ 0 := by positivity
    field_simp at h2 ⊢
    exact h2
  have hη_q : (2 * M + 2) * η ≤ 1 / 4 := by
    have h1 : η ≤ 1 / (4 * (2 * M + 2)) := (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < 2 * M + 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    have hne : (2 * M + 2 : ℝ) ≠ 0 := hpos.ne'
    field_simp at h2 ⊢
    exact h2
  have hπ_K₀ : ∀ x ∈ K₀, ‖fderiv ℝ T.π x - S.Pc x‖ ≤ (2 * M + 2) * η := fun x hx ↦ by
    have h1 := T.norm_fderiv_sub_Pc_le hr hK₀_sub hx
    have hPc_le : ‖S.Pc x‖ ≤ M := (hS_bd x hx).1
    have hdiff : ‖S.Pc x - S.exactPc x‖ < η := hS_Pc x hx
    have hη_lt : η ≤ 1 / 2 := by nlinarith only [hη_q, hM, hη_pos]
    have hex_le : ‖S.exactPc x‖ ≤ M + 1 / 2 := by
      have htri : ‖S.exactPc x‖ ≤ ‖S.Pc x‖ + ‖S.Pc x - S.exactPc x‖ := by
        calc ‖S.exactPc x‖ = ‖S.Pc x - (S.Pc x - S.exactPc x)‖ := by abel_nf
          _ ≤ ‖S.Pc x‖ + ‖S.Pc x - S.exactPc x‖ := norm_sub_le _ _
      linarith
    calc
      ‖fderiv ℝ T.π x - S.Pc x‖
          ≤ (2 * ‖S.exactPc x‖ + 1) * ‖S.Pc x - S.exactPc x‖ := h1
      _ ≤ (2 * M + 2) * η :=
        mul_le_mul (by linarith) hdiff.le (norm_nonneg _) (by positivity)
  -- Local open set `U_loc := U_out ∩ ⋃ x ∈ K₀, ball x (R_exp * ρ)`
  let U_loc : Set E := U_out ∩ ⋃ x ∈ K₀, ball x (R_exp * ρ)
  have hU_loc_open : IsOpen U_loc := hU_out_open.inter (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  have hU_loc_V : U_loc ⊆ T.V := fun _ hz ↦ hU_out_V hz.1
  have hU_loc_mem : ∀ z ∈ U_loc,
      ‖S.A₀ (T.π z)‖ ≤ M + 1 ∧ ‖fderiv ℝ T.π z‖ ≤ M + 2 ∧
      ‖fderiv ℝ (fun w ↦ S.A₀ (T.π w)) z‖ ≤ C_A ∧
      ‖fderiv ℝ (fun w ↦ χ_M (T.π w)) z‖ ≤ C_χM ∧
      ‖fderiv ℝ (fun w ↦ S.Pc (T.π w)) z‖ + ‖fderiv ℝ (fun w ↦ S.Ps (T.π w)) z‖ +
        ‖fderiv ℝ (fun w ↦ S.Pu (T.π w)) z‖ ≤ C_P ∧
      ‖z - T.π z‖ ≤ (M + 3) * R_exp * ρ := by
    intro z hz
    obtain ⟨x₀, hx₀, hzx₀⟩ := mem_iUnion₂.mp hz.2
    have hdx : dist z x₀ ≤ R_exp * ρ := hzx₀.le
    have hπx₀ : T.π x₀ = x₀ := T.idem_on_M₀ x₀ ⟨hK₀_sub hx₀, T.U₀_subset_V (T.K₀_subset_U₀ hx₀)⟩
    have hA_d : ‖S.A₀ (T.π z) - S.A₀ (T.π x₀)‖ ≤ 1 :=
      (hr_A x₀ hx₀ z (hdx.trans (hR_ρ_lt.le.trans hr_min_A))).2
    have hA_bd : ‖S.A₀ (T.π z)‖ ≤ M + 1 := by
      have h0 : ‖S.A₀ (T.π x₀)‖ ≤ M := by rw [hπx₀]; exact (hS_bd x₀ hx₀).2.2.2
      calc ‖S.A₀ (T.π z)‖ = ‖(S.A₀ (T.π z) - S.A₀ (T.π x₀)) + S.A₀ (T.π x₀)‖ := by abel_nf
        _ ≤ ‖S.A₀ (T.π z) - S.A₀ (T.π x₀)‖ + ‖S.A₀ (T.π x₀)‖ := norm_add_le _ _
        _ ≤ 1 + M := add_le_add hA_d h0
        _ = M + 1 := add_comm _ _
    have hπ_d : ‖fderiv ℝ T.π z - fderiv ℝ T.π x₀‖ ≤ ε_π :=
      (hr_π x₀ hx₀ z (hdx.trans (hR_ρ_lt.le.trans hr_min_π))).2
    have hε_π_q : ε_π ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hπ_bd : ‖fderiv ℝ T.π z‖ ≤ M + 2 := by
      have h0 : ‖fderiv ℝ T.π x₀‖ ≤ M + 1 / 4 := by
        calc ‖fderiv ℝ T.π x₀‖ = ‖(fderiv ℝ T.π x₀ - S.Pc x₀) + S.Pc x₀‖ := by abel_nf
          _ ≤ ‖fderiv ℝ T.π x₀ - S.Pc x₀‖ + ‖S.Pc x₀‖ := norm_add_le _ _
          _ ≤ (2 * M + 2) * η + M := add_le_add (hπ_K₀ x₀ hx₀) (hS_bd x₀ hx₀).1
          _ ≤ 1 / 4 + M := by linarith
          _ = M + 1 / 4 := add_comm _ _
      calc ‖fderiv ℝ T.π z‖ = ‖(fderiv ℝ T.π z - fderiv ℝ T.π x₀) + fderiv ℝ T.π x₀‖ := by abel_nf
        _ ≤ ‖fderiv ℝ T.π z - fderiv ℝ T.π x₀‖ + ‖fderiv ℝ T.π x₀‖ := norm_add_le _ _
        _ ≤ ε_π + (M + 1 / 4) := add_le_add hπ_d h0
        _ ≤ M + 2 := by linarith
    have hAd_bd : ‖fderiv ℝ (fun w ↦ S.A₀ (T.π w)) z‖ ≤ C_A := by
      have h1 := (hr_Ad x₀ hx₀ z (hdx.trans (hR_ρ_lt.le.trans hr_min_Ad))).2
      have h0 := hC_A0 x₀ hx₀
      calc ‖fderiv ℝ (fun w ↦ S.A₀ (T.π w)) z‖
          ≤ ‖fderiv ℝ (fun w ↦ S.A₀ (T.π w)) z - fderiv ℝ (fun w ↦ S.A₀ (T.π w)) x₀‖ +
            ‖fderiv ℝ (fun w ↦ S.A₀ (T.π w)) x₀‖ := by
              simpa [sub_add_cancel] using norm_add_le
                (fderiv ℝ (fun w ↦ S.A₀ (T.π w)) z - fderiv ℝ (fun w ↦ S.A₀ (T.π w)) x₀)
                (fderiv ℝ (fun w ↦ S.A₀ (T.π w)) x₀)
        _ ≤ 1 + C_A0 := add_le_add h1 h0
        _ = C_A := add_comm _ _
    have hχMd_bd : ‖fderiv ℝ (fun w ↦ χ_M (T.π w)) z‖ ≤ C_χM := by
      have h1 := (hr_χMd x₀ hx₀ z (hdx.trans (hR_ρ_lt.le.trans hr_min_χMd))).2
      have h0 := hC_χM0 x₀ hx₀
      calc ‖fderiv ℝ (fun w ↦ χ_M (T.π w)) z‖
          ≤ ‖fderiv ℝ (fun w ↦ χ_M (T.π w)) z - fderiv ℝ (fun w ↦ χ_M (T.π w)) x₀‖ +
            ‖fderiv ℝ (fun w ↦ χ_M (T.π w)) x₀‖ := by
              simpa [sub_add_cancel] using norm_add_le
                (fderiv ℝ (fun w ↦ χ_M (T.π w)) z - fderiv ℝ (fun w ↦ χ_M (T.π w)) x₀)
                (fderiv ℝ (fun w ↦ χ_M (T.π w)) x₀)
        _ ≤ 1 + C_χM0 := add_le_add h1 h0
        _ = C_χM := add_comm _ _
    have hPd_bd : ‖fderiv ℝ (fun w ↦ S.Pc (T.π w)) z‖ + ‖fderiv ℝ (fun w ↦ S.Ps (T.π w)) z‖ +
        ‖fderiv ℝ (fun w ↦ S.Pu (T.π w)) z‖ ≤ C_P := by
      have hc := (hr_Pcd x₀ hx₀ z (hdx.trans (hR_ρ_lt.le.trans hr_min_Pcd))).2
      have hs := (hr_Psd x₀ hx₀ z (hdx.trans (hR_ρ_lt.le.trans hr_min_Psd))).2
      have hu := (hr_Pud x₀ hx₀ z (hdx.trans (hR_ρ_lt.le.trans hr_min_Pud))).2
      have h1 : ‖fderiv ℝ (fun w ↦ S.Pc (T.π w)) z‖ ≤ C_Pc0 + 1 := by
        linarith [norm_sub_norm_le (fderiv ℝ (fun w ↦ S.Pc (T.π w)) z)
          (fderiv ℝ (fun w ↦ S.Pc (T.π w)) x₀), hC_Pc0 x₀ hx₀]
      have h2 : ‖fderiv ℝ (fun w ↦ S.Ps (T.π w)) z‖ ≤ C_Ps0 + 1 := by
        linarith [norm_sub_norm_le (fderiv ℝ (fun w ↦ S.Ps (T.π w)) z)
          (fderiv ℝ (fun w ↦ S.Ps (T.π w)) x₀), hC_Ps0 x₀ hx₀]
      have h3 : ‖fderiv ℝ (fun w ↦ S.Pu (T.π w)) z‖ ≤ C_Pu0 + 1 := by
        linarith [norm_sub_norm_le (fderiv ℝ (fun w ↦ S.Pu (T.π w)) z)
          (fderiv ℝ (fun w ↦ S.Pu (T.π w)) x₀), hC_Pu0 x₀ hx₀]
      linarith
    have hπ_lip : ‖T.π z - T.π x₀‖ ≤ (M + 2) * ‖z - x₀‖ := by
      have hcb : closedBall x₀ (R_exp * ρ) ⊆ T.V :=
        fun w hw ↦ hU_out_V (hr_out x₀ hx₀ (hw.trans (hR_ρ_lt.le.trans hr_min_out)))
      have hbd_cb : ∀ w ∈ closedBall x₀ (R_exp * ρ), ‖fderiv ℝ T.π w‖ ≤ M + 2 := by
        intro w hw
        have hdw : ‖fderiv ℝ T.π w - fderiv ℝ T.π x₀‖ ≤ ε_π :=
          (hr_π x₀ hx₀ w (hw.trans (hR_ρ_lt.le.trans hr_min_π))).2
        have h0 : ‖fderiv ℝ T.π x₀‖ ≤ M + 1 / 4 := by
          linarith [norm_sub_norm_le (fderiv ℝ T.π x₀) (S.Pc x₀), hπ_K₀ x₀ hx₀, (hS_bd x₀ hx₀).1]
        linarith [norm_sub_norm_le (fderiv ℝ T.π w) (fderiv ℝ T.π x₀)]
      exact (convex_closedBall x₀ (R_exp * ρ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w hw ↦ (((T.contDiff_π.of_le hr1).contDiffAt
          (T.isOpen_V.mem_nhds (hcb hw))).differentiableAt
            one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
        hbd_cb (mem_closedBall_self (by positivity)) hdx
    have hfib : ‖z - T.π z‖ ≤ (M + 3) * R_exp * ρ := by
      have hzx_n : ‖z - x₀‖ ≤ R_exp * ρ := by rwa [← dist_eq_norm]
      calc ‖z - T.π z‖ = ‖(z - x₀) - (T.π z - T.π x₀)‖ := by rw [hπx₀]; abel_nf
        _ ≤ ‖z - x₀‖ + ‖T.π z - T.π x₀‖ := norm_sub_le _ _
        _ ≤ ‖z - x₀‖ + (M + 2) * ‖z - x₀‖ := add_le_add_right hπ_lip _
        _ = (M + 3) * ‖z - x₀‖ := by ring
        _ ≤ (M + 3) * (R_exp * ρ) := mul_le_mul_of_nonneg_left hzx_n (by positivity)
        _ = (M + 3) * R_exp * ρ := by ring
    exact ⟨hA_bd, hπ_bd, hAd_bd, hχMd_bd, hPd_bd, hfib⟩
  have hF_lin_glob_eq_on : ∀ z ∈ U_loc, F_lin_glob z = linModelVF T z := fun z hz ↦ by
    simp [F_lin_glob, hχ_out_one z hz.1.1]
  have hF_lin_glob_Kloc : ∀ z ∈ U_loc, ‖fderiv ℝ F_lin_glob z‖ ≤ K_loc - 1 := fun z hz ↦ by
    have hev : F_lin_glob =ᶠ[𝓝 z] linModelVF T :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_loc, hU_loc_open.mem_nhds hz, hF_lin_glob_eq_on⟩
    rw [hev.fderiv_eq]
    obtain ⟨hA_bd, hπ_bd, hAd_bd, _, _, hfib⟩ := hU_loc_mem z hz
    have hvf := fderiv_linModelVF_norm_sub_le T hr (hU_loc_V hz)
    have hρ_small : C_A * ((M + 3) * R_exp * ρ) ≤ 1 := by
      have h1 : ρ ≤ 1 / (2 * C_A * (M + 3) * R_exp + 1) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hpos : 0 < 2 * C_A * (M + 3) * R_exp + 1 := by positivity
      have h2 := (le_div_iff₀ hpos).mp h1
      nlinarith only [h2, hρ_pos, hC_A_pos, hM, hR_exp_pos]
    have hterm1 : ‖S.A₀ (T.π z) ∘L (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z)‖ ≤
        (M + 1) * (M + 3) := by
      calc _ ≤ ‖S.A₀ (T.π z)‖ * ‖ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z‖ := opNorm_comp_le _ _
        _ ≤ (M + 1) * (1 + (M + 2)) := by
          refine mul_le_mul hA_bd ?_ (norm_nonneg _) (by positivity)
          calc ‖ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z‖
              ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖fderiv ℝ T.π z‖ := norm_sub_le _ _
            _ ≤ 1 + (M + 2) := add_le_add norm_id_le hπ_bd
        _ = (M + 1) * (M + 3) := by ring
    have hterm2 : ‖fderiv ℝ (fun w ↦ S.A₀ (T.π w)) z‖ * ‖z - T.π z‖ ≤ 1 :=
      (mul_le_mul hAd_bd hfib (norm_nonneg _) hC_A_pos.le).trans hρ_small
    have htri : ‖fderiv ℝ (linModelVF T) z‖ ≤
        ‖fderiv ℝ (linModelVF T) z -
          S.A₀ (T.π z) ∘L (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z)‖ +
        ‖S.A₀ (T.π z) ∘L (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z)‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (fderiv ℝ (linModelVF T) z - S.A₀ (T.π z) ∘L (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z))
        (S.A₀ (T.π z) ∘L (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π z))
    linarith [hvf]
  -- 9. Return `(S, T, ρ, ϑ)` and build `CutoffFlowSpec` for any `ϑ`-`C^1`-close `F'`
  refine ⟨S, T, ρ, ϑ, hSKh, hSα, hρ_pos, hρ_le_max, hϑ_pos, ?_⟩
  intro F' hF'_cd hF'_C0 hF'_C1
  let χ_ρ : E → ℝ := fun y ↦ χ_M (T.π y) * b ((4 * ρ)⁻¹ • (y - T.π y))
  let modVF : E → E := fun y ↦ χ_outer y • (linModelVF T y + χ_ρ y • (F' y - linModelVF T y))
  have hχ_ρ_cd : ContDiffOn ℝ r χ_ρ T.V :=
    ((hχ_M_cd.of_le hr_top).comp_contDiffOn T.contDiff_π).mul
      ((b.contDiff (n := (r : ℕ∞))).comp_contDiffOn
        ((contDiffOn_id.sub T.contDiff_π).const_smul (4 * ρ)⁻¹))
  have hχ_ρ_mem : ∀ y, χ_ρ y ∈ Icc (0 : ℝ) 1 := fun y ↦ by
    let v : E := (4 * ρ)⁻¹ • (y - T.π y)
    exact ⟨mul_nonneg (hχ_M_mem (T.π y)).1 (b.nonneg (x := v)),
      (mul_le_mul (hχ_M_mem (T.π y)).2 (b.le_one (x := v)) (b.nonneg (x := v)) zero_le_one).trans
        (by norm_num)⟩
  have hinner_cd : ContDiffOn ℝ r (fun y ↦ linModelVF T y + χ_ρ y • (F' y - linModelVF T y))
      (T.V ∩ interior Λ) := by
    have hV : ContDiffOn ℝ r (linModelVF T) (T.V ∩ interior Λ) :=
      (contDiffOn_linModelVF T).mono inter_subset_left
    have hF'i : ContDiffOn ℝ r F' (T.V ∩ interior Λ) :=
      hF'_cd.mono (inter_subset_right.trans interior_subset)
    exact hV.add ((hχ_ρ_cd.mono inter_subset_left).smul (hF'i.sub hV))
  have hF_mod_info := contDiff_smul_of_tsupport_subset (T.isOpen_V.inter isOpen_interior)
    hχ_out_cd (hχ_out_tsupp.trans fun _ hz ↦ ⟨T.U₀_subset_V hz.1, hz.2⟩) hinner_cd
  have hF_mod_cd : ContDiff ℝ r modVF := hF_mod_info.1
  have hF_mod_cd1 : ContDiff ℝ 1 modVF := hF_mod_cd.of_le hr1
  have hF_mod_supp : HasCompactSupport modVF :=
    hχ_out_comp.of_isClosed_subset isClosed_closure hF_mod_info.2
  obtain ⟨globLip, hLip⟩ := lipschitzWith_of_contDiff_hasCompactSupport hF_mod_cd1 hF_mod_supp
  have hF_mod_diff : ∀ z ∈ U_loc,
      ‖modVF z - linModelVF T z‖ ≤ δ₀ * ρ ∧
      ‖fderiv ℝ modVF z - fderiv ℝ F_lin_glob z‖ ≤ δ₁ :=
    cutoff_F_mod_diff_bound T hr hr1 hM hC_b_pos hC_A_pos hC_χM_pos hδ₀_pos hδ₁_pos
      hη_pos hε_F_pos hε_π_pos hρ_pos hϑ_pos rfl h3ρ_lt_rmin hr_min_F hr_min_π
      hΩ_open hF_cd hF_eq hK₀_sub hM₀_clUM hS_bd hS_A₀ hC_b_bd hU_out_open hU_out_intΛ
      (fun x hx ↦ hχ_out_one x hx.1) hχ_M_mem hχ_M_tsupp hχMπ_cd hr_F hr_π hπ_K₀
      inter_subset_left hU_loc_V
      (fun z hz ↦ ⟨(hU_loc_mem z hz).2.1, (hU_loc_mem z hz).2.2.1, (hU_loc_mem z hz).2.2.2.1⟩)
      hF_lin_glob_cd1 hF_lin_glob_eq_on (fun _ ↦ rfl) hF'_cd hF'_C0 hF'_C1
      (fun _ ↦ rfl) (fun _ ↦ rfl) hχ_ρ_cd hχ_ρ_mem hF_mod_cd1
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_left _ _).trans (min_le_right _ _))
      (min_le_left _ _)
      ((min_le_left _ _).trans (min_le_right _ _))
      (min_le_right _ _)
      ((min_le_right _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hF_mod_Kloc : ∀ z ∈ U_loc, ‖fderiv ℝ modVF z‖ ≤ K_loc := fun z hz ↦ by
    have h1 := hF_lin_glob_Kloc z hz
    have h2 := (hF_mod_diff z hz).2
    linarith [norm_sub_norm_le (fderiv ℝ modVF z) (fderiv ℝ F_lin_glob z)]
  -- Uniform bounds on `tubeClosed T U_M ρ`
  have htube_K₀ : ∀ y ∈ tubeClosed T U_M ρ, T.π y ∈ K₀ := fun y hy ↦
    hM₀_clUM ⟨(T.mapsTo_M₀ y hy.1).1, hy.2.1⟩
  have htube_Uloc : ∀ y ∈ tubeClosed T U_M ρ, y ∈ U_loc := fun y hy ↦ by
    have hx := htube_K₀ y hy
    have hdy : dist y (T.π y) ≤ 2 * ρ := by
      rw [dist_eq_norm]; exact norm_sub_pi_le_of_mem_tubeClosed T hy
    have hlt : dist y (T.π y) < R_exp * ρ := by nlinarith only [hdy, hρ_pos, hE_TM_ge]
    exact ⟨hr_out (T.π y) hx (hdy.trans (h2ρ_lt_rmin.le.trans hr_min_out)),
      mem_iUnion₂.mpr ⟨T.π y, hx, hlt⟩⟩
  have hπ_fderiv_tube : ∀ y ∈ tubeClosed T U_M ρ,
      ‖fderiv ℝ T.π y - S.Pc (T.π y)‖ ≤ δ_f / (4 * (1 + E_TM)) := fun y hy ↦ by
    have hx := htube_K₀ y hy
    have hdy : dist y (T.π y) ≤ 2 * ρ := by
      rw [dist_eq_norm]; exact norm_sub_pi_le_of_mem_tubeClosed T hy
    have h1 := (hr_π (T.π y) hx y (hdy.trans (h2ρ_lt_rmin.le.trans hr_min_π))).2
    have h0 := hπ_K₀ (T.π y) hx
    have hε_π_1 : ε_π ≤ δ_f / (8 * (1 + E_TM)) := min_le_left _ _
    calc ‖fderiv ℝ T.π y - S.Pc (T.π y)‖
        = ‖(fderiv ℝ T.π y - fderiv ℝ T.π (T.π y)) + (fderiv ℝ T.π (T.π y) - S.Pc (T.π y))‖ := by
          abel_nf
      _ ≤ ‖fderiv ℝ T.π y - fderiv ℝ T.π (T.π y)‖ + ‖fderiv ℝ T.π (T.π y) - S.Pc (T.π y)‖ :=
        norm_add_le _ _
      _ ≤ ε_π + (2 * M + 2) * η := add_le_add h1 h0
      _ ≤ δ_f / (4 * (1 + E_TM)) := by
        have hsum : δ_f / (8 * (1 + E_TM)) + δ_f / (8 * (1 + E_TM)) =
            δ_f / (4 * (1 + E_TM)) := by
          have hne : (1 + E_TM : ℝ) ≠ 0 := by positivity
          field_simp; ring
        linarith only [hε_π_1, hη_π, hsum]
  have hρ_df : (C_exp * T_step * C_A + C_P + C_A + 1) * (2 * ρ) ≤ δ_f / 4 := by
    have h1 : ρ ≤ δ_f / (8 * (C_exp * T_step * C_A + C_P + C_A + 1)) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hpos : 0 < 8 * (C_exp * T_step * C_A + C_P + C_A + 1) := by positivity
    have h2 := (le_div_iff₀ hpos).mp h1
    linarith
  -- Bounds for `linModelFlow T t y` on `tubeClosed T U_M ρ × [-T_step, T_step]`
  have hlin_traj : ∀ y ∈ tubeClosed T U_M ρ, ∀ t ∈ Icc (-T_step) T_step,
      ‖NormedSpace.exp (t • S.A₀ (T.π y)) (y - T.π y)‖ < T.δ ∧
      closedBall (linModelFlow T t y) ρ ⊆ U_loc ∧
      (∀ z ∈ closedBall (linModelFlow T t y) ρ,
        ‖fderiv ℝ F_lin_glob z - fderiv ℝ F_lin_glob (linModelFlow T t y)‖ ≤ δ₁) ∧
      ‖fderiv ℝ (linModelFlow T t) y - linModelFlowDeriv S t (T.π y)‖ ≤ δ_f / 2 ∧
      ‖fderiv ℝ (linModelFlow T t) y‖ ≤ C₀ := by
    intro y hy t ht
    have hx := htube_K₀ y hy
    have hA_le : ‖S.A₀ (T.π y)‖ ≤ M := (hS_bd (T.π y) hx).2.2.2
    have ht_abs : |t| ≤ T_step := abs_le.mpr ht
    have hexp_le : ‖NormedSpace.exp (t • S.A₀ (T.π y))‖ ≤ E_TM := by
      calc ‖NormedSpace.exp (t • S.A₀ (T.π y))‖ ≤ Real.exp ‖t • S.A₀ (T.π y)‖ :=
            norm_exp_clm_le _
        _ = Real.exp (|t| * ‖S.A₀ (T.π y)‖) := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ Real.exp (T_step * M) :=
          Real.exp_le_exp.mpr (mul_le_mul ht_abs hA_le (norm_nonneg _) hT_step.le)
    have hfib_y : ‖y - T.π y‖ ≤ 2 * ρ := norm_sub_pi_le_of_mem_tubeClosed T hy
    have hlin_fib : ‖NormedSpace.exp (t • S.A₀ (T.π y)) (y - T.π y)‖ ≤ 2 * E_TM * ρ := by
      calc _ ≤ ‖NormedSpace.exp (t • S.A₀ (T.π y))‖ * ‖y - T.π y‖ := le_opNorm _ _
        _ ≤ E_TM * (2 * ρ) := mul_le_mul hexp_le hfib_y (norm_nonneg _) (by positivity)
        _ = 2 * E_TM * ρ := by ring
    have hlt_δ : ‖NormedSpace.exp (t • S.A₀ (T.π y)) (y - T.π y)‖ < T.δ := by
      have h1 : 2 * E_TM * ρ < R_exp * ρ := by nlinarith only [hρ_pos]
      linarith only [hlin_fib, h1, hR_ρ_lt, hr_min_δ]
    have hcb_dist : ∀ z ∈ closedBall (linModelFlow T t y) ρ, dist z (T.π y) < R_exp * ρ := by
      intro z hz
      have h0 : dist (linModelFlow T t y) (T.π y) ≤ 2 * E_TM * ρ := by
        rw [linModelFlow_eq, dist_eq_norm, add_sub_cancel_left]
        exact hlin_fib
      calc dist z (T.π y) ≤ dist z (linModelFlow T t y) + dist (linModelFlow T t y) (T.π y) :=
            dist_triangle _ _ _
        _ ≤ ρ + 2 * E_TM * ρ := add_le_add hz h0
        _ < R_exp * ρ := by nlinarith only [hρ_pos]
    have hcb_Uloc : closedBall (linModelFlow T t y) ρ ⊆ U_loc := fun z hz ↦
      ⟨hr_out (T.π y) hx ((hcb_dist z hz).le.trans (hR_ρ_lt.le.trans hr_min_out)),
        mem_iUnion₂.mpr ⟨T.π y, hx, hcb_dist z hz⟩⟩
    have hmod_fl : ∀ z ∈ closedBall (linModelFlow T t y) ρ,
        ‖fderiv ℝ F_lin_glob z - fderiv ℝ F_lin_glob (linModelFlow T t y)‖ ≤ δ₁ := by
      intro z hz
      have h1 := (hr_fl (T.π y) hx z ((hcb_dist z hz).le.trans (hR_ρ_lt.le.trans hr_min_fl))).2
      have h2 := (hr_fl (T.π y) hx (linModelFlow T t y)
        ((hcb_dist _ (mem_closedBall_self hρ_pos.le)).le.trans (hR_ρ_lt.le.trans hr_min_fl))).2
      calc ‖fderiv ℝ F_lin_glob z - fderiv ℝ F_lin_glob (linModelFlow T t y)‖
          = ‖(fderiv ℝ F_lin_glob z - fderiv ℝ F_lin_glob (T.π y)) -
              (fderiv ℝ F_lin_glob (linModelFlow T t y) -
                fderiv ℝ F_lin_glob (T.π y))‖ := by abel_nf
        _ ≤ ‖fderiv ℝ F_lin_glob z - fderiv ℝ F_lin_glob (T.π y)‖ +
            ‖fderiv ℝ F_lin_glob (linModelFlow T t y) -
              fderiv ℝ F_lin_glob (T.π y)‖ := norm_sub_le _ _
        _ ≤ δ₁ / 2 + δ₁ / 2 := add_le_add h1 h2
        _ = δ₁ := add_halves _
    have hexp_d_bd : ‖fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E))
        (t • S.A₀ (T.π y))‖ ≤ C_exp := by
      have hmem : t • S.A₀ (T.π y) ∈ closedBall (0 : E →L[ℝ] E) (T_step * M) := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul ht_abs hA_le (norm_nonneg _) hT_step.le
      linarith [hC_exp0 _ hmem]
    have hderiv_close := norm_fderiv_linModelFlow_sub_deriv_le T hr hT_step.le
      hC_exp_pos.le hC_A_pos.le ht hy.1 hA_le (hπ_fderiv_tube y hy) hexp_d_bd
      (hU_loc_mem y (htube_Uloc y hy)).2.2.1 hfib_y
    have hmul_cancel : (1 + E_TM) * (δ_f / (4 * (1 + E_TM))) = δ_f / 4 := by
      have hne : (1 + E_TM : ℝ) ≠ 0 := by positivity
      field_simp
    have hderiv_half :
        ‖fderiv ℝ (linModelFlow T t) y - linModelFlowDeriv S t (T.π y)‖ ≤ δ_f / 2 := by
      have hA_term : C_exp * T_step * C_A * (2 * ρ) ≤ δ_f / 4 := by
        nlinarith only [hρ_df, hC_P_pos, hC_A_pos, hρ_pos]
      linarith only [hderiv_close, hmul_cancel, hA_term]
    have hZ0_le : ‖fderiv ℝ (linModelFlow T t) y‖ ≤ C₀ := by
      have hld_le : ‖linModelFlowDeriv S t (T.π y)‖ ≤ M + E_TM * (2 * M) := by
        rw [linModelFlowDeriv_eq]
        calc ‖S.Pc (T.π y) + NormedSpace.exp (t • S.A₀ (T.π y)) ∘L (S.Ps (T.π y) + S.Pu (T.π y))‖
            ≤ ‖S.Pc (T.π y)‖ +
              ‖NormedSpace.exp (t • S.A₀ (T.π y)) ∘L (S.Ps (T.π y) + S.Pu (T.π y))‖ :=
              norm_add_le _ _
          _ ≤ M + ‖NormedSpace.exp (t • S.A₀ (T.π y))‖ * ‖S.Ps (T.π y) + S.Pu (T.π y)‖ :=
            add_le_add (hS_bd (T.π y) hx).1 (opNorm_comp_le _ _)
          _ ≤ M + E_TM * (2 * M) := by
            refine add_le_add_right (mul_le_mul hexp_le ?_ (norm_nonneg _) (by positivity)) _
            calc ‖S.Ps (T.π y) + S.Pu (T.π y)‖ ≤ ‖S.Ps (T.π y)‖ + ‖S.Pu (T.π y)‖ := norm_add_le _ _
              _ ≤ M + M := add_le_add (hS_bd (T.π y) hx).2.1 (hS_bd (T.π y) hx).2.2.1
              _ = 2 * M := by ring
      linarith [norm_sub_norm_le (fderiv ℝ (linModelFlow T t) y) (linModelFlowDeriv S t (T.π y))]
    exact ⟨hlt_δ, hcb_Uloc, hmod_fl, hderiv_half, hZ0_le⟩
  exact cutoff_assemble_data T hr hr1 hM hT_step hδ_flow hδ_f_pos hδ_f_le hδ_f_q
    hδ₀_pos hδ₁_pos hK_loc_pos hE_TM_ge rfl rfl (min_le_right _ _)
    hC₀_pos hC_exp_pos hC_A_pos hC_P_pos hρ_pos (lt_of_lt_of_le h2ρ_lt_rmin hr_min_δ) rfl
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    hρ_df hU₁_open hUM_open hU₁_sub hU₂_sub hK₀_comp hK₀_sub hM₀_clUM hS_bd
    (fun (x : E) (hx : x ∈ U_out) ↦ hχ_out_one x hx.1) hclU₂_WM hχ_M_one hr_bdy
    hPcπ_cd hPsπ_cd hPuπ_cd
    hU_loc_open inter_subset_left hU_loc_V
    (fun z hz ↦ ⟨(hU_loc_mem z hz).2.1, (hU_loc_mem z hz).2.2.1, (hU_loc_mem z hz).2.2.2.2.1⟩)
    hLip hLip_lin hF_mod_cd hF_mod_cd1 hF_lin_glob_cd1 hF_lin_glob_eq_on hF_lin_glob_Kloc
    hF_mod_diff hF_mod_Kloc (fun _ ↦ rfl) (fun _ ↦ rfl)
    htube_K₀ htube_Uloc hπ_fderiv_tube hlin_traj
end ExistsCutoffFlowSpec

end PaperLib.Dynamics

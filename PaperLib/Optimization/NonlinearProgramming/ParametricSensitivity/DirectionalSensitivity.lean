module

public import PaperLib.Optimization.NonlinearProgramming.ParametricSensitivity.BasicExt

import PaperLib.Optimization.NonlinearProgramming.ParametricSensitivity.ValueSensitivity
import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Directional Differentiability and Minimax Sensitivity for Parametric Convex Programs

Reusable one-sided directional derivative and minimax sensitivity theory for smooth convex
parametric inequality programs
$\min_{z \in Z} \{ f(z, x) \mid g_j(z, x) \le 0 \text{ for all } j \in J \}$:

- **Directional differentiability and minimax envelope formula (Still Theorem 7.3)**:
  `hasDerivWithinAt_optValue_Ioi_minimax` and
  `hasDerivWithinAt_optValue_Ioi_minimax_of_forall_feasible` proving existence of one-sided
  directional derivatives of `optValue` in every direction `d` and their attained minimax
  characterization over nominal minimizers and KKT multipliers.

## Main declarations

Under `PaperLib.Optimization.ParametricIneqProgram`:

- `hasDerivWithinAt_optValue_Ioi_minimax`.
- `hasDerivWithinAt_optValue_Ioi_minimax_of_forall_feasible`.
-/

public section

open Filter Set
open scoped Topology BigOperators ContDiff NNReal Matrix

namespace PaperLib.Optimization

namespace ParametricIneqProgram

section PartialCalculusHelpers
variable {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma contDiffAt_of_contDiffOn_prod {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) {z : Z} {x : X} (hx : x ∈ T) :
    ContDiffAt ℝ 1 φ (z, x) :=
  hφ.contDiffAt ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ z, hx⟩)

private lemma hasFDerivAt_partial_z {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) {z : Z} {x : X} (hx : x ∈ T) :
    HasFDerivAt (fun w ↦ φ (w, x))
      ((fderiv ℝ φ (z, x)).comp (ContinuousLinearMap.inl ℝ Z X)) z := by
  have h1 := (contDiffAt_of_contDiffOn_prod hT hφ hx (z := z)).differentiableAt one_ne_zero
    |>.hasFDerivAt
  have h2 : HasFDerivAt (fun w : Z ↦ (w, x)) (ContinuousLinearMap.inl ℝ Z X) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const x z)
  exact h1.comp z h2

private lemma fderiv_partial_z_eq {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) {z : Z} {x : X} (hx : x ∈ T) :
    fderiv ℝ (fun w ↦ φ (w, x)) z = (fderiv ℝ φ (z, x)).comp (ContinuousLinearMap.inl ℝ Z X) :=
  (hasFDerivAt_partial_z hT hφ hx).fderiv

private lemma hasFDerivAt_partial_x {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) {z : Z} {x : X} (hx : x ∈ T) :
    HasFDerivAt (fun y ↦ φ (z, y))
      ((fderiv ℝ φ (z, x)).comp (ContinuousLinearMap.inr ℝ Z X)) x := by
  have h1 := (contDiffAt_of_contDiffOn_prod hT hφ hx (z := z)).differentiableAt one_ne_zero
    |>.hasFDerivAt
  have h2 : HasFDerivAt (fun y : X ↦ (z, y)) (ContinuousLinearMap.inr ℝ Z X) x :=
    (hasFDerivAt_const z x).prodMk (hasFDerivAt_id x)
  exact h1.comp x h2

private lemma fderiv_partial_x_eq {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) {z : Z} {x : X} (hx : x ∈ T) :
    fderiv ℝ (fun y ↦ φ (z, y)) x = (fderiv ℝ φ (z, x)).comp (ContinuousLinearMap.inr ℝ Z X) :=
  (hasFDerivAt_partial_x hT hφ hx).fderiv

private lemma continuousOn_fderiv_partial_x {T : Set X} (hT : IsOpen T) {φ : Z × X → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.univ ×ˢ T)) (d : X) :
    ContinuousOn (fun p : Z × X ↦ fderiv ℝ (fun y ↦ φ (p.1, y)) p.2 d) (Set.univ ×ˢ T) := by
  have hc : ContinuousOn (fderiv ℝ φ) (Set.univ ×ˢ T) :=
    hφ.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hT) le_rfl
  have hcomp : ContinuousOn (fun p : Z × X ↦ fderiv ℝ φ p (0, d)) (Set.univ ×ˢ T) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : Z), d)).continuous.comp_continuousOn hc
  refine hcomp.congr fun p hp ↦ ?_
  rw [fderiv_partial_x_eq hT hφ hp.2]
  rfl

end PartialCalculusHelpers

section DirectionalMinimax
variable {Z X J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype J]

/-- **Directional differentiability and minimax formula (Still, Theorem 7.3)**:
for a parametric convex inequality program on an open neighborhood `T` of `xBar` with `C¹` data,
nonempty compact `P.feasibleSet xBar`, and partial MFCQ on `P.minimizerSet xBar`, the one-sided
directional derivative of `P.optValue` in every direction `d` exists and equals the attained
minimax of `paramDerivLagrangian μ z xBar d` over `z ∈ minimizerSet xBar` and
`μ ∈ kktMultipliers z xBar`. -/
theorem hasDerivWithinAt_optValue_Ioi_minimax (P : ParametricIneqProgram Z X J)
    {xBar : X} {T : Set X} (hT : IsOpen T) (hxBar : xBar ∈ T)
    (hne : (P.feasibleSet xBar).Nonempty) (hcomp : IsCompact (P.feasibleSet xBar))
    (hObj : ContDiffOn ℝ 1 P.obj (Set.univ ×ˢ T))
    (hCon : ∀ j, ContDiffOn ℝ 1 (P.con j) (Set.univ ×ˢ T))
    (hObj_conv : ∀ x ∈ T, ConvexOn ℝ Set.univ fun z ↦ P.obj (z, x))
    (hCon_conv : ∀ x ∈ T, ∀ j, ConvexOn ℝ Set.univ fun z ↦ P.con j (z, x))
    (hmfcq : ∀ z ∈ P.minimizerSet xBar, P.HasPartialMFCQ z xBar)
    (d : X) :
    let D : ℝ := sInf ((fun z ↦ sSup ((fun μ ↦ P.paramDerivLagrangian μ z xBar d) ''
      P.kktMultipliers z xBar)) '' P.minimizerSet xBar)
    (P.minimizerSet xBar).Nonempty ∧
    (∀ z ∈ P.minimizerSet xBar,
      (P.kktMultipliers z xBar).Nonempty ∧ IsCompact (P.kktMultipliers z xBar)) ∧
    (∃ z ∈ P.minimizerSet xBar, ∃ μ ∈ P.kktMultipliers z xBar,
      P.paramDerivLagrangian μ z xBar d = D) ∧
    HasDerivWithinAt (fun t : ℝ ↦ P.optValue (xBar + t • d)) D (Ioi (0 : ℝ)) 0 := by
  classical
  intro D
  have hObj_cont : ContinuousOn P.obj (Set.univ ×ˢ T) := hObj.continuousOn
  have hCon_cont : ∀ j, ContinuousOn (P.con j) (Set.univ ×ˢ T) := fun j ↦ (hCon j).continuousOn
  have hObj_slice : ∀ x ∈ T, Continuous fun z ↦ P.obj (z, x) := fun x hx ↦
    hObj_cont.comp_continuous (continuous_id.prodMk continuous_const) fun z ↦ ⟨mem_univ z, hx⟩
  have hCon_slice : ∀ x ∈ T, ∀ j, Continuous fun z ↦ P.con j (z, x) := fun x hx j ↦
    (hCon_cont j).comp_continuous (continuous_id.prodMk continuous_const) fun z ↦ ⟨mem_univ z, hx⟩
  obtain ⟨⟨zBar, hzBar⟩, hMin_comp⟩ := P.nonempty_and_isCompact_minimizerSet_of_isCompact
    hne hcomp (hObj_slice xBar hxBar)
  have hzBar_diff : ∀ j, DifferentiableAt ℝ (fun w ↦ P.con j (w, xBar)) zBar := fun j ↦
    (hasFDerivAt_partial_z hT (hCon j) hxBar).differentiableAt
  obtain ⟨z₀, hz₀⟩ := P.exists_slater_of_hasPartialMFCQ hzBar.1 (hmfcq zBar hzBar) hzBar_diff
  obtain ⟨ε₀, hε₀, hballT, C₀, hC₀, hsubC₀⟩ :=
    P.exists_ball_subset_compact_of_isCompact_feasibleSet hT hxBar hcomp hz₀ hCon_cont
      hCon_conv
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, K, hδ_ne, hLip⟩ :=
    P.exists_lipschitzOnWith_optValue_of_hasPartialMFCQ hT hxBar hne hε₀ hballT hC₀
      (fun x hx ↦ (hsubC₀ x hx).2) hObj hCon hmfcq
  have hkkt_ne_comp : ∀ z ∈ P.minimizerSet xBar,
      (P.kktMultipliers z xBar).Nonempty ∧ IsCompact (P.kktMultipliers z xBar) := fun z hz ↦ by
    have hne_m := P.nonempty_kktMultipliers_of_isLocalMinOn_hasPartialMFCQ hz.1
      ((P.mem_minimizerSet_iff_isMinOn.1 hz).2.isLocalMinOn)
      (hasFDerivAt_partial_z hT hObj hxBar).differentiableAt
      (fun j ↦ (hasFDerivAt_partial_z hT (hCon j) hxBar).differentiableAt) (hmfcq z hz)
    exact ⟨hne_m, P.isCompact_kktMultipliers_of_hasPartialMFCQ hz.1 (hmfcq z hz)⟩
  let g : Z → ℝ := fun z ↦
    sSup ((fun μ ↦ P.paramDerivLagrangian μ z xBar d) '' P.kktMultipliers z xBar)
  -- Upper bound: for every `z ∈ P.minimizerSet xBar` and `ε > 0`, slope ≤ `g z + ε` near `0⁺`.
  have hupper : ∀ z ∈ P.minimizerSet xBar, ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (P.optValue (xBar + t • d) - P.optValue xBar) / t ≤ g z + ε := by
    intro z hz ε hε
    have hμ_cont : Continuous fun μ : J → ℝ ↦ P.paramDerivLagrangian μ z xBar d := by
      change Continuous fun μ : J → ℝ ↦
        fderiv ℝ (fun y ↦ P.obj (z, y)) xBar d + ∑ j, μ j * fderiv ℝ (fun y ↦ P.con j (z, y)) xBar d
      fun_prop
    obtain ⟨μ_top, hμ_top_mem, hμ_top_max⟩ :=
      (hkkt_ne_comp z hz).2.exists_isMaxOn (hkkt_ne_comp z hz).1 hμ_cont.continuousOn
    have hg_eq : g z = P.paramDerivLagrangian μ_top z xBar d :=
      IsGreatest.csSup_eq ⟨⟨μ_top, hμ_top_mem, rfl⟩,
        by rintro _ ⟨μ, hμ, rfl⟩; exact hμ_top_max hμ⟩
    -- Find `ξ` with strict active derivative and `∂_z f ξ + ∂_x f d ≤ g z + ε / 2`.
    have hex_xi : ∃ ξ : Z,
        (∀ j ∈ P.activeSet z xBar,
          fderiv ℝ (fun w ↦ P.con j (w, xBar)) z ξ + fderiv ℝ (fun y ↦ P.con j (z, y)) xBar d < 0) ∧
        fderiv ℝ (fun w ↦ P.obj (w, xBar)) z ξ + fderiv ℝ (fun y ↦ P.obj (z, y)) xBar d ≤
          g z + ε / 2 := by
      obtain ⟨ξ₀, hξ₀⟩ := hmfcq z hz
      by_cases hA_ne : Nonempty (P.activeSet z xBar)
      · let b : Module.Basis (Fin (Module.finrank ℝ Z)) ℝ Z := Module.finBasis ℝ Z
        let ι := Fin (Module.finrank ℝ Z)
        let κ := P.activeSet z xBar
        let A_lp : Matrix κ ι ℝ := Matrix.of fun j i ↦
          -(fderiv ℝ (fun w ↦ P.con j.1 (w, xBar)) z (b i))
        let b_lp : κ → ℝ := fun j ↦ fderiv ℝ (fun y ↦ P.con j.1 (z, y)) xBar d
        let c_lp : ι → ℝ := fun i ↦ fderiv ℝ (fun w ↦ P.obj (w, xBar)) z (b i)
        have hmulVec_eq : ∀ η : ι → ℝ, ∀ j : κ,
            (A_lp *ᵥ η) j = -(fderiv ℝ (fun w ↦ P.con j.1 (w, xBar)) z (∑ i, η i • b i)) :=
          fun η j ↦ by
            simp only [Matrix.mulVec, dotProduct, A_lp, Matrix.of_apply, neg_mul,
              Finset.sum_neg_distrib, map_sum, map_smul, smul_eq_mul]
            exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
        have hdot_eq : ∀ η : ι → ℝ,
            c_lp ⬝ᵥ η = fderiv ℝ (fun w ↦ P.obj (w, xBar)) z (∑ i, η i • b i) := fun η ↦ by
          simp only [dotProduct, c_lp, map_sum, map_smul, smul_eq_mul]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        have hP_feas :
            ∃ η : ι → ℝ, LinearProgramming.IsUnrestrictedIneqPrimalFeasible A_lp b_lp η := by
          let M_sc_fn : κ → ℝ := fun j ↦
            |b_lp j| / (-(fderiv ℝ (fun w ↦ P.con j.1 (w, xBar)) z ξ₀)) + 1
          let M_sc : ℝ := Finset.univ.sup' Finset.univ_nonempty M_sc_fn
          have hM_sc_pos : 0 < M_sc := by
            obtain ⟨j₀⟩ := hA_ne
            have hj₀_pos : 0 < -(fderiv ℝ (fun w ↦ P.con j₀.1 (w, xBar)) z ξ₀) :=
              neg_pos.2 (hξ₀ j₀.1 j₀.2)
            have hterm : 0 < M_sc_fn j₀ := by dsimp [M_sc_fn]; positivity
            exact hterm.trans_le (Finset.le_sup' M_sc_fn (Finset.mem_univ j₀))
          refine ⟨fun i ↦ M_sc * b.repr ξ₀ i, fun j ↦ ?_⟩
          rw [hmulVec_eq, show (∑ i, (M_sc * b.repr ξ₀ i) • b i) = M_sc • ξ₀ from by
            simp_rw [← smul_smul, ← Finset.smul_sum, b.sum_repr], map_smul, smul_eq_mul]
          have hneg_pos : 0 < -(fderiv ℝ (fun w ↦ P.con j.1 (w, xBar)) z ξ₀) :=
            neg_pos.2 (hξ₀ j.1 j.2)
          have hle_M : M_sc_fn j ≤ M_sc := Finset.le_sup' M_sc_fn (Finset.mem_univ j)
          have hdiv_le : |b_lp j| / (-(fderiv ℝ (fun w ↦ P.con j.1 (w, xBar)) z ξ₀)) ≤ M_sc :=
            (le_add_of_nonneg_right zero_le_one).trans hle_M
          have h1 : |b_lp j| ≤ M_sc * (-(fderiv ℝ (fun w ↦ P.con j.1 (w, xBar)) z ξ₀)) :=
            (div_le_iff₀ hneg_pos).1 hdiv_le
          linarith [le_abs_self (b_lp j)]
        obtain ⟨μ₀, hμ₀⟩ := (hkkt_ne_comp z hz).1
        have hD_feas :
            ∃ ν : κ → ℝ, LinearProgramming.IsUnrestrictedIneqDualFeasible A_lp c_lp ν := by
          refine ⟨fun j ↦ μ₀ j.1, ?_, fun j ↦ hμ₀.1 j.1⟩
          ext i
          simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, A_lp, Matrix.of_apply,
            c_lp]
          have hst := congr_arg (fun L : StrongDual ℝ Z ↦ L (b i)) hμ₀.2.2
          simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
            zero_apply] at hst
          have hsum_act : (∑ j : J, μ₀ j * fderiv ℝ (fun w ↦ P.con j (w, xBar)) z (b i)) =
              ∑ j : κ, μ₀ j.1 * fderiv ℝ (fun w ↦ P.con j.1 (w, xBar)) z (b i) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j : J ↦ j ∈ P.activeSet z xBar)]
            have hinact : ∑ j ∈ Finset.univ.filter (fun j : J ↦ j ∉ P.activeSet z xBar),
                μ₀ j * fderiv ℝ (fun w ↦ P.con j (w, xBar)) z (b i) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                rw [P.eq_zero_of_mem_kktMultipliers_of_not_mem_activeSet hμ₀
                  (Finset.mem_filter.1 hj).2, zero_mul]
            rw [hinact, add_zero]
            refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.1 hj).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
              (fun j _ ↦ ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hsum_act] at hst
          have hneg_sum : (∑ j : κ, μ₀ j.1 * -(fderiv ℝ (fun w ↦ P.con j.1 (w, xBar)) z (b i))) =
              -(∑ j : κ, μ₀ j.1 * fderiv ℝ (fun w ↦ P.con j.1 (w, xBar)) z (b i)) := by
            simp only [mul_neg, Finset.sum_neg_distrib]
          rw [hneg_sum]
          linarith
        obtain ⟨η_opt, ν_opt, hη_opt, hν_opt, hgap⟩ :=
          LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
            hP_feas hD_feas
        let μ_opt : J → ℝ := fun j ↦ if h : j ∈ P.activeSet z xBar then ν_opt ⟨j, h⟩ else 0
        have hμ_opt_mem : μ_opt ∈ P.kktMultipliers z xBar := by
          refine ⟨fun j ↦ by
              dsimp [μ_opt]
              split_ifs with hj
              · exact hν_opt.1.2 ⟨j, hj⟩
              · exact le_rfl,
            fun j ↦ by
              dsimp [μ_opt]; split_ifs with hj
              · rw [show P.con j (z, xBar) = 0 from hj, mul_zero]
              · exact zero_mul _,
            ?_⟩
          ext v
          rw [← b.sum_repr v]
          simp only [map_sum, map_smul, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
            smul_eq_mul, zero_apply]
          refine Finset.sum_congr rfl fun i _ ↦ congr_arg (b.repr v i * ·) ?_
          have hst_i := congr_fun hν_opt.1.1 i
          simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, A_lp, Matrix.of_apply,
            c_lp] at hst_i
          have hsum_j : (∑ j : J, μ_opt j * fderiv ℝ (fun w ↦ P.con j (w, xBar)) z (b i)) =
              ∑ j : κ, ν_opt j * fderiv ℝ (fun w ↦ P.con j.1 (w, xBar)) z (b i) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j : J ↦ j ∈ P.activeSet z xBar)]
            have hinact : ∑ j ∈ Finset.univ.filter (fun j : J ↦ j ∉ P.activeSet z xBar),
                μ_opt j * fderiv ℝ (fun w ↦ P.con j (w, xBar)) z (b i) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                dsimp [μ_opt]
                rw [dite_eq_right (Finset.mem_filter.1 hj).2, zero_mul]
            rw [hinact, add_zero]
            refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.1 hj).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
              (fun j _ ↦ ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              (fun j hj ↦ ?_)
            dsimp [μ_opt]
            rw [dite_eq_left (Finset.mem_filter.1 hj).2]
          have hneg_sum : (∑ j : κ, ν_opt j * -(fderiv ℝ (fun w ↦ P.con j.1 (w, xBar)) z (b i))) =
              -(∑ j : κ, ν_opt j * fderiv ℝ (fun w ↦ P.con j.1 (w, xBar)) z (b i)) := by
            simp only [mul_neg, Finset.sum_neg_distrib]
          rw [hneg_sum] at hst_i
          rw [hsum_j]
          linarith
        have hμ_opt_le : P.paramDerivLagrangian μ_opt z xBar d ≤ g z := by
          rw [hg_eq]; exact hμ_top_max hμ_opt_mem
        have hdot_ν :
            b_lp ⬝ᵥ ν_opt = ∑ j : J, μ_opt j * fderiv ℝ (fun y ↦ P.con j (z, y)) xBar d := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : J ↦ j ∈ P.activeSet z xBar)]
          have hinact : ∑ j ∈ Finset.univ.filter (fun j : J ↦ j ∉ P.activeSet z xBar),
              μ_opt j * fderiv ℝ (fun y ↦ P.con j (z, y)) xBar d = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              dsimp [μ_opt]
              rw [dite_eq_right (Finset.mem_filter.1 hj).2, zero_mul]
          rw [hinact, add_zero, dotProduct]
          symm
          refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.1 hj).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
            (fun j _ ↦ ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            (fun j hj ↦ ?_)
          dsimp [μ_opt, b_lp]
          rw [dite_eq_left (Finset.mem_filter.1 hj).2, mul_comm]
        let ξ_opt : Z := ∑ i, η_opt i • b i
        have hc_eq : fderiv ℝ (fun w ↦ P.obj (w, xBar)) z ξ_opt +
            fderiv ℝ (fun y ↦ P.obj (z, y)) xBar d = P.paramDerivLagrangian μ_opt z xBar d := by
          rw [← hdot_eq, hgap, hdot_ν, paramDerivLagrangian_apply]; ring
        let obj_ξ₀ : ℝ := |fderiv ℝ (fun w ↦ P.obj (w, xBar)) z ξ₀| + 1
        let t_p : ℝ := (ε / 2) / obj_ξ₀
        have ht_p_pos : 0 < t_p := by positivity
        refine ⟨ξ_opt + t_p • ξ₀, fun j hj ↦ ?_, ?_⟩
        · have h1 : b_lp ⟨j, hj⟩ ≤ -(fderiv ℝ (fun w ↦ P.con j (w, xBar)) z ξ_opt) := by
            have hfeas_j := hη_opt.1 ⟨j, hj⟩
            rwa [hmulVec_eq η_opt ⟨j, hj⟩] at hfeas_j
          have h2 : fderiv ℝ (fun w ↦ P.con j (w, xBar)) z (ξ_opt + t_p • ξ₀) +
              fderiv ℝ (fun y ↦ P.con j (z, y)) xBar d =
              (fderiv ℝ (fun w ↦ P.con j (w, xBar)) z ξ_opt +
                fderiv ℝ (fun y ↦ P.con j (z, y)) xBar d) +
              t_p * fderiv ℝ (fun w ↦ P.con j (w, xBar)) z ξ₀ := by
            simp [map_add, map_smul, smul_eq_mul]; ring
          rw [h2]
          have h_nonpos : fderiv ℝ (fun w ↦ P.con j (w, xBar)) z ξ_opt +
              fderiv ℝ (fun y ↦ P.con j (z, y)) xBar d ≤ 0 := by
            dsimp [b_lp] at h1; linarith
          have h_neg : t_p * fderiv ℝ (fun w ↦ P.con j (w, xBar)) z ξ₀ < 0 :=
            mul_neg_of_pos_of_neg ht_p_pos (hξ₀ j hj)
          linarith
        · have h_add : fderiv ℝ (fun w ↦ P.obj (w, xBar)) z (ξ_opt + t_p • ξ₀) +
              fderiv ℝ (fun y ↦ P.obj (z, y)) xBar d =
              P.paramDerivLagrangian μ_opt z xBar d +
                t_p * fderiv ℝ (fun w ↦ P.obj (w, xBar)) z ξ₀ := by
            rw [map_add, map_smul, smul_eq_mul, ← hc_eq]; ring
          rw [h_add]
          have h_bd : t_p * fderiv ℝ (fun w ↦ P.obj (w, xBar)) z ξ₀ ≤ ε / 2 := by
            calc t_p * fderiv ℝ (fun w ↦ P.obj (w, xBar)) z ξ₀
                ≤ t_p * |fderiv ℝ (fun w ↦ P.obj (w, xBar)) z ξ₀| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) ht_p_pos.le
              _ ≤ t_p * obj_ξ₀ := by dsimp [obj_ξ₀]; gcongr; linarith
              _ = ε / 2 := by dsimp [t_p]; field_simp [show obj_ξ₀ ≠ 0 by positivity]
          linarith
      · rw [not_nonempty_iff] at hA_ne
        have hno_act : ∀ j : J, j ∉ P.activeSet z xBar := fun j hj ↦ hA_ne.false ⟨j, hj⟩
        have hμ₀ : (0 : J → ℝ) ∈ P.kktMultipliers z xBar := by
          refine ⟨fun _ ↦ le_rfl, fun _ ↦ zero_mul _, ?_⟩
          obtain ⟨μ₁, hμ₁⟩ := (hkkt_ne_comp z hz).1
          have hμ₁_zero : μ₁ = 0 := funext fun j ↦
            P.eq_zero_of_mem_kktMultipliers_of_not_mem_activeSet hμ₁ (hno_act j)
          simpa [hμ₁_zero] using hμ₁.2.2
        have hderiv0 : fderiv ℝ (fun w ↦ P.obj (w, xBar)) z = 0 := by
          simpa using hμ₀.2.2
        refine ⟨0, fun j hj ↦ False.elim (hno_act j hj), ?_⟩
        rw [hderiv0, zero_apply, zero_add]
        have h0_le : fderiv ℝ (fun y ↦ P.obj (z, y)) xBar d ≤ g z := by
          have heq : P.paramDerivLagrangian 0 z xBar d =
              fderiv ℝ (fun y ↦ P.obj (z, y)) xBar d := by
            simp [paramDerivLagrangian_apply]
          rw [← heq, hg_eq]
          exact hμ_top_max hμ₀
        linarith
    obtain ⟨ξ, hξ_act, hξ_obj⟩ := hex_xi
    have hev_feas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), z + t • ξ ∈ P.feasibleSet (xBar + t • d) := by
      simp_rw [ParametricIneqProgram.mem_feasibleSet_iff]
      rw [Filter.eventually_all]
      intro j
      by_cases hj : j ∈ P.activeSet z xBar
      · have hline : HasDerivAt (fun t : ℝ ↦ (z + t • ξ, xBar + t • d)) (ξ, d) 0 := by
          have hz_l : HasDerivAt (fun t : ℝ ↦ z + t • ξ) ξ 0 := by
            simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ξ).const_add z
          have hx_l : HasDerivAt (fun t : ℝ ↦ xBar + t • d) d 0 := by
            simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add xBar
          exact hz_l.prodMk hx_l
        have hfc : HasFDerivAt (P.con j) (fderiv ℝ (P.con j) (z, xBar))
            (z + (0 : ℝ) • ξ, xBar + (0 : ℝ) • d) := by
          rw [zero_smul, add_zero, zero_smul, add_zero]
          exact (contDiffAt_of_contDiffOn_prod hT (hCon j) hxBar (z := z)).differentiableAt
            one_ne_zero |>.hasFDerivAt
        have hd_j : HasDerivAt (fun t : ℝ ↦ P.con j (z + t • ξ, xBar + t • d))
            (fderiv ℝ (fun w ↦ P.con j (w, xBar)) z ξ +
              fderiv ℝ (fun y ↦ P.con j (z, y)) xBar d) 0 := by
          have hd0 := hfc.comp_hasDerivAt 0 hline
          refine hd0.congr_deriv ?_
          rw [fderiv_partial_z_eq hT (hCon j) hxBar, fderiv_partial_x_eq hT (hCon j) hxBar]
          change (fderiv ℝ (P.con j) (z, xBar)) (ξ, d) =
            (fderiv ℝ (P.con j) (z, xBar)) (ξ, 0) + (fderiv ℝ (P.con j) (z, xBar)) (0, d)
          rw [← map_add]; simp
        have hslope := (hasDerivAt_iff_tendsto_slope.1 hd_j).mono_left
          (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi 0) ↦ ne_of_gt ht)
        have htend : Tendsto
            (fun t : ℝ ↦ (P.con j (z + t • ξ, xBar + t • d) - P.con j (z, xBar)) / t)
            (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (fun w ↦ P.con j (w, xBar)) z ξ +
              fderiv ℝ (fun y ↦ P.con j (z, y)) xBar d)) :=
          hslope.congr fun t ↦ by simp [slope_def_field]
        filter_upwards [htend.eventually (gt_mem_nhds (hξ_act j hj)),
          self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht htp
        have hmul := mul_lt_mul_of_pos_right ht htp
        rw [div_mul_cancel₀ _ htp.ne', zero_mul, show P.con j (z, xBar) = 0 from hj, sub_zero]
          at hmul
        exact hmul.le
      · have hlt : P.con j (z, xBar) < 0 := lt_of_le_of_ne (hz.1 j) hj
        have hpair : ContinuousAt (fun t : ℝ ↦ (z + t • ξ, xBar + t • d)) 0 :=
          (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk
            (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
        have hc0 : ContinuousAt (P.con j) (z + (0 : ℝ) • ξ, xBar + (0 : ℝ) • d) := by
          rw [zero_smul, add_zero, zero_smul, add_zero]
          exact (hCon_cont j).continuousAt ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ _, hxBar⟩)
        have hcont : ContinuousAt (fun t : ℝ ↦ P.con j (z + t • ξ, xBar + t • d)) 0 :=
          ContinuousAt.comp (g := P.con j) (f := fun t : ℝ ↦ (z + t • ξ, xBar + t • d)) hc0 hpair
        have htend_j : Tendsto (fun t : ℝ ↦ P.con j (z + t • ξ, xBar + t • d)) (𝓝 0)
            (𝓝 (P.con j (z, xBar))) := by
          have h0 := hcont.tendsto
          rw [zero_smul, add_zero, zero_smul, add_zero] at h0
          exact h0
        filter_upwards [nhdsWithin_le_nhds (htend_j.eventually (gt_mem_nhds hlt))] with _ h using
          h.le
    have hev_obj : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (P.obj (z + t • ξ, xBar + t • d) - P.obj (z, xBar)) / t ≤ g z + ε := by
      have hline : HasDerivAt (fun t : ℝ ↦ (z + t • ξ, xBar + t • d)) (ξ, d) 0 := by
        have hz_l : HasDerivAt (fun t : ℝ ↦ z + t • ξ) ξ 0 := by
          simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ξ).const_add z
        have hx_l : HasDerivAt (fun t : ℝ ↦ xBar + t • d) d 0 := by
          simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add xBar
        exact hz_l.prodMk hx_l
      have hfc : HasFDerivAt P.obj (fderiv ℝ P.obj (z, xBar))
          (z + (0 : ℝ) • ξ, xBar + (0 : ℝ) • d) := by
        rw [zero_smul, add_zero, zero_smul, add_zero]
        exact (contDiffAt_of_contDiffOn_prod hT hObj hxBar (z := z)).differentiableAt
          one_ne_zero |>.hasFDerivAt
      have hd_f : HasDerivAt (fun t : ℝ ↦ P.obj (z + t • ξ, xBar + t • d))
          (fderiv ℝ (fun w ↦ P.obj (w, xBar)) z ξ + fderiv ℝ (fun y ↦ P.obj (z, y)) xBar d) 0 := by
        have hd0 := hfc.comp_hasDerivAt 0 hline
        refine hd0.congr_deriv ?_
        rw [fderiv_partial_z_eq hT hObj hxBar, fderiv_partial_x_eq hT hObj hxBar]
        change (fderiv ℝ P.obj (z, xBar)) (ξ, d) =
          (fderiv ℝ P.obj (z, xBar)) (ξ, 0) + (fderiv ℝ P.obj (z, xBar)) (0, d)
        rw [← map_add]; simp
      have hslope := (hasDerivAt_iff_tendsto_slope.1 hd_f).mono_left
        (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi 0) ↦ ne_of_gt ht)
      have htend : Tendsto (fun t : ℝ ↦ (P.obj (z + t • ξ, xBar + t • d) - P.obj (z, xBar)) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (fun w ↦ P.obj (w, xBar)) z ξ +
            fderiv ℝ (fun y ↦ P.obj (z, y)) xBar d)) :=
        hslope.congr fun t ↦ by simp [slope_def_field]
      exact (htend.eventually (gt_mem_nhds (by linarith : _ < g z + ε))).mono fun _ h ↦ h.le
    have hev_ball : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), xBar + t • d ∈ Metric.ball xBar δ := by
      have hcont : ContinuousAt (fun t : ℝ ↦ xBar + t • d) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hlim0 : Tendsto (fun t : ℝ ↦ xBar + t • d) (𝓝 0) (𝓝 xBar) := by
        simpa only [zero_smul, add_zero] using hcont.tendsto
      exact nhdsWithin_le_nhds (hlim0.eventually (Metric.ball_mem_nhds xBar hδ_pos))
    filter_upwards [hev_feas, hev_obj, hev_ball, self_mem_nhdsWithin] with t ht_f ht_o ht_b ht_p
    have hx_t : xBar + t • d ∈ Metric.ball xBar ε₀ := Metric.ball_subset_ball hδ_lt.le ht_b
    have hcomp_t : IsCompact (P.feasibleSet (xBar + t • d)) :=
      hC₀.of_isClosed_subset (P.isClosed_feasibleSet (hCon_slice _ (hballT hx_t)))
        ((hsubC₀ _ hx_t).2)
    have hle_opt : P.optValue (xBar + t • d) ≤ P.obj (z + t • ξ, xBar + t • d) :=
      csInf_le (hcomp_t.image (hObj_slice _ (hballT hx_t))).bddBelow ⟨z + t • ξ, ht_f, rfl⟩
    rw [← P.obj_eq_optValue_of_mem_minimizerSet hz]
    exact (div_le_div_of_nonneg_right (sub_le_sub_right hle_opt _) (le_of_lt ht_p)).trans ht_o
  -- Sequential lower bound: any `t_k → 0⁺` has a subsequence whose slope limit ≥ `g z* ≥ D`.
  have hslope_bdd : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      |(P.optValue (xBar + t • d) - P.optValue xBar) / t| ≤ (K : ℝ) * ‖d‖ := by
    have hcont : ContinuousAt (fun t : ℝ ↦ xBar + t • d) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hlim0 : Tendsto (fun t : ℝ ↦ xBar + t • d) (𝓝 0) (𝓝 xBar) := by
      simpa only [zero_smul, add_zero] using hcont.tendsto
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), xBar + t • d ∈ Metric.ball xBar δ :=
      nhdsWithin_le_nhds (hlim0.eventually (Metric.ball_mem_nhds xBar hδ_pos))
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht_pos
    rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos]
    have hdist := hLip.dist_le_mul (x := xBar + t • d) (y := xBar) ht (Metric.mem_ball_self hδ_pos)
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      at hdist
    linarith
  have hg_bdd : BddBelow (g '' P.minimizerSet xBar) := by
    refine ⟨-((K : ℝ) * ‖d‖), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (-((K : ℝ) * ‖d‖) - g z) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨t, ht1, ht2⟩ := ((hupper z hz ε hε).and hslope_bdd).exists
    have hlow : -((K : ℝ) * ‖d‖) ≤ (P.optValue (xBar + t • d) - P.optValue xBar) / t :=
      (abs_le.1 ht2).1
    dsimp only [ε] at ht1 hε
    linarith
  have hlower_seq : ∀ (t : ℕ → ℝ), (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ) (zStar : Z), StrictMono φ ∧ zStar ∈ P.minimizerSet xBar ∧
        ∀ ε > 0, ∀ᶠ k in atTop, g zStar - ε ≤
          (P.optValue (xBar + t (φ k) • d) - P.optValue xBar) / t (φ k) := by
    intro t ht_pos ht_lim
    have hlim_x : Tendsto (fun k ↦ xBar + t k • d) atTop (𝓝 xBar) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (ht_lim.smul_const d)
    have hxt_ev : ∀ᶠ k in atTop, xBar + t k • d ∈ Metric.ball xBar δ :=
      hlim_x.eventually (Metric.ball_mem_nhds xBar hδ_pos)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 hxt_ev
    let t' (k : ℕ) : ℝ := t (k + K₀)
    have hz_ex : ∀ k : ℕ, ∃ z ∈ P.minimizerSet (xBar + t' k • d), True := fun k ↦
      let ⟨z, hz⟩ := (hδ_ne (xBar + t' k • d) (hK₀ (k + K₀) (Nat.le_add_left K₀ k))).2
      ⟨z, hz, trivial⟩
    choose z_seq hz_seq _ using hz_ex
    have hz_C₀ : ∀ k : ℕ, z_seq k ∈ C₀ := fun k ↦
      (hsubC₀ _ (Metric.ball_subset_ball hδ_lt.le (hK₀ (k + K₀) (Nat.le_add_left K₀ k)))).2
        (hz_seq k).1
    obtain ⟨zStar, _, ψ, hψ_mono, hz_lim⟩ := hC₀.tendsto_subseq hz_C₀
    let φ : ℕ → ℕ := fun k ↦ ψ k + K₀
    have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) K₀
    have ht_φ_lim : Tendsto (fun k ↦ t (φ k)) atTop (𝓝 0) :=
      ht_lim.comp hφ_mono.tendsto_atTop
    have hx_φ_lim : Tendsto (fun k ↦ xBar + t (φ k) • d) atTop (𝓝 xBar) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (ht_φ_lim.smul_const d)
    have hzStar_feas : zStar ∈ P.feasibleSet xBar := fun j ↦ by
      have htend_j : Tendsto (fun k ↦ P.con j (z_seq (ψ k), xBar + t (φ k) • d)) atTop
          (𝓝 (P.con j (zStar, xBar))) :=
        ((hCon_cont j).continuousAt
          ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ _, hxBar⟩)).tendsto.comp
          (hz_lim.prodMk_nhds hx_φ_lim)
      exact le_of_tendsto htend_j (Eventually.of_forall fun k ↦ (hz_seq (ψ k)).1 j)
    have hzStar_min : zStar ∈ P.minimizerSet xBar := by
      rw [P.minimizerSet_eq_of_isCompact hcomp (hObj_slice xBar hxBar)]
      refine ⟨hzStar_feas, le_antisymm ?_
        (csInf_le (hcomp.image (hObj_slice xBar hxBar)).bddBelow ⟨zStar, hzStar_feas, rfl⟩)⟩
      have h_obj_lim : Tendsto (fun k ↦ P.obj (z_seq (ψ k), xBar + t (φ k) • d)) atTop
          (𝓝 (P.obj (zStar, xBar))) :=
        ((hObj_cont).continuousAt ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ _, hxBar⟩)).tendsto.comp
          (hz_lim.prodMk_nhds hx_φ_lim)
      have h_opt_lim : Tendsto (fun k ↦ P.optValue (xBar + t (φ k) • d)) atTop
          (𝓝 (P.optValue xBar)) :=
        (hLip.continuousOn.continuousAt (Metric.ball_mem_nhds xBar hδ_pos)).tendsto.comp hx_φ_lim
      have heq_seq : ∀ k, P.obj (z_seq (ψ k), xBar + t (φ k) • d) =
          P.optValue (xBar + t (φ k) • d) := fun k ↦
        P.obj_eq_optValue_of_mem_minimizerSet (hz_seq (ψ k))
      exact le_of_eq (tendsto_nhds_unique h_obj_lim (h_opt_lim.congr fun k ↦ (heq_seq k).symm))
    refine ⟨φ, zStar, hφ_mono, hzStar_min, fun ε hε ↦ ?_⟩
    have hμ_cont : Continuous fun μ : J → ℝ ↦ P.paramDerivLagrangian μ zStar xBar d := by
      change Continuous fun μ : J → ℝ ↦
        fderiv ℝ (fun y ↦ P.obj (zStar, y)) xBar d +
          ∑ j, μ j * fderiv ℝ (fun y ↦ P.con j (zStar, y)) xBar d
      fun_prop
    obtain ⟨μStar, hμStar_mem, hμStar_max⟩ :=
      (hkkt_ne_comp zStar hzStar_min).2.exists_isMaxOn (hkkt_ne_comp zStar hzStar_min).1
        hμ_cont.continuousOn
    have hg_eq : g zStar = P.paramDerivLagrangian μStar zStar xBar d :=
      IsGreatest.csSup_eq ⟨⟨μStar, hμStar_mem, rfl⟩,
        by rintro _ ⟨μ, hμ, rfl⟩; exact hμStar_max hμ⟩
    -- Convex Lagrangian slice `L(z) = P.obj (z, xBar) + ∑ j, μStar j * P.con j (z, xBar)`.
    let L_bar : Z → ℝ := fun z ↦ P.obj (z, xBar) + ∑ j, μStar j * P.con j (z, xBar)
    have hsum_conv : ConvexOn ℝ Set.univ (fun z ↦ ∑ j : J, μStar j * P.con j (z, xBar)) := by
      refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
      dsimp only
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj := ((hCon_conv xBar hxBar j).smul (hμStar_mem.1 j)).2 (mem_univ z₁) (mem_univ z₂)
        ha hb hab
      dsimp only at hj
      simp only [smul_eq_mul] at hj
      linarith
    have hL_conv : ConvexOn ℝ Set.univ L_bar :=
      (hObj_conv xBar hxBar).add hsum_conv
    have hL_deriv : HasFDerivAt L_bar (0 : StrongDual ℝ Z) zStar := by
      have hd_obj := (hasFDerivAt_partial_z hT hObj hxBar (z := zStar)).differentiableAt.hasFDerivAt
      have hd_sum : HasFDerivAt (fun w ↦ ∑ j, μStar j * P.con j (w, xBar))
          (∑ j, μStar j • fderiv ℝ (fun w ↦ P.con j (w, xBar)) zStar) zStar :=
        HasFDerivAt.fun_sum fun j _ ↦
          ((hasFDerivAt_partial_z hT (hCon j) hxBar (z := zStar)).differentiableAt.hasFDerivAt)
            |>.const_mul (μStar j)
      have hd_tot := hd_obj.add hd_sum
      rw [← hμStar_mem.2.2]
      exact hd_tot
    have hL_min : ∀ z : Z, L_bar zStar ≤ L_bar z := fun z ↦ by
      have hsub := hL_conv.2 (mem_univ zStar) (mem_univ z)
      by_contra hlt
      push Not at hlt
      have hl : HasDerivAt (fun s : ℝ ↦ zStar + s • (z - zStar)) (z - zStar) 0 := by
        simpa only [one_smul] using
          ((hasDerivAt_id' (0 : ℝ)).smul_const (z - zStar)).const_add zStar
      have hL0 : HasFDerivAt L_bar (0 : StrongDual ℝ Z) (zStar + (0 : ℝ) • (z - zStar)) := by
        rw [zero_smul, add_zero]
        exact hL_deriv
      have hd_line : HasDerivAt (fun s : ℝ ↦ L_bar (zStar + s • (z - zStar))) 0 0 := by
        simpa only [Function.comp_def, zero_apply] using hL0.comp_hasDerivAt 0 hl
      have hslope := (hasDerivAt_iff_tendsto_slope.1 hd_line).mono_left
        (nhdsWithin_mono 0 fun _ (hs : _ ∈ Ioi 0) ↦ ne_of_gt hs)
      have htend : Tendsto (fun s : ℝ ↦ (L_bar (zStar + s • (z - zStar)) - L_bar zStar) / s)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := hslope.congr fun s ↦ by simp [slope_def_field]
      have hle_s : ∀ s ∈ Ioo (0 : ℝ) 1,
          (L_bar (zStar + s • (z - zStar)) - L_bar zStar) / s ≤ L_bar z - L_bar zStar :=
        fun s hs ↦ by
        have hcomb : zStar + s • (z - zStar) = (1 - s) • zStar + s • z := by module
        have hc := hsub (sub_nonneg.2 hs.2.le) hs.1.le (by ring)
        rw [hcomb]; simp only [smul_eq_mul] at hc
        rw [div_le_iff₀ hs.1]; linarith
      have hlim_le : (0 : ℝ) ≤ L_bar z - L_bar zStar := le_of_tendsto htend
        (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs; exact hle_s s hs)
      linarith
    have hL_zStar : L_bar zStar = P.optValue xBar := by
      have hsum0 : ∑ j, μStar j * P.con j (zStar, xBar) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hμStar_mem.2.1 j
      change P.obj (zStar, xBar) + ∑ j, μStar j * P.con j (zStar, xBar) = P.optValue xBar
      rw [hsum0, add_zero, P.obj_eq_optValue_of_mem_minimizerSet hzStar_min]
    -- Apply MVT to `s ↦ L(z_k, xBar + s • d)` on `[0, t_k]`.
    let dL_x : Z × X → ℝ := fun p ↦
      fderiv ℝ (fun y ↦ P.obj (p.1, y)) p.2 d +
        ∑ j, μStar j * fderiv ℝ (fun y ↦ P.con j (p.1, y)) p.2 d
    have hmem_bar : (zStar, xBar) ∈ Set.univ ×ˢ T := ⟨mem_univ zStar, hxBar⟩
    have hdL_cont : ContinuousAt dL_x (zStar, xBar) := by
      have hc0 := (continuousOn_fderiv_partial_x hT hObj d).continuousAt
        ((isOpen_univ.prod hT).mem_nhds hmem_bar)
      have hcj : ∀ j, ContinuousAt (fun p : Z × X ↦ fderiv ℝ (fun y ↦ P.con j (p.1, y)) p.2 d)
          (zStar, xBar) := fun j ↦
        (continuousOn_fderiv_partial_x hT (hCon j) d).continuousAt
          ((isOpen_univ.prod hT).mem_nhds hmem_bar)
      have hsum_cont : ContinuousAt (fun p : Z × X ↦
          ∑ j : J, μStar j * fderiv ℝ (fun y ↦ P.con j (p.1, y)) p.2 d) (zStar, xBar) := by
        suffices ∀ s : Finset J, ContinuousAt (fun p : Z × X ↦
            ∑ j ∈ s, μStar j * fderiv ℝ (fun y ↦ P.con j (p.1, y)) p.2 d) (zStar, xBar)
          from this Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (continuousAt_const.fun_mul (hcj a)).fun_add ih
      exact hc0.add hsum_cont
    have hdL_val : dL_x (zStar, xBar) = g zStar := by rw [hg_eq]; rfl
    obtain ⟨η_z, hη_z_pos, η_t, hη_t_pos, hη_prod⟩ :
        ∃ ρ > 0, ∃ η > 0, ∀ z ∈ Metric.ball zStar ρ, ∀ x ∈ Metric.ball xBar η,
          g zStar - ε < dL_x (z, x) := by
      have hlt_eps : g zStar - ε < dL_x (zStar, xBar) := by linarith [hdL_val]
      have hev := hdL_cont.eventually (lt_mem_nhds hlt_eps)
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
      obtain ⟨p, hp, q, hq, hpq⟩ := hev
      obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.mp hp
      obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.mp hq
      exact ⟨ρ, hρ, η, hη, fun z hz x hx ↦ hpq (hρs hz) (hηs hx)⟩
    have hev_k_z : ∀ᶠ k in atTop, z_seq (ψ k) ∈ Metric.ball zStar η_z :=
      hz_lim.eventually (Metric.ball_mem_nhds zStar hη_z_pos)
    have hev_k_x : ∀ᶠ k in atTop, ∀ s ∈ Icc (0 : ℝ) (t (φ k)),
        xBar + s • d ∈ Metric.ball xBar (min η_t δ) := by
      have hdt : ∀ᶠ k in atTop, t (φ k) * (‖d‖ + 1) < min η_t δ := by
        have ht0 : Tendsto (fun k ↦ t (φ k) * (‖d‖ + 1)) atTop (𝓝 0) := by
          simpa only [zero_mul] using ht_φ_lim.mul_const (‖d‖ + 1)
        exact ht0.eventually (gt_mem_nhds (lt_min hη_t_pos hδ_pos))
      filter_upwards [hdt] with k hk s hs
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs.1]
      have h1 : s * ‖d‖ ≤ t (φ k) * (‖d‖ + 1) := by
        calc s * ‖d‖ ≤ t (φ k) * ‖d‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg d)
          _ ≤ t (φ k) * ‖d‖ + t (φ k) := le_add_of_nonneg_right (hs.1.trans hs.2)
          _ = t (φ k) * (‖d‖ + 1) := by ring
      exact h1.trans_lt hk
    have hev_k_e : ∀ᶠ k in atTop, ∀ s ∈ Icc (0 : ℝ) (t (φ k)), xBar + s • d ∈ T := by
      have hdt : Tendsto (fun k ↦ t (φ k) * (‖d‖ + 1)) atTop (𝓝 0) := by
        simpa only [zero_mul] using ht_φ_lim.mul_const (‖d‖ + 1)
      filter_upwards [hdt.eventually (gt_mem_nhds hε₀)] with k hk s hs
      refine hballT ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      have h1 : s * ‖d‖ ≤ t (φ k) * (‖d‖ + 1) := by
        calc s * ‖d‖ ≤ t (φ k) * ‖d‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg d)
          _ ≤ t (φ k) * ‖d‖ + t (φ k) := le_add_of_nonneg_right (hs.1.trans hs.2)
          _ = t (φ k) * (‖d‖ + 1) := by ring
      exact h1.trans_lt hk
    filter_upwards [hev_k_z, hev_k_x, hev_k_e] with k hzk hxk hxe
    let zk := z_seq (ψ k)
    let tk := t (φ k)
    have htk_pos : 0 < tk := ht_pos (φ k)
    have hL_opt_ge : P.optValue (xBar + tk • d) ≥
        P.obj (zk, xBar + tk • d) + ∑ j, μStar j * P.con j (zk, xBar + tk • d) := by
      rw [P.obj_eq_optValue_of_mem_minimizerSet (hz_seq (ψ k))]
      have hsum_nonpos : ∑ j, μStar j * P.con j (zk, xBar + tk • d) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμStar_mem.1 j)
          ((hz_seq (ψ k)).1 j)
      linarith
    let ψ_x : ℝ → ℝ := fun s ↦
      P.obj (zk, xBar + s • d) + ∑ j, μStar j * P.con j (zk, xBar + s • d)
    have hψ_x_deriv : ∀ s ∈ Icc (0 : ℝ) tk,
        HasDerivAt ψ_x (dL_x (zk, xBar + s • d)) s := fun s hs ↦ by
      have hl : HasDerivAt (fun u : ℝ ↦ xBar + u • d) d s := by
        simpa only [one_smul] using ((hasDerivAt_id' s).smul_const d).const_add xBar
      have hd0 : HasDerivAt (fun u : ℝ ↦ P.obj (zk, xBar + u • d))
          (fderiv ℝ (fun y ↦ P.obj (zk, y)) (xBar + s • d) d) s := by
        simpa only [Function.comp_def] using
          ((hasFDerivAt_partial_x hT hObj (hxe s hs)).differentiableAt.hasFDerivAt).comp_hasDerivAt
            s hl
      have hds : HasDerivAt (fun u : ℝ ↦ ∑ j, μStar j * P.con j (zk, xBar + u • d))
          (∑ j, μStar j * fderiv ℝ (fun y ↦ P.con j (zk, y)) (xBar + s • d) d) s :=
        HasDerivAt.fun_sum fun j _ ↦ by
          simpa only [Function.comp_def] using
            (((hasFDerivAt_partial_x hT (hCon j)
              (hxe s hs)).differentiableAt.hasFDerivAt).comp_hasDerivAt s hl).const_mul (μStar j)
      exact hd0.add hds
    have hψ_cont : ContinuousOn ψ_x (Icc 0 tk) := fun s hs ↦
      (hψ_x_deriv s hs).continuousAt.continuousWithinAt
    obtain ⟨s, hs_Ioo, hslope⟩ := exists_hasDerivAt_eq_slope ψ_x _ htk_pos hψ_cont
      fun s hs ↦ hψ_x_deriv s (Ioo_subset_Icc_self hs)
    rw [sub_zero] at hslope
    have hψ_0 : ψ_x 0 = L_bar zk := by simp [ψ_x, L_bar]
    have hdiff_ge : (ψ_x tk - ψ_x 0) / tk > g zStar - ε := by
      rw [← hslope]; exact hη_prod zk hzk _ (Metric.ball_subset_ball (min_le_left _ _)
        (hxk s (Ioo_subset_Icc_self hs_Ioo)))
    have h_low : P.optValue (xBar + tk • d) - P.optValue xBar ≥ ψ_x tk - ψ_x 0 := by
      rw [hψ_0, ← hL_zStar]
      linarith [hL_min zk, hL_opt_ge]
    exact (le_of_lt hdiff_ge).trans (div_le_div_of_nonneg_right h_low htk_pos.le)
  -- Combine `hupper` and `hlower_seq` into `HasDerivWithinAt`.
  have hD_att : ∃ z ∈ P.minimizerSet xBar, g z = D := by
    by_contra hnot
    obtain ⟨φ, zStar, hφ_mono, hzStar_min, hlow_φ⟩ :=
      hlower_seq (fun k ↦ 1 / ((k : ℝ) + 1)) (fun k ↦ by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have ht_lim : Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
        (Eventually.of_forall fun k ↦ by rw [mem_Ioi]; positivity)
    have hle_D : g zStar ≤ D := by
      refine le_csInf ⟨g zBar, ⟨zBar, hzBar, rfl⟩⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk1, hk2⟩ := ((hlow_φ (ε / 2) (half_pos hε)).and
        (ht_lim.eventually (hupper z hz (ε / 2) (half_pos hε)))).exists
      linarith
    have hD_le : D ≤ g zStar := csInf_le hg_bdd ⟨zStar, hzStar_min, rfl⟩
    exact hnot ⟨zStar, hzStar_min, le_antisymm hle_D hD_le⟩
  obtain ⟨zD, hzD_min, hzD_eq⟩ := hD_att
  have hμ_contD : Continuous fun μ : J → ℝ ↦ P.paramDerivLagrangian μ zD xBar d := by
    change Continuous fun μ : J → ℝ ↦
      fderiv ℝ (fun y ↦ P.obj (zD, y)) xBar d +
        ∑ j, μ j * fderiv ℝ (fun y ↦ P.con j (zD, y)) xBar d
    fun_prop
  obtain ⟨μD, hμD_mem, hμD_max⟩ :=
    (hkkt_ne_comp zD hzD_min).2.exists_isMaxOn (hkkt_ne_comp zD hzD_min).1 hμ_contD.continuousOn
  have hμD_eq : P.paramDerivLagrangian μD zD xBar d = D := by
    have hgr : IsGreatest
        ((fun μ ↦ P.paramDerivLagrangian μ zD xBar d) '' P.kktMultipliers zD xBar)
        (P.paramDerivLagrangian μD zD xBar d) :=
      ⟨⟨μD, hμD_mem, rfl⟩, by rintro _ ⟨μ, hμ, rfl⟩; exact hμD_max hμ⟩
    rw [← hzD_eq]
    dsimp [g]
    exact hgr.csSup_eq.symm
  refine ⟨⟨zBar, hzBar⟩, hkkt_ne_comp, ⟨zD, hzD_min, μD, hμD_mem, hμD_eq⟩, ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  have hfreq : ∃ᶠ t : ℝ in 𝓝[Ioi 0 \ {0}] 0,
      ε ≤ dist (slope (fun t : ℝ ↦ P.optValue (xBar + t • d)) 0 t) D := by
    simpa [not_eventually, not_lt] using hnot
  have hseq_ex : ∀ n : ℕ, ∃ t : ℝ, t ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∧
      ε ≤ |((P.optValue (xBar + t • d) - P.optValue xBar) / t) - D| := fun n ↦ by
    have hmem : Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∈ 𝓝[Ioi 0 \ {0}] 0 := by
      refine mem_nhdsWithin.2 ⟨Metric.ball 0 (1 / ((n : ℝ) + 1)), Metric.isOpen_ball,
        Metric.mem_ball_self (by positivity), fun t ⟨ht_b, ht_s⟩ ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_s.1] at ht_b
      exact ⟨ht_s.1, ht_b⟩
    obtain ⟨t, ht_dist, ht_Ioo⟩ := (hfreq.and_eventually hmem).exists
    rw [Real.dist_eq, slope_def_field, sub_zero, zero_smul, add_zero] at ht_dist
    exact ⟨t, ht_Ioo, ht_dist⟩
  choose t ht_Ioo ht_dist using hseq_ex
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (ht_Ioo n).1.le) (fun n ↦ (ht_Ioo n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, zStar, hφ_mono, hzStar_min, hlow_φ⟩ :=
    hlower_seq t (fun n ↦ (ht_Ioo n).1) ht_lim
  have ht_φ_within : Tendsto (fun k ↦ t (φ k)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht_lim.comp hφ_mono.tendsto_atTop)
      (Eventually.of_forall fun k ↦ (ht_Ioo (φ k)).1)
  have hD_le_zStar : D ≤ g zStar := csInf_le hg_bdd ⟨zStar, hzStar_min, rfl⟩
  have hupper_zD := ht_φ_within.eventually (hupper zD hzD_min (ε / 2) (half_pos hε))
  obtain ⟨k, hk_low, hk_up⟩ := ((hlow_φ (ε / 2) (half_pos hε)).and hupper_zD).exists
  rw [hzD_eq] at hk_up
  have hbad := ht_dist (φ k)
  rw [le_abs] at hbad
  rcases hbad with hbad1 | hbad2 <;> linarith

/-- **Directional differentiability minimax formula (Still, Theorem 7.3 — full MFCQ variant)**:
assuming `P.HasPartialMFCQ z xBar` for every feasible `z ∈ P.feasibleSet xBar`. -/
theorem hasDerivWithinAt_optValue_Ioi_minimax_of_forall_feasible (P : ParametricIneqProgram Z X J)
    {xBar : X} {T : Set X} (hT : IsOpen T) (hxBar : xBar ∈ T)
    (hne : (P.feasibleSet xBar).Nonempty) (hcomp : IsCompact (P.feasibleSet xBar))
    (hObj : ContDiffOn ℝ 1 P.obj (Set.univ ×ˢ T))
    (hCon : ∀ j, ContDiffOn ℝ 1 (P.con j) (Set.univ ×ˢ T))
    (hObj_conv : ∀ x ∈ T, ConvexOn ℝ Set.univ fun z ↦ P.obj (z, x))
    (hCon_conv : ∀ x ∈ T, ∀ j, ConvexOn ℝ Set.univ fun z ↦ P.con j (z, x))
    (hmfcq : ∀ z ∈ P.feasibleSet xBar, P.HasPartialMFCQ z xBar)
    (d : X) :
    let D : ℝ := sInf ((fun z ↦ sSup ((fun μ ↦ P.paramDerivLagrangian μ z xBar d) ''
      P.kktMultipliers z xBar)) '' P.minimizerSet xBar)
    (P.minimizerSet xBar).Nonempty ∧
    (∀ z ∈ P.minimizerSet xBar,
      (P.kktMultipliers z xBar).Nonempty ∧ IsCompact (P.kktMultipliers z xBar)) ∧
    (∃ z ∈ P.minimizerSet xBar, ∃ μ ∈ P.kktMultipliers z xBar,
      P.paramDerivLagrangian μ z xBar d = D) ∧
    HasDerivWithinAt (fun t : ℝ ↦ P.optValue (xBar + t • d)) D (Ioi (0 : ℝ)) 0 :=
  P.hasDerivWithinAt_optValue_Ioi_minimax hT hxBar hne hcomp hObj hCon hObj_conv hCon_conv
    (fun z hz ↦ hmfcq z hz.1) d

end DirectionalMinimax

end ParametricIneqProgram

section Witness

/-- **Nonsmooth minimax witness**: for `min { z | -x - z ≤ 0, x - z ≤ 0, z - 1 ≤ 0 }` on
`ℝ × ℝ`, `optValue x = |x|` near `0`, partial MFCQ holds everywhere on `feasibleSet 0`,
`optValue` is not differentiable at `0`, and its one-sided directional derivative at `0` in any
direction `d` equals `|d|`. -/
private theorem exists_optValue_eq_abs_and_not_differentiableAt_witness :
    ∃ (P : ParametricIneqProgram ℝ ℝ (Fin 3)),
      (∀ x ∈ Icc (-1 : ℝ) 1, P.feasibleSet x = Icc |x| 1 ∧ P.optValue x = |x|) ∧
      (∀ z ∈ P.feasibleSet 0, P.HasPartialMFCQ z 0) ∧
      (∀ d : ℝ, HasDerivWithinAt (fun t : ℝ ↦ P.optValue (0 + t • d)) |d| (Ioi (0 : ℝ)) 0) ∧
      ¬ DifferentiableAt ℝ P.optValue 0 := by
  let P : ParametricIneqProgram ℝ ℝ (Fin 3) :=
    { obj := fun p ↦ p.1
      con := fun j p ↦ match j with | 0 => -p.2 - p.1 | 1 => p.2 - p.1 | 2 => p.1 - 1 }
  have hfeas : ∀ x ∈ Icc (-1 : ℝ) 1, P.feasibleSet x = Icc |x| 1 ∧ P.optValue x = |x| := by
    intro x hx
    have hset : P.feasibleSet x = Icc |x| 1 := by
      ext z
      simp only [ParametricIneqProgram.mem_feasibleSet_iff, mem_Icc, abs_le]
      constructor
      · intro h
        have h0 : -x - z ≤ 0 := h 0
        have h1 : x - z ≤ 0 := h 1
        have h2 : z - 1 ≤ 0 := h 2
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · rintro ⟨⟨hl1, hl2⟩, hu⟩ j
        fin_cases j <;> simp [P] <;> linarith
    have hle1 : |x| ≤ 1 := abs_le.2 hx
    have hleast : IsLeast ((fun z ↦ P.obj (z, x)) '' P.feasibleSet x) |x| := by
      rw [hset]
      exact ⟨⟨|x|, ⟨le_rfl, hle1⟩, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hz.1⟩
    exact ⟨hset, hleast.csInf_eq⟩
  have hmfcq0 : ∀ z ∈ P.feasibleSet 0, P.HasPartialMFCQ z 0 := fun z hz ↦ by
    have hz_Icc : z ∈ Icc (0 : ℝ) 1 := by
      rw [(hfeas 0 (by norm_num)).1, abs_zero] at hz
      exact hz
    refine ⟨1 / 2 - z, fun j hj ↦ ?_⟩
    have hd0 : fderiv ℝ (fun w : ℝ ↦ P.con 0 (w, 0)) z =
        ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ) := by
      simpa [P] using ((hasDerivAt_id z).const_sub (0 : ℝ)).hasFDerivAt.fderiv
    have hd1 : fderiv ℝ (fun w : ℝ ↦ P.con 1 (w, 0)) z =
        ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ) := by
      simpa [P] using ((hasDerivAt_id z).const_sub (0 : ℝ)).hasFDerivAt.fderiv
    have hd2 : fderiv ℝ (fun w : ℝ ↦ P.con 2 (w, 0)) z =
        ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) := by
      simpa [P] using ((hasDerivAt_id z).sub_const (1 : ℝ)).hasFDerivAt.fderiv
    fin_cases j
    · have hz0 : z = 0 := by
        have : -0 - z = 0 := hj
        linarith
      rw [hd0, ContinuousLinearMap.toSpanSingleton_apply, hz0]; norm_num
    · have hz0 : z = 0 := by
        have : 0 - z = 0 := hj
        linarith
      rw [hd1, ContinuousLinearMap.toSpanSingleton_apply, hz0]; norm_num
    · have hz1 : z = 1 := by
        have : z - 1 = 0 := hj
        linarith
      rw [hd2, ContinuousLinearMap.toSpanSingleton_apply, hz1]; norm_num
  have hderiv : ∀ d : ℝ,
      HasDerivWithinAt (fun t : ℝ ↦ P.optValue (0 + t • d)) |d| (Ioi (0 : ℝ)) 0 := fun d ↦ by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ t * |d|) |d| (Ioi (0 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const |d|).hasDerivWithinAt
    refine hlin.congr_of_eventuallyEq ?_ ?_
    · have hδ : (0 : ℝ) < 1 / (|d| + 1) := by positivity
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      have hbd : |t * d| ≤ 1 := by
        rw [abs_mul, abs_of_pos ht.1]
        have h1 : t < 1 / (|d| + 1) := ht.2
        have h2 : t * (|d| + 1) < 1 := (lt_div_iff₀ (by positivity)).1 h1
        nlinarith [abs_nonneg d, ht.1]
      have hx_Icc : 0 + t • d ∈ Icc (-1 : ℝ) 1 := by
        rw [zero_add, smul_eq_mul]
        exact abs_le.1 hbd
      rw [(hfeas (0 + t • d) hx_Icc).2, zero_add, smul_eq_mul, abs_mul, abs_of_pos ht.1]
    · rw [zero_add, zero_smul, (hfeas 0 (by norm_num)).2, abs_zero, zero_mul]
  have hndiff : ¬ DifferentiableAt ℝ P.optValue 0 := fun hdiff ↦ by
    have heq : P.optValue =ᶠ[𝓝 (0 : ℝ)] abs := by
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with x hx
      exact (hfeas x hx).2
    exact not_differentiableAt_abs_zero (hdiff.congr_of_eventuallyEq heq.symm)
  exact ⟨P, hfeas, hmfcq0, hderiv, hndiff⟩

end Witness

end PaperLib.Optimization

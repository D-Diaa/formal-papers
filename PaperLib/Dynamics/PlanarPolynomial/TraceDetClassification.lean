module

public import PaperLib.Dynamics.PlanarPolynomial.EquilibriumClassification

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Trace--Determinant Classification of Planar Hyperbolic Equilibria and Linear Centers

Completes the topological classification of planar hyperbolic equilibria (saddles, attracting and
repelling nodes including degenerate Jordan nodes, attracting and repelling foci) and linear
centers directly from the determinant and trace of the $2 \times 2$ Jacobian matrix.

## Main declarations

- `Dynamics.isSaddlePortraitAt_of_isHyperbolicSaddleAt`: hyperbolic saddles have topological
  saddle phase portraits.
- `Dynamics.isAttractingNodePortraitAt_of_isAttractingNodeAt`,
  `Dynamics.isRepellingNodePortraitAt_of_isRepellingNodeAt`: attracting and repelling nodes
  (both distinct-eigenvalue and Jordan blocks) have topological node portraits.
- `Dynamics.isAttractingFocusPortraitAt_of_isAttractingFocusAt`,
  `Dynamics.isRepellingFocusPortraitAt_of_isRepellingFocusAt`: attracting and repelling foci
  have topological focus portraits via radial scaling.
- `Dynamics.linearCenter_fderiv_equiv_stdCenter`: the linearization at a linear center is
  topologically equivalent to `Dynamics.stdCenterField`.
- `Dynamics.hyperbolic_singular_point_classification`,
  `Dynamics.hyperbolic_singular_point_classification_of_trace_det`: bundled trace--determinant
  classification theorems.
-/

@[expose] public section

open Filter Metric NormedSpace Set Topology PaperLib.Dynamics
open scoped NNReal

namespace Dynamics

private noncomputable def mulLogAbs (y : ℝ) : ℝ := y * Real.log |y|

private lemma continuous_mulLogAbs : Continuous mulLogAbs := by
  have heq : mulLogAbs = fun y : ℝ ↦ if 0 ≤ y then y * Real.log y else -((-y) * Real.log (-y)) := by
    ext y
    dsimp [mulLogAbs]
    split_ifs with hy
    · rcases eq_or_lt_of_le hy with rfl | hpos
      · simp
      · rw [abs_of_pos hpos]
    · have hneg : y < 0 := not_le.mp hy
      rw [abs_of_neg hneg]; ring
  rw [heq]
  refine Continuous.if ?_ Real.continuous_mul_log
    (Real.continuous_mul_log.comp continuous_neg).neg
  intro a ha
  have ha' : a ∈ frontier (Ici (0 : ℝ)) := ha
  rw [frontier_Ici, Set.mem_singleton_iff] at ha'
  simp [ha']

private lemma hasDerivAt_mulLogAbs {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt mulLogAbs (Real.log |y| + 1) y := by
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · have hev : mulLogAbs =ᶠ[𝓝 y] fun t ↦ -((-t) * Real.log (-t)) := by
      filter_upwards [gt_mem_nhds hneg] with t ht
      simp [mulLogAbs, abs_of_neg ht]
    have hd := ((Real.hasDerivAt_mul_log (neg_ne_zero.mpr hy)).scomp y (hasDerivAt_id y).neg).neg
    have hval : -((Real.log (-y) + 1) * (-1)) = Real.log |y| + 1 := by
      rw [abs_of_neg hneg]; ring
    rw [← hval]
    simpa [Function.comp_def] using hd.congr_of_eventuallyEq hev
  · have hev : mulLogAbs =ᶠ[𝓝 y] fun t ↦ t * Real.log t := by
      filter_upwards [lt_mem_nhds hpos] with t ht
      simp [mulLogAbs, abs_of_pos ht]
    have hd := Real.hasDerivAt_mul_log hy
    rw [abs_of_pos hpos]
    exact hd.congr_of_eventuallyEq hev

private lemma jordan_attractingNode_equiv_stdAttractingNode :
    LocallyTopologicallyEquivalentAt (matToPlanarCLM !![(-1 : ℝ), 1; 0, -1]) 0
      stdAttractingNodeField 0 := by
  let h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.1 + mulLogAbs p.2, p.2)
      invFun := fun q ↦ (q.1 - mulLogAbs q.2, q.2)
      left_inv := fun p ↦ Prod.ext (by dsimp; ring) rfl
      right_inv := fun q ↦ Prod.ext (by dsimp; ring) rfl
      continuous_toFun := (continuous_fst.add (continuous_mulLogAbs.comp continuous_snd)).prodMk
        continuous_snd
      continuous_invFun := (continuous_fst.sub (continuous_mulLogAbs.comp continuous_snd)).prodMk
        continuous_snd }
  refine ⟨univ, univ, h, Homeomorph.refl ℝ, isOpen_univ, isOpen_univ, mem_univ 0, mem_univ 0,
    by simp [h, mulLogAbs], image_univ_of_surjective h.surjective, strictMono_id, rfl, ?_, ?_⟩
  · intro I γ ⟨hI_open, hI_conv⟩ ⟨hγd, _⟩
    simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, image_id]
    refine ⟨fun s hs ↦ ?_, mapsTo_univ _ _⟩
    have h1d : ∀ t ∈ I, HasDerivAt (fun u ↦ (γ u).1) (-(γ t).1 + (γ t).2) t := fun t ht ↦
      (hasFDerivAt_fst.comp_hasDerivAt t (hγd t ht)).congr_deriv (by simp)
    have h2d : ∀ t ∈ I, HasDerivAt (fun u ↦ (γ u).2) ((-1 : ℝ) * (γ t).2) t := fun t ht ↦
      (hasFDerivAt_snd.comp_hasDerivAt t (hγd t ht)).congr_deriv (by simp)
    rcases linear_ode_const_or_ne_zero hI_open hI_conv h2d with hzero | hne
    · have hev : (fun u ↦ mulLogAbs (γ u).2) =ᶠ[𝓝 s] fun _ ↦ 0 := by
        filter_upwards [hI_open.mem_nhds hs] with t ht
        simp [hzero t ht, mulLogAbs]
      have hd_log : HasDerivAt (fun u ↦ mulLogAbs (γ u).2) 0 s :=
        (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
      have hd1 : HasDerivAt (fun u ↦ (γ u).1 + mulLogAbs (γ u).2)
          (stdAttractingNodeField (h (γ s))).1 s :=
        ((h1d s hs).add hd_log).congr_deriv (by
          dsimp [h]
          simp only [stdAttractingNodeField_apply, hzero s hs, mulLogAbs]
          ring)
      have hd2 : HasDerivAt (fun u ↦ (γ u).2) (stdAttractingNodeField (h (γ s))).2 s :=
        (h2d s hs).congr_deriv (by
          dsimp [h]
          simp only [stdAttractingNodeField_apply]
          ring)
      dsimp [h]
      exact hd1.prodMk hd2
    · have hd_log : HasDerivAt (fun u ↦ mulLogAbs (γ u).2)
          ((Real.log |(γ s).2| + 1) * ((-1 : ℝ) * (γ s).2)) s := by
        simpa [Function.comp_def, mul_comm] using
          (hasDerivAt_mulLogAbs (hne s hs)).scomp s (h2d s hs)
      have hd1 : HasDerivAt (fun u ↦ (γ u).1 + mulLogAbs (γ u).2)
          (stdAttractingNodeField (h (γ s))).1 s :=
        ((h1d s hs).add hd_log).congr_deriv (by
          dsimp [h]
          simp only [stdAttractingNodeField_apply, mulLogAbs]
          ring)
      have hd2 : HasDerivAt (fun u ↦ (γ u).2) (stdAttractingNodeField (h (γ s))).2 s :=
        (h2d s hs).congr_deriv (by
          dsimp [h]
          simp only [stdAttractingNodeField_apply]
          ring)
      dsimp [h]
      exact hd1.prodMk hd2
  · intro J η ⟨hJ_open, hJ_conv⟩ ⟨hηd, _⟩
    simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, image_id]
    refine ⟨fun s hs ↦ ?_, mapsTo_univ _ _⟩
    have h1d : ∀ t ∈ J, HasDerivAt (fun u ↦ (η u).1) ((-1 : ℝ) * (η t).1) t := fun t ht ↦
      (hasFDerivAt_fst.comp_hasDerivAt t (hηd t ht)).congr_deriv (by simp)
    have h2d : ∀ t ∈ J, HasDerivAt (fun u ↦ (η u).2) ((-1 : ℝ) * (η t).2) t := fun t ht ↦
      (hasFDerivAt_snd.comp_hasDerivAt t (hηd t ht)).congr_deriv (by simp)
    rcases linear_ode_const_or_ne_zero hJ_open hJ_conv h2d with hzero | hne
    · have hev : (fun u ↦ mulLogAbs (η u).2) =ᶠ[𝓝 s] fun _ ↦ 0 := by
        filter_upwards [hJ_open.mem_nhds hs] with t ht
        simp [hzero t ht, mulLogAbs]
      have hd_log : HasDerivAt (fun u ↦ mulLogAbs (η u).2) 0 s :=
        (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
      have hd1 : HasDerivAt (fun u ↦ (η u).1 - mulLogAbs (η u).2)
          ((matToPlanarCLM !![(-1 : ℝ), 1; 0, -1]) (h.symm (η s))).1 s :=
        ((h1d s hs).sub hd_log).congr_deriv (by
          dsimp [h]
          simp only [hzero s hs, mulLogAbs]
          ring)
      have hd2 : HasDerivAt (fun u ↦ (η u).2)
          ((matToPlanarCLM !![(-1 : ℝ), 1; 0, -1]) (h.symm (η s))).2 s :=
        (h2d s hs).congr_deriv (by
          dsimp [h]
          ring)
      dsimp [h]
      exact hd1.prodMk hd2
    · have hd_log : HasDerivAt (fun u ↦ mulLogAbs (η u).2)
          ((Real.log |(η s).2| + 1) * ((-1 : ℝ) * (η s).2)) s := by
        simpa [Function.comp_def, mul_comm] using
          (hasDerivAt_mulLogAbs (hne s hs)).scomp s (h2d s hs)
      have hd1 : HasDerivAt (fun u ↦ (η u).1 - mulLogAbs (η u).2)
          ((matToPlanarCLM !![(-1 : ℝ), 1; 0, -1]) (h.symm (η s))).1 s :=
        ((h1d s hs).sub hd_log).congr_deriv (by
          dsimp [h]
          simp only [mulLogAbs]
          ring)
      have hd2 : HasDerivAt (fun u ↦ (η u).2)
          ((matToPlanarCLM !![(-1 : ℝ), 1; 0, -1]) (h.symm (η s))).2 s :=
        (h2d s hs).congr_deriv (by
          dsimp [h]
          ring)
      dsimp [h]
      exact hd1.prodMk hd2

private lemma attractingNode_matrix_equiv_stdAttractingNode {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < M.det) (hdisc : 0 ≤ M.trace ^ 2 - 4 * M.det) (htr : M.trace < 0) :
    LocallyTopologicallyEquivalentAt (matToPlanarCLM M) 0 stdAttractingNodeField 0 := by
  rcases lt_or_eq_of_le hdisc with hdisc_pos | hdisc_zero
  · let lam₁ := (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
    let lam₂ := (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
    have hsq : Real.sqrt (M.trace ^ 2 - 4 * M.det) ^ 2 = M.trace ^ 2 - 4 * M.det :=
      Real.sq_sqrt hdisc_pos.le
    have hprod : lam₁ * lam₂ = M.det := by dsimp [lam₁, lam₂]; linear_combination -(1 / 4 : ℝ) * hsq
    have hsum : lam₁ + lam₂ = M.trace := by dsimp [lam₁, lam₂]; ring
    have hlam₁_neg : lam₁ < 0 := by nlinarith
    have hlam₂_neg : lam₂ < 0 := by nlinarith
    obtain ⟨P, hPdet, hMP⟩ := exists_diag_matrix_conj hdisc_pos
    have hlin : LocallyTopologicallyEquivalentAt (matToPlanarCLM M) 0
        (matToPlanarCLM (Matrix.diagonal ![lam₁, lam₂])) 0 := by
      refine locallyTopologicallyEquivalentAt_of_linearConj _ _
        (linearEquivOfDetNeZero P hPdet).symm one_pos fun v ↦ ?_
      rw [one_smul]
      exact linearConj_symm_of_matrix_eq M (Matrix.diagonal ![lam₁, lam₂]) P hPdet hMP v
    exact hlin.trans (diag_attractingNode_equiv_stdAttractingNode hlam₁_neg hlam₂_neg)
  · have htr_eq : M.trace ^ 2 = 4 * M.det := by linarith
    have hMtr : M 0 0 + M 1 1 = M.trace := (Matrix.trace_fin_two M).symm
    have hMdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = M.det := (Matrix.det_fin_two M).symm
    let lam := M.trace / 2
    have hlam_neg : lam < 0 := by dsimp [lam]; linarith
    have hlam_pos : 0 < -lam := neg_pos.mpr hlam_neg
    by_cases h01 : M 0 1 ≠ 0
    · let P : Matrix (Fin 2) (Fin 2) ℝ := !![M 0 1, 0; lam - M 0 0, -lam]
      have hPdet : P.det ≠ 0 := by
        rw [Matrix.det_fin_two]
        simp only [P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, zero_mul, sub_zero]
        exact mul_ne_zero h01 (neg_ne_zero.mpr hlam_neg.ne)
      have hMP : M * P = P * ((-lam) • !![(-1 : ℝ), 1; 0, -1]) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, lam, Matrix.mul_apply, Fin.sum_univ_two]
        · ring
        · linear_combination -hMdet + (1 / 4 : ℝ) * htr_eq + (1 / 2 : ℝ) * M.trace * hMtr
        · linear_combination -(1 / 2 : ℝ) * M.trace * hMtr
      have hlin : LocallyTopologicallyEquivalentAt (matToPlanarCLM M) 0
          (matToPlanarCLM !![(-1 : ℝ), 1; 0, -1]) 0 := by
        refine locallyTopologicallyEquivalentAt_of_linearConj _ _
          (linearEquivOfDetNeZero P hPdet).symm hlam_pos fun v ↦ ?_
        have h1 := linearConj_symm_of_matrix_eq M ((-lam) • !![(-1 : ℝ), 1; 0, -1]) P hPdet hMP v
        rw [h1]
        ext <;> simp; ring
      exact hlin.trans jordan_attractingNode_equiv_stdAttractingNode
    · push Not at h01
      simp only [h01, zero_mul, sub_zero] at hMdet
      have hdiag_sq : (M 0 0 - M 1 1) ^ 2 = 0 := by
        linear_combination (M 0 0 + M 1 1 + M.trace) * hMtr - 4 * hMdet + htr_eq
      have h00_eq : M 0 0 = lam := by
        have heq : M 0 0 = M 1 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiag_sq)
        dsimp [lam]; linarith
      have h11_eq : M 1 1 = lam := by dsimp [lam] at h00_eq ⊢; linarith
      by_cases h10 : M 1 0 ≠ 0
      · let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, -lam; M 1 0, lam - M 1 1]
        have hPdet : P.det ≠ 0 := by
          rw [Matrix.det_fin_two]
          simp only [P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, zero_mul, zero_sub]
          exact neg_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr hlam_neg.ne) h10)
        have hMP : M * P = P * ((-lam) • !![(-1 : ℝ), 1; 0, -1]) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [P, lam, h01, h00_eq, h11_eq, Matrix.mul_apply, Fin.sum_univ_two]; ring
        have hlin : LocallyTopologicallyEquivalentAt (matToPlanarCLM M) 0
            (matToPlanarCLM !![(-1 : ℝ), 1; 0, -1]) 0 := by
          refine locallyTopologicallyEquivalentAt_of_linearConj _ _
            (linearEquivOfDetNeZero P hPdet).symm hlam_pos fun v ↦ ?_
          have h1 := linearConj_symm_of_matrix_eq M ((-lam) • !![(-1 : ℝ), 1; 0, -1]) P hPdet hMP v
          rw [h1]
          ext <;> simp; ring
        exact hlin.trans jordan_attractingNode_equiv_stdAttractingNode
      · push Not at h10
        have heq_std : (stdAttractingNodeField : (ℝ × ℝ) → (ℝ × ℝ)) =
            matToPlanarCLM !![(-1 : ℝ), 0; 0, -1] := by
          ext ⟨x, y⟩ <;> simp
        rw [heq_std]
        refine locallyTopologicallyEquivalentAt_of_linearConj _ _
          (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) hlam_pos fun v ↦ ?_
        ext <;> simp [h01, h10, h00_eq, h11_eq]

private noncomputable def radScale (α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 ^ 2 + p.2 ^ 2) ^ α * p.1, (p.1 ^ 2 + p.2 ^ 2) ^ α * p.2)

private lemma radScale_zero (α : ℝ) : radScale α 0 = 0 := by simp [radScale]

private lemma continuous_radScale {α : ℝ} (hα : 0 < 1 + 2 * α) : Continuous (radScale α) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = 0
  · subst hp
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hexp : 0 < α + 1 / 2 := by linarith
    have hexp2 : 0 < 2 * α + 1 := by linarith
    let C : ℝ := 2 ^ (α + 1 / 2)
    have hC : 0 < C := Real.rpow_pos_of_pos two_pos _
    let δ : ℝ := (ε / (2 * C)) ^ (1 / (2 * α + 1))
    refine ⟨δ, Real.rpow_pos_of_pos (div_pos hε (by positivity)) _, fun q hq ↦ ?_⟩
    rw [radScale_zero, dist_zero_right]
    have hq_lt : ‖q‖ < δ := by simpa [dist_zero_right] using hq
    have hq1 : |q.1| ≤ ‖q‖ := (Real.norm_eq_abs q.1).symm.trans_le (norm_fst_le q)
    have hq2 : |q.2| ≤ ‖q‖ := (Real.norm_eq_abs q.2).symm.trans_le (norm_snd_le q)
    let R := q.1 ^ 2 + q.2 ^ 2
    have hR_nonneg : 0 ≤ R := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hR_le : R ≤ 2 * ‖q‖ ^ 2 := by
      have h1 : q.1 ^ 2 ≤ ‖q‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq1 2
      have h2 : q.2 ^ 2 ≤ ‖q‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq2 2
      dsimp [R]; linarith
    have h1_le : |q.1| ≤ R ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs q.1, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (sq_nonneg _) (by dsimp [R]; linarith [sq_nonneg q.2]) (by norm_num)
    have h2_le : |q.2| ≤ R ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs q.2, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (sq_nonneg _) (by dsimp [R]; linarith [sq_nonneg q.1]) (by norm_num)
    have hprod : ∀ {x : ℝ}, |x| ≤ R ^ (1 / 2 : ℝ) → |R ^ α * x| ≤ R ^ (α + 1 / 2) := by
      intro x hx
      by_cases hR0 : R = 0
      · have hx0 : x = 0 := abs_nonpos_iff.mp
          (by rw [hR0, Real.zero_rpow (one_div_ne_zero two_ne_zero)] at hx; exact hx)
        rw [hR0, hx0, mul_zero, abs_zero]
        exact Real.rpow_nonneg le_rfl _
      · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hR_nonneg _), Real.rpow_add hR_pos]
        exact mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hR_nonneg _)
    have hR_bound : R ^ (α + 1 / 2) < ε / 2 := by
      calc R ^ (α + 1 / 2)
          ≤ (2 * ‖q‖ ^ 2) ^ (α + 1 / 2) := Real.rpow_le_rpow hR_nonneg hR_le hexp.le
        _ = C * (‖q‖ ^ 2) ^ (α + 1 / 2) := Real.mul_rpow two_pos.le (sq_nonneg _)
        _ = C * ‖q‖ ^ (2 * α + 1) := by
            congr 1; rw [← Real.rpow_natCast ‖q‖ 2, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
        _ < C * δ ^ (2 * α + 1) :=
            mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hq_lt hexp2) hC
        _ = C * (ε / (2 * C)) := by
            congr 1; dsimp [δ]
            rw [← Real.rpow_mul (div_nonneg hε.le (by positivity)),
              one_div_mul_cancel hexp2.ne', Real.rpow_one]
        _ = ε / 2 := by field_simp [hC.ne']
    have hR_lt_eps : R ^ (α + 1 / 2) < ε := hR_bound.trans (half_lt_self hε)
    exact (Prod.norm_def _).trans_lt
      (max_lt ((hprod h1_le).trans_lt hR_lt_eps) ((hprod h2_le).trans_lt hR_lt_eps))
  · have hR_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra hle; push Not at hle
      exact hp (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))
        (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])))
    have hR_cont : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p :=
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt
    have hrpow_cont : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 ^ 2 + q.2 ^ 2) ^ α) p :=
      hR_cont.rpow_const (Or.inl hR_pos.ne')
    exact (hrpow_cont.mul continuous_fst.continuousAt).prodMk
      (hrpow_cont.mul continuous_snd.continuousAt)

private lemma radScale_comp {α β : ℝ} (hrel : α + (2 * α + 1) * β = 0) (p : ℝ × ℝ) :
    radScale β (radScale α p) = p := by
  by_cases hp : p = 0
  · subst hp; simp [radScale]
  · have hR_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra hle; push Not at hle
      exact hp (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))
        (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])))
    let R := p.1 ^ 2 + p.2 ^ 2
    have hR_new : (radScale α p).1 ^ 2 + (radScale α p).2 ^ 2 = R ^ (2 * α + 1) := by
      have hsq : (R ^ α) ^ 2 = R ^ (2 * α) := by
        dsimp [R]; rw [← Real.rpow_natCast ((p.1 ^ 2 + p.2 ^ 2) ^ α) 2, ← Real.rpow_mul hR_pos.le]
        ring_nf
      calc (radScale α p).1 ^ 2 + (radScale α p).2 ^ 2
          = (R ^ α) ^ 2 * R := by dsimp [radScale, R]; ring
        _ = R ^ (2 * α) * R ^ (1 : ℝ) := by rw [hsq, Real.rpow_one]
        _ = R ^ (2 * α + 1) := (Real.rpow_add hR_pos _ _).symm
    have hexp_eq : R ^ ((2 * α + 1) * β) * R ^ α = 1 := by
      rw [← Real.rpow_add hR_pos]
      have hsum : (2 * α + 1) * β + α = 0 := by linarith
      rw [hsum, Real.rpow_zero]
    ext
    · change ((radScale α p).1 ^ 2 + (radScale α p).2 ^ 2) ^ β * (radScale α p).1 = p.1
      rw [hR_new, ← Real.rpow_mul hR_pos.le]
      change R ^ ((2 * α + 1) * β) * (R ^ α * p.1) = p.1
      linear_combination p.1 * hexp_eq
    · change ((radScale α p).1 ^ 2 + (radScale α p).2 ^ 2) ^ β * (radScale α p).2 = p.2
      rw [hR_new, ← Real.rpow_mul hR_pos.le]
      change R ^ ((2 * α + 1) * β) * (R ^ α * p.2) = p.2
      linear_combination p.2 * hexp_eq

private lemma hasDerivAt_radScale_focus {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {γ : ℝ → ℝ × ℝ} {k α s : ℝ} (hs : s ∈ I)
    (hγ : ∀ t ∈ I, HasDerivAt γ (matToPlanarCLM !![-k, -1; 1, -k] (γ t)) t) :
    HasDerivAt (fun t ↦ radScale α (γ t))
      (matToPlanarCLM !![-(k + 2 * k * α), -1; 1, -(k + 2 * k * α)] (radScale α (γ s))) s := by
  let R : ℝ → ℝ := fun t ↦ (γ t).1 ^ 2 + (γ t).2 ^ 2
  have hR_deriv : ∀ t ∈ I, HasDerivAt R ((-2 * k) * R t) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun u ↦ (γ u).1) (-k * (γ t).1 - (γ t).2) t :=
      (hasFDerivAt_fst.comp_hasDerivAt t (hγ t ht)).congr_deriv (by simp; ring)
    have hd2 : HasDerivAt (fun u ↦ (γ u).2) ((γ t).1 - k * (γ t).2) t :=
      (hasFDerivAt_snd.comp_hasDerivAt t (hγ t ht)).congr_deriv (by simp; ring)
    have hsq1 : HasDerivAt (fun u ↦ (γ u).1 ^ 2) (2 * (γ t).1 * (-k * (γ t).1 - (γ t).2)) t :=
      (hd1.pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have hsq2 : HasDerivAt (fun u ↦ (γ u).2 ^ 2) (2 * (γ t).2 * ((γ t).1 - k * (γ t).2)) t :=
      (hd2.pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    exact (hsq1.add hsq2).congr_deriv (by dsimp [R]; ring)
  rcases linear_ode_const_or_ne_zero hI_open hI_conv hR_deriv with hzero | hne
  · have hev : (fun t ↦ radScale α (γ t)) =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [hI_open.mem_nhds hs] with t ht
      have hRt : R t = 0 := hzero t ht
      have hγt : γ t = 0 := Prod.ext
        (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2]))
        (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (γ t).1, sq_nonneg (γ t).2]))
      simp [hγt, radScale_zero]
    have hRs : R s = 0 := hzero s hs
    have hγs0 : γ s = 0 := Prod.ext
      (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (γ s).1, sq_nonneg (γ s).2]))
      (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (γ s).1, sq_nonneg (γ s).2]))
    rw [hγs0, radScale_zero, map_zero]
    exact (hasDerivAt_const s (0 : ℝ × ℝ)).congr_of_eventuallyEq hev
  · have hRs_pos : 0 < R s := by
      rcases lt_or_gt_of_ne (hne s hs) with hlt | hgt
      · linarith [sq_nonneg (γ s).1, sq_nonneg (γ s).2]
      · exact hgt
    have hrpow : HasDerivAt (fun t ↦ R t ^ α) ((-2 * k * α) * R s ^ α) s := by
      refine ((hR_deriv s hs).rpow_const (p := α) (Or.inl hRs_pos.ne')).congr_deriv ?_
      have hsplit : R s ^ α = R s ^ (α - 1) * R s := by
        conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hRs_pos, Real.rpow_one]
      rw [hsplit]; ring
    have hd1 : HasDerivAt (fun u ↦ (γ u).1) (-k * (γ s).1 - (γ s).2) s :=
      (hasFDerivAt_fst.comp_hasDerivAt s (hγ s hs)).congr_deriv (by simp; ring)
    have hd2 : HasDerivAt (fun u ↦ (γ u).2) ((γ s).1 - k * (γ s).2) s :=
      (hasFDerivAt_snd.comp_hasDerivAt s (hγ s hs)).congr_deriv (by simp; ring)
    have hp1 : HasDerivAt (fun t ↦ R t ^ α * (γ t).1)
        ((matToPlanarCLM !![-(k + 2 * k * α), -1; 1, -(k + 2 * k * α)]) (radScale α (γ s))).1 s :=
      (hrpow.mul hd1).congr_deriv
        (by simp only [matToPlanarCLM_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, radScale, R]; ring)
    have hp2 : HasDerivAt (fun t ↦ R t ^ α * (γ t).2)
        ((matToPlanarCLM !![-(k + 2 * k * α), -1; 1, -(k + 2 * k * α)]) (radScale α (γ s))).2 s :=
      (hrpow.mul hd2).congr_deriv
        (by simp only [matToPlanarCLM_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, radScale, R]; ring)
    dsimp [radScale]
    exact hp1.prodMk hp2

private lemma focus_attracting_equiv_stdAttractingFocus {k : ℝ} (hk : 0 < k) :
    LocallyTopologicallyEquivalentAt (matToPlanarCLM !![-k, -1; 1, -k]) 0
      stdAttractingFocusField 0 := by
  let q : ℝ := (1 - k) / (2 * k)
  let q' : ℝ := (k - 1) / 2
  have h1q : 0 < 1 + 2 * q := by
    have : 1 + 2 * q = k⁻¹ := by dsimp [q]; field_simp [hk.ne']; ring
    rw [this]; exact inv_pos.mpr hk
  have h1q' : 0 < 1 + 2 * q' := by dsimp [q']; linarith
  have hrel1 : q + (2 * q + 1) * q' = 0 := by dsimp [q, q']; field_simp [hk.ne']; ring
  have hrel2 : q' + (2 * q' + 1) * q = 0 := by dsimp [q, q']; field_simp [hk.ne']; ring
  let h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := radScale q
      invFun := radScale q'
      left_inv := radScale_comp hrel1
      right_inv := radScale_comp hrel2
      continuous_toFun := continuous_radScale h1q
      continuous_invFun := continuous_radScale h1q' }
  refine ⟨univ, univ, h, Homeomorph.refl ℝ, isOpen_univ, isOpen_univ, mem_univ 0, mem_univ 0,
    radScale_zero q, image_univ_of_surjective h.surjective, strictMono_id, rfl, ?_, ?_⟩
  · intro I γ ⟨hI_open, hI_conv⟩ ⟨hγd, _⟩
    simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, image_id]
    refine ⟨fun s hs ↦ ?_, mapsTo_univ _ _⟩
    have hd := hasDerivAt_radScale_focus (α := q) hI_open hI_conv hs hγd
    have hc : k + 2 * k * q = 1 := by dsimp [q]; field_simp [hk.ne']; ring
    have hd1 : HasDerivAt (fun u ↦ (h (γ u)).1) (stdAttractingFocusField (h (γ s))).1 s :=
      (hasFDerivAt_fst.comp_hasDerivAt s hd).congr_deriv (by
        dsimp [h]
        simp only [stdAttractingFocusField_apply]
        rw [hc]; ring)
    have hd2 : HasDerivAt (fun u ↦ (h (γ u)).2) (stdAttractingFocusField (h (γ s))).2 s :=
      (hasFDerivAt_snd.comp_hasDerivAt s hd).congr_deriv (by
        dsimp [h]
        simp only [stdAttractingFocusField_apply]
        rw [hc]; ring)
    dsimp [h]
    exact hd1.prodMk hd2
  · intro J η ⟨hJ_open, hJ_conv⟩ ⟨hηd, _⟩
    simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, image_id]
    refine ⟨fun s hs ↦ ?_, mapsTo_univ _ _⟩
    have hηd' : ∀ t ∈ J, HasDerivAt η (matToPlanarCLM !![-(1 : ℝ), -1; 1, -1] (η t)) t :=
      fun t ht ↦ by
        have hd1 : HasDerivAt (fun u ↦ (η u).1)
            ((matToPlanarCLM !![-(1 : ℝ), -1; 1, -1]) (η t)).1 t :=
          (hasFDerivAt_fst.comp_hasDerivAt t (hηd t ht)).congr_deriv
            (by simp only [ContinuousLinearMap.coe_fst', matToPlanarCLM_apply, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              stdAttractingFocusField_apply]; ring)
        have hd2 : HasDerivAt (fun u ↦ (η u).2)
            ((matToPlanarCLM !![-(1 : ℝ), -1; 1, -1]) (η t)).2 t :=
          (hasFDerivAt_snd.comp_hasDerivAt t (hηd t ht)).congr_deriv
            (by simp only [ContinuousLinearMap.coe_snd', matToPlanarCLM_apply, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              stdAttractingFocusField_apply]; ring)
        rw [show η = fun u ↦ ((η u).1, (η u).2) from funext fun _ ↦ rfl]
        exact hd1.prodMk hd2
    have hd := hasDerivAt_radScale_focus (α := q') hJ_open hJ_conv hs hηd'
    have hc : (1 : ℝ) + 2 * (1 : ℝ) * q' = k := by dsimp [q']; ring
    rw [hc] at hd
    exact hd

private lemma focus_or_center_matrix_conj (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdisc : M.trace ^ 2 - 4 * M.det < 0) :
    let α := M.trace / 2
    let β := Real.sqrt (4 * M.det - M.trace ^ 2) / 2
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧ 0 < β ∧
      M * P = P * !![α, -β; β, α] := by
  intro α β
  have hMtr : M 0 0 + M 1 1 = M.trace := (Matrix.trace_fin_two M).symm
  have hMdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = M.det := (Matrix.det_fin_two M).symm
  have hpos : 0 < 4 * M.det - M.trace ^ 2 := by linarith
  have hβ_pos : 0 < β := half_pos (Real.sqrt_pos.mpr hpos)
  have hsqrt_sq : Real.sqrt (4 * M.det - M.trace ^ 2) ^ 2 = 4 * M.det - M.trace ^ 2 :=
    Real.sq_sqrt hpos.le
  have h01 : M 0 1 ≠ 0 := by
    intro h0
    have h1 : (M 0 0 - M 1 1) ^ 2 = M.trace ^ 2 - 4 * M.det := by
      linear_combination (M 0 0 + M 1 1 + M.trace) * hMtr - 4 * hMdet - 4 * h0 * M 1 0
    nlinarith [sq_nonneg (M 0 0 - M 1 1)]
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![M 0 1, 0; α - M 0 0, -β]
  refine ⟨P, ?_, hβ_pos, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hne : -(M 0 1 * β) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h01 hβ_pos.ne')
    simpa [mul_neg] using hne
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, α, β, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination -hMdet + (1 / 4 : ℝ) * hsqrt_sq + (1 / 2 : ℝ) * M.trace * hMtr
    · linear_combination -(Real.sqrt (4 * M.det - M.trace ^ 2) / 2) * hMtr

private lemma attractingFocus_matrix_equiv_stdAttractingFocus {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : M.trace ^ 2 - 4 * M.det < 0) (htr : M.trace < 0) :
    LocallyTopologicallyEquivalentAt (matToPlanarCLM M) 0 stdAttractingFocusField 0 := by
  let α := M.trace / 2
  let β := Real.sqrt (4 * M.det - M.trace ^ 2) / 2
  obtain ⟨P, hPdet, hβ_pos, hMP⟩ := focus_or_center_matrix_conj M hdisc
  have hsqrt_ne : Real.sqrt (4 * M.det - M.trace ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith)).ne'
  let k := -α / β
  have hk_pos : 0 < k := div_pos (neg_pos.mpr (by dsimp [α]; linarith)) hβ_pos
  have hlin : LocallyTopologicallyEquivalentAt (matToPlanarCLM M) 0
      (matToPlanarCLM !![-k, -1; 1, -k]) 0 := by
    refine locallyTopologicallyEquivalentAt_of_linearConj _ _
      (linearEquivOfDetNeZero P hPdet).symm hβ_pos fun v ↦ ?_
    have h1 := linearConj_symm_of_matrix_eq M !![α, -β; β, α] P hPdet hMP v
    rw [h1]
    dsimp only [k, α, β]
    ext <;> simp only [matToPlanarCLM_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      div_eq_mul_inv] <;> field_simp [hsqrt_ne]
  exact hlin.trans (focus_attracting_equiv_stdAttractingFocus hk_pos)

/-- A hyperbolic saddle `V` at `x₀` has a topological saddle phase portrait at `x₀`. -/
theorem isSaddlePortraitAt_of_isHyperbolicSaddleAt
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} (h : IsHyperbolicSaddleAt V x₀) :
    IsSaddlePortraitAt V x₀ := by
  rcases h with ⟨hV0, hV, hdet⟩
  set M := planarDerivMatrix V x₀
  have hdisc : 0 < M.trace ^ 2 - 4 * M.det := by nlinarith [sq_nonneg M.trace]
  let lam₁ := (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
  let lam₂ := (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
  have hsq : Real.sqrt (M.trace ^ 2 - 4 * M.det) ^ 2 = M.trace ^ 2 - 4 * M.det :=
    Real.sq_sqrt hdisc.le
  have hprod : lam₁ * lam₂ = M.det := by dsimp [lam₁, lam₂]; linear_combination -(1 / 4 : ℝ) * hsq
  have hlt : lam₂ < lam₁ := by
    have : 0 < Real.sqrt (M.trace ^ 2 - 4 * M.det) := Real.sqrt_pos.mpr hdisc
    dsimp [lam₁, lam₂]; linarith
  have hlam₁_pos : 0 < lam₁ := by nlinarith
  have hlam₂_neg : lam₂ < 0 := by nlinarith
  obtain ⟨P, hPdet, hMP⟩ := exists_diag_matrix_conj hdisc
  have hhg := locallyTopologicallyEquivalentAt_fderiv_of_contDiffAt hV0 hV
    (charpoly_roots_re_ne_zero_of_det_trace (Or.inl hdet))
  have hlin : LocallyTopologicallyEquivalentAt (fderiv ℝ V x₀) 0
      (matToPlanarCLM (Matrix.diagonal ![lam₁, lam₂])) 0 := by
    rw [fderiv_eq_matToPlanarCLM]
    refine locallyTopologicallyEquivalentAt_of_linearConj _ _
      (linearEquivOfDetNeZero P hPdet).symm one_pos fun v ↦ ?_
    rw [one_smul]
    exact linearConj_symm_of_matrix_eq M (Matrix.diagonal ![lam₁, lam₂]) P hPdet hMP v
  exact (hhg.trans hlin).trans (diag_saddle_equiv_stdSaddle hlam₁_pos hlam₂_neg)

/-- An attracting node `V` at `x₀` has an attracting topological node portrait at `x₀`. -/
theorem isAttractingNodePortraitAt_of_isAttractingNodeAt
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} (h : IsAttractingNodeAt V x₀) :
    IsAttractingNodePortraitAt V x₀ := by
  rcases h with ⟨hV0, hV, hdet, hdisc, htr⟩
  have hhg := locallyTopologicallyEquivalentAt_fderiv_of_contDiffAt hV0 hV
    (charpoly_roots_re_ne_zero_of_det_trace (Or.inr ⟨hdet, htr.ne⟩))
  rw [fderiv_eq_matToPlanarCLM] at hhg
  exact hhg.trans (attractingNode_matrix_equiv_stdAttractingNode hdet hdisc htr)

private lemma locallyTopologicallyEquivalentAt_neg
    {V₁ V₂ : (ℝ × ℝ) → (ℝ × ℝ)} {x₁ x₂ : ℝ × ℝ}
    (h : LocallyTopologicallyEquivalentAt (fun x ↦ -V₁ x) x₁ (fun x ↦ -V₂ x) x₂) :
    LocallyTopologicallyEquivalentAt V₁ x₁ V₂ x₂ := by
  rcases h with ⟨U₁, U₂, φ, τ, hU₁, hU₂, hx₁, hx₂, hφx, hφU, hτ, hτ0, hfwd, hbwd⟩
  let τ' : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (τ.trans (Homeomorph.neg ℝ))
  have hτ' : StrictMono τ' := fun a b hab ↦ neg_lt_neg (hτ (neg_lt_neg hab))
  have hτ'0 : τ' 0 = 0 := by
    change -(τ (-0)) = 0
    rw [neg_zero, hτ0, neg_zero]
  refine ⟨U₁, U₂, φ, τ', hU₁, hU₂, hx₁, hx₂, hφx, hφU, hτ', hτ'0, ?_, ?_⟩
  · intro I γ ⟨hI_open, hI_conv⟩ ⟨hγd, hγU⟩
    let I' : Set ℝ := Neg.neg ⁻¹' I
    have hI' : IsOpen I' ∧ Convex ℝ I' :=
      ⟨hI_open.preimage continuous_neg, fun a ha b hb u v hu hv huv ↦ by
        change -((u • a + v • b)) ∈ I
        rw [neg_add, ← smul_neg, ← smul_neg]
        exact hI_conv ha hb hu hv huv⟩
    let γ' : ℝ → ℝ × ℝ := fun u ↦ γ (-u)
    have hγ'd : ∀ t ∈ I', HasDerivAt γ' (-V₁ (γ' t)) t := fun t ht ↦
      ((hγd (-t) ht).scomp t (hasDerivAt_id t).neg).congr_deriv (by simp [γ'])
    obtain ⟨h1, h2⟩ := hfwd I' γ' hI' ⟨hγ'd, fun t ht ↦ hγU ht⟩
    have himg : τ' '' I = Neg.neg ⁻¹' (τ '' I') := by
      ext s
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨-t, by simpa [I'] using ht, by simp [τ']⟩
      · rintro ⟨u, hu, hsu⟩
        refine ⟨-u, by simpa [I'] using hu, ?_⟩
        change -(τ (-(-u))) = s
        rw [neg_neg, hsu, neg_neg]
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rw [himg] at hs
      have hd := h1 (-s) hs
      have hcomp : HasDerivAt (fun x ↦ φ (γ' (τ.symm (-x)))) (V₂ (φ (γ' (τ.symm (-s))))) s :=
        (hd.scomp s (hasDerivAt_id s).neg).congr_deriv (by simp)
      have hfun : (fun x ↦ φ (γ' (τ.symm (-x)))) = fun u ↦ φ (γ (τ'.symm u)) :=
        funext fun x ↦ by simp [γ', τ']
      have harg : τ.symm (-s) = -τ'.symm s := by simp [τ']
      rw [hfun] at hcomp
      convert hcomp using 2
      simp [γ', harg]
    · rw [himg] at hs
      have h2' := h2 hs
      dsimp only at h2'
      have hval : φ (γ' (τ.symm (-s))) = φ (γ (τ'.symm s)) := by simp [γ', τ']
      rwa [hval] at h2'
  · intro J η ⟨hJ_open, hJ_conv⟩ ⟨hηd, hηU⟩
    let J' : Set ℝ := Neg.neg ⁻¹' J
    have hJ' : IsOpen J' ∧ Convex ℝ J' :=
      ⟨hJ_open.preimage continuous_neg, fun a ha b hb u v hu hv huv ↦ by
        change -((u • a + v • b)) ∈ J
        rw [neg_add, ← smul_neg, ← smul_neg]
        exact hJ_conv ha hb hu hv huv⟩
    let η' : ℝ → ℝ × ℝ := fun u ↦ η (-u)
    have hη'd : ∀ t ∈ J', HasDerivAt η' (-V₂ (η' t)) t := fun t ht ↦
      ((hηd (-t) ht).scomp t (hasDerivAt_id t).neg).congr_deriv (by simp [η'])
    obtain ⟨h1, h2⟩ := hbwd J' η' hJ' ⟨hη'd, fun t ht ↦ hηU ht⟩
    have himg : τ'.symm '' J = Neg.neg ⁻¹' (τ.symm '' J') := by
      ext s
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨-t, by simpa [J'] using ht, by simp [τ']⟩
      · rintro ⟨u, hu, hsu⟩
        refine ⟨-u, by simpa [J'] using hu, ?_⟩
        change -(τ.symm (-(-u))) = s
        rw [neg_neg, hsu, neg_neg]
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rw [himg] at hs
      have hd := h1 (-s) hs
      have hcomp : HasDerivAt (fun x ↦ φ.symm (η' (τ (-x)))) (V₁ (φ.symm (η' (τ (-s))))) s :=
        (hd.scomp s (hasDerivAt_id s).neg).congr_deriv (by simp)
      have hfun : (fun x ↦ φ.symm (η' (τ (-x)))) = fun u ↦ φ.symm (η (τ' u)) :=
        funext fun x ↦ by simp [η', τ']
      have harg : τ (-s) = -τ' s := by simp [τ']
      rw [hfun] at hcomp
      convert hcomp using 2
      simp [η', harg]
    · rw [himg] at hs
      have h2' := h2 hs
      dsimp only at h2'
      have hval : φ.symm (η' (τ (-s))) = φ.symm (η (τ' s)) := by simp [η', τ']
      rwa [hval] at h2'

private lemma planarDerivMatrix_neg (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    planarDerivMatrix (fun x ↦ -V x) x₀ = -planarDerivMatrix V x₀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarDerivMatrix_def]

private lemma neg_stdRepellingNodeField :
    (fun x ↦ -stdRepellingNodeField x) = stdAttractingNodeField := by
  ext ⟨x, y⟩ <;> simp

private lemma neg_stdRepellingFocusField_equiv :
    LocallyTopologicallyEquivalentAt (fun x ↦ -stdRepellingFocusField x) 0
      stdAttractingFocusField 0 := by
  have heq1 : (fun x ↦ -stdRepellingFocusField x) =
      (matToPlanarCLM !![(-1 : ℝ), 1; -1, -1] : (ℝ × ℝ) → (ℝ × ℝ)) := by
    ext ⟨x, y⟩ <;> simp <;> ring
  have heq2 : (stdAttractingFocusField : (ℝ × ℝ) → (ℝ × ℝ)) =
      (matToPlanarCLM !![(-1 : ℝ), -1; 1, -1] : (ℝ × ℝ) → (ℝ × ℝ)) := by
    ext ⟨x, y⟩ <;> simp <;> ring
  rw [heq1, heq2]
  have hPdet : (!![(1 : ℝ), 0; 0, -1]).det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num
  refine locallyTopologicallyEquivalentAt_of_linearConj _ _
    (linearEquivOfDetNeZero !![1, 0; 0, -1] hPdet).symm one_pos fun v ↦ ?_
  rw [one_smul]
  refine linearConj_symm_of_matrix_eq _ _ _ hPdet ?_ v
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- A repelling node `V` at `x₀` has a repelling topological node portrait at `x₀`. -/
theorem isRepellingNodePortraitAt_of_isRepellingNodeAt
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} (h : IsRepellingNodeAt V x₀) :
    IsRepellingNodePortraitAt V x₀ := by
  rcases h with ⟨hV0, hV, hdet, hdisc, htr⟩
  have hneg : IsAttractingNodeAt (fun x ↦ -V x) x₀ := by
    refine ⟨by simp [hV0], hV.neg, ?_, ?_, ?_⟩ <;> rw [planarDerivMatrix_neg]
    · simpa [Matrix.det_neg] using hdet
    · simpa [Matrix.trace_neg, Matrix.det_neg] using hdisc
    · simpa [Matrix.trace_neg] using htr
  have hport : LocallyTopologicallyEquivalentAt (fun x ↦ -V x) x₀
      (fun x ↦ -stdRepellingNodeField x) 0 := by
    rw [neg_stdRepellingNodeField]
    exact isAttractingNodePortraitAt_of_isAttractingNodeAt hneg
  exact locallyTopologicallyEquivalentAt_neg hport

/-- An attracting focus `V` at `x₀` has an attracting topological focus portrait at `x₀`. -/
theorem isAttractingFocusPortraitAt_of_isAttractingFocusAt
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} (h : IsAttractingFocusAt V x₀) :
    IsAttractingFocusPortraitAt V x₀ := by
  rcases h with ⟨hV0, hV, hdet, hdisc, htr⟩
  have hhg := locallyTopologicallyEquivalentAt_fderiv_of_contDiffAt hV0 hV
    (charpoly_roots_re_ne_zero_of_det_trace (Or.inr ⟨hdet, htr.ne⟩))
  rw [fderiv_eq_matToPlanarCLM] at hhg
  exact hhg.trans (attractingFocus_matrix_equiv_stdAttractingFocus hdisc htr)

/-- A repelling focus `V` at `x₀` has a repelling topological focus portrait at `x₀`. -/
theorem isRepellingFocusPortraitAt_of_isRepellingFocusAt
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} (h : IsRepellingFocusAt V x₀) :
    IsRepellingFocusPortraitAt V x₀ := by
  rcases h with ⟨hV0, hV, hdet, hdisc, htr⟩
  have hneg : IsAttractingFocusAt (fun x ↦ -V x) x₀ := by
    refine ⟨by simp [hV0], hV.neg, ?_, ?_, ?_⟩ <;> rw [planarDerivMatrix_neg]
    · simpa [Matrix.det_neg] using hdet
    · simpa [Matrix.trace_neg, Matrix.det_neg] using hdisc
    · simpa [Matrix.trace_neg] using htr
  have hport : LocallyTopologicallyEquivalentAt (fun x ↦ -V x) x₀
      (fun x ↦ -stdRepellingFocusField x) 0 :=
    (isAttractingFocusPortraitAt_of_isAttractingFocusAt hneg).trans
      neg_stdRepellingFocusField_equiv.symm
  exact locallyTopologicallyEquivalentAt_neg hport

/-- The linearization `fderiv ℝ V x₀` at a linear center is topologically equivalent at `0` to
`stdCenterField`. -/
theorem linearCenter_fderiv_equiv_stdCenter
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} (h : IsLinearCenterAt V x₀) :
    LocallyTopologicallyEquivalentAt (fderiv ℝ V x₀) 0 stdCenterField 0 := by
  rcases h with ⟨_, _, hdet, htr⟩
  set M := planarDerivMatrix V x₀
  have hdisc : M.trace ^ 2 - 4 * M.det < 0 := by rw [htr]; linarith
  obtain ⟨P, hPdet, hβ_pos, hMP⟩ := focus_or_center_matrix_conj M hdisc
  have heq_center : (stdCenterField : (ℝ × ℝ) → (ℝ × ℝ)) =
      (matToPlanarCLM !![(0 : ℝ), -1; 1, 0] : (ℝ × ℝ) → (ℝ × ℝ)) := by
    ext ⟨x, y⟩ <;> simp
  rw [fderiv_eq_matToPlanarCLM, heq_center]
  refine locallyTopologicallyEquivalentAt_of_linearConj
    (matToPlanarCLM M) (matToPlanarCLM !![(0 : ℝ), -1; 1, 0])
    (linearEquivOfDetNeZero P hPdet).symm hβ_pos fun v ↦ ?_
  have h1 := linearConj_symm_of_matrix_eq M
    !![M.trace / 2, -(Real.sqrt (4 * M.det - M.trace ^ 2) / 2);
       Real.sqrt (4 * M.det - M.trace ^ 2) / 2, M.trace / 2] P hPdet hMP v
  rw [h1]
  ext <;> simp only [matToPlanarCLM_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    htr] <;> ring

/-- **Planar hyperbolic singular point and linear center classification**: classifies planar
equilibria into topological saddles, attracting/repelling nodes, attracting/repelling foci, and
linear centers from the trace and determinant of the Jacobian matrix. -/
theorem hyperbolic_singular_point_classification
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} :
    (IsHyperbolicSaddleAt V x₀ → IsSaddlePortraitAt V x₀) ∧
    (IsAttractingNodeAt V x₀ → IsAttractingNodePortraitAt V x₀) ∧
    (IsRepellingNodeAt V x₀ → IsRepellingNodePortraitAt V x₀) ∧
    (IsAttractingFocusAt V x₀ → IsAttractingFocusPortraitAt V x₀) ∧
    (IsRepellingFocusAt V x₀ → IsRepellingFocusPortraitAt V x₀) ∧
    (IsLinearCenterAt V x₀ →
      LocallyTopologicallyEquivalentAt (fderiv ℝ V x₀) 0 stdCenterField 0) :=
  ⟨isSaddlePortraitAt_of_isHyperbolicSaddleAt,
   isAttractingNodePortraitAt_of_isAttractingNodeAt,
   isRepellingNodePortraitAt_of_isRepellingNodeAt,
   isAttractingFocusPortraitAt_of_isAttractingFocusAt,
   isRepellingFocusPortraitAt_of_isRepellingFocusAt,
   linearCenter_fderiv_equiv_stdCenter⟩

/-- Trace-determinant form of the planar hyperbolic singular point classification. -/
theorem hyperbolic_singular_point_classification_of_trace_det
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hV0 : V x₀ = 0) (hV : ContDiffAt ℝ 1 V x₀) :
    ((planarDerivMatrix V x₀).det < 0 → IsSaddlePortraitAt V x₀) ∧
    (0 < (planarDerivMatrix V x₀).det ∧
      0 ≤ (planarDerivMatrix V x₀).trace ^ 2 - 4 * (planarDerivMatrix V x₀).det ∧
      (planarDerivMatrix V x₀).trace < 0 → IsAttractingNodePortraitAt V x₀) ∧
    (0 < (planarDerivMatrix V x₀).det ∧
      0 ≤ (planarDerivMatrix V x₀).trace ^ 2 - 4 * (planarDerivMatrix V x₀).det ∧
      0 < (planarDerivMatrix V x₀).trace → IsRepellingNodePortraitAt V x₀) ∧
    (0 < (planarDerivMatrix V x₀).det ∧
      (planarDerivMatrix V x₀).trace ^ 2 - 4 * (planarDerivMatrix V x₀).det < 0 ∧
      (planarDerivMatrix V x₀).trace < 0 → IsAttractingFocusPortraitAt V x₀) ∧
    (0 < (planarDerivMatrix V x₀).det ∧
      (planarDerivMatrix V x₀).trace ^ 2 - 4 * (planarDerivMatrix V x₀).det < 0 ∧
      0 < (planarDerivMatrix V x₀).trace → IsRepellingFocusPortraitAt V x₀) :=
  ⟨fun h ↦ isSaddlePortraitAt_of_isHyperbolicSaddleAt ⟨hV0, hV, h⟩,
   fun ⟨h1, h2, h3⟩ ↦ isAttractingNodePortraitAt_of_isAttractingNodeAt ⟨hV0, hV, h1, h2, h3⟩,
   fun ⟨h1, h2, h3⟩ ↦ isRepellingNodePortraitAt_of_isRepellingNodeAt ⟨hV0, hV, h1, h2, h3⟩,
   fun ⟨h1, h2, h3⟩ ↦ isAttractingFocusPortraitAt_of_isAttractingFocusAt ⟨hV0, hV, h1, h2, h3⟩,
   fun ⟨h1, h2, h3⟩ ↦ isRepellingFocusPortraitAt_of_isRepellingFocusAt ⟨hV0, hV, h1, h2, h3⟩⟩

end Dynamics

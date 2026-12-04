module

public import PaperLib.NumericalAnalysis.FiniteElement.PolyhedralBrambleHilbert.DyadicTraceStep
public import PaperLib.NumericalAnalysis.FiniteElement.PolyhedralBrambleHilbert.IntegerBounds
public import PaperLib.NumericalAnalysis.FiniteElement.PolyhedralBrambleHilbert.PositiveFractionalTaylor

import PaperLib.NumericalAnalysis.PolyhedralFEM.FractionalTrace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Mesh-Uniform Fractional Polyhedral Bramble--Hilbert Bounds

Establishes mesh-uniform fractional-order approximation and face trace estimates in three spatial
dimensions for the ball-averaged Taylor polynomial `ballAvgTaylorPoly` and the cellwise $L^2(K)$
orthogonal polynomial projection `PolyhedralMesh.cellL2Proj` on shape-regular conforming
polyhedral meshes under standard Lean axioms. All constants depend solely on the shape-regularity
parameter `ρ`, polynomial degree `m`, and Sobolev order `σ` or `t`, quantified uniformly before
the domain `Ω` and polyhedral mesh `M : PolyhedralMesh 3 Ω`.

## Main results

* `PaperLib.NumericalAnalysis.FiniteElement.exists_ballAvgTaylorPoly_zero_face_trace_bound`:
  mesh-uniform $H^\sigma(K)$ ($\sigma \in (1/2, 1)$) face trace estimate for `ballAvgTaylorPoly 0`.
* `PaperLib.NumericalAnalysis.FiniteElement.exists_cellL2Proj_zero_frac_bound`: mesh-uniform
  combined cell $L^2(K)$ and face $L^2(e)$ trace $H^\sigma(K)$ ($\sigma \in (1/2, 1)$)
  approximation estimate for `PolyhedralMesh.cellL2Proj`.
* `PaperLib.NumericalAnalysis.FiniteElement.exists_cellL2Proj_fractional_bound`: mesh-uniform
  fractional polyhedral Bramble--Hilbert $L^2(K)$, $H^1(K)$, and face trace approximation estimate
  for `PolyhedralMesh.cellL2Proj` across all Sobolev orders `t ∈ (1/2, m + 1]`.

## References

* [V. I. Bogachev, *Measure Theory, Vol. I*][bogachev2007] (2007), Springer-Verlag, Berlin,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [L. C. Evans and R. F. Gariepy, *Measure theory and fine properties of
  functions*][lawrenceronald2025] (2025), CRC Press, Boca Raton, FL, doi:10.1201/9781003583004, ISBN
  978-1-032-94644-3, Zbl 1569.28001.

## Tags

finite element, Bramble-Hilbert, fractional Sobolev space, polyhedral mesh, trace inequality
-/

public section

noncomputable section

namespace PaperLib.NumericalAnalysis.FiniteElement

open Bornology Filter MeasureTheory Metric Module NumericalAnalysis.PolyhedralFEM Set TauCeti
  TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-- Mesh-uniform $H^\sigma(K)$ ($\sigma \in (1/2, 1)$) face trace approximation bound for the
zero-order ball-averaged Taylor polynomial `ballAvgTaylorPoly 0` on three-dimensional conforming
polyhedral meshes, with constant `C_tr > 0` independent of `Ω` and `M`. -/
theorem exists_ballAvgTaylorPoly_zero_face_trace_bound
    {ρ : ℝ} (hρ : 0 < ρ) {σ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) :
    ∃ C_tr > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
      (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ e ∈ M.cellFaces K,
      ∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 1 u →
        M.cellDiam K *
          ∫ y in M.face e,
            (u y - ballAvgTaylorPoly 0 xK (ρ * M.cellDiam K) u y) ^ 2 ∂μHE[2] ≤
        C_tr * M.cellDiam K ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
  obtain ⟨C_tel, hC_tel, htel⟩ := exists_dyadicTraceBallAvg_telescoping_le hρ hσ0 hσ1
  refine ⟨2 * C_tel, by positivity, fun {Ω} M K xK hball e he u hu ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin 3)
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let rB := ρ * hK
  let m_j := fun n z ↦ dyadicTraceBallAvg xK rB u n z
  have hm_contOn : ∀ n : ℕ, ContinuousOn (m_j n) (M.face e) := fun n ↦
    continuousOn_dyadicTraceBallAvg M hρ K xK hball he hu n
  have hface_int : ∀ {f : E → ℝ}, ContinuousOn f (M.face e) →
      IntegrableOn f (M.face e) (μHE[2]) := fun {f} hf ↦
    let ⟨C, hC⟩ := (M.isCompact_face e).exists_bound_of_continuousOn hf
    have _ : IsFiniteMeasure (μHE[2].restrict (M.face e)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact M.euclideanHausdorffMeasure_face_lt_top e⟩
    Integrable.of_bound (hf.aestronglyMeasurable (M.measurableSet_face e)) C
      ((ae_restrict_mem (M.measurableSet_face e)).mono hC)
  have hlimit : hK * ∫ y in M.face e, (u y - m_j 0 y) ^ 2 ∂μHE[2] ≤
      2 * C_tel * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let M_e : ℝ := 2 * hK * (μHE[2]).real (M.face e) + 1
    have hMe_pos : 0 < M_e := by dsimp [M_e]; positivity
    let ε : ℝ := Real.sqrt (η / M_e)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hη hMe_pos)
    obtain ⟨N, hunif_N⟩ := exists_nat_abs_sub_dyadicTraceBallAvg_le M hρ K xK hball he hu hε_pos
    have hint_u0 : IntegrableOn (fun y : E ↦ (u y - m_j 0 y) ^ 2) (M.face e) (μHE[2]) :=
      hface_int ((hu.continuous.continuousOn.sub (hm_contOn 0)).pow 2)
    have hint_uN : IntegrableOn (fun y : E ↦ (u y - m_j N y) ^ 2) (M.face e) (μHE[2]) :=
      hface_int ((hu.continuous.continuousOn.sub (hm_contOn N)).pow 2)
    have hint_N0 : IntegrableOn (fun y : E ↦ (m_j N y - m_j 0 y) ^ 2) (M.face e) (μHE[2]) :=
      hface_int (((hm_contOn N).sub (hm_contOn 0)).pow 2)
    have htri : ∫ y in M.face e, (u y - m_j 0 y) ^ 2 ∂μHE[2] ≤
        2 * ∫ y in M.face e, (u y - m_j N y) ^ 2 ∂μHE[2] +
          2 * ∫ y in M.face e, (m_j N y - m_j 0 y) ^ 2 ∂μHE[2] := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_uN.const_mul 2) (hint_N0.const_mul 2)]
      refine setIntegral_mono_on hint_u0
        ((hint_uN.const_mul 2).add (hint_N0.const_mul 2)) (M.measurableSet_face e) fun y _ ↦ ?_
      nlinarith [sq_nonneg ((u y - m_j N y) - (m_j N y - m_j 0 y))]
    have huN_le : ∫ y in M.face e, (u y - m_j N y) ^ 2 ∂μHE[2] ≤
        (μHE[2]).real (M.face e) * ε ^ 2 := by
      calc ∫ y in M.face e, (u y - m_j N y) ^ 2 ∂μHE[2]
          ≤ ∫ _y in M.face e, ε ^ 2 ∂μHE[2] := by
            refine setIntegral_mono_on hint_uN
              (integrableOn_const (hs := (M.euclideanHausdorffMeasure_face_lt_top e).ne))
              (M.measurableSet_face e) fun y hy ↦ ?_
            have h1 : |u y - m_j N y| ≤ ε := hunif_N y hy
            calc (u y - m_j N y) ^ 2 = |u y - m_j N y| ^ 2 := (sq_abs _).symm
              _ ≤ ε ^ 2 := by gcongr
        _ = (μHE[2]).real (M.face e) * ε ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    have hη_le : 2 * hK * ((μHE[2]).real (M.face e) * ε ^ 2) ≤ η := by
      have hε_sq : ε ^ 2 = η / M_e := Real.sq_sqrt (div_nonneg hη.le hMe_pos.le)
      rw [hε_sq]
      calc 2 * hK * ((μHE[2]).real (M.face e) * (η / M_e))
          = (2 * hK * (μHE[2]).real (M.face e)) * (η / M_e) := by ring
        _ ≤ M_e * (η / M_e) := by gcongr; dsimp [M_e]; linarith
        _ = η := mul_div_cancel₀ η hMe_pos.ne'
    have htel_N := htel M K xK hball e he u hu N
    calc hK * ∫ y in M.face e, (u y - m_j 0 y) ^ 2 ∂μHE[2]
        ≤ hK * ((2 * ∫ y in M.face e, (u y - m_j N y) ^ 2 ∂μHE[2]) +
            (2 * ∫ y in M.face e, (m_j N y - m_j 0 y) ^ 2 ∂μHE[2])) :=
          mul_le_mul_of_nonneg_left htri hhK.le
      _ = (2 * hK * ∫ y in M.face e, (u y - m_j N y) ^ 2 ∂μHE[2]) +
            (2 * (hK * ∫ y in M.face e, (m_j N y - m_j 0 y) ^ 2 ∂μHE[2])) := by ring
      _ ≤ 2 * hK * ((μHE[2]).real (M.face e) * ε ^ 2) +
            2 * (C_tel * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u) :=
          add_le_add (mul_le_mul_of_nonneg_left huN_le (by positivity))
            (mul_le_mul_of_nonneg_left htel_N (by norm_num))
      _ ≤ η + 2 * C_tel * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by linarith
      _ = 2 * C_tel * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u + η := by ring
  dsimp only [m_j, rB, hK] at hlimit
  simp_rw [dyadicTraceBallAvg_zero] at hlimit
  exact hlimit

/-- Mesh-uniform combined cell $L^2(K)$ and face $L^2(e)$ trace $H^\sigma(K)$ ($\sigma \in
(1/2, 1)$) approximation bound for `PolyhedralMesh.cellL2Proj` in three dimensions, with constant
`C_zero > 0` independent of `Ω` and `M`. -/
theorem exists_cellL2Proj_zero_frac_bound
    {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) {σ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) :
    ∃ C_zero > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
      (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ e ∈ M.cellFaces K,
      ∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 1 u →
        (∫ x in M.cell K, (u x - (M.cellL2Proj m K u).1 x) ^ 2) +
          M.cellDiam K *
            ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2] ≤
        C_zero * M.cellDiam K ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
  let E := EuclideanSpace ℝ (Fin 3)
  let C_l2 := (volume.real (Metric.ball (0 : E) 1))⁻¹ * ρ⁻¹ ^ 3
  let C_face := 4 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  obtain ⟨C_tr, hC_tr, htr_bound⟩ := exists_ballAvgTaylorPoly_zero_face_trace_bound hρ hσ0 hσ1
  obtain ⟨C_sup, hC_sup, hsup_bound⟩ :=
    PolyhedralMesh.exists_polyFunSubmodule_supNormOn_sq_le 3 hρ m
  have hω₃_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hω₂_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  let C_zero := C_l2 + 2 * C_tr + 8 * C_face * C_sup * C_l2
  refine ⟨C_zero, by positivity, fun {Ω} M K xK hball e he u hu ↦ ?_⟩
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let P₀ := ballAvgTaylorPoly 0 xK (ρ * hK) u
  have hP₀_mem : P₀ ∈ Module.polyFunSubmodule E m :=
    Module.polyFunSubmodule_mono (Nat.zero_le m)
      (ballAvgTaylorPoly_mem_polyFunSubmodule 0 xK (ρ * hK) (hu.of_le (by norm_num)))
  have hmeas_K_lt : volume (M.cell K) < ⊤ :=
    (measure_mono subset_closure).trans_lt (M.isCompact_closure_cell K).measure_lt_top
  have hfin_K : IsFiniteMeasure (volume.restrict (M.cell K)) := ⟨by simpa using hmeas_K_lt⟩
  have hu_memLp : MemLp u 2 (volume.restrict (M.cell K)) := by
    obtain ⟨C, hC⟩ := (M.isCompact_closure_cell K).exists_bound_of_continuousOn
      hu.continuous.continuousOn
    exact MemLp.of_bound hu.continuous.aestronglyMeasurable (max C 0)
      ((ae_restrict_mem (M.measurableSet_cell K)).mono fun x hx ↦
        (hC x (subset_closure hx)).trans (le_max_left _ _))
  have hl2_P₀ : ∫ x in M.cell K, (u x - P₀ x) ^ 2 ≤
      C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u :=
    M.ballAvgTaylorPoly_zero_l2_le hρ K xK hball (by linarith) hσ1 hu
  have hl2_Q : ∫ x in M.cell K, (u x - (M.cellL2Proj m K u).1 x) ^ 2 ≤
      C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u :=
    (M.setIntegral_sub_cellL2Proj_sq_le_of_mem m K hu_memLp hP₀_mem).trans hl2_P₀
  let q := (M.cellL2Proj m K u).1 - P₀
  have hq_mem : q ∈ Module.polyFunSubmodule E m :=
    Submodule.sub_mem _ (M.cellL2Proj m K u).2 hP₀_mem
  have hq_cont : Continuous q :=
    (_root_.FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hq_mem).1.continuous
  have hP₀_cont : Continuous P₀ :=
    (_root_.FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hP₀_mem).1.continuous
  have hQ_cont : Continuous (M.cellL2Proj m K u).1 :=
    (_root_.FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (M.cellL2Proj m K u).2).1.continuous
  have hq_l2 : ∫ x in M.cell K, (q x) ^ 2 ≤
      4 * C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
    have hint_q : IntegrableOn (fun x : E ↦ (q x) ^ 2) (M.cell K) :=
      M.integrableOn_cell_of_continuous K (hq_cont.pow 2)
    have hint_uQ : IntegrableOn (fun x : E ↦ (u x - (M.cellL2Proj m K u).1 x) ^ 2) (M.cell K) :=
      M.integrableOn_cell_of_continuous K ((hu.continuous.sub hQ_cont).pow 2)
    have hint_uP : IntegrableOn (fun x : E ↦ (u x - P₀ x) ^ 2) (M.cell K) :=
      M.integrableOn_cell_of_continuous K ((hu.continuous.sub hP₀_cont).pow 2)
    calc ∫ x in M.cell K, (q x) ^ 2
        ≤ ∫ x in M.cell K, (2 * (u x - (M.cellL2Proj m K u).1 x) ^ 2 + 2 * (u x - P₀ x) ^ 2) := by
          refine setIntegral_mono_on hint_q ((hint_uQ.const_mul 2).add (hint_uP.const_mul 2))
            (M.measurableSet_cell K) fun x _ ↦ ?_
          dsimp [q]; nlinarith [sq_nonneg ((u x - (M.cellL2Proj m K u).1 x) + (u x - P₀ x))]
      _ = (2 * ∫ x in M.cell K, (u x - (M.cellL2Proj m K u).1 x) ^ 2) +
            (2 * ∫ x in M.cell K, (u x - P₀ x) ^ 2) := by
          rw [integral_add (hint_uQ.const_mul 2) (hint_uP.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 4 * C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
          dsimp only [E] at *; linarith
  have he_sub_cb : M.face e ⊆ Metric.closedBall xK hK :=
    (M.face_subset_closure_cell he).trans (M.closure_cell_subset_closedBall hρ hball)
  have he_meas_le : (μHE[2]).real (M.face e) ≤ C_face * hK ^ 2 := by
    have heq : M.face e = M.face e ∩ Metric.closedBall xK hK :=
      (Set.inter_eq_left.mpr he_sub_cb).symm
    rw [heq]
    exact M.hausdorffMeasure_face_inter_closedBall_le e xK hhK.le
  have hface_int : ∀ {f : E → ℝ}, Continuous f →
      IntegrableOn f (M.face e) (μHE[2]) := fun {f} hf ↦
    let ⟨_, hC⟩ := (M.isCompact_face e).exists_bound_of_continuousOn hf.continuousOn
    Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top e).ne
      hf.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face e)).mono hC)
  have hint_qe : IntegrableOn (fun y : E ↦ (q y) ^ 2) (M.face e) (μHE[2]) :=
    hface_int (hq_cont.pow 2)
  have hq_trace : hK * ∫ y in M.face e, (q y) ^ 2 ∂μHE[2] ≤
      4 * C_face * C_sup * C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
    have hq_sup := hsup_bound M K xK hball q hq_mem
    have hbdd : BddAbove ((fun x ↦ |q x|) '' Metric.closedBall xK hK) :=
      ((isCompact_closedBall xK hK).image (continuous_abs.comp hq_cont)).bddAbove
    have hpt_q : ∀ y ∈ M.face e, (q y) ^ 2 ≤
        C_sup * hK⁻¹ ^ 3 * ∫ x in M.cell K, (q x) ^ 2 := fun y hy ↦ by
      have hy_cb := he_sub_cb hy
      have h1 : |q y| ≤ _root_.FiniteElement.supNormOn (Metric.closedBall xK hK) q :=
        _root_.FiniteElement.abs_apply_le_supNormOn hbdd hy_cb
      calc (q y) ^ 2 = |q y| ^ 2 := (sq_abs _).symm
        _ ≤ (_root_.FiniteElement.supNormOn (Metric.closedBall xK hK) q) ^ 2 := by gcongr
        _ ≤ C_sup * hK⁻¹ ^ 3 * ∫ x in M.cell K, (q x) ^ 2 := hq_sup
    have hint_q_nn : 0 ≤ ∫ x in M.cell K, (q x) ^ 2 :=
      setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _
    have hcancel : hK * ((C_face * hK ^ 2) * (C_sup * hK⁻¹ ^ 3)) = C_face * C_sup := by
      field_simp [hhK.ne']
    calc hK * ∫ y in M.face e, (q y) ^ 2 ∂μHE[2]
        ≤ hK * ∫ _y in M.face e, (C_sup * hK⁻¹ ^ 3 * ∫ x in M.cell K, (q x) ^ 2) ∂μHE[2] :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint_qe
              (integrableOn_const (hs := (M.euclideanHausdorffMeasure_face_lt_top e).ne))
              (M.measurableSet_face e) hpt_q) hhK.le
      _ = hK * ((μHE[2]).real (M.face e) * (C_sup * hK⁻¹ ^ 3 * ∫ x in M.cell K, (q x) ^ 2)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ hK * ((C_face * hK ^ 2) * (C_sup * hK⁻¹ ^ 3 * ∫ x in M.cell K, (q x) ^ 2)) := by
          gcongr
      _ = (hK * ((C_face * hK ^ 2) * (C_sup * hK⁻¹ ^ 3))) * ∫ x in M.cell K, (q x) ^ 2 := by ring
      _ = (C_face * C_sup) * ∫ x in M.cell K, (q x) ^ 2 := by rw [hcancel]
      _ ≤ (C_face * C_sup) * (4 * C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u) := by
          gcongr
      _ = 4 * C_face * C_sup * C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by ring
  have hint_uQe : IntegrableOn (fun y : E ↦ (u y - (M.cellL2Proj m K u).1 y) ^ 2)
      (M.face e) (μHE[2]) :=
    hface_int ((hu.continuous.sub hQ_cont).pow 2)
  have hint_uPe : IntegrableOn (fun y : E ↦ (u y - P₀ y) ^ 2) (M.face e) (μHE[2]) :=
    hface_int ((hu.continuous.sub hP₀_cont).pow 2)
  have htr_Q : hK * ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2] ≤
      (2 * C_tr + 8 * C_face * C_sup * C_l2) * hK ^ (2 * σ) *
        sobolevSlobodeckijSq σ (M.cell K) u := by
    calc hK * ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2]
        ≤ hK * ∫ y in M.face e, (2 * (u y - P₀ y) ^ 2 + 2 * (q y) ^ 2) ∂μHE[2] := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint_uQe ((hint_uPe.const_mul 2).add (hint_qe.const_mul 2))
              (M.measurableSet_face e) fun y _ ↦ ?_) hhK.le
          dsimp [q]; nlinarith [sq_nonneg ((u y - P₀ y) + ((M.cellL2Proj m K u).1 y - P₀ y))]
      _ = 2 * (hK * ∫ y in M.face e, (u y - P₀ y) ^ 2 ∂μHE[2]) +
            2 * (hK * ∫ y in M.face e, (q y) ^ 2 ∂μHE[2]) := by
          rw [integral_add (hint_uPe.const_mul 2) (hint_qe.const_mul 2),
            integral_const_mul, integral_const_mul]; ring
      _ ≤ 2 * (C_tr * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u) +
            2 * (4 * C_face * C_sup * C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u) :=
          add_le_add (mul_le_mul_of_nonneg_left (htr_bound M K xK hball e he u hu) zero_le_two)
            (mul_le_mul_of_nonneg_left hq_trace zero_le_two)
      _ = (2 * C_tr + 8 * C_face * C_sup * C_l2) * hK ^ (2 * σ) *
            sobolevSlobodeckijSq σ (M.cell K) u := by ring
  dsimp [C_zero]
  nlinarith [hl2_Q, htr_Q]

/-- **Mesh-uniform fractional-order polyhedral Bramble--Hilbert error bound** (`1/2 < t ≤ m + 1`):
for every shape-regularity parameter `ρ > 0`, polynomial degree `m`, and real Sobolev order
`1/2 < t ≤ m + 1`, there exists a constant `C_real > 0` depending only on `(ρ, m, t)` such that
for every domain `Ω ⊆ ℝ^3`, conforming polyhedral mesh `M : PolyhedralMesh 3 Ω`, cell `K`
containing `Metric.ball xK (ρ * M.cellDiam K)`, face `e ∈ M.cellFaces K`, and
`u ∈ C^{⌊t⌋₊ + 1}(ℝ^3)`, the cellwise `L^2(K)` polynomial projection `M.cellL2Proj m K u`
satisfies the combined `L^2(K)`, optional scaled `H^1(K)` (when `1 ≤ t`), and scaled face `L^2(e)`
trace error estimate at rate `h_K^{2t}` against `sobolevSeminormSq t (M.cell K) u`. -/
theorem exists_cellL2Proj_fractional_bound
    {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t ≤ (m : ℝ) + 1) :
    ∃ C_real > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
      (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ e ∈ M.cellFaces K,
      ∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ (Nat.floor t + 1) u →
        (∫ x in M.cell K, (u x - (M.cellL2Proj m K u).1 x) ^ 2) +
          (if (1 : ℝ) ≤ t then
            M.cellDiam K ^ 2 *
              ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - (M.cellL2Proj m K u).1 z) x‖ ^ 2
          else 0) +
          M.cellDiam K *
            ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2] ≤
        C_real * M.cellDiam K ^ (2 * t) * sobolevSeminormSq t (M.cell K) u := by
  let r₀ := Nat.floor t
  let σ := t - (r₀ : ℝ)
  have ht_nn : 0 ≤ t := by linarith
  have hσ_nn : 0 ≤ σ := sub_nonneg.mpr (Nat.floor_le ht_nn)
  have hσ_lt1 : σ < 1 := sub_lt_iff_lt_add.mpr (by simpa [add_comm] using Nat.lt_floor_add_one t)
  have ht_eq : t = (r₀ : ℝ) + σ := by dsimp [σ]; ring
  rcases eq_or_lt_of_le hσ_nn with hσ_zero | hσ_pos
  · have ht_nat : t = (r₀ : ℝ) := by linarith
    have hr₀_lo : 1 ≤ r₀ := by
      by_contra h0
      simp only [not_le, Nat.lt_one_iff] at h0
      rw [h0, Nat.cast_zero] at ht_nat
      linarith
    have hr₀_hi : r₀ ≤ m + 1 := by
      have : (r₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨C_int, hC_int, hint⟩ := exists_cellL2Proj_integer_bound 3 hρ m r₀ hr₀_lo hr₀_hi
    refine ⟨2 * C_int, by positivity, fun {Ω} M K xK hball e he u hu ↦ ?_⟩
    let hK := M.cellDiam K
    have hhK : 0 < hK := M.cellDiam_pos K
    have ht_ge1 : (1 : ℝ) ≤ t := by
      have h1_le_r₀ : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀_lo
      linarith
    obtain ⟨hh1, htr⟩ := hint M K xK hball e he u (hu.of_le (by exact_mod_cast Nat.le_succ r₀))
    have hsem : sobolevSeminormSq t (M.cell K) u =
        ∫ x in M.cell K, ‖iteratedFDeriv ℝ r₀ u x‖ ^ 2 := by
      rw [ht_nat]; exact sobolevSeminormSq_of_nat r₀ (M.cell K) u
    have hpow1 : hK ^ (2 * t) = hK ^ (2 * r₀) := by
      rw [ht_nat, ← Real.rpow_natCast hK (2 * r₀)]; congr 1; push_cast; ring
    have hpow2 : hK * hK ^ (2 * r₀ - 1) = hK ^ (2 * r₀) := by
      have h2r : 2 * r₀ = (2 * r₀ - 1) + 1 := by omega
      conv_rhs => rw [h2r, pow_succ, mul_comm]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht_ge1 h), hsem, hpow1]
    have htr' := mul_le_mul_of_nonneg_left htr hhK.le
    have htr'' : hK * ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2] ≤
        C_int * hK ^ (2 * r₀) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r₀ u x‖ ^ 2 := by
      calc hK * ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2]
          ≤ hK * (C_int * hK ^ (2 * r₀ - 1) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r₀ u x‖ ^ 2) :=
            htr'
        _ = C_int * (hK * hK ^ (2 * r₀ - 1)) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r₀ u x‖ ^ 2 := by
            ring
        _ = C_int * hK ^ (2 * r₀) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r₀ u x‖ ^ 2 := by rw [hpow2]
    dsimp only [hK] at hh1 htr''
    exact (add_le_add hh1 htr'').trans_eq (by ring)
  · rcases Nat.eq_zero_or_pos r₀ with hr0 | hr_pos
    · have ht_lt1 : t < 1 := by dsimp [r₀] at hr0; exact (Nat.floor_eq_zero).mp hr0
      have hσ_gt_half : 1 / 2 < σ := by dsimp [σ]; rw [hr0, Nat.cast_zero, sub_zero]; exact ht0
      have hσ_eq_t : σ = t := by dsimp [σ]; rw [hr0, Nat.cast_zero, sub_zero]
      obtain ⟨C_zero, hC_zero, hzero⟩ := exists_cellL2Proj_zero_frac_bound hρ m hσ_gt_half hσ_lt1
      refine ⟨C_zero, hC_zero, fun {Ω} M K xK hball e he u hu ↦ ?_⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht_lt1)), add_zero,
        sobolevSeminormSq_eq_sobolevSlobodeckijSq_of_lt_one (by linarith) ht_lt1]
      have h1 := hzero M K xK hball e he u (by simpa [r₀, hr0] using hu)
      simpa only [hσ_eq_t] using h1
    · have ht_ge1 : (1 : ℝ) ≤ t := by
        have : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr_pos
        linarith
      have hr₀_le_m : r₀ ≤ m := by
        have : (r₀ : ℝ) < (m : ℝ) + 1 := by linarith
        exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
      obtain ⟨C_proj, hC_proj, hproj⟩ := cellL2Proj_h1_trace_of_poly_bounds 3 hρ m
      obtain ⟨C_rem, hC_rem, hrem⟩ :=
        exists_ballAvgTaylorPoly_pos_frac_l2_bound hρ r₀ hr_pos hσ_pos hσ_lt1
      obtain ⟨C_dir, hC_dir, hdir⟩ :=
        exists_fderiv_ballAvgTaylorPoly_pos_frac_l2_bound hρ r₀ hr_pos hσ_pos hσ_lt1
      refine ⟨2 * C_proj * (C_rem + C_dir), by positivity, fun {Ω} M K xK hball e he u hu ↦ ?_⟩
      let hK := M.cellDiam K
      have hhK : 0 < hK := M.cellDiam_pos K
      let P := ballAvgTaylorPoly r₀ xK (ρ * hK) u
      have hP_mem : P ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) m :=
        Module.polyFunSubmodule_mono hr₀_le_m
          (ballAvgTaylorPoly_mem_polyFunSubmodule r₀ xK (ρ * hK)
            (hu.of_le (by exact_mod_cast Nat.le_succ r₀)))
      have hfl_r₀ : Nat.floor ((r₀ : ℝ) + σ) = r₀ :=
        Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith, by linarith⟩
      have hsem_nn : 0 ≤ sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
        rw [sobolevSeminormSq_def]
        dsimp only
        have hσ_eq : (r₀ : ℝ) + σ - (⌊(r₀ : ℝ) + σ⌋₊ : ℝ) = σ := by
          rw [hfl_r₀]; ring
        rw [hσ_eq, ite_eq_right_iff.mpr fun h ↦ False.elim (hσ_pos.ne' h)]
        exact setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦
          setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦
            div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      have hB_tot : (∫ x in M.cell K, (u x - P x) ^ 2) +
          hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2 ≤
          (C_rem + C_dir) * hK ^ (2 * ((r₀ : ℝ) + σ)) *
            sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
        nlinarith [add_le_add (hrem M K xK hball u hu) (hdir M K xK hball u hu)]
      obtain ⟨hh1, htr⟩ := hproj M K xK hball e he u P
        (hu.of_le (by exact_mod_cast Nat.le_add_left 1 r₀)) hP_mem (by positivity) hB_tot
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht_ge1 h), ht_eq]
      have htr' := mul_le_mul_of_nonneg_left htr hhK.le
      have htr'' : M.cellDiam K *
          ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2] ≤
          C_proj * (C_rem + C_dir) * M.cellDiam K ^ (2 * ((r₀ : ℝ) + σ)) *
            sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
        dsimp only [hK] at htr' hhK
        calc M.cellDiam K * ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2]
            ≤ M.cellDiam K * (C_proj * (M.cellDiam K)⁻¹ *
                ((C_rem + C_dir) * M.cellDiam K ^ (2 * ((r₀ : ℝ) + σ)) *
                  sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u)) := htr'
          _ = (M.cellDiam K * (M.cellDiam K)⁻¹) *
                (C_proj * (C_rem + C_dir) * M.cellDiam K ^ (2 * ((r₀ : ℝ) + σ)) *
                  sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u) := by ring
          _ = C_proj * (C_rem + C_dir) * M.cellDiam K ^ (2 * ((r₀ : ℝ) + σ)) *
                sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
              rw [mul_inv_cancel₀ hhK.ne', one_mul]
      dsimp only [hK] at hh1
      rw [← mul_assoc, ← mul_assoc] at hh1
      exact (add_le_add hh1 htr'').trans_eq (by ring)

end PaperLib.NumericalAnalysis.FiniteElement

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.Homogenization.HConvergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Unconditional One-Dimensional Constant-Coefficient Discrete $H$-Convergence

Direct proof under standard Lean axioms that the constant one-dimensional nearest-neighbor
difference operator $(\alpha / 2) I_{\Lambda_{\mathrm{nn}}}$ discretely $H$-converges on
$(-1, 1) \subseteq \mathbb{R}^1$ to $\alpha I_1$ for every $\alpha > 0$.

## Main declarations

* `discreteHConvergesOn_const_dim_one`.

## References

* S. M. Kozlov, *Averaging of difference schemes*, Math. USSR-Sb. 57(2), 351--369, 1987.
* A. Piatnitski and E. Remy, *Homogenization of elliptic difference operators*, SIAM J. Math.
  Anal. 33(1), 53--83, 2001.
-/

public section
namespace EllipticHomogenization
noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section OneDimBaseCase

private abbrev Q1 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1

private abbrev e1Pos : Fin 1 → ℤ := Pi.single 0 1

private abbrev e1Neg : Fin 1 → ℤ := Pi.single 0 (-1)

private def toE1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := t • EuclideanSpace.single 0 1

private lemma toE1_apply (t : ℝ) (i : Fin 1) : toE1 t i = t := by
  rw [Subsingleton.elim i 0]; simp [toE1, EuclideanSpace.single]

private lemma mem_Q1_iff {x : EuclideanSpace ℝ (Fin 1)} : x ∈ Q1 ↔ |x 0| < 1 := by
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma volume_Q1_eq : volume Q1 = ENNReal.ofReal 2 := by
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    show (@WithLp.toLp 2 (Fin 1 → ℝ)) ⁻¹' Q1 =
      Set.univ.pi fun _ : Fin 1 ↦ Set.Ioo (-1 : ℝ) 1 by
      ext y; rw [Set.mem_preimage, mem_Q1_iff, abs_lt]; simp [Unique.forall_iff],
    Real.volume_pi_Ioo]
  simp; norm_num

private lemma memLp_energyIntegrand_const_elliptic {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsOpen Q) {A : Matrix (Fin d) (Fin d) ℝ}
    {lam Lam : ℝ} (hell : TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A) lam Lam) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand ((fun _ ↦ A) x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)
      ((0 : EuclideanSpace ℝ (Fin d) → ℝ) x)) ⊤ (volume.restrict (⟨Q, hQ⟩ : Opens _)) :=
  TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := ⟨Q, hQ⟩)
    (b := 0) (c := 0) (beta := 0) (gamma := 0) hell.upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ hell.upper_bound hx η ξ)
    (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]) (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero])

private lemma existsUnique_dirichlet_const_of_subset_ball {d : ℕ} [NeZero d]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsOpen Q) {R : ℝ}
    (hQ_ball : Q ⊆ Metric.ball 0 R) {A : Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (hell : TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A) lam Lam)
    (f : Lp ℝ 2 (volume.restrict Q)) :
    ∃! u : W1p0 volume ⟨Q, hQ⟩ 2, TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ A) 0 0 f u := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne d) with ⟨n, rfl⟩
  exact TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball
    (Omega := ⟨Q, hQ⟩) (b := 0) (c := 0) hell aestronglyMeasurable_const
    aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero])
    (gamma := 0) (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero])
    (fun _ _ ↦ le_rfl) hQ_ball (by simpa using hell.pos) f

private lemma tendsto_eLpNorm_meshExtend_gridPoint {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ_bdd : Bornology.IsBounded Q) {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ) {F : Lp ℝ 2 (volume.restrict Q)}
    (hF : (F : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Q] ψ) :
    Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (fun k ↦ ψ (gridPoint ε k)) x - F x) 2
      (volume.restrict Q)) (𝓝[>] 0) (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hQ_bdd.measure_lt_top]⟩
  have huc : UniformContinuous ψ := hψ_cs.uniformContinuous_of_continuous hψ_cont
  suffices hψ_lim : Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (fun k ↦ ψ (gridPoint ε k)) x -
      ψ x) 2 (volume.restrict Q)) (𝓝[>] 0) (𝓝 0) from
    hψ_lim.congr fun ε ↦ eLpNorm_congr_ae (hF.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [ENNReal.tendsto_nhds_zero]; intro η hη
  let V : ℝ≥0∞ := volume.restrict Q Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹
  have hV_fin : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  let η₁ : ℝ := (min (η / 2) 1).toReal / (V.toReal + 1)
  have hη₁_pos : 0 < η₁ := div_pos (ENNReal.toReal_pos
    (lt_min (ENNReal.half_pos hη.ne') zero_lt_one).ne'
    ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc η₁ hη₁_pos
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ_pos (by positivity : (0 : ℝ) < Real.sqrt d + 1))]
    with ε ⟨hε_pos, hε_lt⟩
  have hdist : ∀ x : EuclideanSpace ℝ (Fin d), dist (gridPoint ε (meshIndex ε x)) x ≤
      Real.sqrt d * ε := fun x ↦ by
    have hcell : x ∈ gridCell ε (meshIndex ε x) :=
      (mem_gridCell_iff_meshIndex_eq hε_pos x _).mpr rfl
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    refine (Finset.sum_le_sum (g := fun _ ↦ ε ^ 2) fun r _ ↦ ?_).trans_eq (by
      simp [Finset.sum_const, nsmul_eq_mul])
    rcases (mem_gridCell.mp hcell) r with ⟨h1, h2⟩
    simp only [PiLp.sub_apply, gridPoint_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [h1, h2]
  have hpt : ∀ x, ‖meshExtend ε (fun k ↦ ψ (gridPoint ε k)) x - ψ x‖ ≤ η₁ := fun x ↦ by
    rw [meshExtend_def, Real.norm_eq_abs, ← Real.dist_eq]
    refine (hδ ((hdist x).trans_lt ?_)).le
    calc Real.sqrt d * ε < (Real.sqrt d + 1) * (δ / (Real.sqrt d + 1)) := by
          nlinarith [Real.sqrt_nonneg d]
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hle : eLpNorm (fun x ↦ meshExtend ε (fun k ↦ ψ (gridPoint ε k)) x - ψ x) 2
      (volume.restrict Q) ≤ V * ENNReal.ofReal η₁ :=
    eLpNorm_le_of_ae_bound
      ((measurable_meshExtend ε _).aestronglyMeasurable.sub hψ_cont.aestronglyMeasurable)
      (Eventually.of_forall hpt)
  have hprod : V * ENNReal.ofReal η₁ ≤ min (η / 2) 1 := by
    rw [mul_comm, ← ENNReal.ofReal_toReal hV_fin, ← ENNReal.ofReal_mul hη₁_pos.le]
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq
      (ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne)
    dsimp only [η₁]; rw [div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) ENNReal.toReal_nonneg
      (by nlinarith [ENNReal.toReal_nonneg (a := min (η / 2) 1), ENNReal.toReal_nonneg (a := V)])
  exact hle.trans (hprod.trans ((min_le_left _ _).trans ENNReal.half_le_self))

private lemma gradient_apply_eq_fderiv_single {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (s : Fin d) :
    gradient f x s = fderiv ℝ f x (EuclideanSpace.single s 1) := by
  have h := EuclideanSpace.inner_single_right (𝕜 := ℝ) s 1 (gradient f x)
  rw [conj_trivial, one_mul, inner_gradient_left] at h
  exact h.symm

private lemma memLp_meshExtend_Q1 {ε : ℝ} (hε : 0 < ε) (g : (Fin 1 → ℤ) → ℝ) :
    MemLp (meshExtend ε g) 2 (volume.restrict Q1) := by
  let B : ℤ := ⌈(1 + ε) / ε⌉
  have hfin : Set.Finite (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-B) B) :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc (-B) B
  have : IsFiniteMeasure (volume.restrict Q1) := ⟨by simp [Metric.isBounded_ball.measure_lt_top]⟩
  refine MemLp.of_bound (measurable_meshExtend ε g).aestronglyMeasurable
    (∑ k ∈ hfin.toFinset, |g k|) (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet
      fun x hx ↦ ?_)
  have hx1 := abs_lt.mp (mem_Q1_iff.mp hx)
  have hB_ge : (1 + ε) / ε ≤ (B : ℝ) := Int.le_ceil _
  have hm : meshIndex ε x ∈ hfin.toFinset := hfin.mem_toFinset.mpr fun r _ ↦ by
    rw [Subsingleton.elim r 0]
    have hup : (meshIndex ε x 0 : ℝ) ≤ B := (Int.floor_le _).trans <| le_trans (by
      rw [show x 0 / ε + 1 / 2 = (x 0 + ε / 2) / ε by field_simp [hε.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hε.le) hB_ge
    have hlow : -(B : ℝ) ≤ (meshIndex ε x 0 : ℝ) := le_trans (by
      calc -(B : ℝ) ≤ -(1 + ε) / ε := (neg_le_neg hB_ge).trans_eq (neg_div _ _).symm
        _ ≤ (x 0 - ε / 2) / ε := div_le_div_of_nonneg_right (by linarith) hε.le
        _ = x 0 / ε + 1 / 2 - 1 := by field_simp [hε.ne']; ring) (Int.sub_one_lt_floor _).le
    exact ⟨by exact_mod_cast hlow, by exact_mod_cast hup⟩
  rw [Real.norm_eq_abs, meshExtend_def]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (g k)) hm

private lemma memLp_meshExtend_volume_Q1 {ε : ℝ} (hε : 0 < ε) {z : (Fin 1 → ℤ) → ℝ}
    {T : Finset (Fin 1 → ℤ)} (hzT : ∀ k ∉ T, z k = 0) :
    MemLp (meshExtend ε z) 2 volume ∧
      (eLpNorm (meshExtend ε z) 2 volume).toReal ^ 2 = ε * ∑ k ∈ T, (z k) ^ 2 := by
  have hmem : MemLp (meshExtend ε z) 2 volume := by
    refine (memLp_two_iff_integrable_sq (measurable_meshExtend ε _).aestronglyMeasurable).mpr ?_
    have hind : (fun x ↦ (meshExtend ε z x) ^ 2) =
        fun x ↦ ∑ k ∈ T, (gridCell ε k).indicator (fun _ ↦ (z k) ^ 2) x := by
      ext x; by_cases hm : meshIndex ε x ∈ T
      · rw [Finset.sum_eq_single (meshIndex ε x),
          Set.indicator_of_mem ((mem_gridCell_iff_meshIndex_eq hε x _).mpr rfl), meshExtend_def]
        · exact fun k _ hkm ↦ Set.indicator_of_notMem (f := fun _ ↦ (z k) ^ 2) fun hxk ↦
            hkm ((mem_gridCell_iff_meshIndex_eq hε x k).mp hxk).symm
        · exact fun hnot ↦ absurd hm hnot
      · rw [meshExtend_def, hzT _ hm, zero_pow two_ne_zero, Finset.sum_eq_zero]
        exact fun k hk ↦ Set.indicator_of_notMem (f := fun _ ↦ (z k) ^ 2) fun hxk ↦
          hm (((mem_gridCell_iff_meshIndex_eq hε x k).mp hxk) ▸ hk)
    rw [hind]; refine integrable_finsetSum T fun k _ ↦ ?_
    have hgm : MeasurableSet (gridCell ε k) := by
      rw [show gridCell ε k = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹'
          Set.Ico (ε * (k 0 : ℝ) - ε / 2) (ε * (k 0 : ℝ) + ε / 2) by
        ext x; simp [mem_gridCell, Unique.forall_iff]]
      exact (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable measurableSet_Ico
    exact (integrable_indicator_iff hgm).mpr
      (integrableOn_const (hs := by rw [volume_gridCell hε k]; exact ENNReal.ofReal_ne_top))
  refine ⟨hmem, ?_⟩
  calc (eLpNorm (meshExtend ε z) 2 volume).toReal ^ 2
      = ∫ x, ‖hmem.toLp (meshExtend ε z) x‖ ^ 2 := by
        rw [← Lp.norm_toLp (meshExtend ε z) hmem, ← Lp.integral_norm_sq_eq_norm_sq]
    _ = ∫ x, (meshExtend ε z x) ^ 2 :=
        integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by
          simp [hx, Real.norm_eq_abs, sq_abs])
    _ = ε * ∑ k ∈ T, (z k) ^ 2 := by
        simpa only [sq, pow_one] using integral_meshExtend_mul hε (v := z) hzT

private lemma discreteL2NormSq_le_two_mul_setIntegral_Q1 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (g : (Fin 1 → ℤ) → ℝ) :
    discreteL2NormSq Q1 Metric.isBounded_ball ε hε g ≤
      2 * ∫ x in Q1, (meshExtend ε g x) ^ 2 := by
  let S := discreteGridFinset Q1 Metric.isBounded_ball hε
  let halfCell : (Fin 1 → ℤ) → Set (EuclideanSpace ℝ (Fin 1)) := fun k ↦
    if 0 ≤ k 0 then {x | ε * (k 0 : ℝ) - ε / 2 ≤ x 0 ∧ x 0 < ε * (k 0 : ℝ)}
    else {x | ε * (k 0 : ℝ) ≤ x 0 ∧ x 0 < ε * (k 0 : ℝ) + ε / 2}
  have hmeas_hc : ∀ k, MeasurableSet (halfCell k) := fun k ↦ by
    dsimp only [halfCell]; split_ifs <;>
      exact ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable measurableSet_Ico)
  have hsub_cell : ∀ k, halfCell k ⊆ gridCell ε k := fun k x hx ↦ by
    rw [mem_gridCell]; intro r; rw [Subsingleton.elim r 0]; dsimp only [halfCell] at hx
    split_ifs at hx <;> constructor <;> linarith [hx.1, hx.2]
  have hsub_Q1 : ∀ k ∈ S, halfCell k ⊆ Q1 := fun k hk x hx ↦ by
    have hkQ : |ε * (k 0 : ℝ)| < 1 := by
      simpa [gridPoint_apply] using mem_Q1_iff.mp (mem_discreteGridFinset.mp hk)
    rw [mem_Q1_iff, abs_lt]; dsimp only [halfCell] at hx; split_ifs at hx with hk0
    · rcases eq_or_lt_of_le hk0 with hk_eq | hk_pos
      · rw [← hk_eq, Int.cast_zero, mul_zero] at hx; constructor <;> linarith [hx.1, hx.2]
      · have : (1 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast hk_pos
        constructor <;> nlinarith [hx.1, hx.2, (abs_lt.mp hkQ).2]
    · have : (k 0 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hk0)
      constructor <;> nlinarith [hx.1, hx.2, (abs_lt.mp hkQ).1]
  have hvol_hc : ∀ k, volume (halfCell k) = ENNReal.ofReal (ε / 2) := fun k ↦ by
    have hpre : ∀ a b : ℝ, volume {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 < b} =
        ENNReal.ofReal (b - a) := fun a b ↦ by
      have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 < b} :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable measurableSet_Ico
      rw [← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage hm.nullMeasurableSet,
        show (@WithLp.toLp 2 (Fin 1 → ℝ)) ⁻¹' {x | a ≤ x 0 ∧ x 0 < b} =
          Set.univ.pi fun _ : Fin 1 ↦ Set.Ico a b by ext y; simp [Unique.forall_iff],
        Real.volume_pi_Ico]
      simp
    dsimp only [halfCell]; split_ifs <;> rw [hpre] <;> ring_nf
  have hint_Q1 : IntegrableOn (fun x ↦ (meshExtend ε g x) ^ 2) Q1 volume :=
    (memLp_two_iff_integrable_sq (measurable_meshExtend ε g).aestronglyMeasurable).mp
      (memLp_meshExtend_Q1 hε g)
  have hsum_int : ∑ k ∈ S, (ε / 2) * (g k) ^ 2 ≤ ∫ x in Q1, (meshExtend ε g x) ^ 2 := by
    calc ∑ k ∈ S, (ε / 2) * (g k) ^ 2
        = ∑ k ∈ S, ∫ x in halfCell k, (meshExtend ε g x) ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [setIntegral_congr_fun (hmeas_hc k) fun x hx ↦ by
                  rw [meshExtend_def, (mem_gridCell_iff_meshIndex_eq hε x k).mp (hsub_cell k hx)],
                setIntegral_const, smul_eq_mul, Measure.real, hvol_hc k,
                ENNReal.toReal_ofReal (by positivity), mul_comm]
      _ = ∫ x in ⋃ k ∈ S, halfCell k, (meshExtend ε g x) ^ 2 :=
          (integral_biUnion_finset S (fun k _ ↦ hmeas_hc k) (fun k₁ _ k₂ _ hne ↦
            (pairwiseDisjoint_gridCell hε hne).mono (hsub_cell k₁) (hsub_cell k₂))
            fun k hk ↦ hint_Q1.mono_set (hsub_Q1 k hk)).symm
      _ ≤ ∫ x in Q1, (meshExtend ε g x) ^ 2 :=
          setIntegral_mono_set hint_Q1 (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall (Set.iUnion₂_subset hsub_Q1))
  rw [discreteL2NormSq_def, pow_one]; linarith [Finset.mul_sum S (fun k ↦ (g k) ^ 2) (ε / 2)]

private lemma e1Pos_ne_e1Neg : e1Pos ≠ e1Neg := fun h ↦ by
  have := congr_fun h 0; norm_num [e1Pos, e1Neg] at this

private lemma univ_nn_dim_one :
    (Finset.univ : Finset (nearestNeighborStencil 1)) =
      {⟨e1Pos, (containsCoordBasis_nearestNeighborStencil 1 0).1⟩,
       ⟨e1Neg, (containsCoordBasis_nearestNeighborStencil 1 0).2⟩} := by
  ext ⟨z, hz⟩
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
  rcases mem_nearestNeighborStencil.mp hz with ⟨i, hi⟩; rwa [Subsingleton.elim i 0] at hi

private lemma discreteDivOp_const_nn_dim_one {ε : ℝ} (hε : ε ≠ 0) (α : ℝ)
    (u : (Fin 1 → ℤ) → ℝ) (k : Fin 1 → ℤ) :
    discreteDivOp ε (nearestNeighborStencil 1)
      (fun _ ↦ (α / 2) • (1 : Matrix (nearestNeighborStencil 1) (nearestNeighborStencil 1) ℝ))
      u k = -α * (u (k + e1Pos) + u (k - e1Pos) - 2 * u k) / ε ^ 2 := by
  have hne : (⟨e1Pos, (containsCoordBasis_nearestNeighborStencil 1 0).1⟩ :
      nearestNeighborStencil 1) ≠ ⟨e1Neg, (containsCoordBasis_nearestNeighborStencil 1 0).2⟩ :=
    ne_of_apply_ne Subtype.val e1Pos_ne_e1Neg
  have heNeg : e1Neg = -e1Pos := by ext i; rw [Subsingleton.elim i 0]; simp [e1Pos, e1Neg]
  rw [discreteDivOp_def]
  have hinner : ∀ (y : Fin 1 → ℤ) (i : nearestNeighborStencil 1),
      (∑ j : nearestNeighborStencil 1,
        ((α / 2) • (1 : Matrix (nearestNeighborStencil 1) (nearestNeighborStencil 1) ℝ)) i j *
          latticeDiffOp ε j.1 u y) = (α / 2) * latticeDiffOp ε i.1 u y := fun y i ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner]
  rw [univ_nn_dim_one, Finset.sum_pair hne]
  simp only [latticeDiffOp_def, heNeg, neg_neg, ← sub_eq_add_neg, sub_add_cancel,
    add_sub_cancel_right]
  field_simp [hε]; ring

private lemma discreteFluxVec_const_nn_dim_one_symm {ε : ℝ} (hε : ε ≠ 0) (α : ℝ)
    (u : (Fin 1 → ℤ) → ℝ) (k : Fin 1 → ℤ) :
    discreteFluxVec ε (nearestNeighborStencil 1)
      (fun _ ↦ (α / 2) • (1 : Matrix (nearestNeighborStencil 1) (nearestNeighborStencil 1) ℝ))
      u k 0 = (α / 2) * (latticeDiffOp ε e1Pos u k + latticeDiffOp ε e1Pos u (k - e1Pos)) := by
  have hne : (⟨e1Pos, (containsCoordBasis_nearestNeighborStencil 1 0).1⟩ :
      nearestNeighborStencil 1) ≠ ⟨e1Neg, (containsCoordBasis_nearestNeighborStencil 1 0).2⟩ :=
    ne_of_apply_ne Subtype.val e1Pos_ne_e1Neg
  have heNeg : e1Neg = -e1Pos := by ext i; rw [Subsingleton.elim i 0]; simp [e1Pos, e1Neg]
  have hinner : ∀ i : nearestNeighborStencil 1,
      (∑ j : nearestNeighborStencil 1, (i.1 0 : ℝ) *
        ((α / 2) • (1 : Matrix (nearestNeighborStencil 1) (nearestNeighborStencil 1) ℝ)) i j *
          latticeDiffOp ε j.1 u k) = (i.1 0 : ℝ) * (α / 2) * latticeDiffOp ε i.1 u k :=
    fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [discreteFluxVec_apply]; simp_rw [hinner]
  rw [univ_nn_dim_one, Finset.sum_pair hne]
  simp only [e1Pos, Pi.single_eq_same, Int.cast_one, latticeDiffOp_def, heNeg, Pi.neg_apply,
    Int.cast_neg, ← sub_eq_add_neg, sub_add_cancel]
  field_simp [hε]; ring

private lemma exists_smooth_1d_dirichlet_sol {α : ℝ} (hα : 0 < α)
    (ψ : 𝓓(⟨Q1, Metric.isOpen_ball⟩, ℝ))
    {u₀_ψ : W1p0 volume ⟨Q1, Metric.isOpen_ball⟩ 2}
    (hu₀_ψ : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ α • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      0 0 (testFunctionLp 2 ψ) u₀_ψ) :
    ∃ w w' : ℝ → ℝ, w (-1) = 0 ∧ w 1 = 0 ∧ Continuous w' ∧
      (∀ t, HasDerivAt w (w' t) t) ∧ (∀ t, HasDerivAt w' (-(1 / α) * ψ (toE1 t)) t) ∧
      W1p.value (u₀_ψ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) =ᵐ[volume.restrict Q1]
        (fun x ↦ w (x 0)) := by
  let ψ₁ : ℝ → ℝ := fun t ↦ ψ (toE1 t)
  have hψ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₁ := ψ.contDiff.comp (contDiff_id.smul contDiff_const)
  let I₁ : ℝ → ℝ := fun t ↦ ∫ r in (-1 : ℝ)..t, ψ₁ r
  have hI₁_deriv : ∀ t, HasDerivAt I₁ (ψ₁ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hψ₁_smooth.continuous.intervalIntegrable _ _)
      (hψ₁_smooth.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
      hψ₁_smooth.continuous.continuousAt
  have hI₁_cont : Continuous I₁ := Differentiable.continuous fun t ↦ (hI₁_deriv t).differentiableAt
  let I₂ : ℝ → ℝ := fun t ↦ ∫ s in (-1 : ℝ)..t, I₁ s
  have hI₂_deriv : ∀ t, HasDerivAt I₂ (I₁ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hI₁_cont.intervalIntegrable _ _)
      (hI₁_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hI₁_cont.continuousAt
  let c_ψ : ℝ := I₂ 1 / (2 * α)
  let w : ℝ → ℝ := fun t ↦ -(1 / α) * I₂ t + c_ψ * (t + 1)
  let w' : ℝ → ℝ := fun t ↦ -(1 / α) * I₁ t + c_ψ
  have hw_m1 : w (-1) = 0 := by simp [w, I₂]
  have hw_p1 : w 1 = 0 := by dsimp [w, c_ψ]; field_simp [hα.ne']; ring
  have hw_deriv : ∀ t, HasDerivAt w (w' t) t := fun t ↦ by
    convert (((hI₂_deriv t).const_mul (-(1 / α))).add
      (((hasDerivAt_id t).add_const (1 : ℝ)).const_mul c_ψ) : HasDerivAt w _ t) using 1
    dsimp [w']; ring
  have hw'_deriv : ∀ t, HasDerivAt w' (-(1 / α) * ψ₁ t) t := fun t ↦
    ((hI₁_deriv t).const_mul (-(1 / α))).add_const c_ψ
  have hw'_cont : Continuous w' := Differentiable.continuous fun t ↦ (hw'_deriv t).differentiableAt
  have hw_c1 : ContDiff ℝ 1 w := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hw_deriv t).differentiableAt, by
      rwa [show deriv w = w' from funext fun t ↦ (hw_deriv t).deriv]⟩
  let wE : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ w (x 0)
  have hwE_c1 : ContDiff ℝ 1 wE := hw_c1.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hwE_grad : ∀ x : EuclideanSpace ℝ (Fin 1), gradient wE x = toE1 (w' (x 0)) := fun x ↦ by
    have hdf : HasFDerivAt wE (w' (x 0) • (EuclideanSpace.proj (𝕜 := ℝ) 0)) x := by
      change HasFDerivAt (w ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) _ x
      exact ((hw_deriv (x 0)).hasFDerivAt.comp x
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv
        (by ext v; simp [smul_eq_mul, mul_comm])
    ext i; rw [Subsingleton.elim i 0, gradient_apply_eq_fderiv_single 0, hdf.fderiv, toE1_apply]
    simp [EuclideanSpace.single]
  obtain ⟨W_w1p, hW_val, hW_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ⟨Q1, Metric.isOpen_ball⟩) (p := 2) isOpen_univ hwE_c1.contDiffOn
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) Metric.ball_subset_closedBall
    (Set.subset_univ _)
  have hW_mem0 : W_w1p ∈ w1p0Submodule volume ⟨Q1, Metric.isOpen_ball⟩ 2 :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) Metric.isBounded_ball
      hwE_c1.continuous.continuousOn (fun x hx ↦ by
        change x ∈ frontier Q1 at hx
        rw [frontier_ball 0 one_ne_zero, Metric.mem_sphere, dist_zero_right,
          EuclideanSpace.norm_eq] at hx
        have hx_abs : |x 0| = 1 := by simpa [Real.sqrt_sq_eq_abs] using hx
        rcases (abs_eq (zero_le_one' ℝ)).mp hx_abs with hp1 | hm1
        · simp [wE, hp1, hw_p1]
        · simp [wE, hm1, hw_m1]) hW_val
  have hu₀_eq : u₀_ψ = ⟨W_w1p, hW_mem0⟩ := by
    have hEll := TauCeti.PDE.uniformlyEllipticOn_const_smul_one_self (n := Fin 1) Q1 hα
    obtain ⟨_, _, huniq⟩ := existsUnique_dirichlet_const_of_subset_ball Metric.isOpen_ball
      Subset.rfl hEll (testFunctionLp 2 ψ)
    refine (huniq u₀_ψ hu₀_ψ).trans (huniq ⟨W_w1p, hW_mem0⟩ ?_).symm
    change TauCeti.PDE.IsWeakSolutionDirichlet _ 0 0 _ ⟨W_w1p, hW_mem0⟩
    rw [TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction
      (memLp_energyIntegrand_const_elliptic Metric.isOpen_ball hEll)]
    intro θ; rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    let g_fn : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ α * w' (x 0)
    have hg_diff : ∀ x, HasFDerivAt g_fn
        ((-ψ₁ (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) 0)) x := fun x ↦ by
      change HasFDerivAt ((fun t ↦ α * w' t) ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) _ x
      refine (((hw'_deriv (x 0)).const_mul α).hasFDerivAt.comp x
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv ?_
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_comp,
        Function.comp_apply, EuclideanSpace.coe_proj, ContinuousLinearMap.toSpanSingleton_apply, ψ₁]
      field_simp [hα.ne']
    have hae : ∀ᵐ x ∂volume.restrict Q1,
        TauCeti.PDE.matrixBilinearForm (α • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (W1p.gradient (W1p.ofTestFunctionₗ volume ⟨Q1, Metric.isOpen_ball⟩ 2 θ) x)
          (W1p.gradient W_w1p x) =
          g_fn x * fderiv ℝ (θ : EuclideanSpace ℝ (Fin 1) → ℝ) x (toE1 1) := by
      filter_upwards [(hW_grad : ∀ᵐ x ∂volume.restrict Q1, _),
        gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ⟨Q1, Metric.isOpen_ball⟩) 2 θ]
        with x hxW hxθ
      rw [W1p.gradient_ofTestFunctionₗ θ, hxθ, hxW, hwE_grad x]
      have hdθ : gradient (θ : EuclideanSpace ℝ (Fin 1) → ℝ) x 0 =
          fderiv ℝ (θ : EuclideanSpace ℝ (Fin 1) → ℝ) x (toE1 1) := by
        rw [gradient_apply_eq_fderiv_single 0, show toE1 1 = EuclideanSpace.single 0 1 by
          simp [toE1]]
      simp [TauCeti.PDE.matrixBilinearForm_apply, dotProduct, Matrix.mulVec, hdθ, g_fn, toE1_apply]
      ring
    have hg_cont : Continuous g_fn :=
      continuous_const.mul (hw'_cont.comp (PiLp.continuous_apply 2 _ 0))
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := g_fn)
      (g := (θ : EuclideanSpace ℝ (Fin 1) → ℝ)) (v := toE1 1)
      (((((hψ₁_smooth.continuous.comp (PiLp.continuous_apply 2 _ 0)).neg).mul θ.continuous)
        |>.integrable_of_hasCompactSupport θ.hasCompactSupport.mul_left).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only; rw [(hg_diff x).fderiv]; simp [toE1_apply]))
      ((hg_cont.mul ((θ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const))
        |>.integrable_of_hasCompactSupport
        (HasCompactSupport.intro θ.hasCompactSupport.isCompact fun x hx ↦ by
          simp [(notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]))
      ((hg_cont.mul θ.continuous).integrable_of_hasCompactSupport θ.hasCompactSupport.mul_left)
      (fun x _ ↦ (hg_diff x).differentiableAt)
      (fun x _ ↦ (θ.contDiff.differentiable (by simp)).differentiableAt)
    change ∫ x in Q1, _ = ∫ x in Q1, _
    rw [integral_congr_ae hae, show ∫ x in Q1, g_fn x *
        fderiv ℝ (θ : EuclideanSpace ℝ (Fin 1) → ℝ) x (toE1 1) =
        ∫ x, g_fn x * fderiv ℝ (θ : EuclideanSpace ℝ (Fin 1) → ℝ) x (toE1 1) by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]; congr 1; ext x
      by_cases hxQ : x ∈ Q1
      · simp [Set.indicator_of_mem hxQ]
      · simp [Set.indicator_of_notMem hxQ,
          (notMem_tsupport_iff_eventuallyEq.mp fun hc ↦ hxQ (θ.tsupport_subset hc)).fderiv_eq],
      hibp, ← integral_neg]
    calc ∫ x, -(fderiv ℝ g_fn x (toE1 1) * θ x) = ∫ x in Q1, ψ x * θ x := by
          rw [← integral_indicator Metric.isOpen_ball.measurableSet]; congr 1; ext x
          have h1x : toE1 (x 0) = x := by ext i; rw [Subsingleton.elim i 0, toE1_apply]
          by_cases hxQ : x ∈ Q1
          · rw [Set.indicator_of_mem hxQ, (hg_diff x).fderiv]; simp [ψ₁, h1x, toE1_apply]
          · simp [Set.indicator_of_notMem hxQ, θ.zero_on_compl hxQ]
      _ = ∫ x in Q1, testFunctionLp 2 ψ x * θ x :=
          integral_congr_ae ((testFunctionLp_apply_ae (mu := volume)
            (Omega := ⟨Q1, Metric.isOpen_ball⟩) 2 ψ).mono fun x hx ↦ by
            dsimp only; rw [← hx])
  exact ⟨w, w', hw_m1, hw_p1, hw'_cont, hw_deriv, hw'_deriv, hu₀_eq ▸ hW_val⟩

private lemma smooth_forcing_l2_tendsto_zero_dim_one {α : ℝ} (hα : 0 < α)
    (ψ : 𝓓(⟨Q1, Metric.isOpen_ball⟩, ℝ))
    {w w' : ℝ → ℝ} (hw_m1 : w (-1) = 0) (hw_p1 : w 1 = 0) (hw'_cont : Continuous w')
    (hw_deriv : ∀ t, HasDerivAt w (w' t) t)
    (hw'_deriv : ∀ t, HasDerivAt w' (-(1 / α) * ψ (toE1 t)) t)
    {u_fam_ψ : ℝ → (Fin 1 → ℤ) → ℝ}
    (hu_ψ : ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ 1 → IsSupportedOnGrid Q1 ε (u_fam_ψ ε) ∧
      ∀ k ∈ discreteGrid Q1 ε,
        discreteDivOp ε (nearestNeighborStencil 1)
          (fun _ ↦
            (α / 2) • (1 : Matrix (nearestNeighborStencil 1) (nearestNeighborStencil 1) ℝ))
          (u_fam_ψ ε) k = ψ (gridPoint ε k)) :
    Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (u_fam_ψ ε) x - w (x 0)) 2
      (volume.restrict Q1)) (𝓝[>] 0) (𝓝 0) := by
  classical
  have : IsFiniteMeasure (volume.restrict Q1) := ⟨by simp [Metric.isBounded_ball.measure_lt_top]⟩
  let clamp1 : ℝ → ℝ := fun t ↦ max (min t 1) (-1)
  let w_fam : ℝ → (Fin 1 → ℤ) → ℝ := fun ε k ↦ w (clamp1 (ε * (k 0 : ℝ)))
  have hw_supp : ∀ {ε : ℝ}, IsSupportedOnGrid Q1 ε (w_fam ε) := fun {ε} k hk ↦ by
    have hge : 1 ≤ |ε * (k 0 : ℝ)| := not_lt.mp fun hlt ↦
      hk (mem_discreteGrid.mpr (mem_Q1_iff.mpr (by simpa [gridPoint_apply] using hlt)))
    dsimp only [w_fam, clamp1]
    rcases le_or_gt 1 (ε * k 0) with h1 | h1
    · rw [min_eq_right h1, max_eq_left (by norm_num), hw_p1]
    · have hm1 : ε * k 0 ≤ -1 := by
        rcases abs_cases (ε * (k 0 : ℝ)) with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
      rw [min_eq_left h1.le, max_eq_right hm1, hw_m1]
  obtain ⟨Lw, hLw_pos, hLw_bd⟩ : ∃ Lw > 0, ∀ t ∈ Set.Icc (-2 : ℝ) 2, |w' t| ≤ Lw := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw'_cont.continuousOn
    exact ⟨max C 0 + 1, by positivity, fun t ht ↦
      (Real.norm_eq_abs _ ▸ hC t ht).trans ((le_max_left _ _).trans (by linarith))⟩
  have hw_ext_lip : ∀ a b : ℝ, |w (clamp1 a) - w (clamp1 b)| ≤ Lw * |a - b| := fun a b ↦ by
    have hcl_mem : ∀ t, clamp1 t ∈ Set.Icc (-2 : ℝ) 2 := fun t ↦
      ⟨by dsimp [clamp1]; linarith [le_max_right (min t 1) (-1)],
       by dsimp [clamp1]; exact max_le ((min_le_right t 1).trans (by norm_num)) (by norm_num)⟩
    have hcl_lip : |clamp1 a - clamp1 b| ≤ |a - b| :=
      (abs_max_sub_max_le_abs (min a 1) (min b 1) (-1)).trans <| by
        have := abs_max_sub_max_le_abs (-a) (-b) (-1)
        rwa [show max (-a) (-1) - max (-b) (-1) = -(min a 1 - min b 1) by
          simp only [min_def, max_def]; split_ifs <;> linarith, abs_neg,
          show -a - -b = -(a - b) by ring, abs_neg] at this
    have hmvt : ∀ u v : ℝ, u ∈ Set.Icc (-2 : ℝ) 2 → v ∈ Set.Icc (-2 : ℝ) 2 → u ≤ v →
        |w u - w v| ≤ Lw * |u - v| := fun u v hu hv huv ↦ by
      have hbd : ∀ t ∈ Set.Icc u v, ‖deriv w t‖ ≤ Lw := fun t ht ↦ by
        rw [(hw_deriv t).deriv, Real.norm_eq_abs]
        exact hLw_bd t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
      have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := w) (C := Lw) (s := Set.Icc u v)
        (fun t _ ↦ (hw_deriv t).differentiableAt) hbd (convex_Icc u v) ⟨huv, le_rfl⟩ ⟨le_rfl, huv⟩
      simpa [Real.norm_eq_abs, abs_sub_comm] using h
    rcases le_total (clamp1 a) (clamp1 b) with hle | hle
    · exact (hmvt _ _ (hcl_mem a) (hcl_mem b) hle).trans
        (mul_le_mul_of_nonneg_left hcl_lip hLw_pos.le)
    · rw [abs_sub_comm (w _), abs_sub_comm a b]
      have hcl_lip' : |clamp1 b - clamp1 a| ≤ |b - a| := by
        rwa [abs_sub_comm (clamp1 b), abs_sub_comm b a]
      exact (hmvt _ _ (hcl_mem b) (hcl_mem a) hle).trans
        (mul_le_mul_of_nonneg_left hcl_lip' hLw_pos.le)
  let ψ₁ : ℝ → ℝ := fun t ↦ ψ (toE1 t)
  have hψ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₁ := ψ.contDiff.comp (contDiff_id.smul contDiff_const)
  have hψ₁_supp : ∀ t, 1 ≤ |t| → ψ₁ t = 0 := fun t ht ↦
    ψ.zero_on_compl fun hm ↦ not_lt.mpr (by simpa [toE1_apply] using ht) (mem_Q1_iff.mp hm)
  obtain ⟨Mψ', hMψ'_nn, hMψ'_bd⟩ : ∃ Mψ' ≥ 0, ∀ a b : ℝ, |ψ₁ a - ψ₁ b| ≤ Mψ' * |a - b| := by
    have hdψ_cs : HasCompactSupport (deriv ψ₁) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        fun t ht ↦ by
          by_contra hnot
          have hgt : 1 < |t| := not_le.mp fun hle ↦ hnot (abs_le.mp hle)
          have hev : ψ₁ =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem
            ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt) fun s hs ↦ hψ₁_supp s hs.le
          exact ht (by simpa using hev.deriv_eq)
    obtain ⟨C, hC⟩ := hdψ_cs.exists_bound_of_continuous (hψ₁_smooth.continuous_deriv (by simp))
    refine ⟨max C 0, le_max_right _ _, fun a b ↦ ?_⟩
    rcases le_total a b with hab | hab
    · have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := ψ₁) (C := max C 0)
        (s := Set.Icc a b) (fun t _ ↦ (hψ₁_smooth.differentiable (by simp)).differentiableAt)
        (fun t _ ↦ (hC t).trans (le_max_left C 0)) (convex_Icc a b) ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
      simpa [Real.norm_eq_abs, abs_sub_comm] using h
    · have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := ψ₁) (C := max C 0)
        (s := Set.Icc b a) (fun t _ ↦ (hψ₁_smooth.differentiable (by simp)).differentiableAt)
        (fun t _ ↦ (hC t).trans (le_max_left C 0)) (convex_Icc b a) ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
      simpa [Real.norm_eq_abs, abs_sub_comm] using h
  obtain ⟨Mψ, hMψ_nn, hMψ_bd⟩ : ∃ Mψ ≥ 0, ∀ t, |ψ₁ t| ≤ Mψ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-1 : ℝ) 1) hψ₁_smooth.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
    by_cases ht : |t| ≤ 1
    · exact (Real.norm_eq_abs _ ▸ hC t (abs_le.mp ht)).trans (le_max_left C 0)
    · rw [hψ₁_supp t (not_le.mp ht).le, abs_zero]; exact le_max_right C 0
  have htaylor : ∀ (t ε : ℝ), 0 < ε →
      |-α * (w (t + ε) + w (t - ε) - 2 * w t) / ε ^ 2 - ψ₁ t| ≤ 2 * Mψ' * ε := fun t ε hε ↦ by
    let g : ℝ → ℝ := fun h ↦ w (t + h) + w (t - h) - 2 * w t + (1 / α) * ψ₁ t * h ^ 2
    have hg_deriv : ∀ h, HasDerivAt g (w' (t + h) - w' (t - h) + (2 / α) * ψ₁ t * h) h :=
      fun h ↦ by
        have h1 := (hw_deriv (t + h)).comp h ((hasDerivAt_id h).const_add t)
        have h2 := (hw_deriv (t - h)).comp h ((hasDerivAt_id h).const_sub t)
        have h3 := (hasDerivAt_pow 2 h).const_mul ((1 / α) * ψ₁ t)
        exact (((h1.add h2).sub_const (2 * w t)).add h3).congr_deriv (by simp; ring)
    have hg'_bd : ∀ h ∈ Set.Icc 0 ε, |w' (t + h) - w' (t - h) + (2 / α) * ψ₁ t * h| ≤
        (2 * Mψ' / α) * ε ^ 2 := fun h ⟨hh0, hhε⟩ ↦ by
      let q : ℝ → ℝ := fun r ↦ w' r + (1 / α) * ψ₁ t * (r - t)
      have hq_d : ∀ r, HasDerivAt q (-(1 / α) * (ψ₁ r - ψ₁ t)) r := fun r ↦ by
        have h' := (hw'_deriv r).add (((hasDerivAt_id r).sub_const t).const_mul ((1 / α) * ψ₁ t))
        exact h'.congr_deriv (by dsimp only [ψ₁]; ring)
      have hq_bd : ∀ r ∈ Set.Icc (t - h) (t + h), ‖deriv q r‖ ≤ (Mψ' / α) * h := fun r hr ↦ by
        rw [(hq_d r).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hα)]
        have hr_t : |r - t| ≤ h := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
        calc (1 / α) * |ψ₁ r - ψ₁ t| ≤ (1 / α) * (Mψ' * |r - t|) :=
              mul_le_mul_of_nonneg_left (hMψ'_bd r t) (by positivity)
          _ ≤ (1 / α) * (Mψ' * h) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hr_t hMψ'_nn) (by positivity)
          _ = (Mψ' / α) * h := by ring
      have hq_mvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := q)
        (C := (Mψ' / α) * h) (s := Set.Icc (t - h) (t + h))
        (fun r _ ↦ (hq_d r).differentiableAt) hq_bd (convex_Icc _ _) ⟨by linarith, le_rfl⟩
        ⟨le_rfl, by linarith⟩
      have hq_eq : ‖q (t - h) - q (t + h)‖ = |w' (t + h) - w' (t - h) + (2 / α) * ψ₁ t * h| := by
        rw [Real.norm_eq_abs, ← abs_neg]; congr 1; dsimp [q]; ring
      have hlen : ‖(t - h) - (t + h)‖ = 2 * h := by
        rw [Real.norm_eq_abs, show (t - h) - (t + h) = -(2 * h) by ring, abs_neg,
          abs_of_nonneg (by linarith)]
      rw [hq_eq, hlen] at hq_mvt
      exact hq_mvt.trans (by
        rw [show (Mψ' / α) * h * (2 * h) = (2 * Mψ' / α) * h ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh0 hhε 2) (by positivity))
    have hg_mvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := g)
      (C := (2 * Mψ' / α) * ε ^ 2) (s := Set.Icc 0 ε) (fun h _ ↦ (hg_deriv h).differentiableAt)
      (fun h hh ↦ by rw [(hg_deriv h).deriv, Real.norm_eq_abs]; exact hg'_bd h hh)
      (convex_Icc 0 ε) ⟨hε.le, le_rfl⟩ ⟨le_rfl, hε.le⟩
    have hg0 : g 0 = 0 := by simp [g]; ring
    have hg_eq : ‖g 0 - g ε‖ = |g ε| := by rw [hg0, zero_sub, norm_neg, Real.norm_eq_abs]
    have hε_eq : ‖(0 : ℝ) - ε‖ = ε := by simp [Real.norm_eq_abs, abs_of_pos hε]
    rw [hg_eq, hε_eq] at hg_mvt
    rw [show |-α * (w (t + ε) + w (t - ε) - 2 * w t) / ε ^ 2 - ψ₁ t| = (α / ε ^ 2) * |g ε| by
      rw [← abs_of_pos (div_pos hα (sq_pos_of_pos hε)), ← abs_mul, ← abs_neg]
      congr 1; dsimp [g]; field_simp [hα.ne', hε.ne']; ring]
    exact (mul_le_mul_of_nonneg_left hg_mvt (by positivity)).trans_eq
      (by field_simp [hα.ne', hε.ne'])
  let Λ := nearestNeighborStencil 1
  let A_nn := (α / 2) • (1 : Matrix Λ Λ ℝ)
  have hne_st : (⟨e1Pos, (containsCoordBasis_nearestNeighborStencil 1 0).1⟩ : Λ) ≠
      ⟨e1Neg, (containsCoordBasis_nearestNeighborStencil 1 0).2⟩ :=
    ne_of_apply_ne Subtype.val e1Pos_ne_e1Neg
  have hnn_quad : ∀ (k : Fin 1 → ℤ) (ν : Λ → ℝ),
      (α / 2) * ∑ r : Fin 1,
        (ν ⟨Pi.single r 1, (containsCoordBasis_nearestNeighborStencil 1 r).1⟩ ^ 2 +
         ν ⟨Pi.single r (-1), (containsCoordBasis_nearestNeighborStencil 1 r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A_nn i j * ν j * ν i := fun _ ν ↦ by
    have hinner : ∀ i : Λ, (∑ j : Λ, A_nn i j * ν j * ν i) = (α / 2) * (ν i) ^ 2 := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp [A_nn, sq]; ring
      · intro j _ hji; simp [A_nn, hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [Fintype.sum_unique]; simp_rw [hinner]; rw [univ_nn_dim_one, Finset.sum_pair hne_st]
    exact le_of_eq (by dsimp [e1Pos, e1Neg]; ring)
  let M_st : ℝ := 1 + ∑ i : Λ, ((∑ r : Fin 1, (i.1 r).natAbs : ℕ) : ℝ) ^ 2
  let c_coerc : ℝ := (α / 2) / M_st
  have hc_pos : 0 < c_coerc := div_pos (half_pos hα)
    (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  let K_tot : ℝ := 18 * Mψ' + 2 * Mψ + 4 * α * Lw + 1
  have hK_pos : 0 < K_tot := by positivity
  have hz_l2 : Tendsto (fun ε ↦ eLpNorm (meshExtend ε (u_fam_ψ ε - w_fam ε)) 2
      (volume.restrict Q1)) (𝓝[>] 0) (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]; intro η hη
    let r₀ : ℝ := (min (η / 2) 1).toReal / 3
    have hr₀_pos : 0 < r₀ := div_pos (ENNReal.toReal_pos
      (lt_min (ENNReal.half_pos hη.ne') zero_lt_one).ne'
      ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne) (by positivity)
    let ε_bd : ℝ := min 1 ((c_coerc * r₀ / K_tot) ^ 2)
    filter_upwards [Ioo_mem_nhdsGT (show 0 < ε_bd by positivity)] with ε ⟨hε0, hε_lt⟩
    have hε1 : ε ≤ 1 := hε_lt.le.trans (min_le_left _ _)
    let z := u_fam_ψ ε - w_fam ε
    have hz_supp : IsSupportedOnGrid Q1 ε z := fun k hk ↦ by
      simp [z, (hu_ψ hε0 hε1).1 k hk, hw_supp k hk]
    let H := discreteH10NormSq Q1 Λ Metric.isBounded_ball ε hε0 z
    have hH_nn : 0 ≤ H := mul_nonneg (pow_nonneg hε0.le 1)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    let S := discreteGridFinset Q1 Metric.isBounded_ball hε0
    have hH_le : Real.sqrt H ≤ r₀ := by
      by_cases hH0 : H = 0
      · rw [hH0, Real.sqrt_zero]; exact hr₀_pos.le
      have hH_pos : 0 < H := lt_of_le_of_ne hH_nn (Ne.symm hH0)
      have hcoerc_z : c_coerc * H ≤ ε * ∑ k ∈ S, discreteDivOp ε Λ (fun _ ↦ A_nn) z k * z k := by
        have hnn := (discreteEnergy_coercive_of_nearestNeighbor Metric.isBounded_ball
          (isSymmetricStencil_nearestNeighborStencil 1)
          (containsCoordBasis_nearestNeighborStencil 1) hε0 (half_pos hα) hnn_quad).2 z hz_supp
        rwa [← sum_discreteDivOp_mul_eq (isSymmetricStencil_nearestNeighborStencil 1)
          Metric.isBounded_ball hε0 (fun _ ↦ A_nn) z hz_supp, pow_one] at hnn
      let S_int := S.filter fun k ↦ |ε * (k 0 : ℝ)| < 1 - ε
      let S_bd := S.filter fun k ↦ ¬(|ε * (k 0 : ℝ)| < 1 - ε)
      have hdiv_z : ∀ k ∈ S, discreteDivOp ε Λ (fun _ ↦ A_nn) z k =
          ψ₁ (ε * k 0) - discreteDivOp ε Λ (fun _ ↦ A_nn) (w_fam ε) k := fun k hk ↦ by
        have hz_add : u_fam_ψ ε = z + w_fam ε := by ext y; simp [z]
        have hlin := discreteDivOp_add ε Λ (fun _ ↦ A_nn) z (w_fam ε) k
        have hu_eq := (hu_ψ hε0 hε1).2 k (mem_discreteGridFinset.mp hk)
        have hgp : ψ (gridPoint ε k) = ψ₁ (ε * k 0) := by
          congr 1; ext i; rw [Subsingleton.elim i 0, toE1_apply]; rfl
        linarith [hz_add ▸ hu_eq]
      have hcard_ε : ε * (S.card : ℝ) ≤ 4 := by
        have h1 := discreteL2NormSq_le_two_mul_setIntegral_Q1 hε0 hε1 (fun _ ↦ 1)
        simp only [discreteL2NormSq_def, pow_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
          meshExtend_def, setIntegral_const, smul_eq_mul, Measure.real, volume_Q1_eq,
          ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2)] at h1
        linarith
      have hint_bd : ε * ∑ k ∈ S_int, discreteDivOp ε Λ (fun _ ↦ A_nn) z k * z k ≤
          18 * Mψ' * ε * Real.sqrt H := by
        have hres_int : ∀ k ∈ S_int, |discreteDivOp ε Λ (fun _ ↦ A_nn) z k| ≤ 2 * Mψ' * ε :=
          fun k hk ↦ by
            rcases Finset.mem_filter.mp hk with ⟨hkS, hk_in⟩
            have hin := abs_lt.mp hk_in
            have hcl : ∀ s : ℝ, |s| ≤ 1 → w (clamp1 s) = w s := fun s hs ↦ by
              rcases abs_le.mp hs with ⟨h1, h2⟩; simp [clamp1, min_eq_left h2, max_eq_left h1]
            rw [hdiv_z k hkS, discreteDivOp_const_nn_dim_one hε0.ne',
              show w_fam ε k = w (ε * k 0) from hcl _ (by rw [abs_le]; constructor <;> linarith),
              show w_fam ε (k + e1Pos) = w (ε * k 0 + ε) by
                simpa [w_fam, e1Pos, mul_add] using
                  hcl (ε * k 0 + ε) (by rw [abs_le]; constructor <;> linarith),
              show w_fam ε (k - e1Pos) = w (ε * k 0 - ε) by
                simpa [w_fam, e1Pos, mul_sub] using
                  hcl (ε * k 0 - ε) (by rw [abs_le]; constructor <;> linarith),
              abs_sub_comm]
            exact htaylor (ε * k 0) ε hε0
        have hsum_z_le : ε * ∑ k ∈ S_int, |z k| ≤ 9 * Real.sqrt H := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun k ↦ |z k|)
          simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, sq_abs] at hcs
          have hsub : ∑ k ∈ S_int, |z k| ≤ ∑ k ∈ S, |z k| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
              fun _ _ _ ↦ abs_nonneg _
          have hpoin := discreteL2NormSq_le_mul_discreteH10NormSq zero_lt_one Subset.rfl
            Metric.isBounded_ball (isSymmetricStencil_nearestNeighborStencil 1)
            (containsCoordBasis_nearestNeighborStencil 1) hε0 hε1 hz_supp
          refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
          calc (ε * ∑ k ∈ S_int, |z k|) ^ 2 ≤ ε ^ 2 * (∑ k ∈ S, |z k|) ^ 2 := by
                rw [mul_pow]; gcongr
            _ ≤ ε ^ 2 * ((S.card : ℝ) * ∑ k ∈ S, (z k) ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg ε)
            _ = (ε * S.card) * discreteL2NormSq Q1 Metric.isBounded_ball ε hε0 z := by
                rw [discreteL2NormSq_def, pow_one]; ring
            _ ≤ 4 * ((2 * 1 + 1) ^ 2 * H) := mul_le_mul hcard_ε hpoin
                (mul_nonneg (pow_nonneg hε0.le 1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
                (by positivity)
            _ ≤ (9 * Real.sqrt H) ^ 2 := by rw [mul_pow, Real.sq_sqrt hH_nn]; linarith
        calc ε * ∑ k ∈ S_int, discreteDivOp ε Λ (fun _ ↦ A_nn) z k * z k
            ≤ ε * ∑ k ∈ S_int, (2 * Mψ' * ε) * |z k| := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k hk ↦ (le_abs_self _).trans <| by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hres_int k hk) (abs_nonneg _)) hε0.le
          _ = (2 * Mψ' * ε) * (ε * ∑ k ∈ S_int, |z k|) := by rw [← Finset.mul_sum]; ring
          _ ≤ 18 * Mψ' * ε * Real.sqrt H := by
              nlinarith [mul_le_mul_of_nonneg_left hsum_z_le (show 0 ≤ 2 * Mψ' * ε by positivity)]
      have hbd_bd : ε * ∑ k ∈ S_bd, discreteDivOp ε Λ (fun _ ↦ A_nn) z k * z k ≤
          (2 * Mψ + 4 * α * Lw) * Real.sqrt ε * Real.sqrt H := by
        let S_pos := S.filter fun k ↦ 1 - ε ≤ ε * (k 0 : ℝ)
        let S_neg := S.filter fun k ↦ ε * (k 0 : ℝ) ≤ -(1 - ε)
        have hbd_sub : S_bd ⊆ S_pos ∪ S_neg := fun k hk ↦ by
          rcases Finset.mem_filter.mp hk with ⟨hkS, hnot⟩
          rcases le_or_gt (1 - ε) (ε * k 0) with hp | hp
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkS, hp⟩)
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkS, ?_⟩)
            rcases abs_cases (ε * (k 0 : ℝ)) with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [not_lt.mp hnot]
        have hcard_one : ∀ (P : (Fin 1 → ℤ) → Prop) [DecidablePred P],
            (∀ k₁ ∈ S, P k₁ → ∀ k₂ ∈ S, P k₂ → ε * |(k₁ 0 - k₂ 0 : ℝ)| < ε) →
            (S.filter P).card ≤ 1 := fun P _ hP ↦ Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ by
          rcases Finset.mem_filter.mp hk₁ with ⟨s₁, p₁⟩
          rcases Finset.mem_filter.mp hk₂ with ⟨s₂, p₂⟩
          ext i; rw [Subsingleton.elim i 0]
          have hlt1 : |(k₁ 0 - k₂ 0 : ℝ)| < 1 := lt_of_mul_lt_mul_left
            (by simpa [mul_one] using hP k₁ s₁ p₁ k₂ s₂ p₂) hε0.le
          have hint : |(k₁ 0 - k₂ 0 : ℤ)| < 1 := by exact_mod_cast hlt1
          exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hint)
        have hcard_bd : (S_bd.card : ℝ) ≤ 2 := by
          have hp : S_pos.card ≤ 1 := hcard_one _ fun k₁ s₁ p₁ k₂ s₂ p₂ ↦ by
            have u₁ := (abs_lt.mp (mem_Q1_iff.mp (mem_discreteGridFinset.mp s₁))).2
            have u₂ := (abs_lt.mp (mem_Q1_iff.mp (mem_discreteGridFinset.mp s₂))).2
            simp only [gridPoint_apply] at u₁ u₂
            rw [← abs_of_pos hε0, ← abs_mul, abs_of_pos hε0, mul_sub, abs_lt]
            constructor <;> linarith [p₁, p₂]
          have hn : S_neg.card ≤ 1 := hcard_one _ fun k₁ s₁ p₁ k₂ s₂ p₂ ↦ by
            have l₁ := (abs_lt.mp (mem_Q1_iff.mp (mem_discreteGridFinset.mp s₁))).1
            have l₂ := (abs_lt.mp (mem_Q1_iff.mp (mem_discreteGridFinset.mp s₂))).1
            simp only [gridPoint_apply] at l₁ l₂
            rw [← abs_of_pos hε0, ← abs_mul, abs_of_pos hε0, mul_sub, abs_lt]
            constructor <;> linarith [p₁, p₂]
          exact_mod_cast (Finset.card_le_card hbd_sub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add hp hn))
        have hpt_bd : ∀ k ∈ S_bd, ε * |discreteDivOp ε Λ (fun _ ↦ A_nn) z k * z k| ≤
            (Mψ + 2 * α * Lw) * Real.sqrt ε * Real.sqrt H := fun k hk ↦ by
          rcases Finset.mem_filter.mp hk with ⟨hkS, _⟩
          have hres_k : ε * |discreteDivOp ε Λ (fun _ ↦ A_nn) z k| ≤ Mψ * ε + 2 * α * Lw := by
            rw [hdiv_z k hkS, discreteDivOp_const_nn_dim_one hε0.ne']
            have hw_d1 : |w_fam ε (k + e1Pos) - w_fam ε k| ≤ Lw * ε := by
              simpa [w_fam, e1Pos, mul_add, abs_of_pos hε0] using
                hw_ext_lip (ε * k 0 + ε) (ε * k 0)
            have hw_d2 : |w_fam ε (k - e1Pos) - w_fam ε k| ≤ Lw * ε := by
              simpa [w_fam, e1Pos, mul_sub, abs_of_pos hε0] using
                hw_ext_lip (ε * k 0 - ε) (ε * k 0)
            have hsum_d : |w_fam ε (k + e1Pos) + w_fam ε (k - e1Pos) - 2 * w_fam ε k| ≤
                2 * Lw * ε := by
              rw [show w_fam ε (k + e1Pos) + w_fam ε (k - e1Pos) - 2 * w_fam ε k =
                (w_fam ε (k + e1Pos) - w_fam ε k) + (w_fam ε (k - e1Pos) - w_fam ε k) by ring]
              exact (abs_add_le _ _).trans (by linarith)
            have hdiv_w : ε * |-α * (w_fam ε (k + e1Pos) + w_fam ε (k - e1Pos) - 2 * w_fam ε k) /
                ε ^ 2| ≤ 2 * α * Lw := by
              rw [abs_div, abs_mul, abs_neg, abs_of_pos hα, abs_of_pos (sq_pos_of_pos hε0)]
              exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsum_d hα.le) (sq_nonneg ε)) hε0.le).trans_eq
                (by field_simp [hε0.ne'])
            calc ε * |ψ₁ (ε * k 0) - -α * (w_fam ε (k + e1Pos) + w_fam ε (k - e1Pos) -
                    2 * w_fam ε k) / ε ^ 2|
                ≤ ε * |ψ₁ (ε * k 0)| + ε * |-α * (w_fam ε (k + e1Pos) + w_fam ε (k - e1Pos) -
                    2 * w_fam ε k) / ε ^ 2| := by rw [← mul_add]; gcongr; exact abs_sub _ _
              _ ≤ Mψ * ε + 2 * α * Lw := by nlinarith [hMψ_bd (ε * k 0)]
          have hzk_le : |z k| ≤ Real.sqrt ε * Real.sqrt H := by
            have hstep : ∀ w_st : Λ, z (k + w_st.1) = 0 → |z k| ≤ Real.sqrt ε * Real.sqrt H :=
              fun w_st hzw ↦ by
                refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
                rw [show |z k| = ε * |latticeDiffOp ε w_st.1 z k| by
                    rw [latticeDiffOp_def, hzw, zero_sub, abs_div, abs_neg, abs_of_pos hε0,
                      mul_div_cancel₀ _ hε0.ne'],
                  mul_pow, mul_pow, Real.sq_sqrt hε0.le, Real.sq_sqrt hH_nn, sq_abs,
                  show H = ε * ∑ m ∈ discreteClosureFinset Q1 Λ Metric.isBounded_ball hε0,
                      ∑ i : Λ, (latticeDiffOp ε i.1 z m) ^ 2 by
                    dsimp only [H]; rw [discreteH10NormSq_def, pow_one]]
                have hk_cl : k ∈ discreteClosureFinset Q1 Λ Metric.isBounded_ball hε0 :=
                  mem_discreteClosureFinset.mpr (Or.inl (mem_discreteGridFinset.mp hkS))
                have hterm := (Finset.single_le_sum
                  (f := fun i : Λ ↦ (latticeDiffOp ε i.1 z k) ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w_st)).trans
                  (Finset.single_le_sum (f := fun m ↦ ∑ i : Λ, (latticeDiffOp ε i.1 z m) ^ 2)
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hk_cl)
                rw [← mul_assoc, ← pow_two]
                exact mul_le_mul_of_nonneg_left hterm (sq_nonneg ε)
            rcases Finset.mem_union.mp (hbd_sub hk) with hpos | hneg
            · refine hstep ⟨e1Pos, (containsCoordBasis_nearestNeighborStencil 1 0).1⟩ (hz_supp _ ?_)
              intro hm; have hlt := (abs_lt.mp (mem_Q1_iff.mp hm)).2
              simp only [gridPoint_apply, Pi.add_apply, e1Pos, Pi.single_eq_same, Int.cast_add,
                Int.cast_one, mul_add, mul_one] at hlt
              linarith [(Finset.mem_filter.mp hpos).2]
            · refine hstep ⟨e1Neg, (containsCoordBasis_nearestNeighborStencil 1 0).2⟩ (hz_supp _ ?_)
              intro hm; have hgt := (abs_lt.mp (mem_Q1_iff.mp hm)).1
              simp only [gridPoint_apply, Pi.add_apply, e1Neg, Pi.single_eq_same, Int.cast_add,
                Int.cast_neg, Int.cast_one, mul_add, mul_neg, mul_one] at hgt
              linarith [(Finset.mem_filter.mp hneg).2]
          calc ε * |discreteDivOp ε Λ (fun _ ↦ A_nn) z k * z k|
              = (ε * |discreteDivOp ε Λ (fun _ ↦ A_nn) z k|) * |z k| := by
                rw [abs_mul, mul_assoc]
            _ ≤ (Mψ * ε + 2 * α * Lw) * (Real.sqrt ε * Real.sqrt H) :=
                mul_le_mul hres_k hzk_le (abs_nonneg _) (by positivity)
            _ ≤ (Mψ + 2 * α * Lw) * (Real.sqrt ε * Real.sqrt H) :=
                mul_le_mul_of_nonneg_right (by nlinarith [mul_le_of_le_one_right hMψ_nn hε1])
                  (by positivity)
            _ = (Mψ + 2 * α * Lw) * Real.sqrt ε * Real.sqrt H := by ring
        calc ε * ∑ k ∈ S_bd, discreteDivOp ε Λ (fun _ ↦ A_nn) z k * z k
            ≤ ∑ k ∈ S_bd, (Mψ + 2 * α * Lw) * Real.sqrt ε * Real.sqrt H := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun k hk ↦ (mul_le_mul_of_nonneg_left (le_abs_self _)
                hε0.le).trans (hpt_bd k hk)
          _ = (S_bd.card : ℝ) * ((Mψ + 2 * α * Lw) * Real.sqrt ε * Real.sqrt H) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * ((Mψ + 2 * α * Lw) * Real.sqrt ε * Real.sqrt H) :=
              mul_le_mul_of_nonneg_right hcard_bd (by positivity)
          _ = (2 * Mψ + 4 * α * Lw) * Real.sqrt ε * Real.sqrt H := by ring
      have hsum_all : c_coerc * H ≤ K_tot * Real.sqrt ε * Real.sqrt H := by
        have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun k ↦ |ε * (k 0 : ℝ)| < 1 - ε)
          fun k ↦ discreteDivOp ε Λ (fun _ ↦ A_nn) z k * z k).symm
        have hε_le_sqrt : ε ≤ Real.sqrt ε := by
          conv_lhs => rw [← Real.sqrt_sq hε0.le]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hint_sqrt : 18 * Mψ' * ε * Real.sqrt H ≤ 18 * Mψ' * Real.sqrt ε * Real.sqrt H :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_le_sqrt (by positivity))
            (Real.sqrt_nonneg H)
        calc c_coerc * H
            ≤ ε * ∑ k ∈ S, discreteDivOp ε Λ (fun _ ↦ A_nn) z k * z k := hcoerc_z
          _ = ε * ∑ k ∈ S_int, discreteDivOp ε Λ (fun _ ↦ A_nn) z k * z k +
                ε * ∑ k ∈ S_bd, discreteDivOp ε Λ (fun _ ↦ A_nn) z k * z k := by
              rw [hsplit, mul_add]
          _ ≤ 18 * Mψ' * ε * Real.sqrt H +
                (2 * Mψ + 4 * α * Lw) * Real.sqrt ε * Real.sqrt H := add_le_add hint_bd hbd_bd
          _ ≤ (18 * Mψ' + 2 * Mψ + 4 * α * Lw) * Real.sqrt ε * Real.sqrt H := by linarith
          _ ≤ K_tot * Real.sqrt ε * Real.sqrt H :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by dsimp [K_tot]; linarith) (Real.sqrt_nonneg ε))
                (Real.sqrt_nonneg H)
      have h1 : c_coerc * Real.sqrt H ≤ K_tot * Real.sqrt ε :=
        le_of_mul_le_mul_right (by rwa [show c_coerc * Real.sqrt H * Real.sqrt H = c_coerc * H by
          rw [mul_assoc, Real.mul_self_sqrt hH_nn]]) (Real.sqrt_pos.mpr hH_pos)
      have hsqrt_ε : Real.sqrt ε ≤ c_coerc * r₀ / K_tot := by
        simpa [Real.sqrt_sq (by positivity : 0 ≤ c_coerc * r₀ / K_tot)] using
          Real.sqrt_le_sqrt (hε_lt.le.trans (min_le_right _ _))
      exact le_of_mul_le_mul_left (h1.trans ((mul_le_mul_of_nonneg_left hsqrt_ε hK_pos.le).trans_eq
        (mul_div_cancel₀ _ hK_pos.ne'))) hc_pos
    have hzS : ∀ k ∉ S, z k = 0 := fun k hk ↦ hz_supp k fun hc ↦ hk (mem_discreteGridFinset.mpr hc)
    obtain ⟨hmem, hsq0⟩ := memLp_meshExtend_volume_Q1 hε0 hzS
    have hnorm_le : eLpNorm (meshExtend ε z) 2 (volume.restrict Q1) ≤ ENNReal.ofReal (3 * r₀) := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (eLpNorm (meshExtend ε z) 2 volume).toReal ^ 2 =
          discreteL2NormSq Q1 Metric.isBounded_ball ε hε0 z := by
        rw [hsq0, discreteL2NormSq_def, pow_one]
      have hpoin := discreteL2NormSq_le_mul_discreteH10NormSq zero_lt_one Subset.rfl
        Metric.isBounded_ball (isSymmetricStencil_nearestNeighborStencil 1)
        (containsCoordBasis_nearestNeighborStencil 1) hε0 hε1 hz_supp
      rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hsq]
      exact (Real.sqrt_le_sqrt hpoin).trans <| by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * 1 + 1) ^ 2),
          show (2 * (1 : ℝ) + 1) ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        exact mul_le_mul_of_nonneg_left hH_le (by positivity)
    have h3r₀ : ENNReal.ofReal (3 * r₀) = min (η / 2) 1 := by
      dsimp [r₀]; rw [mul_div_cancel₀ _ (by norm_num),
        ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne]
    exact (hnorm_le.trans_eq h3r₀).trans ((min_le_left _ _).trans ENNReal.half_le_self)
  have hw_l2 : Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (w_fam ε) x - w (x 0)) 2
      (volume.restrict Q1)) (𝓝[>] 0) (𝓝 0) := by
    have hupper : Tendsto (fun ε ↦ volume.restrict Q1 Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ *
        ENNReal.ofReal (Lw * |ε|)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (Lw * |ε|)) (𝓝[>] 0) (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal
          (((continuous_const.mul continuous_abs).tendsto 0).mono_left nhdsWithin_le_nhds)
      simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.rpow_ne_top_of_nonneg
        (by positivity) (measure_ne_top (volume.restrict Q1) Set.univ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hw_cont : Continuous w := Differentiable.continuous fun t ↦ (hw_deriv t).differentiableAt
    refine eLpNorm_le_of_ae_bound ((measurable_meshExtend ε _).aestronglyMeasurable.sub
      (hw_cont.comp (PiLp.continuous_apply 2 _ 0)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x hx ↦ ?_)
    rcases abs_lt.mp (mem_Q1_iff.mp hx) with ⟨hx1, hx2⟩
    have hcell := (mem_gridCell.mp ((mem_gridCell_iff_meshIndex_eq hε x _).mpr rfl)) 0
    rw [Real.norm_eq_abs, meshExtend_def,
      show w (x 0) = w (clamp1 (x 0)) by simp [clamp1, min_eq_left hx2.le, max_eq_left hx1.le],
      abs_of_pos hε]
    exact (hw_ext_lip _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [abs_le]; constructor <;> linarith) hLw_pos.le)
  have hsum0 : Tendsto (fun ε ↦ eLpNorm (meshExtend ε (u_fam_ψ ε - w_fam ε)) 2 (volume.restrict Q1)
      + eLpNorm (fun x ↦ meshExtend ε (w_fam ε) x - w (x 0)) 2 (volume.restrict Q1))
      (𝓝[>] 0) (𝓝 0) := by simpa using hz_l2.add hw_l2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  rw [show (fun x ↦ meshExtend ε (u_fam_ψ ε) x - w (x 0)) =
      meshExtend ε (u_fam_ψ ε - w_fam ε) + (fun x ↦ meshExtend ε (w_fam ε) x - w (x 0)) by
    ext x; simp [meshExtend_def]]
  exact eLpNorm_add_le one_le_two

private lemma denseRange_testFunctionLp_two {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsOpen Q) : DenseRange (testFunctionLp (mu := volume) (Omega := ⟨Q, hQ⟩) 2) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Q, hQ⟩
  have hdense_ι : DenseRange (fun φ : 𝓓(Ω, ℝ) ↦
      (⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
        W1p0 volume Ω 2)) :=
    Metric.denseRange_iff.mpr fun v η hη ↦ by
      have hv_cl : (v : W1p volume Ω 2) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
        rw [← coe_w1p0Submodule]; exact v.2
      obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hv_cl η hη; exact ⟨φ, hdist⟩
  convert (W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).comp hdense_ι
    W1p0.valueL.continuous using 1
  ext φ; simp

private lemma setIntegral_mul_eq_inner_Q1 {f g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : MemLp f 2 (volume.restrict Q1)) {G : Lp ℝ 2 (volume.restrict Q1)}
    (hG : (G : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict Q1] g) :
    ∫ x in Q1, f x * g x = ⟪hf.toLp f, G⟫_ℝ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((hf.coeFn_toLp.and hG).mono fun x ⟨hfx, hgx⟩ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm])

private abbrev Λ1 : Finset (Fin 1 → ℤ) := nearestNeighborStencil 1

private abbrev nnMat1 (α : ℝ) : Matrix Λ1 Λ1 ℝ := (α / 2) • (1 : Matrix Λ1 Λ1 ℝ)

private abbrev contMat1 (α : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := α • (1 : Matrix (Fin 1) (Fin 1) ℝ)

private def c2Dim1 (α : ℝ) : ℝ :=
  (α / 2) / (1 + ∑ i : Λ1, ((∑ r : Fin 1, (i.1 r).natAbs : ℕ) : ℝ) ^ 2)

private lemma c2Dim1_pos {α : ℝ} (hα : 0 < α) : 0 < c2Dim1 α :=
  div_pos (half_pos hα)
    (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private def cdDim1 (α : ℝ) : ℝ := (3 / c2Dim1 α) ^ 2

private lemma exists_coercive_const_dim_one {α : ℝ} (hα : 0 < α) :
    ∃ C₀ > 0, ∀ w : W1p0 volume ⟨Q1, Metric.isOpen_ball⟩ 2,
      C₀ * ‖w‖ ^ 2 ≤ TauCeti.PDE.energyFormH1 (fun _ ↦ contMat1 α) 0 0
        (w : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2)
        (w : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) := by
  have hEll := TauCeti.PDE.uniformlyEllipticOn_const_smul_one_self (n := Fin 1) Q1 hα
  have hcoeff := memLp_energyIntegrand_const_elliptic Metric.isOpen_ball hEll
  have hco := TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball
    (n := 0) (Omega := ⟨Q1, Metric.isOpen_ball⟩) (b := 0) (c := 0) hEll
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero])
    (gamma := 0) (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero])
    (fun _ _ ↦ le_rfl) Subset.rfl (by simpa using hEll.pos)
  rcases hco hcoeff with ⟨C₀, hC₀, hlow⟩
  exact ⟨C₀, hC₀, fun w ↦ by
    have hw := hlow w; rw [TauCeti.PDE.energyFormH1L0_apply] at hw
    simpa [sq, mul_assoc] using hw⟩

private lemma discreteDirichlet_dim_one_bound {α : ℝ} (hα : 0 < α)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (rhs : (Fin 1 → ℤ) → ℝ) :
    (∃! u : (Fin 1 → ℤ) → ℝ, IsSupportedOnGrid Q1 ε u ∧
      ∀ k ∈ discreteGrid Q1 ε, discreteDivOp ε Λ1 (fun _ ↦ nnMat1 α) u k = rhs k) ∧
    ∀ u : (Fin 1 → ℤ) → ℝ, IsSupportedOnGrid Q1 ε u →
      (∀ k ∈ discreteGrid Q1 ε, discreteDivOp ε Λ1 (fun _ ↦ nnMat1 α) u k = rhs k) →
      discreteH10NormSq Q1 Λ1 Metric.isBounded_ball ε hε u ≤
        2 * cdDim1 α * (eLpNorm (meshExtend ε rhs) 2 (volume.restrict Q1)).toReal ^ 2 := by
  have hne_st : (⟨e1Pos, (containsCoordBasis_nearestNeighborStencil 1 0).1⟩ : Λ1) ≠
      ⟨e1Neg, (containsCoordBasis_nearestNeighborStencil 1 0).2⟩ :=
    ne_of_apply_ne Subtype.val e1Pos_ne_e1Neg
  have hnn_quad : ∀ (k : Fin 1 → ℤ) (ν : Λ1 → ℝ),
      (α / 2) * ∑ r : Fin 1,
        (ν ⟨Pi.single r 1, (containsCoordBasis_nearestNeighborStencil 1 r).1⟩ ^ 2 +
         ν ⟨Pi.single r (-1), (containsCoordBasis_nearestNeighborStencil 1 r).2⟩ ^ 2) ≤
      ∑ i : Λ1, ∑ j : Λ1, nnMat1 α i j * ν j * ν i := fun _ ν ↦ by
    have hinner : ∀ i : Λ1, (∑ j : Λ1, nnMat1 α i j * ν j * ν i) = (α / 2) * (ν i) ^ 2 :=
      fun i ↦ by
        rw [Finset.sum_eq_single i]
        · simp [nnMat1, sq]; ring
        · intro j _ hji; simp [nnMat1, hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [Fintype.sum_unique]; simp_rw [hinner]; rw [univ_nn_dim_one, Finset.sum_pair hne_st]
    exact le_of_eq (by dsimp [e1Pos, e1Neg]; ring)
  have hco := (discreteEnergy_coercive_of_nearestNeighbor (Q := Q1) Metric.isBounded_ball
    (isSymmetricStencil_nearestNeighborStencil 1)
    (containsCoordBasis_nearestNeighborStencil 1) hε (half_pos hα) hnn_quad).2
  have hc₂_pos := c2Dim1_pos hα
  change ∀ v : (Fin 1 → ℤ) → ℝ, IsSupportedOnGrid Q1 ε v →
      c2Dim1 α * discreteH10NormSq Q1 Λ1 Metric.isBounded_ball ε hε v ≤ _ at hco
  obtain ⟨_, _, hsol⟩ := existsUnique_discreteDirichlet (Q := Q1) zero_lt_one Subset.rfl
    Metric.isBounded_ball (isSymmetricStencil_nearestNeighborStencil 1)
    (containsCoordBasis_nearestNeighborStencil 1) hε hε1 hc₂_pos hco
  refine ⟨(hsol rhs).1, fun u hu_s hu_e ↦ ?_⟩
  let H := discreteH10NormSq Q1 Λ1 Metric.isBounded_ball ε hε u
  have hH_nn : 0 ≤ H := mul_nonneg (pow_nonneg hε.le 1)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hL2_le : discreteL2NormSq Q1 Metric.isBounded_ball ε hε rhs ≤
      2 * (eLpNorm (meshExtend ε rhs) 2 (volume.restrict Q1)).toReal ^ 2 := by
    refine (discreteL2NormSq_le_two_mul_setIntegral_Q1 hε hε1 rhs).trans (le_of_eq ?_)
    congr 1
    have hm := memLp_meshExtend_Q1 hε rhs
    rw [← Lp.norm_toLp _ hm, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by simp [hx, Real.norm_eq_abs, sq_abs])
  by_cases hH0 : H = 0
  · change H ≤ _; rw [hH0]; have : 0 ≤ cdDim1 α := sq_nonneg _; positivity
  have hH_pos : 0 < H := lt_of_le_of_ne hH_nn (Ne.symm hH0)
  have hpair : c2Dim1 α * H ≤ ε * ∑ k ∈ discreteGridFinset Q1 Metric.isBounded_ball hε,
      rhs k * u k := (hco u hu_s).trans <| by
    rw [← sum_discreteDivOp_mul_eq (isSymmetricStencil_nearestNeighborStencil 1)
      Metric.isBounded_ball hε (fun _ ↦ nnMat1 α) u hu_s, pow_one]
    exact le_of_eq (congr_arg (ε * ·) (Finset.sum_congr rfl fun k hk ↦ by
      rw [hu_e k (mem_discreteGridFinset.mp hk)]))
  have hcs : (ε * ∑ k ∈ discreteGridFinset Q1 Metric.isBounded_ball hε, rhs k * u k) ^ 2 ≤
      discreteL2NormSq Q1 Metric.isBounded_ball ε hε rhs *
        discreteL2NormSq Q1 Metric.isBounded_ball ε hε u := by
    rw [discreteL2NormSq_def, discreteL2NormSq_def, pow_one, mul_pow]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ rhs u)
      (sq_nonneg ε)).trans_eq (by ring)
  have hpoin := discreteL2NormSq_le_mul_discreteH10NormSq (Q := Q1) zero_lt_one Subset.rfl
    Metric.isBounded_ball (isSymmetricStencil_nearestNeighborStencil 1)
    (containsCoordBasis_nearestNeighborStencil 1) hε hε1 hu_s
  have hsq := (pow_le_pow_left₀ (mul_nonneg hc₂_pos.le hH_nn) hpair 2).trans <| hcs.trans <|
    mul_le_mul_of_nonneg_left hpoin
      (mul_nonneg (pow_nonneg hε.le 1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hcancel : c2Dim1 α ^ 2 * H ≤ 9 * discreteL2NormSq Q1 Metric.isBounded_ball ε hε rhs :=
    le_of_mul_le_mul_right (by linarith [show c2Dim1 α ^ 2 * H * H = (c2Dim1 α * H) ^ 2 by ring])
      hH_pos
  have hH_cd : H ≤ cdDim1 α * discreteL2NormSq Q1 Metric.isBounded_ball ε hε rhs := by
    rw [cdDim1, div_pow, div_mul_eq_mul_div]
    exact (le_div_iff₀ (pow_pos hc₂_pos 2)).mpr (by linarith)
  have hcd_nn : 0 ≤ cdDim1 α := sq_nonneg _
  exact hH_cd.trans ((mul_le_mul_of_nonneg_left hL2_le hcd_nn).trans_eq (by ring))

private lemma norm_value_sub_le_of_isWeakSolutionDirichlet_const {α : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hEll : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (fun _ ↦ contMat1 α) α α)
    {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hC₀_low : ∀ w : W1p0 volume Ω 2,
      C₀ * ‖w‖ ^ 2 ≤ TauCeti.PDE.energyFormH1 (fun _ ↦ contMat1 α) 0 0
        (w : W1p volume Ω 2) (w : W1p volume Ω 2))
    {f₁ f₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))}
    {u₁ u₂ : W1p0 volume Ω 2}
    (hu₁ : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ contMat1 α) 0 0 f₁ u₁)
    (hu₂ : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ contMat1 α) 0 0 f₂ u₂) :
    ‖W1p.value (u₁ : W1p volume Ω 2) - W1p.value (u₂ : W1p volume Ω 2)‖ ≤
      C₀⁻¹ * ‖f₁ - f₂‖ := by
  have hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand ((fun _ ↦ contMat1 α) x)
      ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
      ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x)) ⊤ (volume.restrict Ω) :=
    memLp_energyIntegrand_const_elliptic Ω.isOpen hEll
  have hcoe_sub : ((u₁ - u₂ : W1p0 volume Ω 2) : W1p volume Ω 2) =
      (u₁ : W1p volume Ω 2) - (u₂ : W1p volume Ω 2) := rfl
  have hsol_diff : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ contMat1 α) 0 0
      (f₁ - f₂) (u₁ - u₂) := by
    rw [TauCeti.PDE.isWeakSolutionDirichlet_iff]
    intro v
    have h1 := hu₁.energyFormH1_eq_dirichletForcing v
    have h2 := hu₂.energyFormH1_eq_dirichletForcing v
    rw [TauCeti.PDE.dirichletForcing_apply] at h1 h2
    have hset := TauCeti.PDE.dirichletForcing_apply_eq_setIntegral (f := f₁ - f₂) v
    rw [TauCeti.PDE.dirichletForcing_apply] at hset
    rw [hcoe_sub, TauCeti.PDE.energyFormH1_sub_left hcoeff, h1, h2]
    exact (inner_sub_left f₁ f₂ (W1p.value (v : W1p volume Ω 2))).symm.trans hset
  have hn := TauCeti.PDE.norm_le_of_isWeakSolutionDirichlet hC₀_pos hC₀_low hsol_diff
  have hval_sub : W1p.value (u₁ : W1p volume Ω 2) - W1p.value (u₂ : W1p volume Ω 2) =
      W1p.value ((u₁ - u₂ : W1p0 volume Ω 2) : W1p volume Ω 2) :=
    (Lp.ext ((Lp.coeFn_sub (W1p.value (u₁ : W1p volume Ω 2))
        (W1p.value (u₂ : W1p volume Ω 2))).trans
      (TauCeti.W1p.value_sub_ae (u₁ : W1p volume Ω 2) (u₂ : W1p volume Ω 2)).symm)).trans
      (congrArg (W1p.value (mu := volume) (Omega := Ω) (p := 2)) hcoe_sub.symm)
  rw [hval_sub, inv_mul_eq_div]
  exact (W1p.norm_value_le _).trans hn

private lemma tendsto_eLpNorm_u_const_dim_one {α : ℝ} (hα : 0 < α)
    (f : Lp ℝ 2 (volume.restrict Q1)) (f_fam : ℝ → (Fin 1 → ℤ) → ℝ)
    (hf_conv : Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (f_fam ε) x - f x) 2
      (volume.restrict Q1)) (𝓝[>] 0) (𝓝 0))
    (u_fam : ℝ → (Fin 1 → ℤ) → ℝ)
    (hu_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSupportedOnGrid Q1 ε (u_fam ε) ∧
      ∀ k ∈ discreteGrid Q1 ε, discreteDivOp ε Λ1 (fun _ ↦ nnMat1 α) (u_fam ε) k = f_fam ε k)
    (u₀ : W1p0 volume ⟨Q1, Metric.isOpen_ball⟩ 2)
    (hu₀ : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ contMat1 α) 0 0 f u₀) :
    Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (u_fam ε) x -
      W1p.value (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x) 2 (volume.restrict Q1))
      (𝓝[>] 0) (𝓝 0) := by
  classical
  have hEll := TauCeti.PDE.uniformlyEllipticOn_const_smul_one_self (n := Fin 1) Q1 hα
  obtain ⟨C₀, hC₀_pos, hC₀_low⟩ := exists_coercive_const_dim_one hα
  have hCd_nn : 0 ≤ cdDim1 α := sq_nonneg _
  rw [ENNReal.tendsto_nhds_zero]; intro η hη
  let r_target : ℝ := (min (η / 2) 1).toReal
  have hr_pos : 0 < r_target := ENNReal.toReal_pos
    (lt_min (ENNReal.half_pos hη.ne') zero_lt_one).ne'
    ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  let K_stab : ℝ := 3 * Real.sqrt (2 * cdDim1 α) + C₀⁻¹ + 1
  have hK_pos : 0 < K_stab := by positivity
  let δ_f : ℝ := r_target / (4 * K_stab)
  obtain ⟨ψ, hψ_dist⟩ := Metric.denseRange_iff.mp (denseRange_testFunctionLp_two
    Metric.isOpen_ball) f δ_f (by positivity)
  let ψ_lp : Lp ℝ 2 (volume.restrict Q1) := testFunctionLp 2 ψ
  obtain ⟨u₀_ψ, hu₀_ψ, -⟩ := existsUnique_dirichlet_const_of_subset_ball Metric.isOpen_ball
    Subset.rfl hEll ψ_lp
  obtain ⟨w, w', hw_m1, hw_p1, hw'_cont, hw_deriv, hw'_deriv, hW_val⟩ :=
    exists_smooth_1d_dirichlet_sol hα ψ hu₀_ψ
  have hex_uψ : ∀ ε : ℝ, ∃ u : (Fin 1 → ℤ) → ℝ, 0 < ε → ε ≤ 1 → IsSupportedOnGrid Q1 ε u ∧
      ∀ k ∈ discreteGrid Q1 ε, discreteDivOp ε Λ1 (fun _ ↦ nnMat1 α) u k = ψ (gridPoint ε k) :=
    fun ε ↦ by
      by_cases hε : 0 < ε ∧ ε ≤ 1
      · exact ⟨(discreteDirichlet_dim_one_bound hα hε.1 hε.2 _).1.choose,
          fun _ _ ↦ (discreteDirichlet_dim_one_bound hα hε.1 hε.2 _).1.choose_spec.1⟩
      · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hε⟩
  choose u_fam_ψ hu_ψ using hex_uψ
  have hψ_l2 := smooth_forcing_l2_tendsto_zero_dim_one hα ψ hw_m1 hw_p1 hw'_cont hw_deriv
    hw'_deriv (fun {ε} h1 h2 ↦ hu_ψ ε h1 h2)
  have hψ_grid_conv := tendsto_eLpNorm_meshExtend_gridPoint Metric.isBounded_ball ψ.continuous
    ψ.hasCompactSupport (testFunctionLp_apply_ae 2 ψ)
  have hcont_diff : ‖W1p.value (u₀_ψ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) -
      W1p.value (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2)‖ ≤ C₀⁻¹ * δ_f :=
    (norm_value_sub_le_of_isWeakSolutionDirichlet_const hEll hC₀_pos hC₀_low hu₀_ψ hu₀).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm, dist_comm]; exact hψ_dist.le)
        (inv_nonneg.mpr hC₀_pos.le))
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ), hu_ev,
    ENNReal.tendsto_nhds_zero.mp hf_conv (ENNReal.ofReal δ_f)
      (ENNReal.ofReal_pos.mpr (by positivity)),
    ENNReal.tendsto_nhds_zero.mp hψ_grid_conv (ENNReal.ofReal δ_f)
      (ENNReal.ofReal_pos.mpr (by positivity)),
    ENNReal.tendsto_nhds_zero.mp hψ_l2 (ENNReal.ofReal (r_target / 4))
      (ENNReal.ofReal_pos.mpr (by positivity))]
    with ε ⟨hε0, hε1⟩ ⟨hu_s, hu_e⟩ hf_ε hψg_ε huψ_ε
  let diff_u := u_fam ε - u_fam_ψ ε
  let diff_f := fun k ↦ f_fam ε k - ψ (gridPoint ε k)
  have hdu_s : IsSupportedOnGrid Q1 ε diff_u := fun k hk ↦ by
    simp [diff_u, hu_s k hk, (hu_ψ ε hε0 hε1).1 k hk]
  have hdu_e : ∀ k ∈ discreteGrid Q1 ε, discreteDivOp ε Λ1 (fun _ ↦ nnMat1 α) diff_u k = diff_f k :=
    fun k hk ↦ by
      have hadd : u_fam ε = diff_u + u_fam_ψ ε := by ext y; simp [diff_u]
      have hl := discreteDivOp_add ε Λ1 (fun _ ↦ nnMat1 α) diff_u (u_fam_ψ ε) k
      linarith [hadd ▸ hu_e k hk, (hu_ψ ε hε0 hε1).2 k hk]
  have hdf_norm : (eLpNorm (meshExtend ε diff_f) 2 (volume.restrict Q1)).toReal ≤ 3 * δ_f := by
    have htri : eLpNorm (meshExtend ε diff_f) 2 (volume.restrict Q1) ≤
        ENNReal.ofReal (3 * δ_f) := by
      have h1 : eLpNorm (fun x ↦ meshExtend ε (f_fam ε) x - ψ_lp x) 2
          (volume.restrict Q1) ≤ ENNReal.ofReal (2 * δ_f) := by
        rw [show (fun x ↦ meshExtend ε (f_fam ε) x - ψ_lp x) =
            (fun x ↦ meshExtend ε (f_fam ε) x - f x) +
            (fun x ↦ f x - ψ_lp x) by
          ext x; simp]
        refine (eLpNorm_add_le one_le_two).trans ?_
        have hfp : eLpNorm (fun x ↦ f x - ψ_lp x) 2 (volume.restrict Q1) ≤
            ENNReal.ofReal δ_f := by
          have heq : (fun x ↦ (f : EuclideanSpace ℝ (Fin 1) → ℝ) x - ψ_lp x)
              =ᵐ[volume.restrict Q1] (f - ψ_lp : Lp ℝ 2 (volume.restrict Q1)) :=
            (Lp.coeFn_sub f ψ_lp).symm
          rw [eLpNorm_congr_ae heq,
            ← ENNReal.ofReal_toReal (Lp.memLp (f - ψ_lp)).eLpNorm_lt_top.ne, ← Lp.norm_def]
          rw [dist_eq_norm] at hψ_dist
          exact ENNReal.ofReal_le_ofReal (by simpa only [ψ_lp] using hψ_dist.le)
        rw [show (2 * δ_f : ℝ) = δ_f + δ_f by ring,
          ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add hf_ε hfp
      rw [show meshExtend ε diff_f =
          (fun x ↦ meshExtend ε (f_fam ε) x - ψ_lp x) -
          (fun x ↦ meshExtend ε (fun k ↦ ψ (gridPoint ε k)) x - ψ_lp x) by
        ext x; simp [diff_f, meshExtend_def]]
      refine (eLpNorm_sub_le one_le_two).trans ?_
      rw [show (3 * δ_f : ℝ) = 2 * δ_f + δ_f by ring,
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add h1 hψg_ε
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htri).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hdu_l2 : eLpNorm (meshExtend ε diff_u) 2 (volume.restrict Q1) ≤
      ENNReal.ofReal (3 * Real.sqrt (2 * cdDim1 α) * (3 * δ_f)) := by
    have hH_le := (discreteDirichlet_dim_one_bound hα hε0 hε1 diff_f).2 diff_u hdu_s hdu_e
    let S := discreteGridFinset Q1 Metric.isBounded_ball hε0
    have hzS : ∀ k ∉ S, diff_u k = 0 := fun k hk ↦
      hdu_s k fun hc ↦ hk (mem_discreteGridFinset.mpr hc)
    obtain ⟨hmem, hsq0⟩ := memLp_meshExtend_volume_Q1 hε0 hzS
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : (eLpNorm (meshExtend ε diff_u) 2 volume).toReal ^ 2 =
        discreteL2NormSq Q1 Metric.isBounded_ball ε hε0 diff_u := by
      rw [hsq0, discreteL2NormSq_def, pow_one]
    have hpoin := discreteL2NormSq_le_mul_discreteH10NormSq (Q := Q1) zero_lt_one Subset.rfl
      Metric.isBounded_ball (isSymmetricStencil_nearestNeighborStencil 1)
      (containsCoordBasis_nearestNeighborStencil 1) hε0 hε1 hdu_s
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hsq]
    exact (Real.sqrt_le_sqrt
        (hpoin.trans (mul_le_mul_of_nonneg_left hH_le (by positivity)))).trans <| by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * 1 + 1) ^ 2),
        Real.sqrt_mul (by positivity : 0 ≤ 2 * cdDim1 α), Real.sqrt_sq ENNReal.toReal_nonneg,
        show (2 * (1 : ℝ) + 1) ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdf_norm (by positivity))
          (by norm_num : (0 : ℝ) ≤ 3)
  have hmid_l2 : eLpNorm (fun x ↦ meshExtend ε (u_fam_ψ ε) x -
      W1p.value (u₀_ψ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x) 2 (volume.restrict Q1) ≤
      ENNReal.ofReal (r_target / 4) := by
    have heq : (fun x ↦ meshExtend ε (u_fam_ψ ε) x -
        W1p.value (u₀_ψ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x) =ᵐ[volume.restrict Q1]
        (fun x ↦ meshExtend ε (u_fam_ψ ε) x - w (x 0)) :=
      hW_val.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [eLpNorm_congr_ae heq]
    exact huψ_ε
  have htail_l2 : eLpNorm (fun x ↦ W1p.value (u₀_ψ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x -
      W1p.value (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x) 2 (volume.restrict Q1) ≤
      ENNReal.ofReal (C₀⁻¹ * δ_f) := by
    let vψ : Lp ℝ 2 (volume.restrict Q1) :=
      W1p.value (u₀_ψ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2)
    let v₀ : Lp ℝ 2 (volume.restrict Q1) :=
      W1p.value (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2)
    have hsub_ae : (fun x ↦ (vψ : EuclideanSpace ℝ (Fin 1) → ℝ) x - v₀ x)
        =ᵐ[volume.restrict Q1] (vψ - v₀ : Lp ℝ 2 (volume.restrict Q1)) :=
      (Lp.coeFn_sub vψ v₀).symm
    change eLpNorm (fun x ↦ (vψ : EuclideanSpace ℝ (Fin 1) → ℝ) x - v₀ x) 2
      (volume.restrict Q1) ≤ ENNReal.ofReal (C₀⁻¹ * δ_f)
    rw [eLpNorm_congr_ae hsub_ae,
      ← ENNReal.ofReal_toReal (Lp.memLp (vψ - v₀)).eLpNorm_lt_top.ne, ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal hcont_diff
  have hsplit : eLpNorm (fun x ↦ meshExtend ε (u_fam ε) x -
      W1p.value (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x) 2 (volume.restrict Q1) ≤
      ENNReal.ofReal (3 * Real.sqrt (2 * cdDim1 α) * (3 * δ_f) + r_target / 4 + C₀⁻¹ * δ_f) := by
    rw [show (fun x ↦ meshExtend ε (u_fam ε) x -
          W1p.value (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x) =
        meshExtend ε diff_u +
        ((fun x ↦ meshExtend ε (u_fam_ψ ε) x -
          W1p.value (u₀_ψ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x) +
         (fun x ↦ W1p.value (u₀_ψ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x -
          W1p.value (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x)) by
      ext x; simp [diff_u, meshExtend_def]]
    refine (eLpNorm_add_le one_le_two).trans ?_
    refine (add_le_add hdu_l2 (eLpNorm_add_le one_le_two)).trans ?_
    refine (add_le_add le_rfl (add_le_add hmid_l2 htail_l2)).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), add_assoc]
  have hsum_lt : 3 * Real.sqrt (2 * cdDim1 α) * (3 * δ_f) + r_target / 4 + C₀⁻¹ * δ_f ≤
      r_target := by
    have hcoef : 9 * Real.sqrt (2 * cdDim1 α) + C₀⁻¹ ≤ 3 * K_stab := by
      dsimp [K_stab]; linarith [inv_pos.mpr hC₀_pos]
    have hδ_mul : (9 * Real.sqrt (2 * cdDim1 α) + C₀⁻¹) * δ_f ≤ 3 * (r_target / 4) := by
      calc (9 * Real.sqrt (2 * cdDim1 α) + C₀⁻¹) * δ_f
          ≤ (3 * K_stab) * (r_target / (4 * K_stab)) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = 3 * (r_target / 4) := by field_simp [hK_pos.ne']
    linarith
  have hrt_eq : ENNReal.ofReal r_target = min (η / 2) 1 := by
    dsimp [r_target]
    exact ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  refine (hsplit.trans (ENNReal.ofReal_le_ofReal hsum_lt)).trans ?_
  rw [hrt_eq]
  exact (min_le_left _ _).trans ENNReal.half_le_self

/-- **One-dimensional constant-coefficient discrete $H$-convergence**: for every $\alpha > 0$,
the constant nearest-neighbor difference operator $(\alpha / 2) I_{\Lambda_{\mathrm{nn}}}$
discretely $H$-converges on $B(0, 1) \subseteq \mathbb{R}^1$ to $\alpha I_1$. -/
theorem discreteHConvergesOn_const_dim_one {α : ℝ} (hα : 0 < α) :
    DiscreteHConvergesOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) Metric.isOpen_ball
      (nearestNeighborStencil 1)
      (fun _ _ ↦ (α / 2) • (1 : Matrix (nearestNeighborStencil 1) (nearestNeighborStencil 1) ℝ))
      (fun _ ↦ α • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  classical
  let Λ := Λ1
  let A_nn := nnMat1 α
  let A₀ := contMat1 α
  rw [discreteHConvergesOn_iff]
  intro f f_fam hf_conv u_fam hu_ev u₀ hu₀
  have hu_strong := tendsto_eLpNorm_u_const_dim_one hα f f_fam hf_conv u_fam hu_ev u₀ hu₀
  have hpart_a : ∀ g, MemLp g 2 (volume.restrict Q1) →
      Tendsto (fun ε ↦ ∫ x in Q1, meshExtend ε (u_fam ε) x * g x) (𝓝[>] 0)
        (𝓝 (∫ x in Q1, W1p.value (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x * g x)) := by
    intro g hg
    let u₀_val : Lp ℝ 2 (volume.restrict Q1) :=
      W1p.value (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2)
    let G : Lp ℝ 2 (volume.restrict Q1) := hg.toLp g
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm0 : Tendsto (fun ε ↦ (eLpNorm (fun x ↦ meshExtend ε (u_fam ε) x - u₀_val x) 2
        (volume.restrict Q1)).toReal * ‖G‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        hu_strong).mul_const ‖G‖
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm0
    filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
    have hmemε := memLp_meshExtend_Q1 hε0 (u_fam ε)
    let Uε : Lp ℝ 2 (volume.restrict Q1) := hmemε.toLp (meshExtend ε (u_fam ε))
    rw [setIntegral_mul_eq_inner_Q1 hmemε hg.coeFn_toLp,
      setIntegral_mul_eq_inner_Q1 (Lp.memLp u₀_val) hg.coeFn_toLp]
    change ‖⟪Uε, G⟫_ℝ - ⟪(Lp.memLp u₀_val).toLp u₀_val, G⟫_ℝ‖ ≤ _
    rw [Lp.toLp_coeFn, ← inner_sub_left, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm (Uε - u₀_val) G).trans ?_
    refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _)
    rw [Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae ((Lp.coeFn_sub Uε u₀_val).trans
      (hmemε.coeFn_toLp.sub EventuallyEq.rfl))
  have hCd_nn : 0 ≤ cdDim1 α := sq_nonneg _
  let B₀ : ℝ := Real.sqrt (2 * cdDim1 α) * (1 + ‖f‖)
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have hH10_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ hε : 0 < ε, ε ≤ 1 ∧ IsSupportedOnGrid Q1 ε (u_fam ε) ∧
      discreteH10NormSq Q1 Λ Metric.isBounded_ball ε hε (u_fam ε) ≤ B₀ ^ 2 := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ), hu_ev,
      ENNReal.tendsto_nhds_zero.mp hf_conv 1 one_pos] with ε ⟨hε0, hε1⟩ ⟨hu_s, hu_e⟩ hf1
    refine ⟨hε0, hε1, hu_s, ?_⟩
    have hf_le : (eLpNorm (meshExtend ε (f_fam ε)) 2 (volume.restrict Q1)).toReal ≤ 1 + ‖f‖ := by
      have hadd : eLpNorm (meshExtend ε (f_fam ε)) 2 (volume.restrict Q1) ≤
          ENNReal.ofReal (1 + ‖f‖) := by
        rw [show meshExtend ε (f_fam ε) =
            (fun x ↦ meshExtend ε (f_fam ε) x - f x) + f by ext x; simp]
        refine (eLpNorm_add_le one_le_two).trans ?_
        rw [ENNReal.ofReal_add zero_le_one (norm_nonneg f), ENNReal.ofReal_one,
          ← ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_lt_top.ne, ← Lp.norm_def]
        exact add_le_add hf1 le_rfl
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hadd).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hH := (discreteDirichlet_dim_one_bound hα hε0 hε1 (f_fam ε)).2 (u_fam ε) hu_s hu_e
    have hsq : (eLpNorm (meshExtend ε (f_fam ε)) 2 (volume.restrict Q1)).toReal ^ 2 ≤
        (1 + ‖f‖) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hf_le 2
    calc discreteH10NormSq Q1 Λ Metric.isBounded_ball ε hε0 (u_fam ε)
        ≤ 2 * cdDim1 α * (1 + ‖f‖) ^ 2 :=
          hH.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
      _ = B₀ ^ 2 := by dsimp [B₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hpart_b : ∀ (r : Fin 1) g, MemLp g 2 (volume.restrict Q1) →
      Tendsto (fun ε ↦ ∫ x in Q1,
        meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x * g x) (𝓝[>] 0)
        (𝓝 (∫ x in Q1, W1p.gradient (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x r * g x)) := by
    intro r g hg
    refine tendsto_integral_meshExtend_latticeDiffOp_w1p0 Metric.isOpen_ball u₀ hpart_a r
      ⟨B₀, ?_⟩ hg
    filter_upwards [hH10_ev] with ε ⟨hε0, _, hu_s, hH⟩
    refine (eLpNorm_meshExtend_latticeDiffOp_le Metric.isBounded_ball
      (isSymmetricStencil_nearestNeighborStencil 1) hε0 hu_s
      (containsCoordBasis_nearestNeighborStencil 1 r).1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (Real.sqrt_le_sqrt hH).trans_eq (Real.sqrt_sq hB₀_nn)
  refine ⟨hpart_a, hpart_b, fun r g hg ↦ ?_⟩
  rw [Subsingleton.elim r 0]
  have hlim_rhs : ∫ x in Q1,
      ((fun _ ↦ A₀) x *ᵥ W1p.gradient (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x) 0 * g x =
      (α / 2) * (∫ x in Q1,
        W1p.gradient (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x 0 * g x) +
      (α / 2) * (∫ x in Q1,
        W1p.gradient (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x 0 * g x) := by
    have hmul : ∀ v : EuclideanSpace ℝ (Fin 1), (A₀ *ᵥ v.ofLp) 0 = α * v 0 := fun v ↦ by
      simp [A₀, Matrix.smul_mulVec]
    have hl : (∫ x in Q1, ((fun _ ↦ A₀) x *ᵥ
        W1p.gradient (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x) 0 * g x) =
        α * (∫ x in Q1, W1p.gradient (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x 0 * g x) := by
      simp_rw [hmul, mul_assoc, integral_const_mul]
    rw [hl]; ring
  have hshift_eq : ∀ {ε : ℝ}, 0 < ε → ∀ u : (Fin 1 → ℤ) → ℝ, ∀ x : EuclideanSpace ℝ (Fin 1),
      meshExtend ε (fun k ↦ latticeDiffOp ε e1Pos u (k - e1Pos)) x =
        meshExtend ε (latticeDiffOp ε e1Pos u) (x - toE1 ε) := fun {ε} hε u x ↦ by
    have hm : meshIndex ε (x - toE1 ε) = meshIndex ε x - e1Pos := by
      ext i; rw [Subsingleton.elim i 0]
      simp only [meshIndex_apply, PiLp.sub_apply, toE1_apply, Pi.sub_apply, e1Pos,
        Pi.single_eq_same]
      rw [show (x 0 - ε) / ε + 1 / 2 = (x 0 / ε + 1 / 2) + ((-1 : ℤ) : ℝ) by
        field_simp [hε.ne']; ring, Int.floor_add_intCast]
      ring
    simp only [meshExtend_def, hm]
  have hpb0 : Tendsto (fun ε ↦ ∫ x in Q1,
      meshExtend ε (latticeDiffOp ε e1Pos (u_fam ε)) x * g x) (𝓝[>] 0)
      (𝓝 (∫ x in Q1, W1p.gradient (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x 0 * g x)) :=
    hpart_b 0 g hg
  have hshift_tend : Tendsto (fun ε ↦ ∫ x in Q1,
      meshExtend ε (latticeDiffOp ε e1Pos (u_fam ε)) (x - toE1 ε) * g x) (𝓝[>] 0)
      (𝓝 (∫ x in Q1, W1p.gradient (u₀ : W1p volume ⟨Q1, Metric.isOpen_ball⟩ 2) x 0 * g x)) := by
    have hdiff0 : Tendsto (fun ε ↦ (∫ x in Q1,
        meshExtend ε (latticeDiffOp ε e1Pos (u_fam ε)) (x - toE1 ε) * g x) -
        (∫ x in Q1, meshExtend ε (latticeDiffOp ε e1Pos (u_fam ε)) x * g x)) (𝓝[>] 0) (𝓝 0) := by
      let g_ext : EuclideanSpace ℝ (Fin 1) → ℝ := Q1.indicator g
      have hg_ext : MemLp g_ext 2 volume :=
        (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet).mpr hg
      have htrans_norm : Tendsto (fun ε ↦ (eLpNorm
          (fun y ↦ g_ext (y + toE1 ε) - g_ext y) 2 volume).toReal * B₀) (𝓝[>] 0) (𝓝 0) := by
        have htoE1 : Tendsto toE1 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc : Continuous toE1 := continuous_id.smul continuous_const
          simpa [toE1] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have htr := (hg_ext.tendsto_eLpNorm_comp_add_sub one_le_two ENNReal.ofNat_ne_top).comp
          htoE1
        simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
          htr).mul_const B₀
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htrans_norm
      filter_upwards [hH10_ev] with ε ⟨hε0, _, hu_s, hH⟩
      let w := latticeDiffOp ε e1Pos (u_fam ε)
      let T := discreteClosureFinset Q1 Λ1 Metric.isBounded_ball hε0
      have hwT : ∀ k ∉ T, w k = 0 := fun k hk ↦ by
        have hk_cl : k ∉ discreteClosure Q1 Λ1 ε :=
          fun hc ↦ hk (mem_discreteClosureFinset.mpr hc)
        have hk_g : k ∉ discreteGrid Q1 ε := fun h ↦ hk_cl (Or.inl h)
        have hneg_mem : -e1Pos ∈ Λ1 := (isSymmetricStencil_nearestNeighborStencil 1) e1Pos
          (containsCoordBasis_nearestNeighborStencil 1 0).1
        simp only [w, latticeDiffOp_def, hu_s k hk_g, hu_s (k + e1Pos) fun h ↦
          hk_cl (Or.inr ⟨⟨k + e1Pos, h, -e1Pos, hneg_mem, by simp⟩, hk_g⟩), sub_self, zero_div]
      obtain ⟨hmem_w, hw_sq⟩ := memLp_meshExtend_volume_Q1 hε0 hwT
      have hw_norm_le : ‖hmem_w.toLp (meshExtend ε w)‖ ≤ B₀ := by
        refine (sq_le_sq₀ (norm_nonneg _) hB₀_nn).mp ?_
        rw [Lp.norm_toLp _ hmem_w, hw_sq]
        have hsum_le : ∑ k ∈ T, w k ^ 2 ≤
            ∑ k ∈ T, ∑ i : Λ1, (latticeDiffOp ε i.1 (u_fam ε) k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ Finset.single_le_sum
            (f := fun i : Λ1 ↦ (latticeDiffOp ε i.1 (u_fam ε) k) ^ 2)
            (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ (⟨e1Pos, (containsCoordBasis_nearestNeighborStencil 1 0).1⟩ : Λ1))
        refine (mul_le_mul_of_nonneg_left hsum_le hε0.le).trans ?_
        simpa only [discreteH10NormSq_def, pow_one] using hH
      have hg_shift : MemLp (fun y ↦ g_ext (y + toE1 ε)) 2 volume :=
        hg_ext.comp_measurePreserving (measurePreserving_add_right volume (toE1 ε))
      have hg_diff : MemLp (fun y ↦ g_ext (y + toE1 ε) - g_ext y) 2 volume := hg_shift.sub hg_ext
      have hi1 : ∫ x in Q1, meshExtend ε w (x - toE1 ε) * g x =
          ∫ y, meshExtend ε w y * g_ext (y + toE1 ε) := by
        rw [← integral_indicator Metric.isOpen_ball.measurableSet,
          ← integral_sub_right_eq_self (fun y ↦ meshExtend ε w y * g_ext (y + toE1 ε)) (toE1 ε)]
        congr 1; ext x; by_cases hx : x ∈ Q1 <;> simp [g_ext, hx]
      have hi2 : ∫ x in Q1, meshExtend ε w x * g x = ∫ y, meshExtend ε w y * g_ext y := by
        rw [← integral_indicator Metric.isOpen_ball.measurableSet]
        congr 1; ext x; by_cases hx : x ∈ Q1 <;> simp [g_ext, hx]
      have hint1 : Integrable (fun y ↦ meshExtend ε w y * g_ext (y + toE1 ε)) volume :=
        hmem_w.integrable_mul hg_shift
      have hint2 : Integrable (fun y ↦ meshExtend ε w y * g_ext y) volume :=
        hmem_w.integrable_mul hg_ext
      rw [sub_zero, Real.norm_eq_abs, hi1, hi2, ← integral_sub hint1 hint2]
      have hsub_eq : ∫ y, meshExtend ε w y * g_ext (y + toE1 ε) - meshExtend ε w y * g_ext y =
          ⟪hmem_w.toLp (meshExtend ε w), hg_diff.toLp _⟫_ℝ := by
        rw [L2.inner_def]
        exact integral_congr_ae ((hmem_w.coeFn_toLp.and hg_diff.coeFn_toLp).mono
          fun y ⟨hy1, hy2⟩ ↦ by
            dsimp only; rw [RCLike.inner_apply, conj_trivial, hy1, hy2]; ring)
      rw [hsub_eq]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [Lp.norm_toLp _ hg_diff]
      exact (mul_le_mul_of_nonneg_right hw_norm_le ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
    simpa only [zero_add, sub_add_cancel] using hdiff0.add hpb0
  have hcomb := (hpb0.const_mul (α / 2)).add (hshift_tend.const_mul (α / 2))
  rw [hlim_rhs]
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
  have h1 : Integrable (fun x ↦ (α / 2) * (meshExtend ε (latticeDiffOp ε e1Pos (u_fam ε)) x * g x))
      (volume.restrict Q1) := ((memLp_meshExtend_Q1 hε0 _).integrable_mul hg).const_mul (α / 2)
  have h2 : Integrable (fun x ↦ (α / 2) *
      (meshExtend ε (fun k ↦ latticeDiffOp ε e1Pos (u_fam ε) (k - e1Pos)) x * g x))
      (volume.restrict Q1) := ((memLp_meshExtend_Q1 hε0 _).integrable_mul hg).const_mul (α / 2)
  simp_rw [← hshift_eq hε0 (u_fam ε)]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
  simp only [meshExtend_def, discreteFluxVec_const_nn_dim_one_symm hε0.ne']
  ring

end OneDimBaseCase

end
end EllipticHomogenization

module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.TimeModTrace
public import Mathlib.MeasureTheory.Function.UniformIntegrable

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Countable Dense Test Family, Exponential Tail Bounds, and $L^q_{\mathrm{loc}}$ Interpolation

Provides the analytical building blocks connecting the 1D continuous traces in `TimeModTrace` to
the raw slicewise time-continuous representative $u_{\mathrm{raw}} \in L^\infty([0, T]; L^{p'})$:

1. **Countable Uniformly Dense $C_c^\infty(\mathbb{R}^d)$ Test Sequence**
   (`exists_countable_dense_smooth_compact`): using second countability of $C(\overline{B(0, N)},
   \mathbb{R})$ and spatial mollification, constructs a countable family $\{\zeta_m\} \subset
   C_c^\infty(\mathbb{R}^d)$ approximating every $\psi \in C_c^\infty(\mathbb{R}^d)$ uniformly with
   uniformly bounded compact support.
2. **Continuous Weak Pairing Transfer** (`exists_continuousOn_pairing_of_dense_seq`): transfers
   continuity on $[0, T]$ of pairings against $\{\zeta_m\}$ for an $L^\infty([0, T]; L^{p'})$ curve
   to continuity of $t \mapsto \int v(t) \psi$ for every $\psi \in C_c^\infty(\mathbb{R}^d)$.
3. **Two-Sided Exponential Grönwall Comparison & Uniform Tail Vanishing**
   (`abs_primitive_le_exp_mul_of_ae_bound`, `exists_uniform_tail_renorm_traces`): proves that for
   any nonnegative primitive $F \in C([0, T])$ of $g$ with $|g| \le \alpha F$ a.e. and $\alpha \in
   L^1(0, T)$, $F(t) \le \exp(\int_0^T \alpha) F(t_*)$ across $[0, T]$, yielding
   $\sup_{t \in [0, T]} \Phi_A(t) \to 0$ as $A \to \infty$ for $1 \le p' < \infty$.
4. **Uniform Integrability & $L^q_{\mathrm{loc}}$ Upgrade**
   (`tendsto_eLpNorm_one_compact_of_tendstoInMeasure_tail`,
   `tendsto_eLpNorm_compact_of_tendsto_eLpNorm_one`): upgrades convergence in measure on compact
   sets to $L^{p'}_{\mathrm{loc}}$ convergence via `arctanTailRpowRenorm` when $p' < \infty$ (and
   uniform $L^2_{\mathrm{loc}}$ boundedness when $p' = \infty$), and interpolates $L^1(K) \cap
   L^{p'}(K)$ convergence to all intermediate exponents $1 \le q \le p'$, $q < \infty$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution Topology

namespace MeasureTheory.ContinuityTransportProof

/-! ### Section 1: Countable Uniformly Dense Smooth Compactly Supported Test Family -/

section CountableDenseTest

/-- There exists a countable sequence `ζ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ` of smooth compactly
supported test functions such that every `ψ ∈ C_c^∞(ℝ^d)` can be uniformly approximated within any
`ε > 0` by some `ζ m` supported inside a fixed closed ball depending only on `ψ`. -/
lemma exists_countable_dense_smooth_compact (d : ℕ) :
    ∃ ζ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ m : ℕ, ContDiff ℝ ∞ (ζ m) ∧ HasCompactSupport (ζ m)) ∧
      ∀ (ψ : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∃ R : ℝ, 0 ≤ R ∧ ∀ ε : ℝ, 0 < ε →
          ∃ m : ℕ, tsupport (ζ m) ⊆ closedBall 0 R ∧ ∀ x, |ζ m x - ψ x| ≤ ε := by
  let cut : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun N ↦
    (⟨(N : ℝ) + 1, (N : ℝ) + 2, by positivity, by linarith⟩ :
      ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
  have hcut_cd : ∀ N : ℕ, ContDiff ℝ ∞ (cut N) := fun _ ↦ ContDiffBump.contDiff _
  have hcut_one : ∀ (N : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ closedBall 0 ((N : ℝ) + 1) → cut N x = 1 := fun _ _ hx ↦
    ContDiffBump.one_of_mem_closedBall _ hx
  have hcut_supp : ∀ N : ℕ, tsupport (cut N) ⊆ closedBall 0 ((N : ℝ) + 2) := fun N ↦ by
    dsimp [cut]; rw [ContDiffBump.tsupport_eq]
  let retract : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun N x ↦
    if ‖x‖ ≤ (N : ℝ) + 2 then x else (((N : ℝ) + 2) / ‖x‖) • x
  have hretract_mem : ∀ (N : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      retract N x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N : ℝ) + 2) := fun N x ↦ by
    dsimp only [retract]
    split_ifs with hx
    · simpa [mem_closedBall, dist_zero_right] using hx
    · have hpos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) (not_le.mp hx).le
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hpos.ne']
  have hretract_eq : ∀ (N : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N : ℝ) + 2) → retract N x = x :=
    fun N x hx ↦ by
      have hx' : ‖x‖ ≤ (N : ℝ) + 2 := by simpa [mem_closedBall, dist_zero_right] using hx
      simp [retract, hx']
  have hretract_cont : ∀ N : ℕ, Continuous (retract N) := fun N ↦ by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : ‖x‖ < (N : ℝ) + 2
    · have hnhd : {y : EuclideanSpace ℝ (Fin d) | ‖y‖ < (N : ℝ) + 2} ∈ 𝓝 x :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hx
      exact continuousAt_id.congr
        (eventually_of_mem hnhd fun y (hy : ‖y‖ < (N : ℝ) + 2) ↦ by simp [retract, hy.le])
    · have hnhd : {y : EuclideanSpace ℝ (Fin d) | (N : ℝ) + 1 < ‖y‖} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds
          (show (N : ℝ) + 1 < ‖x‖ by linarith [not_lt.mp hx])
      have hmin : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
          (((N : ℝ) + 2) / max ‖y‖ ((N : ℝ) + 2)) • y) :=
        (continuous_const.div (continuous_norm.max continuous_const) fun y ↦
          (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne').smul continuous_id
      refine hmin.continuousAt.congr (eventually_of_mem hnhd fun y _ ↦ ?_)
      dsimp only [retract]
      split_ifs with hy
      · rw [max_eq_right hy, div_self (by positivity), one_smul]
      · rw [max_eq_left (not_le.mp hy).le]
  let KN : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun N ↦ closedBall 0 ((N : ℝ) + 2)
  have _ : ∀ N, CompactSpace (KN N) := fun N ↦
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 ((N : ℝ) + 2))
  let retractSub : ∀ N : ℕ, EuclideanSpace ℝ (Fin d) → KN N := fun N x ↦
    ⟨retract N x, hretract_mem N x⟩
  have hretractSub_cont : ∀ N, Continuous (retractSub N) := fun N ↦
    (hretract_cont N).subtype_mk _
  let rawSeq : ℕ × ℕ × ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (mollifierScale p.2.2) (mollifierScale_pos p.2.2)
      (fun y ↦ cut p.1 y *
        (TopologicalSpace.denseSeq C(KN p.1, ℝ) p.2.1) (retractSub p.1 y))
  have hraw_cont : ∀ N j : ℕ, Continuous (fun y ↦ cut N y *
      (TopologicalSpace.denseSeq C(KN N, ℝ) j) (retractSub N y)) := fun N j ↦
    (hcut_cd N).continuous.mul
      ((TopologicalSpace.denseSeq C(KN N, ℝ) j).continuous.comp (hretractSub_cont N))
  have hraw_cs : ∀ N j : ℕ, HasCompactSupport (fun y ↦ cut N y *
      (TopologicalSpace.denseSeq C(KN N, ℝ) j) (retractSub N y)) := fun N j ↦
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ((N : ℝ) + 2))
      ((subset_tsupport _).trans (hcut_supp N))).mul_right
  have hraw_cd : ∀ p : ℕ × ℕ × ℕ, ContDiff ℝ ∞ (rawSeq p) := fun p ↦
    mollifySpace_contDiff (mollifierScale p.2.2) (mollifierScale_pos p.2.2)
      (hraw_cont p.1 p.2.1).locallyIntegrable
  have hraw_supp : ∀ p : ℕ × ℕ × ℕ,
      tsupport (rawSeq p) ⊆ closedBall 0 ((p.1 : ℝ) + 3) := fun ⟨N, j, k⟩ ↦ by
    dsimp only [rawSeq]
    rw [MeasureTheory.mollifySpace_eq_convolution]
    have hsub_sum : Function.support
        ((mollifierBump (E := EuclideanSpace ℝ (Fin d))
          (mollifierScale k) (mollifierScale_pos k)).normed volume ⋆[
            ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y ↦ cut N y *
            (TopologicalSpace.denseSeq C(KN N, ℝ) j) (retractSub N y))) ⊆
        closedBall 0 ((N : ℝ) + 3) := by
      intro z hz
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ :=
        support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hz
      have hy₁_le : ‖y₁‖ ≤ 1 := by
        rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right, mollifierBump_rOut] at hy₁
        exact hy₁.le.trans (mollifierScale_le_one k)
      have hy₂_le : ‖y₂‖ ≤ (N : ℝ) + 2 := by
        have h1 : y₂ ∈ tsupport (cut N) :=
          subset_tsupport _ (left_ne_zero_of_mul (Function.mem_support.mp hy₂))
        simpa [mem_closedBall, dist_zero_right] using hcut_supp N h1
      rw [mem_closedBall, dist_zero_right]
      exact (norm_add_le y₁ y₂).trans (by linarith)
    exact closure_minimal hsub_sum isClosed_closedBall
  have hraw_compact : ∀ p : ℕ × ℕ × ℕ, HasCompactSupport (rawSeq p) := fun p ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ((p.1 : ℝ) + 3))
      ((subset_tsupport _).trans (hraw_supp p))
  let enc : ℕ ≃ ℕ × ℕ × ℕ :=
    Nat.pairEquiv.symm.trans (Equiv.prodCongrRight fun _ ↦ Nat.pairEquiv.symm)
  refine ⟨fun m ↦ rawSeq (enc m), fun m ↦ ⟨hraw_cd (enc m), hraw_compact (enc m)⟩,
    fun ψ hψ_cd hψ_cs ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := hψ_cs.isCompact.isBounded.subset_closedBall 0
  set N : ℕ := ⌈max R₀ 0⌉₊
  have hts_N : tsupport ψ ⊆ closedBall 0 ((N : ℝ) + 1) :=
    hR₀.trans (closedBall_subset_closedBall
      ((le_max_left R₀ 0).trans ((Nat.le_ceil _).trans (by linarith))))
  refine ⟨(N : ℝ) + 3, by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hψ_uc⟩ := Metric.uniformContinuous_iff.mp
    (hψ_cs.uniformContinuous_of_continuous hψ_cd.continuous) (ε / 2) (half_pos hε)
  obtain ⟨k, hk⟩ := ((tendsto_mollifierScale).eventually (gt_mem_nhds hδ)).exists
  have h_moll_ψ : ∀ x : EuclideanSpace ℝ (Fin d),
      |mollifySpace volume (mollifierScale k) (mollifierScale_pos k) ψ x - ψ x| ≤ ε / 2 :=
    fun x ↦ by
      rw [MeasureTheory.mollifySpace_eq_convolution, ← Real.dist_eq]
      refine ContDiffBump.dist_normed_convolution_le hψ_cd.continuous.aestronglyMeasurable
        fun y hy ↦ (hψ_uc ?_).le
      rw [mem_ball, mollifierBump_rOut] at hy
      exact hy.trans hk
  let ψ_C : C(KN N, ℝ) := ⟨fun x ↦ ψ x, hψ_cd.continuous.comp continuous_subtype_val⟩
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp
    (TopologicalSpace.denseRange_denseSeq C(KN N, ℝ) ψ_C) (ε / 2) (half_pos hε)
  have hcut_ψ : ∀ y : EuclideanSpace ℝ (Fin d), cut N y * ψ_C (retractSub N y) = ψ y := fun y ↦ by
    by_cases hy : y ∈ closedBall 0 ((N : ℝ) + 1)
    · have hy2 : y ∈ closedBall 0 ((N : ℝ) + 2) := closedBall_subset_closedBall (by linarith) hy
      simp [ψ_C, hcut_one N y hy, retractSub, hretract_eq N y hy2]
    · have hy0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hts_N hm)
      by_cases hy2 : y ∈ closedBall 0 ((N : ℝ) + 2)
      · simp [ψ_C, retractSub, hretract_eq N y hy2, hy0]
      · have hcut0 : cut N y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hy2 (hcut_supp N hm)
        simp [hcut0, hy0]
  have hdiff_pt : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖cut N y * (TopologicalSpace.denseSeq C(KN N, ℝ) j) (retractSub N y) - ψ y‖ ≤ ε / 2 :=
    fun y ↦ by
      rw [← hcut_ψ y, ← mul_sub, Real.norm_eq_abs, abs_mul]
      have hcut_le : |cut N y| ≤ 1 := by
        rw [abs_of_nonneg (ContDiffBump.nonneg _)]; exact ContDiffBump.le_one _
      have hj_le : |(TopologicalSpace.denseSeq C(KN N, ℝ) j) (retractSub N y) -
          ψ_C (retractSub N y)| ≤ ε / 2 := by
        rw [← Real.dist_eq, dist_comm]
        exact (ContinuousMap.dist_apply_le_dist (retractSub N y)).trans hj.le
      exact (mul_le_mul hcut_le hj_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨enc.symm (N, j, k), ?_, fun x ↦ ?_⟩
  · simpa only [Equiv.apply_symm_apply] using hraw_supp (N, j, k)
  · simp only [Equiv.apply_symm_apply]
    have hdiff_moll : |rawSeq (N, j, k) x -
        mollifySpace volume (mollifierScale k) (mollifierScale_pos k) ψ x| ≤ ε / 2 := by
      have hsub : rawSeq (N, j, k) x -
          mollifySpace volume (mollifierScale k) (mollifierScale_pos k) ψ x =
          mollifySpace volume (mollifierScale k) (mollifierScale_pos k)
            (fun y ↦ cut N y * (TopologicalSpace.denseSeq C(KN N, ℝ) j) (retractSub N y) -
              ψ y) x := by
        dsimp only [rawSeq]
        rw [MeasureTheory.mollifySpace_eq_convolution, MeasureTheory.mollifySpace_eq_convolution,
          MeasureTheory.mollifySpace_eq_convolution, convolution_def, convolution_def,
          convolution_def, ← integral_sub]
        · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]; ring
        · exact ((ContDiffBump.hasCompactSupport_normed _).convolutionExists_left _
            (ContDiffBump.continuous_normed _) (hraw_cont N j).locallyIntegrable x).integrable
        · exact ((ContDiffBump.hasCompactSupport_normed _).convolutionExists_left _
            (ContDiffBump.continuous_normed _) hψ_cd.continuous.locallyIntegrable x).integrable
      rw [hsub, ← Real.norm_eq_abs]
      exact norm_mollifySpace_le (mollifierScale k) (mollifierScale_pos k)
        (half_pos hε).le (ae_of_all _ hdiff_pt) x
    calc |rawSeq (N, j, k) x - ψ x|
        = |(rawSeq (N, j, k) x -
            mollifySpace volume (mollifierScale k) (mollifierScale_pos k) ψ x) +
          (mollifySpace volume (mollifierScale k) (mollifierScale_pos k) ψ x - ψ x)| := by ring_nf
      _ ≤ |rawSeq (N, j, k) x -
            mollifySpace volume (mollifierScale k) (mollifierScale_pos k) ψ x| +
          |mollifySpace volume (mollifierScale k) (mollifierScale_pos k) ψ x - ψ x| :=
          abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hdiff_moll (h_moll_ψ x)
      _ = ε := add_halves ε

/-- Bounding `|∫ v(x) * g(x) dx| ≤ M * vol(closedBall 0 R)^{1/p} * sup |g|` for `v ∈ L^{p'}` and
`g` continuous and supported in `closedBall 0 R`. -/
lemma abs_integral_mul_le_of_tsupport_subset_closedBall {d : ℕ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p') {M R Cg : ℝ} (hM : 0 ≤ M) (hCg : 0 ≤ Cg)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_bdd : eLpNorm v p' volume ≤ ENNReal.ofReal M)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    (hg_supp : tsupport g ⊆ closedBall 0 R) (hg_bdd : ∀ x, |g x| ≤ Cg) :
    |∫ x, v x * g x| ≤
      M * (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).toReal ^ (1 / p.toReal) * Cg := by
  have _ : p'.HolderConjugate p := hpp'.symm
  have hp1 : 1 ≤ p := hpp'.one_le
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set B : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 R
  have hB_fin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hg_cs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      ((subset_tsupport _).trans hg_supp)
  have hg_eLp : eLpNorm g p volume ≤
      ENNReal.ofReal Cg * (volume B) ^ (1 / p.toReal) := by
    have hg_ind : g = B.indicator g := funext fun x ↦ by
      by_cases hx : x ∈ B
      · exact (Set.indicator_of_mem hx g).symm
      · rw [Set.indicator_of_notMem hx]
        exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hg_supp hm)
    rw [hg_ind, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet]
    by_cases htop : p = ⊤
    · subst htop
      simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one]
      exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hg_bdd x)) |>.trans_eq'
        (eLpNorm_exponent_top hg_cont.aestronglyMeasurable).symm
    · calc eLpNorm g p (volume.restrict B)
          ≤ eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ Cg) p (volume.restrict B) :=
            eLpNorm_mono_real (hg_cont.aestronglyMeasurable) hg_bdd
        _ = ENNReal.ofReal Cg * (volume B) ^ (1 / p.toReal) := by
            rw [eLpNorm_const' Cg hp0 htop, Real.eNorm_eq_ofReal hCg, Measure.restrict_apply_univ]
  have hen : ‖∫ x, v x * g x‖ₑ ≤
      ENNReal.ofReal
        (M * (volume B).toReal ^ (1 / p.toReal) * Cg) := by
    calc ‖∫ x, v x * g x‖ₑ
        ≤ eLpNorm v p' volume * eLpNorm g p volume := TauCeti.enorm_integral_mul_le
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal Cg * (volume B) ^ (1 / p.toReal)) :=
          mul_le_mul' hv_bdd hg_eLp
      _ = ENNReal.ofReal (M * (volume B).toReal ^ (1 / p.toReal) * Cg) := by
          have hr : (volume B) ^ (1 / p.toReal) =
              ENNReal.ofReal ((volume B).toReal ^ (1 / p.toReal)) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
              ENNReal.ofReal_toReal hB_fin]
          rw [hr, ← ENNReal.ofReal_mul hCg, ← ENNReal.ofReal_mul hM]
          congr 1; ring
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hen
  exact hen

/-- Transfers continuity of `t ↦ ∫ v t x * ζ m x` on `[0, T]` along the dense sequence `ζ` to
every `ψ ∈ C_c^∞(ℝ^d)` for any bounded-in-time `L^{p'}` curve `v`. -/
lemma continuousOn_pairing_of_dense_seq {d : ℕ} {T : ℝ}
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p') {M : ℝ} (hM : 0 ≤ M)
    {ζ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_reg : ∀ m, ContDiff ℝ ∞ (ζ m) ∧ HasCompactSupport (ζ m))
    (hζ_dense : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∃ R : ℝ, 0 ≤ R ∧ ∀ ε : ℝ, 0 < ε →
        ∃ m : ℕ, tsupport (ζ m) ⊆ closedBall 0 R ∧ ∀ x, |ζ m x - ψ x| ≤ ε)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_mem : ∀ t ∈ Set.Icc 0 T, MemLp (v t) p' volume ∧
      eLpNorm (v t) p' volume ≤ ENNReal.ofReal M)
    (hv_cont_ζ : ∀ m : ℕ, ContinuousOn (fun t ↦ ∫ x, v t x * ζ m x) (Set.Icc 0 T))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    ContinuousOn (fun t ↦ ∫ x, v t x * ψ x) (Set.Icc 0 T) := by
  have _ : p'.HolderConjugate p := hpp'.symm
  obtain ⟨R₁, hR₁, happrox⟩ := hζ_dense ψ hψ_cd hψ_cs
  obtain ⟨R₂, hR₂⟩ := hψ_cs.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := max R₁ R₂
  set V : ℝ := M * (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).toReal ^ (1 / p.toReal)
  have hV_nn : 0 ≤ V := by positivity
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  set η : ℝ := (ε / 3) / (V + 1)
  have hη_pos : 0 < η := div_pos (by positivity) (by linarith)
  obtain ⟨m, hm_supp, hm_err⟩ := happrox η hη_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hv_cont_ζ m) t₀ ht₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  have hdiff_supp : tsupport (fun x ↦ ζ m x - ψ x) ⊆ closedBall 0 R := by
    refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
    · exact hm_supp.trans (closedBall_subset_closedBall (le_max_left _ _))
    · exact hR₂.trans (closedBall_subset_closedBall (le_max_right _ _))
  have herr_slice : ∀ s ∈ Set.Icc 0 T,
      |(∫ x, v s x * ζ m x) - ∫ x, v s x * ψ x| ≤ ε / 3 := fun s hs ↦ by
    have hi1 : Integrable (fun x ↦ v s x * ζ m x) volume :=
      (hv_mem s hs).1.integrable_mul
        ((hζ_reg m).1.continuous.memLp_of_hasCompactSupport (p := p) (hζ_reg m).2)
    have hi2 : Integrable (fun x ↦ v s x * ψ x) volume :=
      (hv_mem s hs).1.integrable_mul (hψ_cd.continuous.memLp_of_hasCompactSupport (p := p) hψ_cs)
    rw [← integral_sub hi1 hi2,
      show (fun x ↦ v s x * ζ m x - v s x * ψ x) = fun x ↦ v s x * (ζ m x - ψ x) from
        funext fun _ ↦ (mul_sub _ _ _).symm]
    calc |∫ x, v s x * (ζ m x - ψ x)|
        ≤ V * η := abs_integral_mul_le_of_tsupport_subset_closedBall hpp' hM hη_pos.le
            (hv_mem s hs).2 ((hζ_reg m).1.continuous.sub hψ_cd.continuous)
            hdiff_supp hm_err
      _ ≤ (V + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
      _ = ε / 3 := mul_div_cancel₀ _ (by linarith)
  have h1 := herr_slice t ht
  have h2 := herr_slice t₀ ht₀
  have h3 : |(∫ x, v t x * ζ m x) - ∫ x, v t₀ x * ζ m x| < ε / 3 := by
    simpa [Real.dist_eq] using hδ t ht hdist
  rw [Real.dist_eq]
  calc |(∫ x, v t x * ψ x) - ∫ x, v t₀ x * ψ x|
      = |((∫ x, v t x * ζ m x) - ∫ x, v t₀ x * ζ m x) -
          ((∫ x, v t x * ζ m x) - ∫ x, v t x * ψ x) +
          ((∫ x, v t₀ x * ζ m x) - ∫ x, v t₀ x * ψ x)| := by ring_nf
    _ ≤ |(∫ x, v t x * ζ m x) - ∫ x, v t₀ x * ζ m x| +
          |(∫ x, v t x * ζ m x) - ∫ x, v t x * ψ x| +
          |(∫ x, v t₀ x * ζ m x) - ∫ x, v t₀ x * ψ x| := by
        refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        exact abs_sub _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end CountableDenseTest

/-! ### Section 2: Two-Sided Exponential Grönwall Comparison and Uniform Tail Vanishing -/

section ExponentialTailBound

/-- **Two-sided exponential Grönwall bound on `[0, T]`**: if `F` is nonnegative on `[0, T]`,
`F t₂ - F t₁ = ∫_{Ioc t₁ t₂} g` for all `0 ≤ t₁ ≤ t₂ ≤ T`, and `|g s| ≤ α s * F s` for a.e.
`s ∈ (0, T)` with `α ≥ 0` integrable on `(0, T)`, then
`F t ≤ exp (∫ s in Ioo 0 T, α s) * F t₀` for ALL `t, t₀ ∈ [0, T]`. -/
lemma primitive_le_exp_mul_of_ae_bound {T : ℝ} (hT : 0 < T)
    {F g α : ℝ → ℝ} (hF_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ F t)
    (hg_int : IntegrableOn g (Set.Ioo 0 T) volume)
    (hα_int : IntegrableOn α (Set.Ioo 0 T) volume)
    (hα_nonneg : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), 0 ≤ α s)
    (hF_diff : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      F t₂ - F t₁ = ∫ s in Set.Ioc t₁ t₂, g s)
    (hg_bound : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), |g s| ≤ α s * F s)
    {t t₀ : ℝ} (ht : t ∈ Set.Icc 0 T) (ht₀ : t₀ ∈ Set.Icc 0 T) :
    F t ≤ Real.exp (∫ s in Set.Ioo 0 T, α s) * F t₀ := by
  have hg_ii : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hg_int
  have hα_ii : IntervalIntegrable α volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hα_int
  let A : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, α s
  have hF_eq : Set.EqOn (fun r ↦ F 0 + ∫ s in (0 : ℝ)..r, g s) F (Set.uIcc 0 T) := fun r hr ↦ by
    dsimp only
    rw [Set.uIcc_of_le hT.le] at hr
    rw [intervalIntegral.integral_of_le hr.1, ← hF_diff 0 r le_rfl hr.1 hr.2]; ring
  have hF_ac : AbsolutelyContinuousOnInterval F 0 T :=
    ((LipschitzWith.const (F 0)).lipschitzOnWith.absolutelyContinuousOnInterval.fun_add
      (hg_ii.absolutelyContinuousOnInterval_intervalIntegral (c := 0)
        Set.left_mem_uIcc)).congr hF_eq
  have hA_ac : AbsolutelyContinuousOnInterval A 0 T :=
    hα_ii.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
  have hneT : ∀ᵐ r : ℝ, r ≠ T := by rw [ae_iff]; simp
  have hF_der : ∀ᵐ r, r ∈ Set.uIoc 0 T → HasDerivAt F (g r) r := by
    filter_upwards [hg_ii.ae_hasDerivAt_integral, hneT] with r hr hne hmem
    have hd := (hr (uIoc_subset_uIcc hmem) 0 Set.left_mem_uIcc).const_add (F 0)
    rw [Set.uIoc_of_le hT.le] at hmem
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 hne)] with s hs
    exact (hF_eq (by rw [Set.uIcc_of_le hT.le]; exact ⟨hs.1.le, hs.2.le⟩)).symm
  have hA_der : ∀ᵐ r, r ∈ Set.uIoc 0 T → HasDerivAt A (α r) r := by
    filter_upwards [hα_ii.ae_hasDerivAt_integral] with r hr hmem
    exact hr (uIoc_subset_uIcc hmem) 0 Set.left_mem_uIcc
  have hexp_neg_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (-A r)) 0 T :=
    hA_ac.comp_of_contDiffAt fun _ _ ↦ (Real.contDiff_exp.comp contDiff_neg).contDiffAt
  have hexp_pos_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (A r)) 0 T :=
    hA_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hprod_neg_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (-A r) * F r) 0 T :=
    (hexp_neg_ac.prodMk hF_ac).comp_of_contDiffAt
      (φ := fun p : ℝ × ℝ ↦ p.1 * p.2) fun _ _ ↦ contDiff_mul.contDiffAt
  have hprod_pos_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (A r) * F r) 0 T :=
    (hexp_pos_ac.prodMk hF_ac).comp_of_contDiffAt
      (φ := fun p : ℝ × ℝ ↦ p.1 * p.2) fun _ _ ↦ contDiff_mul.contDiffAt
  have hder_neg : ∀ᵐ r, r ∈ Set.uIoc 0 T →
      HasDerivAt (fun s ↦ Real.exp (-A s) * F s)
        (Real.exp (-A r) * (g r - α r * F r)) r := by
    filter_upwards [hA_der, hF_der] with r hAr hFr hmem
    have hd := (((hAr hmem).neg).exp).mul (hFr hmem)
    exact hd.congr_deriv (by dsimp only [Pi.neg_apply]; ring)
  have hder_pos : ∀ᵐ r, r ∈ Set.uIoc 0 T →
      HasDerivAt (fun s ↦ Real.exp (A s) * F s)
        (Real.exp (A r) * (g r + α r * F r)) r := by
    filter_upwards [hA_der, hF_der] with r hAr hFr hmem
    exact (((hAr hmem).exp).mul (hFr hmem)).congr_deriv (by ring)
  have hg_ae_all : ∀ᵐ r : ℝ, r ∈ Set.Ioo 0 T → |g r| ≤ α r * F r ∧ 0 ≤ α r :=
    ae_imp_of_ae_restrict (hg_bound.and hα_nonneg)
  have hA_diff_le : ∀ r₁ r₂ : ℝ, r₁ ∈ Set.Icc 0 T → r₂ ∈ Set.Icc 0 T → r₁ ≤ r₂ →
      A r₂ - A r₁ ≤ ∫ s in Set.Ioo 0 T, α s := fun r₁ r₂ hr₁ hr₂ hr₁₂ ↦ by
    have hr₁_u : r₁ ∈ Set.uIcc 0 T := by rw [Set.uIcc_of_le hT.le]; exact hr₁
    have hr₂_u : r₂ ∈ Set.uIcc 0 T := by rw [Set.uIcc_of_le hT.le]; exact hr₂
    have hsub := intervalIntegral.integral_interval_sub_left
      (hα_ii.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc hr₂_u))
      (hα_ii.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc hr₁_u))
    change (∫ s in (0 : ℝ)..r₂, α s) - ∫ s in (0 : ℝ)..r₁, α s ≤ ∫ s in Set.Ioo 0 T, α s
    rw [hsub, intervalIntegral.integral_of_le hr₁₂, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hα_int hα_nonneg
      (Ioo_subset_Ioo hr₁.1 hr₂.2).eventuallySubset
  rcases le_total t₀ t with hle | hle
  · -- Case `t₀ ≤ t`: use `r ↦ exp (-A r) * F r` nonincreasing on `[t₀, t]`
    have hsub_u : Set.uIcc t₀ t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le hle, Set.uIcc_of_le hT.le]
      exact Icc_subset_Icc ht₀.1 ht.2
    have hder_sub : ∀ᵐ r, r ∈ Set.uIoc t₀ t →
        HasDerivAt (fun s ↦ Real.exp (-A s) * F s)
          (Real.exp (-A r) * (g r - α r * F r)) r := by
      filter_upwards [hder_neg] with r hr hmem
      exact hr (uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub_u hmem)
    have hftc := (hprod_neg_ac.mono hsub_u).integral_eq_sub_of_ae_hasDerivAt hder_sub
    have hint_nonpos : ∫ r in t₀..t, Real.exp (-A r) * (g r - α r * F r) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonpos_of_ae_restrict ?_
      filter_upwards [ae_restrict_of_ae hg_ae_all, ae_restrict_mem measurableSet_Ioo]
        with r hr hr_mem
      have hr0T : r ∈ Set.Ioo 0 T := ⟨lt_of_le_of_lt ht₀.1 hr_mem.1, lt_of_lt_of_le hr_mem.2 ht.2⟩
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [(abs_le.mp (hr hr0T).1).2])
    have hcomp : Real.exp (-A t) * F t ≤ Real.exp (-A t₀) * F t₀ := by linarith [hftc]
    have hmul := mul_le_mul_of_nonneg_left hcomp (Real.exp_pos (A t)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ← mul_assoc,
      ← Real.exp_add, show A t + -A t₀ = A t - A t₀ by ring] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (hA_diff_le t₀ t ht₀ ht hle)) (hF_nonneg t₀ ht₀))
  · -- Case `t ≤ t₀`: use `r ↦ exp (A r) * F r` nondecreasing on `[t, t₀]`
    have hsub_u : Set.uIcc t t₀ ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le hle, Set.uIcc_of_le hT.le]
      exact Icc_subset_Icc ht.1 ht₀.2
    have hder_sub : ∀ᵐ r, r ∈ Set.uIoc t t₀ →
        HasDerivAt (fun s ↦ Real.exp (A s) * F s)
          (Real.exp (A r) * (g r + α r * F r)) r := by
      filter_upwards [hder_pos] with r hr hmem
      exact hr (uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub_u hmem)
    have hftc := (hprod_pos_ac.mono hsub_u).integral_eq_sub_of_ae_hasDerivAt hder_sub
    have hint_nonneg : 0 ≤ ∫ r in t..t₀, Real.exp (A r) * (g r + α r * F r) := by
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg_of_ae_restrict ?_
      filter_upwards [ae_restrict_of_ae hg_ae_all, ae_restrict_mem measurableSet_Ioo]
        with r hr hr_mem
      have hr0T : r ∈ Set.Ioo 0 T := ⟨lt_of_le_of_lt ht.1 hr_mem.1, lt_of_lt_of_le hr_mem.2 ht₀.2⟩
      exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (hr hr0T).1).1])
    have hcomp : Real.exp (A t) * F t ≤ Real.exp (A t₀) * F t₀ := by linarith [hftc]
    have hmul := mul_le_mul_of_nonneg_left hcomp (Real.exp_pos (-A t)).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← mul_assoc,
      ← Real.exp_add, show -A t + A t₀ = A t₀ - A t by ring] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (hA_diff_le t t₀ ht ht₀ hle)) (hF_nonneg t₀ ht₀))

/-- Constructs the sequence of continuous global traces `Φ A ∈ C([0, T])` of
`t ↦ ∫ arctanTailRpowRenorm (A + 1) p'.toReal (u t x) dx` for `1 ≤ p' < ⊤`, and proves uniform
vanishing `sup_{t ∈ [0, T]} Φ A t → 0` as `A → ∞` via `primitive_le_exp_mul_of_ae_bound` and
dominated convergence at a single good time slice. -/
lemma exists_uniform_tail_renorm_traces {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p') (hp'_top : p' ≠ ⊤)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hgrowth : ∃ b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry b₁) ∧ Measurable (Function.uncurry b₂) ∧
      IntegrableOn (Function.uncurry b₁) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume < ⊤) ∧
      ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
        ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    (h_renorm_all : ∀ (γ : ℝ → ℝ), ContDiff ℝ 1 γ →
      (∃ Cγ : ℝ, 0 ≤ Cγ ∧ ∀ s : ℝ, |deriv γ s| ≤ Cγ) →
      ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
        ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (γ (u q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (γ (u q.1 q.2) • b q.1 q.2) -
            (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
              (u q.1 q.2 * deriv γ (u q.1 q.2) - γ (u q.1 q.2)) * φ q) = 0) :
    ∃ Φ : ℕ → ℝ → ℝ,
      (∀ A : ℕ, ContinuousOn (Φ A) (Set.Icc 0 T)) ∧
      (∀ A : ℕ, ∀ t ∈ Set.Icc 0 T, 0 ≤ Φ A t) ∧
      (∀ A : ℕ, (fun t ↦ ∫ x, arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (u t x))
        =ᵐ[volume.restrict (Set.Ioo 0 T)] Φ A) ∧
      (∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ t ∈ Set.Icc 0 T, Φ A t ≤ ε) := by
  have hp'1 : 1 ≤ p' := hpp'.symm.one_le
  have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp'1).ne'
  have hq1 : 1 ≤ p'.toReal := by simpa using ENNReal.toReal_mono hp'_top hp'1
  have hq0 : p'.toReal ≠ 0 := by positivity
  set divb : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i
  have hdiv_meas : Measurable (Function.uncurry divb) := measurable_spatialDiv hDb_meas
  let ψ : ℕ → ℝ → ℝ := fun A ↦ arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal
  have hA_trace : ∀ A : ℕ,
      let gA : ℝ → ℝ := fun t ↦ -∫ x, divb t x * (u t x * deriv (ψ A) (u t x) - ψ A (u t x))
      IntegrableOn gA (Set.Ioo 0 T) volume ∧
      ∃ F : ℝ → ℝ, ContinuousOn F (Set.Icc 0 T) ∧
        (fun t ↦ ∫ x, ψ A (u t x)) =ᵐ[volume.restrict (Set.Ioo 0 T)] F ∧
        ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
          F t₂ - F t₁ = ∫ s in Set.Ioc t₁ t₂, gA s := fun A ↦ by
    have hA_pos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
    have h := exists_continuousOn_global_balance_of_renorm hT hpp' hp'_top hb_meas hDb_meas
      hgrowth hdiv_lp hu_meas hu_bdd h_renorm_all (β := ψ A)
      (contDiff_arctanTailRpowRenorm hA_pos hq1) (arctanTailRpowRenorm_zero hq0)
      (C := p'.toReal) (by positivity)
      (fun s ↦ by
        rw [abs_of_nonneg (arctanTailRpowRenorm_nonneg hA_pos.le _ _)]
        exact (arctanTailRpowRenorm_le_abs_rpow hA_pos.le _ _).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg s) _) hq1))
      (abs_mul_deriv_arctanTailRpowRenorm_le hA_pos hq1)
    exact ⟨h.2.1, h.2.2⟩
  choose hgA_int Φ hΦ_cont hΦ_ae hΦ_diff using hA_trace
  -- Nonnegativity of `Φ A` on ALL of `[0, T]` by density of the a.e. coincidence set in `[0, T]`
  have hΦ_nonneg : ∀ A : ℕ, ∀ t ∈ Set.Icc 0 T, 0 ≤ Φ A t := fun A t ht ↦ by
    have hA_nn : ∀ s : ℝ, 0 ≤ ∫ x, ψ A (u s x) := fun s ↦
      integral_nonneg fun x ↦ arctanTailRpowRenorm_nonneg (by positivity) _ _
    have hae_nn : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), 0 ≤ Φ A s :=
      (hΦ_ae A).mono fun s hs ↦ hs ▸ hA_nn s
    by_contra hneg
    have hlt : Φ A t < 0 := not_le.mp hneg
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hΦ_cont A) t ht (-Φ A t / 2)
      (by linarith)
    set a : ℝ := max 0 (t - δ / 2)
    set b : ℝ := min T (t + δ / 2)
    have hab : a < b := lt_min
      (max_lt hT (by linarith [ht.2]))
      (max_lt (by linarith [ht.1]) (by linarith))
    have hsub : Set.Ioo a b ⊆ Set.Ioo 0 T :=
      Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    have hμ_ne : volume.restrict (Set.Ioo a b) ≠ 0 := by
      intro h0
      have hv : volume (Set.Ioo a b) = 0 := by
        simpa [Measure.restrict_apply_univ] using congrArg (fun μ ↦ μ Set.univ) h0
      rw [Real.volume_Ioo] at hv
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hv
    have _ : (ae (volume.restrict (Set.Ioo a b))).NeBot := ae_neBot.mpr hμ_ne
    have h_ae_sub : ∀ᵐ s ∂volume.restrict (Set.Ioo a b), 0 ≤ Φ A s :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hae_nn
    obtain ⟨s, hs_mem, hs_nn⟩ := ((ae_restrict_mem measurableSet_Ioo).and h_ae_sub).exists
    have hs_Icc : s ∈ Set.Icc 0 T := Ioo_subset_Icc_self (hsub hs_mem)
    have hs_dist : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right 0 (t - δ / 2), hs_mem.1],
        by linarith [min_le_right T (t + δ / 2), hs_mem.2]⟩
    have hclose := hδ s hs_Icc hs_dist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).2]
  -- Integrable rate `α s = (3 * p'.toReal + 1) * (eLpNorm (divb s) ⊤ volume).toReal`
  let α : ℝ → ℝ := fun s ↦ (3 * p'.toReal + 1) * (eLpNorm (divb s) ⊤ volume).toReal
  have hα_int : IntegrableOn α (Set.Ioo 0 T) volume := by
    have hm : Measurable (fun s ↦ (eLpNorm (divb s) ⊤ volume).toReal) :=
      (measurable_eLpNorm_of_measurable ⊤ hdiv_meas).ennreal_toReal
    have hi : IntegrableOn (fun s ↦ (eLpNorm (divb s) ⊤ volume).toReal) (Set.Ioo 0 T) volume := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hle : ∀ s, ‖(eLpNorm (divb s) ⊤ volume).toReal‖ₑ ≤ eLpNorm (divb s) ⊤ volume :=
        fun s ↦ by
          rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le
      exact (lintegral_mono hle).trans_lt hdiv_lp
    exact hi.const_mul _
  obtain ⟨M, hM0, hMt⟩ := ae_slice_memLp_and_eLpNorm_le hu_bdd
  have hdiv_fin : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), eLpNorm (divb s) ⊤ volume < ⊤ :=
    ae_lt_top (measurable_eLpNorm_of_measurable ⊤ hdiv_meas) hdiv_lp.ne
  -- Bound `|gA s| ≤ α s * Φ A s` a.e. on `Ioo 0 T`
  have hgA_bound : ∀ A : ℕ, ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      |-∫ x, divb s x * (u s x * deriv (ψ A) (u s x) - ψ A (u s x))| ≤ α s * Φ A s := fun A ↦ by
    have hA_pos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
    filter_upwards [hMt, hdiv_fin, hΦ_ae A] with s ⟨hus_mem, _⟩ hs_div hs_Φ
    have hψ_int : Integrable (fun x ↦ ψ A (u s x)) volume := by
      have hrpow_int : Integrable (fun x ↦ |u s x| ^ p'.toReal) volume := by
        simpa [Real.norm_eq_abs] using hus_mem.integrable_norm_rpow hp'0 hp'_top
      refine hrpow_int.mono'
        (((contDiff_arctanTailRpowRenorm hA_pos hq1).continuous.comp_aestronglyMeasurable
          hus_mem.aestronglyMeasurable))
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (arctanTailRpowRenorm_nonneg hA_pos.le _ _)]
          exact arctanTailRpowRenorm_le_abs_rpow hA_pos.le _ _)
    have hd_ae : ∀ᵐ x ∂volume, ‖divb s x‖ ≤ (eLpNorm (divb s) ⊤ volume).toReal := by
      have hm_d : AEStronglyMeasurable (divb s) volume :=
        (hdiv_meas.comp measurable_prodMk_left).aestronglyMeasurable
      filter_upwards [eNorm_ae_le_eLpNormEssSup (divb s) volume] with x hx
      have hx' : ‖divb s x‖ₑ ≤ eLpNorm (divb s) ⊤ volume :=
        hx.trans (eLpNorm_exponent_top hm_d).ge
      rw [← ofReal_norm] at hx'
      exact (ENNReal.ofReal_le_iff_le_toReal hs_div.ne).mp hx'
    rw [abs_neg, ← Real.norm_eq_abs]
    calc ‖∫ x, divb s x * (u s x * deriv (ψ A) (u s x) - ψ A (u s x))‖
        ≤ ∫ x, ‖divb s x * (u s x * deriv (ψ A) (u s x) - ψ A (u s x))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, (eLpNorm (divb s) ⊤ volume).toReal * ((3 * p'.toReal + 1) * ψ A (u s x)) := by
          refine integral_mono_ae ?_
            ((hψ_int.const_mul (3 * p'.toReal + 1)).const_mul _) (hd_ae.mono fun x hx ↦ ?_)
          · refine ((hψ_int.const_mul (3 * p'.toReal + 1)).const_mul
              (eLpNorm (divb s) ⊤ volume).toReal).mono' ?_ (hd_ae.mono fun x hx ↦ ?_)
            · have hdef_cont : Continuous (fun r ↦ r * deriv (ψ A) r - ψ A r) :=
                (continuous_id.mul
                  ((contDiff_arctanTailRpowRenorm hA_pos hq1).continuous_deriv le_rfl)).sub
                  (contDiff_arctanTailRpowRenorm hA_pos hq1).continuous
              exact (((hdiv_meas.comp measurable_prodMk_left).aestronglyMeasurable.mul
                (hdef_cont.comp_aestronglyMeasurable hus_mem.aestronglyMeasurable))).norm
            · change ‖‖divb s x * (u s x * deriv (ψ A) (u s x) - ψ A (u s x))‖‖ ≤
                (eLpNorm (divb s) ⊤ volume).toReal * ((3 * p'.toReal + 1) * ψ A (u s x))
              rw [norm_norm, norm_mul, Real.norm_eq_abs (u s x * _ - _)]
              exact mul_le_mul hx (abs_defect_arctanTailRpowRenorm_le hA_pos hq1 (u s x))
                (abs_nonneg _) ENNReal.toReal_nonneg
          · change ‖divb s x * (u s x * deriv (ψ A) (u s x) - ψ A (u s x))‖ ≤
              (eLpNorm (divb s) ⊤ volume).toReal * ((3 * p'.toReal + 1) * ψ A (u s x))
            rw [norm_mul, Real.norm_eq_abs (u s x * _ - _)]
            exact mul_le_mul hx (abs_defect_arctanTailRpowRenorm_le hA_pos hq1 (u s x))
              (abs_nonneg _) ENNReal.toReal_nonneg
      _ = α s * ∫ x, ψ A (u s x) := by
          rw [integral_const_mul, integral_const_mul]; dsimp only [α]; ring
      _ = α s * Φ A s := by rw [hs_Φ]
  -- Pick a single good time `tStar ∈ Ioo 0 T` where `MemLp (u tStar) p'` and `∀ A, Φ A = ∫ ψ A`
  have hgood_t : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      s ∈ Set.Ioo 0 T ∧ MemLp (u s) p' volume ∧
        ∀ A : ℕ, ∫ x, ψ A (u s x) = Φ A s :=
    (ae_restrict_mem measurableSet_Ioo).and
      ((hMt.mono fun _ h ↦ h.1).and (ae_all_iff.mpr hΦ_ae))
  have hμ0T_ne : volume.restrict (Set.Ioo 0 T) ≠ 0 := by
    intro h0
    have hv : volume (Set.Ioo 0 T) = 0 := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ ↦ μ Set.univ) h0
    rw [Real.volume_Ioo, sub_zero] at hv
    exact (ENNReal.ofReal_pos.mpr hT).ne' hv
  have _ : (ae (volume.restrict (Set.Ioo 0 T))).NeBot := ae_neBot.mpr hμ0T_ne
  obtain ⟨tStar, htStar_Ioo, hutStar_mem, htStar_eq⟩ := hgood_t.exists
  have htStar_Icc : tStar ∈ Set.Icc 0 T := Ioo_subset_Icc_self htStar_Ioo
  -- By DCT, `Φ A tStar = ∫ ψ A (u tStar) → 0` as `A → ∞`
  have hlim_tStar : Tendsto (fun A : ℕ ↦ Φ A tStar) atTop (𝓝 0) := by
    have hrpow_int : Integrable (fun x ↦ |u tStar x| ^ p'.toReal) volume := by
      simpa [Real.norm_eq_abs] using hutStar_mem.integrable_norm_rpow hp'0 hp'_top
    have hdct : Tendsto (fun A : ℕ ↦ ∫ x, ψ A (u tStar x)) atTop
        (𝓝 (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence _
        (fun A ↦
          (contDiff_arctanTailRpowRenorm (by positivity) hq1).continuous.comp_aestronglyMeasurable
            hutStar_mem.aestronglyMeasurable)
        hrpow_int
        (fun A ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (arctanTailRpowRenorm_nonneg (by positivity) _ _)]
          exact arctanTailRpowRenorm_le_abs_rpow (by positivity) _ _)
        (ae_of_all _ fun x ↦ (tendsto_arctanTailRpowRenorm_atTop p'.toReal (u tStar x)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [integral_zero] at hdct
    exact hdct.congr fun A ↦ htStar_eq A
  refine ⟨Φ, hΦ_cont, hΦ_nonneg, hΦ_ae, fun ε hε ↦ ?_⟩
  set Cexp : ℝ := Real.exp (∫ s in Set.Ioo 0 T, α s)
  have hCexp_pos : 0 < Cexp := Real.exp_pos _
  obtain ⟨A, hA⟩ := (hlim_tStar.eventually (gt_mem_nhds (div_pos hε hCexp_pos))).exists
  refine ⟨A, fun t ht ↦ ?_⟩
  have hle := primitive_le_exp_mul_of_ae_bound hT (hΦ_nonneg A) (hgA_int A) hα_int
    (ae_of_all _ fun s ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (hΦ_diff A) (hgA_bound A) ht htStar_Icc
  exact hle.trans ((mul_le_mul_of_nonneg_left hA.le hCexp_pos.le).trans_eq
    (mul_div_cancel₀ _ hCexp_pos.ne'))

end ExponentialTailBound

/-! ### Section 3: Uniform Integrability and $L^q_{\mathrm{loc}}$ Upgrade -/

section UniformIntegrabilityAndInterpolation

/-- If a sequence `v : ℕ → ℝ^d → ℝ` in `L^{p'}(ℝ^d)` (`1 ≤ p' < ⊤`) satisfies uniform tail decay
`∀ η > 0, ∃ A : ℕ, ∀ n, ∫ arctanTailRpowRenorm (A + 1) p'.toReal (v n x) ≤ η`, then `(v n)` is
`UniformIntegrable` on `volume.restrict K` at exponent `p'` for every compact `K ⊆ ℝ^d`. -/
lemma uniformIntegrable_compact_of_tail_renorm {d : ℕ} {p' : ℝ≥0∞}
    (hp'1 : 1 ≤ p') (hp'_top : p' ≠ ⊤)
    {v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_mem : ∀ n, MemLp (v n) p' volume)
    (hv_tail : ∀ η : ℝ, 0 < η → ∃ A : ℕ, ∀ n : ℕ,
      ∫ x, arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (v n x) ≤ η)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    UniformIntegrable v p' (volume.restrict K) := by
  have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp'1).ne'
  have hq1 : 1 ≤ p'.toReal := by simpa using ENNReal.toReal_mono hp'_top hp'1
  have hq_pos : 0 < p'.toReal := by positivity
  have _ : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  refine uniformIntegrable_of hp'1 hp'_top
    (fun n ↦ (hv_mem n).aestronglyMeasurable.restrict) fun ε hε ↦ ?_
  by_cases hε_top : ε = ⊤
  · subst hε_top; exact ⟨0, fun _ ↦ le_top⟩
  have hε_pos_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  set η : ℝ := (ε.toReal ^ p'.toReal) / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨A, hA⟩ := hv_tail η hη_pos
  set R : ℝ≥0 := ⟨(4 * ((A : ℝ) + 1)) ^ (1 / p'.toReal), by positivity⟩
  refine ⟨R, fun n ↦ ?_⟩
  have hA_pos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  set S : Set (EuclideanSpace ℝ (Fin d)) := {x | R ≤ ‖v n x‖₊}
  have hS_meas : NullMeasurableSet S (volume.restrict K) :=
    nullMeasurableSet_le aemeasurable_const
      (hv_mem n).aestronglyMeasurable.restrict.nnNorm.aemeasurable
  have hind_asm : AEStronglyMeasurable (S.indicator (v n)) (volume.restrict K) :=
    (hv_mem n).aestronglyMeasurable.restrict.indicator₀ hS_meas
  have hψ_int : Integrable
      (fun x ↦ arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (v n x)) volume := by
    have hrpow_int : Integrable (fun x ↦ |v n x| ^ p'.toReal) volume := by
      simpa [Real.norm_eq_abs] using (hv_mem n).integrable_norm_rpow hp'0 hp'_top
    refine hrpow_int.mono'
      ((contDiff_arctanTailRpowRenorm hA_pos hq1).continuous.comp_aestronglyMeasurable
        (hv_mem n).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (arctanTailRpowRenorm_nonneg hA_pos.le _ _)]
        exact arctanTailRpowRenorm_le_abs_rpow hA_pos.le _ _)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖S.indicator (v n) x‖ₑ ^ p'.toReal ≤
        ENNReal.ofReal (2 * arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (v n x)) := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have hx' : (R : ℝ) ≤ |v n x| := by
        have h1 : (R : ℝ) ≤ (‖v n x‖₊ : ℝ) := NNReal.coe_le_coe.mpr hx
        simpa only [coe_nnNorm, Real.norm_eq_abs] using h1
      have h4A : 4 * ((A : ℝ) + 1) ≤ |v n x| ^ p'.toReal := by
        calc 4 * ((A : ℝ) + 1)
            = ((4 * ((A : ℝ) + 1)) ^ (1 / p'.toReal)) ^ p'.toReal := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
          _ ≤ |v n x| ^ p'.toReal := Real.rpow_le_rpow (by positivity) hx' hq_pos.le
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
      exact ENNReal.ofReal_le_ofReal (abs_rpow_le_two_mul_arctanTailRpowRenorm hA_pos _ h4A)
    · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hq_pos]
  have hlint : ∫⁻ x, ‖S.indicator (v n) x‖ₑ ^ p'.toReal ∂volume.restrict K ≤
      ENNReal.ofReal (ε.toReal ^ p'.toReal) := by
    calc ∫⁻ x, ‖S.indicator (v n) x‖ₑ ^ p'.toReal ∂volume.restrict K
        ≤ ∫⁻ x, ENNReal.ofReal
            (2 * arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (v n x)) ∂volume.restrict K :=
          lintegral_mono hpt
      _ ≤ ∫⁻ x, ENNReal.ofReal
            (2 * arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (v n x)) ∂volume :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal
            (∫ x, 2 * arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (v n x)) :=
          (ofReal_integral_eq_lintegral_ofReal (hψ_int.const_mul 2)
            (ae_of_all _ fun x ↦ mul_nonneg zero_le_two
              (arctanTailRpowRenorm_nonneg hA_pos.le _ _))).symm
      _ ≤ ENNReal.ofReal (ε.toReal ^ p'.toReal) := by
          rw [integral_const_mul]
          have hAn := hA n
          have h2 : 2 * ∫ x, arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (v n x) ≤ 2 * η :=
            mul_le_mul_of_nonneg_left hAn zero_le_two
          exact ENNReal.ofReal_le_ofReal (h2.trans_eq (by dsimp only [η]; ring))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_top hind_asm,
    ← ENNReal.ofReal_toReal hε_top]
  calc (∫⁻ x, ‖S.indicator (v n) x‖ₑ ^ p'.toReal ∂volume.restrict K) ^ (1 / p'.toReal)
      ≤ (ENNReal.ofReal (ε.toReal ^ p'.toReal)) ^ (1 / p'.toReal) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal ε.toReal := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hε_pos_real.le hq_pos.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]

/-- Upgrades convergence in measure on a compact set `K` to `L^q(K)` convergence for all
`1 ≤ q ≤ p'`, `q < ⊤`, assuming uniform `L^{p'}` bounds and (when `p' < ⊤`) uniform
`arctanTailRpowRenorm` tail decay. -/
lemma tendsto_eLpNorm_compact_of_tendstoInMeasure {d : ℕ} {p' q : ℝ≥0∞}
    (hq1 : 1 ≤ q) (hqp' : q ≤ p') (hq_top : q ≠ ⊤)
    {M : ℝ} (hM : 0 ≤ M)
    {v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_mem : ∀ n, MemLp (v n) p' volume ∧ eLpNorm (v n) p' volume ≤ ENNReal.ofReal M)
    (hw_mem : MemLp w p' volume ∧ eLpNorm w p' volume ≤ ENNReal.ofReal M)
    (hv_tail : p' ≠ ⊤ → ∀ η : ℝ, 0 < η → ∃ A : ℕ, ∀ n : ℕ,
      ∫ x, arctanTailRpowRenorm ((A : ℝ) + 1) p'.toReal (v n x) ≤ η)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (htend_meas : TendstoInMeasure (volume.restrict K) v atTop w) :
    Tendsto (fun n ↦ eLpNorm (v n - w) q (volume.restrict K)) atTop (𝓝 0) := by
  have _ : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  by_cases htop : p' = ⊤
  · subst htop
    have hui : UnifIntegrable v q (volume.restrict K) := by
      set M₁ : ℝ≥0 := ⟨M + 1, by linarith⟩
      refine unifIntegrable_of hq1 hq_top (fun n ↦ (hv_mem n).1.aestronglyMeasurable.restrict)
        fun ε _ ↦ ⟨M₁, fun n ↦ ?_⟩
      have hae_le : ∀ᵐ x ∂volume.restrict K, ‖v n x‖ ≤ M := by
        refine ae_mono Measure.restrict_le_self ?_
        filter_upwards [eNorm_ae_le_eLpNormEssSup (v n) volume] with x hx
        have hx' : ‖v n x‖ₑ ≤ ENNReal.ofReal M :=
          hx.trans ((eLpNorm_exponent_top (hv_mem n).1.aestronglyMeasurable).ge.trans (hv_mem n).2)
        rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM] at hx'
      have hae_zero : ({x | M₁ ≤ ‖v n x‖₊}.indicator (v n))
          =ᵐ[volume.restrict K] 0 := by
        filter_upwards [hae_le] with x hx
        have hnot : x ∉ {y | M₁ ≤ ‖v n y‖₊} := by
          intro hmem
          have h1 : (M₁ : ℝ) ≤ (‖v n x‖₊ : ℝ) := NNReal.coe_le_coe.mpr hmem
          rw [coe_nnNorm] at h1
          have hM₁ : (M₁ : ℝ) = M + 1 := rfl
          linarith
        exact Set.indicator_of_notMem hnot _
      rw [eLpNorm_congr_ae hae_zero, eLpNorm_zero]
      positivity
    have hw_q : MemLp w q (volume.restrict K) := (hw_mem.1.restrict K).mono_exponent le_top
    exact tendsto_Lp_finite_of_tendstoInMeasure hq1 hq_top
      (fun n ↦ (hv_mem n).1.aestronglyMeasurable.restrict) hw_q hui htend_meas
  · have hp'1 : 1 ≤ p' := hq1.trans hqp'
    have hui : UnifIntegrable v p' (volume.restrict K) :=
      (uniformIntegrable_compact_of_tail_renorm hp'1 htop (fun n ↦ (hv_mem n).1)
        (hv_tail htop) hK).1
    have hlp' : Tendsto (fun n ↦ eLpNorm (v n - w) p' (volume.restrict K)) atTop (𝓝 0) :=
      tendsto_Lp_finite_of_tendstoInMeasure hp'1 htop
        (fun n ↦ (hv_mem n).1.aestronglyMeasurable.restrict) (hw_mem.1.restrict K) hui htend_meas
    set C_K : ℝ≥0∞ := (volume.restrict K Set.univ) ^ (1 / q.toReal - 1 / p'.toReal)
    have hC_K_top : C_K ≠ ⊤ := by
      dsimp only [C_K]
      rw [Measure.restrict_apply_univ]
      have hsub_nn : 0 ≤ 1 / q.toReal - 1 / p'.toReal := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top)
          (ENNReal.toReal_mono htop hqp')
      exact ENNReal.rpow_ne_top_of_nonneg hsub_nn hK.measure_lt_top.ne
    have hmul_lim : Tendsto (fun n ↦ eLpNorm (v n - w) p' (volume.restrict K) * C_K)
        atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hlp' (Or.inr hC_K_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_lim
      (fun _ ↦ by positivity) fun n ↦ ?_
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp'
      ((hv_mem n).1.restrict K |>.sub (hw_mem.1.restrict K)).aestronglyMeasurable
    simpa only [one_div, C_K] using h

end UniformIntegrabilityAndInterpolation

/-! ### Section 4: Spatial $L^1(\mathbb{R}^d)$ Weak Limit via Smooth Truncation -/

section WeakStarLimitL1

/-- **Norming an $L^2(\mathbb{R}^d)$ function in $L^1(\mathbb{R}^d)$ by smooth compactly supported
functions bounded by $1$**: if $h \in L^2(\mathbb{R}^d)$ satisfies $|\int h \psi| \le C$ for every
$\psi \in C_c^\infty(\mathbb{R}^d)$ with $|\psi| \le 1$, then
`eLpNorm h 1 volume ≤ ENNReal.ofReal C`. -/
lemma eLpNorm_one_le_of_memLp_two_of_forall_abs_integral_contDiff_le {d : ℕ} {C : ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_mem2 : MemLp h 2 volume)
    (hpair : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, |ψ x| ≤ 1) → |∫ x, h x * ψ x| ≤ C) :
    eLpNorm h 1 volume ≤ ENNReal.ofReal C := by
  have _ : (1 : ℝ≥0∞).HolderConjugate ⊤ := ENNReal.HolderConjugate.one_top
  have _ : (2 : ℝ≥0∞).HolderConjugate 2 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hh_loc : LocallyIntegrable h volume := hh_mem2.locallyIntegrable (by norm_num)
  refine hh_mem2.aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℝ)
    (q' := ⊤) ENNReal.one_ne_top fun g s hs_fin hg_supp hg_mem ↦ ?_
  by_cases hg0 : eLpNorm g ⊤ volume = 0
  · have hg_ae0 : g =ᵐ[volume] 0 := by
      have _ : AEStronglyMeasurable g volume := hg_mem.aestronglyMeasurable
      exact (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp hg0
    have hi0 : ∫ x, inner ℝ (h x) (g x) = 0 := by
      refine (integral_congr_ae (hg_ae0.mono fun x hx ↦ ?_)).trans (integral_zero _ _)
      dsimp only [Pi.zero_apply] at hx; simp [hx]
    rw [hi0, eNorm_zero]; exact zero_le
  · set M_g : ℝ := (eLpNorm g ⊤ volume).toReal
    have hMg_pos : 0 < M_g := ENNReal.toReal_pos hg0 hg_mem.eLpNorm_lt_top.ne
    have hg_le : ∀ᵐ x ∂volume, ‖g x‖ ≤ M_g := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup g volume] with x hx
      have h1 : ‖g x‖ₑ ≤ eLpNorm g ⊤ volume :=
        hx.trans (eLpNorm_exponent_top hg_mem.aestronglyMeasurable).ge
      rw [← ofReal_norm] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hg_mem.eLpNorm_lt_top.ne).mp h1
    have hg_mem2 : MemLp g 2 volume :=
      hg_mem.mono_exponent_of_measure_support_ne_top hg_supp hs_fin le_top
    have hhg_int : Integrable (fun x ↦ h x * (g x / M_g)) volume := by
      refine ((hh_mem2.integrable_mul hg_mem2).mul_const M_g⁻¹).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.mul_apply]; ring
    have hball_bound : ∀ N : ℕ,
        |∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, h x * (g x / M_g)| ≤ C := fun N ↦ by
      set B : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 N
      set B1 : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 ((N : ℝ) + 1)
      set gN : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator fun x ↦ g x / M_g
      have hgN_meas : AEStronglyMeasurable gN volume := by
        simpa only [gN, div_eq_mul_inv] using
          (hg_mem.aestronglyMeasurable.mul_const M_g⁻¹).indicator measurableSet_closedBall
      have hgN_le : ∀ᵐ x ∂volume, ‖gN x‖ ≤ 1 := by
        filter_upwards [hg_le] with x hx
        dsimp only [gN]
        by_cases hxB : x ∈ B
        · rw [Set.indicator_of_mem hxB, norm_div, Real.norm_of_nonneg hMg_pos.le]
          exact (div_le_one hMg_pos).mpr hx
        · simp [Set.indicator_of_notMem hxB]
      have hgN_loc : LocallyIntegrable gN volume :=
        (memLp_top_of_bound hgN_meas 1 hgN_le).locallyIntegrable le_top
      have hgN_mem2 : MemLp gN 2 volume :=
        (memLp_top_of_bound hgN_meas 1 hgN_le).mono_exponent_of_measure_support_ne_top (s := B)
          (fun x hx ↦ Set.indicator_of_notMem hx _)
          measure_closedBall_lt_top.ne le_top
      set ψk : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦
        mollifySpace volume (mollifierScale k) (mollifierScale_pos k) gN
      have hψk_cd : ∀ k, ContDiff ℝ ∞ (ψk k) := fun k ↦
        mollifySpace_contDiff (mollifierScale k) (mollifierScale_pos k) hgN_loc
      have hψk_supp_B1 : ∀ k, tsupport (ψk k) ⊆ B1 := fun k ↦ by
        dsimp only [ψk]
        rw [MeasureTheory.mollifySpace_eq_convolution]
        refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ :=
          support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hz
        have hy₁_le : ‖y₁‖ ≤ 1 := by
          rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right, mollifierBump_rOut] at hy₁
          exact hy₁.le.trans (mollifierScale_le_one k)
        have hy₂_le : ‖y₂‖ ≤ N := by
          by_contra hgt
          have hnot : y₂ ∉ B := by simpa [B, mem_closedBall, dist_zero_right] using hgt
          exact Function.mem_support.mp hy₂ (by simp [gN, Set.indicator_of_notMem hnot])
        rw [mem_closedBall, dist_zero_right]
        exact (norm_add_le y₁ y₂).trans (by linarith)
      have hψk_cs : ∀ k, HasCompactSupport (ψk k) := fun k ↦
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ((N : ℝ) + 1))
          ((subset_tsupport _).trans (hψk_supp_B1 k))
      have hψk_le : ∀ k x, |ψk k x| ≤ 1 := fun k x ↦ by
        simpa only [Real.norm_eq_abs] using
          norm_mollifySpace_le (mollifierScale k) (mollifierScale_pos k) zero_le_one hgN_le x
      have hψk_l2 : Tendsto (fun k ↦ eLpNorm (ψk k - gN) 2 volume) atTop (𝓝 0) :=
        tendsto_mollifySpace_eLpNorm_sub (by norm_num) hgN_mem2
      obtain ⟨φ_sub, _, hsub_ae⟩ :=
        (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hψk_l2).exists_seq_tendsto_ae
      have hh_B1 : Integrable (B1.indicator (fun x ↦ ‖h x‖)) volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          ((hh_loc.integrableOn_isCompact (isCompact_closedBall 0 ((N : ℝ) + 1))).norm)
      have hdct : Tendsto (fun j ↦ ∫ x, h x * ψk (φ_sub j) x) atTop
          (𝓝 (∫ x, h x * gN x)) := by
        refine tendsto_integral_of_dominated_convergence (B1.indicator (fun x ↦ ‖h x‖))
          (fun j ↦ hh_loc.aestronglyMeasurable.mul
            (hψk_cd (φ_sub j)).continuous.aestronglyMeasurable)
          hh_B1
          (fun j ↦ ae_of_all _ fun x ↦ by
            by_cases hxB1 : x ∈ B1
            · rw [Set.indicator_of_mem hxB1, norm_mul, Real.norm_eq_abs (ψk _ _)]
              exact mul_le_of_le_one_right (norm_nonneg _) (hψk_le _ x)
            · have h0 : ψk (φ_sub j) x = 0 :=
                image_eq_zero_of_notMem_tsupport fun hm ↦ hxB1 (hψk_supp_B1 _ hm)
              simp [Set.indicator_of_notMem hxB1, h0])
          (hsub_ae.mono fun x hx ↦ hx.const_mul _)
      have hrew : (∫ x, h x * gN x) = ∫ x in B, h x * (g x / M_g) := by
        rw [← integral_indicator measurableSet_closedBall]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hxB : x ∈ B <;> simp [B, gN, hxB]
      rw [← hrew]
      exact le_of_tendsto (hdct.abs) (Eventually.of_forall fun j ↦
        hpair (ψk (φ_sub j)) (hψk_cd _) (hψk_cs _) (hψk_le _))
    -- Send `N → ∞` by dominated convergence with dominator `‖h x * (g x / M_g)‖`!
    have hdct_N : Tendsto (fun N : ℕ ↦
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, h x * (g x / M_g))
        atTop (𝓝 (∫ x, h x * (g x / M_g))) := by
      have heq_ind : ∀ N : ℕ,
          (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) N, h x * (g x / M_g)) =
            ∫ x, (closedBall (0 : EuclideanSpace ℝ (Fin d)) N).indicator
              (fun y ↦ h y * (g y / M_g)) x :=
        fun N ↦ (integral_indicator measurableSet_closedBall).symm
      simp_rw [heq_ind]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖h x * (g x / M_g)‖)
        (fun N ↦ hhg_int.aestronglyMeasurable.indicator measurableSet_closedBall)
        hhg_int.norm
        (fun N ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ x)
        (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with N hN
      have hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) N := by
        rw [mem_closedBall, dist_zero_right]
        exact (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hN)
      exact (Set.indicator_of_mem hxB (fun y ↦ h y * (g y / M_g))).symm
    have hdiv_bound : |∫ x, h x * (g x / M_g)| ≤ C :=
      le_of_tendsto hdct_N.abs (Eventually.of_forall hball_bound)
    have hinner_eq : ∫ x, inner ℝ (h x) (g x) = M_g * ∫ x, h x * (g x / M_g) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change g x * h x = M_g * (h x * (g x / M_g))
      field_simp [hMg_pos.ne']
    rw [hinner_eq, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos hMg_pos, mul_comm M_g,
      ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal hg_mem.eLpNorm_lt_top.ne]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hdiv_bound) le_rfl

/-- **Spatial $L^1(\mathbb{R}^d)$ weak limit via smooth truncation**:
if `(v n)` is bounded in `L^1(ℝ^d)` by `M`, its pairings `∫ v n * ψ` converge for all
`ψ ∈ C_c^∞(ℝ^d)`, its truncated pairings `∫ arctanTrunc (A + 1) (v n) * ψ` converge for all
`A : ℕ` and `ψ ∈ C_c^∞(ℝ^d)`, and `(v n)` is uniformly integrable via
`∫ arctanTailRenorm (A + 1) (v n) ≤ η_A` with `η_A → 0`, then there exists `w ∈ L^1(ℝ^d)` with
`eLpNorm w 1 volume ≤ ENNReal.ofReal M` realizing all `C_c^∞` pairing limits! -/
theorem exists_memLp_one_of_forall_tendsto_integral_contDiff {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_mem : ∀ n, MemLp (v n) 1 volume ∧ eLpNorm (v n) 1 volume ≤ ENNReal.ofReal M)
    (hcauchy : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∃ L : ℝ, Tendsto (fun n ↦ ∫ x, v n x * ψ x) atTop (𝓝 L))
    (hcauchy_trunc : ∀ (A : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∃ L : ℝ, Tendsto (fun n ↦ ∫ x, arctanTrunc ((A : ℝ) + 1) (v n x) * ψ x) atTop (𝓝 L))
    {η_tail : ℕ → ℝ} (hη_nn : ∀ A, 0 ≤ η_tail A) (hη_lim : Tendsto η_tail atTop (𝓝 0))
    (hv_tail : ∀ A n : ℕ, ∫ x, arctanTailRenorm ((A : ℝ) + 1) (v n x) ≤ η_tail A) :
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp w 1 volume ∧
      eLpNorm w 1 volume ≤ ENNReal.ofReal M ∧
      ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        Tendsto (fun n ↦ ∫ x, v n x * ψ x) atTop (𝓝 (∫ x, w x * ψ x)) := by
  have htrunc_l2 : ∀ A : ℕ,
      ∃ wA : EuclideanSpace ℝ (Fin d) → ℝ,
        StronglyMeasurable wA ∧ MemLp wA 2 volume ∧
        ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          Tendsto (fun n ↦ ∫ x, arctanTrunc ((A : ℝ) + 1) (v n x) * ψ x)
            atTop (𝓝 (∫ x, wA x * ψ x)) := fun A ↦ by
    have hA_pos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
    set MA : ℝ := Real.sqrt (2 * ((A : ℝ) + 1) * M)
    have hMA_nn : 0 ≤ MA := Real.sqrt_nonneg _
    have hvA_bdd : ∀ n : ℕ,
        eLpNorm (fun x ↦ arctanTrunc ((A : ℝ) + 1) (v n x)) 2 volume ≤ ENNReal.ofReal MA :=
      fun n ↦ by
        have hm : AEStronglyMeasurable (fun x ↦ arctanTrunc ((A : ℝ) + 1) (v n x)) volume :=
          (contDiff_arctanTrunc _).continuous.comp_aestronglyMeasurable
            (hv_mem n).1.aestronglyMeasurable
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
        have hpt : ∀ x, ‖arctanTrunc ((A : ℝ) + 1) (v n x)‖ₑ ^ (2 : ℝ≥0∞).toReal ≤
            ENNReal.ofReal (2 * ((A : ℝ) + 1)) * ‖v n x‖ₑ := fun x ↦ by
          rw [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, sq, Real.eNorm_eq_ofReal_abs,
            Real.eNorm_eq_ofReal_abs (v n x), ← ENNReal.ofReal_mul (abs_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul (abs_arctanTrunc_le_mul hA_pos.le _)
            (abs_arctanTrunc_le_abs hA_pos.le _) (abs_nonneg _) (by positivity))
        have hv_l1 : ∫⁻ x, ‖v n x‖ₑ ≤ ENNReal.ofReal M := by
          simpa only [eLpNorm_one_eq_lintegral_eNorm (hv_mem n).1.aestronglyMeasurable] using
            (hv_mem n).2
        calc (∫⁻ x, ‖arctanTrunc ((A : ℝ) + 1) (v n x)‖ₑ ^ (2 : ℝ≥0∞).toReal) ^
                (1 / (2 : ℝ≥0∞).toReal)
            ≤ (ENNReal.ofReal (2 * ((A : ℝ) + 1)) * ∫⁻ x, ‖v n x‖ₑ) ^
                (1 / (2 : ℝ≥0∞).toReal) := by
              gcongr
              exact (lintegral_mono hpt).trans_eq
                (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
          _ ≤ (ENNReal.ofReal (2 * ((A : ℝ) + 1)) * ENNReal.ofReal M) ^ (1 / (2 : ℝ)) := by
              rw [ENNReal.toReal_ofNat]; gcongr
          _ = ENNReal.ofReal MA := by
              dsimp only [MA]
              rw [← ENNReal.ofReal_mul (by positivity), Real.sqrt_eq_rpow,
                ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    obtain ⟨wA, hwA_sm, hwA_mem2, _, hwA_lim⟩ :=
      exists_memLp_of_forall_tendsto_integral_contDiff (q := 2) (by norm_num) hMA_nn hvA_bdd
        (hcauchy_trunc A)
    exact ⟨wA, hwA_sm, hwA_mem2, hwA_lim⟩
  choose wA _ hwA_mem2 hwA_lim using htrunc_l2
  -- Each `wA` is in `L^1(ℝ^d)` with `eLpNorm (wA A) 1 volume ≤ ENNReal.ofReal M`:
  have hwA_l1_bdd : ∀ A : ℕ, eLpNorm (wA A) 1 volume ≤ ENNReal.ofReal M := fun A ↦ by
    have hA_pos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
    refine eLpNorm_one_le_of_memLp_two_of_forall_abs_integral_contDiff_le (hwA_mem2 A)
      fun ψ hψ_cd hψ_cs hψ_le ↦ ?_
    refine le_of_tendsto (hwA_lim A ψ hψ_cd hψ_cs).abs (Eventually.of_forall fun n ↦ ?_)
    have hint_vn : Integrable (v n) volume := memLp_one_iff_integrable.mp (hv_mem n).1
    have hvn_norm : ∫ x, ‖v n x‖ ≤ M := by
      have h1 : ENNReal.ofReal (∫ x, ‖v n x‖) ≤ ENNReal.ofReal M := by
        rw [ofReal_integral_norm_eq_lintegral_eNorm hint_vn]
        simpa only [eLpNorm_one_eq_lintegral_eNorm (hv_mem n).1.aestronglyMeasurable] using
          (hv_mem n).2
      exact (ENNReal.ofReal_le_ofReal_iff hM).mp h1
    rw [← Real.norm_eq_abs]
    calc ‖∫ x, arctanTrunc ((A : ℝ) + 1) (v n x) * ψ x‖
        ≤ ∫ x, ‖arctanTrunc ((A : ℝ) + 1) (v n x) * ψ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖v n x‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_vn.norm
            (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (ψ x), Real.norm_eq_abs (v n x)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hψ_le x)).trans
            (abs_arctanTrunc_le_abs hA_pos.le _)
      _ ≤ M := hvn_norm
  have hwA_mem1 : ∀ A : ℕ, MemLp (wA A) 1 volume := fun A ↦
    memLp_iff.mpr ((hwA_l1_bdd A).trans_lt ENNReal.ofReal_lt_top)
  -- Pairwise difference bound on `wA A - wA B` in `L^1(ℝ^d)`:
  have hwA_diff_bdd : ∀ A B : ℕ,
      eLpNorm (wA A - wA B) 1 volume ≤ ENNReal.ofReal (η_tail A + η_tail B) := fun A B ↦ by
    have hA_pos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
    have hB_pos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
    refine eLpNorm_one_le_of_memLp_two_of_forall_abs_integral_contDiff_le
      ((hwA_mem2 A).sub (hwA_mem2 B))
      fun ψ hψ_cd hψ_cs hψ_le ↦ ?_
    have hlim_sub : Tendsto (fun n ↦
        (∫ x, arctanTrunc ((A : ℝ) + 1) (v n x) * ψ x) -
          ∫ x, arctanTrunc ((B : ℝ) + 1) (v n x) * ψ x)
        atTop (𝓝 (∫ x, (wA A - wA B) x * ψ x)) := by
      have _ : (1 : ℝ≥0∞).HolderConjugate ⊤ := ENNReal.HolderConjugate.one_top
      have hiA : Integrable (fun x ↦ wA A x * ψ x) volume :=
        (hwA_mem1 A).integrable_mul
          (hψ_cd.continuous.memLp_of_hasCompactSupport (p := ⊤) hψ_cs)
      have hiB : Integrable (fun x ↦ wA B x * ψ x) volume :=
        (hwA_mem1 B).integrable_mul
          (hψ_cd.continuous.memLp_of_hasCompactSupport (p := ⊤) hψ_cs)
      have heq_lim : (∫ x, wA A x * ψ x) - ∫ x, wA B x * ψ x =
          ∫ x, (wA A - wA B) x * ψ x := by
        rw [← integral_sub hiA hiB]
        exact integral_congr_ae (ae_of_all _ fun x ↦ (sub_mul _ _ _).symm)
      rw [← heq_lim]
      exact (hwA_lim A ψ hψ_cd hψ_cs).sub (hwA_lim B ψ hψ_cd hψ_cs)
    refine le_of_tendsto hlim_sub.abs (Eventually.of_forall fun n ↦ ?_)
    have hint_vn : Integrable (v n) volume := memLp_one_iff_integrable.mp (hv_mem n).1
    have hi_trunc_ψ : ∀ K_A : ℝ, 0 < K_A →
        Integrable (fun x ↦ arctanTrunc K_A (v n x) * ψ x) volume := fun K_A hKA ↦
      (hψ_cd.continuous.integrable_of_hasCompactSupport hψ_cs).bdd_mul
        ((contDiff_arctanTrunc K_A).continuous.comp_aestronglyMeasurable
          hint_vn.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          simpa [Real.norm_eq_abs] using abs_arctanTrunc_le_mul hKA.le (v n x))
    have htail_int : ∀ K_A : ℕ, Integrable
        (fun x ↦ arctanTailRenorm ((K_A : ℝ) + 1) (v n x)) volume := fun K_A ↦
      hint_vn.norm.mono'
        ((contDiff_arctanTailRenorm (by positivity)).continuous.comp_aestronglyMeasurable
          hint_vn.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (arctanTailRenorm_nonneg (by positivity) _),
            Real.norm_eq_abs]
          exact arctanTailRenorm_le_abs (by positivity) _)
    rw [← integral_sub (hi_trunc_ψ _ hA_pos) (hi_trunc_ψ _ hB_pos), ← Real.norm_eq_abs]
    calc ‖∫ x, (arctanTrunc ((A : ℝ) + 1) (v n x) * ψ x -
            arctanTrunc ((B : ℝ) + 1) (v n x) * ψ x)‖
        ≤ ∫ x, ‖arctanTrunc ((A : ℝ) + 1) (v n x) * ψ x -
            arctanTrunc ((B : ℝ) + 1) (v n x) * ψ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (arctanTailRenorm ((A : ℝ) + 1) (v n x) +
            arctanTailRenorm ((B : ℝ) + 1) (v n x)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((htail_int A).add (htail_int B)) (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (ψ x)]
          have htri : |arctanTrunc ((A : ℝ) + 1) (v n x) - arctanTrunc ((B : ℝ) + 1) (v n x)| ≤
              arctanTailRenorm ((A : ℝ) + 1) (v n x) +
                arctanTailRenorm ((B : ℝ) + 1) (v n x) := by
            rw [← abs_sub_arctanTrunc_eq_arctanTailRenorm hA_pos,
              ← abs_sub_arctanTrunc_eq_arctanTailRenorm hB_pos]
            calc |arctanTrunc ((A : ℝ) + 1) (v n x) - arctanTrunc ((B : ℝ) + 1) (v n x)|
                = |(arctanTrunc ((A : ℝ) + 1) (v n x) - v n x) +
                    (v n x - arctanTrunc ((B : ℝ) + 1) (v n x))| := by ring_nf
              _ ≤ |arctanTrunc ((A : ℝ) + 1) (v n x) - v n x| +
                    |v n x - arctanTrunc ((B : ℝ) + 1) (v n x)| := abs_add_le _ _
              _ = |v n x - arctanTrunc ((A : ℝ) + 1) (v n x)| +
                    |v n x - arctanTrunc ((B : ℝ) + 1) (v n x)| := by rw [abs_sub_comm]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hψ_le x)).trans htri
      _ = (∫ x, arctanTailRenorm ((A : ℝ) + 1) (v n x)) +
            ∫ x, arctanTailRenorm ((B : ℝ) + 1) (v n x) :=
          integral_add (htail_int A) (htail_int B)
      _ ≤ η_tail A + η_tail B := add_le_add (hv_tail A n) (hv_tail B n)
  -- Now `(wA A)` is Cauchy in `Lp ℝ 1 volume`, which is complete!
  have _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let W_seq : ℕ → Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun A ↦ (hwA_mem1 A).toLp (wA A)
  have hW_cauchy : CauchySeq W_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hη_lim (ε / 2) (half_pos hε)
    refine ⟨N, fun A hA B hB ↦ ?_⟩
    have hηA : η_tail A < ε / 2 := by
      have hd := hN A hA
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hη_nn A)] at hd
    have hηB : η_tail B < ε / 2 := by
      have hd := hN B hB
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hη_nn B)] at hd
    rw [dist_eq_norm, Lp.norm_def]
    have hae_sub : (↑(W_seq A - W_seq B) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        wA A - wA B :=
      (Lp.coeFn_sub _ _).trans ((hwA_mem1 A).coeFn_toLp.sub (hwA_mem1 B).coeFn_toLp)
    rw [eLpNorm_congr_ae hae_sub]
    calc (eLpNorm (wA A - wA B) 1 volume).toReal
        ≤ (ENNReal.ofReal (η_tail A + η_tail B)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hwA_diff_bdd A B)
      _ = η_tail A + η_tail B := ENNReal.toReal_ofReal (add_nonneg (hη_nn A) (hη_nn B))
      _ < ε / 2 + ε / 2 := add_lt_add hηA hηB
      _ = ε := add_halves ε
  obtain ⟨W_lim, hW_lim⟩ := cauchySeq_tendsto_of_complete hW_cauchy
  let w : EuclideanSpace ℝ (Fin d) → ℝ := W_lim
  have hw_mem : MemLp w 1 volume := Lp.memLp W_lim
  have hw_bdd : eLpNorm w 1 volume ≤ ENNReal.ofReal M := by
    have hnorm_lim : Tendsto (fun A ↦ ‖W_seq A‖) atTop (𝓝 ‖W_lim‖) := hW_lim.norm
    have hnorm_le : ‖W_lim‖ ≤ M := le_of_tendsto hnorm_lim (Eventually.of_forall fun A ↦ by
      rw [Lp.norm_toLp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hwA_l1_bdd A)).trans_eq
        (ENNReal.toReal_ofReal hM))
    rw [show eLpNorm w 1 volume = ENNReal.ofReal ‖W_lim‖ from by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp W_lim).eLpNorm_lt_top.ne]]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  refine ⟨w, hw_mem, hw_bdd, fun ψ hψ_cd hψ_cs ↦ ?_⟩
  obtain ⟨L, hL⟩ := hcauchy ψ hψ_cd hψ_cs
  suffices hL_eq : L = ∫ x, w x * ψ x by rwa [← hL_eq]
  obtain ⟨Cψ, hCψ⟩ := hψ_cs.exists_bound_of_continuous hψ_cd.continuous
  set Bψ : ℝ := max Cψ 0
  have hBψ_nn : 0 ≤ Bψ := le_max_right _ _
  -- Show `∫ wA A * ψ → L` AND `∫ wA A * ψ → ∫ w * ψ` as `A → ∞`!
  have hwA_to_w : Tendsto (fun A ↦ ∫ x, wA A x * ψ x) atTop (𝓝 (∫ x, w x * ψ x)) := by
    have _ : (1 : ℝ≥0∞).HolderConjugate ⊤ := ENNReal.HolderConjugate.one_top
    let Λψ : StrongDual ℝ (Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
      (MeasureTheory.Lp.toDual ℝ volume ⊤ 1
        ((hψ_cd.continuous.memLp_of_hasCompactSupport (p := ⊤) hψ_cs).toLp ψ))
    have hΛ_lim := (Λψ.continuous.tendsto W_lim).comp hW_lim
    have hrew_A : ∀ A : ℕ, Λψ (W_seq A) = ∫ x, wA A x * ψ x := fun A ↦ by
      dsimp only [Λψ, W_seq]
      rw [MeasureTheory.Lp.toDual_apply]
      refine integral_congr_ae ?_
      filter_upwards [(hψ_cd.continuous.memLp_of_hasCompactSupport (p := ⊤) hψ_cs).coeFn_toLp,
        (hwA_mem1 A).coeFn_toLp] with x hxψ hxw
      rw [hxψ, hxw, mul_comm]
    have hrew_w : Λψ W_lim = ∫ x, w x * ψ x := by
      dsimp only [Λψ, w]
      rw [MeasureTheory.Lp.toDual_apply]
      refine integral_congr_ae ?_
      filter_upwards [(hψ_cd.continuous.memLp_of_hasCompactSupport (p := ⊤) hψ_cs).coeFn_toLp]
        with x hxψ
      rw [hxψ, mul_comm]
    simpa only [Function.comp_def, hrew_A, hrew_w] using hΛ_lim
  have hwA_to_L : Tendsto (fun A ↦ ∫ x, wA A x * ψ x) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hBη_lim : Tendsto (fun A ↦ Bψ * η_tail A) atTop (𝓝 0) := by
      simpa only [mul_zero] using hη_lim.const_mul Bψ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hBη_lim ε hε
    refine ⟨N, fun A hA ↦ ?_⟩
    have hA_pos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
    have _ : (1 : ℝ≥0∞).HolderConjugate ⊤ := ENNReal.HolderConjugate.one_top
    have hdiff_lim : Tendsto (fun n ↦
        (∫ x, arctanTrunc ((A : ℝ) + 1) (v n x) * ψ x) - ∫ x, v n x * ψ x)
        atTop (𝓝 ((∫ x, wA A x * ψ x) - L)) :=
      (hwA_lim A ψ hψ_cd hψ_cs).sub hL
    have hdiff_le : |(∫ x, wA A x * ψ x) - L| ≤ Bψ * η_tail A := by
      refine le_of_tendsto hdiff_lim.abs (Eventually.of_forall fun n ↦ ?_)
      have hint_vn : Integrable (v n) volume := memLp_one_iff_integrable.mp (hv_mem n).1
      have hi1 : Integrable (fun x ↦ arctanTrunc ((A : ℝ) + 1) (v n x) * ψ x) volume :=
        (hψ_cd.continuous.integrable_of_hasCompactSupport hψ_cs).bdd_mul
          ((contDiff_arctanTrunc _).continuous.comp_aestronglyMeasurable
            hint_vn.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            simpa [Real.norm_eq_abs] using abs_arctanTrunc_le_mul hA_pos.le (v n x))
      have hi2 : Integrable (fun x ↦ v n x * ψ x) volume :=
        (hv_mem n).1.integrable_mul
          (hψ_cd.continuous.memLp_of_hasCompactSupport (p := ⊤) hψ_cs)
      have htail_int : Integrable (fun x ↦ arctanTailRenorm ((A : ℝ) + 1) (v n x)) volume :=
        hint_vn.norm.mono'
          ((contDiff_arctanTailRenorm hA_pos).continuous.comp_aestronglyMeasurable
            hint_vn.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (arctanTailRenorm_nonneg hA_pos.le _),
              Real.norm_eq_abs]
            exact arctanTailRenorm_le_abs hA_pos.le _)
      rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
      calc ‖∫ x, (arctanTrunc ((A : ℝ) + 1) (v n x) * ψ x - v n x * ψ x)‖
          ≤ ∫ x, ‖arctanTrunc ((A : ℝ) + 1) (v n x) * ψ x - v n x * ψ x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, Bψ * arctanTailRenorm ((A : ℝ) + 1) (v n x) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (htail_int.const_mul Bψ) (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [← sub_mul, norm_mul, Real.norm_eq_abs, abs_sub_comm,
              abs_sub_arctanTrunc_eq_arctanTailRenorm hA_pos, mul_comm]
            exact mul_le_mul_of_nonneg_right ((hCψ x).trans (le_max_left _ _))
              (arctanTailRenorm_nonneg hA_pos.le _)
        _ = Bψ * ∫ x, arctanTailRenorm ((A : ℝ) + 1) (v n x) := integral_const_mul _ _
        _ ≤ Bψ * η_tail A := mul_le_mul_of_nonneg_left (hv_tail A n) hBψ_nn
    have hN_lt : Bψ * η_tail A < ε := by
      have hd := hN A hA
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hBψ_nn (hη_nn A))] at hd
    rw [Real.dist_eq]
    exact hdiff_le.trans_lt hN_lt
  exact tendsto_nhds_unique hwA_to_L hwA_to_w

end WeakStarLimitL1

end MeasureTheory.ContinuityTransportProof

module

public import PaperLib.Analysis.InnerProductSpace.RiccatiSubspace
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
public import TauCeti.Analysis.InnerProductSpace.Complexification
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Riesz Projection Continuity, Finite-Dimensional Spectral Convergence, and Rosenblum's Theorem

Spectral perturbation theory for bounded linear operators on complex Banach and Hilbert spaces,
finite-dimensional eigenvalue convergence with algebraic multiplicity, and Rosenblum's theorem
on invertibility of the Sylvester operator under disjoint spectra (with real Hilbert-space
transfer via `L²` complexification).

## Main declarations

* Resolvent & Riesz continuity: `ContinuousLinearMap.resolvent_sub_resolvent_eq`,
  `ContinuousLinearMap.mem_resolventSet_of_norm_sub_mul_lt`,
  `ContinuousLinearMap.norm_resolvent_le_of_norm_sub_mul_lt`,
  `ContinuousLinearMap.norm_resolvent_sub_resolvent_le_of_norm_sub_mul_lt`,
  `ContinuousLinearMap.eventually_subset_resolventSet_of_tendsto`,
  `ContinuousLinearMap.eventually_norm_resolvent_sub_lt_of_tendsto`,
  `ContinuousLinearMap.eventually_isSpectralCycle_of_tendsto`,
  `ContinuousLinearMap.tendsto_rieszIntegral_of_tendsto`,
  `ContinuousLinearMap.tendsto_rieszProjection_of_tendsto`.
* Projection gap:
  `ContinuousLinearMap.tendsto_projectionGap_topologicalClosure_range_rieszProjection_of_tendsto`,
  `ContinuousLinearMap.tendsto_projectionGap_range_rieszProjection_of_tendsto`.
* Finite-dimensional spectra: `ContinuousLinearMap.spectrum_eq_spectrum_toLinearMap`,
  `ContinuousLinearMap.mem_spectrum_iff_mem_roots_charpoly`,
  `ContinuousLinearMap.continuous_charpoly_coeff`,
  `ContinuousLinearMap.eventually_rel_roots_charpoly_of_tendsto`,
  `ContinuousLinearMap.eventually_countP_roots_charpoly_mem_ball_of_tendsto`,
  `ContinuousLinearMap.exists_sum_circleCycle_isSpectralCycle`,
  `ContinuousLinearMap.exists_isSpectralCycle_of_subset_spectrum`.
* Rosenblum's theorem & real transfer: `ContinuousLinearMap.rieszProjection_spectrum_eq_one`,
  `ContinuousLinearMap.rieszProjection_eq_zero_of_windingNumber_eq_zero`,
  `ContinuousLinearMap.rosenblumInv`, `ContinuousLinearMap.rosenblumInv_def`,
  `ContinuousLinearMap.rosenblumInv_apply`, `ContinuousLinearMap.rosenblumInv_zero`,
  `ContinuousLinearMap.sylvester_comp_rosenblumInv`,
  `ContinuousLinearMap.rosenblumInv_comp_sylvester`,
  `ContinuousLinearMap.isUnit_sylvester_of_isSpectralCycle_disjoint`,
  `ContinuousLinearMap.isUnit_sylvester_of_disjoint_spectrum`,
  `ContinuousLinearMap.exists_pos_mul_norm_le_norm_sylvester_of_disjoint_spectrum`,
  `ContinuousLinearMap.sylvester_complexifyL2`,
  `ContinuousLinearMap.exists_pos_mul_norm_le_norm_sylvester_real_of_disjoint_spectrum`.
* Witnesses: `ContinuousLinearMap.isUnit_sylvester_diagTwoOp_witness`,
  `ContinuousLinearMap.tendsto_rieszProjection_and_roots_diagTwoOp_witness`,
  `ContinuousLinearMap.not_isUnit_sylvester_diagTwoOp_witness`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TauCeti.Contour
open scoped Interval Real

/-! ## Resolvent perturbation and Riesz projection norm continuity -/

namespace ContinuousLinearMap

section ResolventPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma norm_two_pi_I_inv : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

private def cycleLength (C : Cycle) : ℝ :=
  ∑ γ ∈ FreeAbelianGroup.support C,
    |(FreeAbelianGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖

private lemma cycleLength_nonneg (C : Cycle) : 0 ≤ cycleLength C :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)

private lemma isIn_resolventSet_of_isSpectralCycle {A : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : (A.toLinearMap.toPMap ⊤).IsSpectralCycle W C) : C.IsIn (resolventSet ℂ A) :=
  Cycle.isIn_iff.mpr fun z hz ↦
    (mem_resolventSet_toPMap_top_iff A z).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hz)

/-- **Second resolvent identity** for bounded operators: for `z` in the resolvent sets of both `A`
and `A₀`, `resolvent A z - resolvent A₀ z = resolvent A z * (A - A₀) * resolvent A₀ z`. -/
theorem resolvent_sub_resolvent_eq {A A₀ : E →L[ℂ] E} {z : ℂ}
    (hz : z ∈ resolventSet ℂ A) (hz₀ : z ∈ resolventSet ℂ A₀) :
    resolvent A z - resolvent A₀ z = resolvent A z * (A - A₀) * resolvent A₀ z := by
  have h1 : resolvent A z * (algebraMap ℂ (E →L[ℂ] E) z - A) = 1 := by
    rw [spectrum.resolvent_eq hz]; exact hz.val_inv_mul
  have h2 : (algebraMap ℂ (E →L[ℂ] E) z - A₀) * resolvent A₀ z = 1 := by
    rw [spectrum.resolvent_eq hz₀]; exact hz₀.mul_val_inv
  have hdiff : A - A₀ = (algebraMap ℂ (E →L[ℂ] E) z - A₀) - (algebraMap ℂ (E →L[ℂ] E) z - A) := by
    abel
  symm; rw [hdiff, mul_sub, sub_mul, mul_assoc (resolvent A z), h2, mul_one, h1, one_mul]

variable [CompleteSpace E]

private lemma continuousOn_resolvent_of_subset {A : E →L[ℂ] E} {S : Set ℂ}
    (hS : S ⊆ resolventSet ℂ A) : ContinuousOn (resolvent A) S :=
  ((A.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
    fun z hz ↦ (mem_resolventSet_toPMap_top_iff A z).mpr (hS hz)).congr
    fun _ hz ↦ (resolvent_toPMap_top A (hS hz)).symm

/-- **Small perturbation survival of resolvent points.** If `z ∈ resolventSet ℂ A₀` with
`‖resolvent A₀ z‖ ≤ M` and `‖A - A₀‖ * M < 1`, then `z ∈ resolventSet ℂ A`. -/
theorem mem_resolventSet_of_norm_sub_mul_lt {A A₀ : E →L[ℂ] E} {z : ℂ}
    (hz₀ : z ∈ resolventSet ℂ A₀) {M : ℝ} (hM : ‖resolvent A₀ z‖ ≤ M)
    (hsmall : ‖A - A₀‖ * M < 1) : z ∈ resolventSet ℂ A := by
  have hnorm : ‖(A - A₀) * resolvent A₀ z‖ < 1 :=
    (norm_mul_le _ _).trans_lt <| (mul_le_mul_of_nonneg_left hM (norm_nonneg _)).trans_lt hsmall
  have hinv : resolvent A₀ z * (algebraMap ℂ (E →L[ℂ] E) z - A₀) = 1 := by
    rw [spectrum.resolvent_eq hz₀]; exact hz₀.val_inv_mul
  have hfac : (1 - (A - A₀) * resolvent A₀ z) * (algebraMap ℂ (E →L[ℂ] E) z - A₀) =
      algebraMap ℂ (E →L[ℂ] E) z - A := by
    rw [sub_mul, one_mul, mul_assoc, hinv, mul_one]; abel
  change IsUnit (algebraMap ℂ (E →L[ℂ] E) z - A)
  rw [← hfac]; exact (isUnit_one_sub_of_norm_lt_one hnorm).mul hz₀

/-- **Quantitative resolvent norm bound under small perturbation:**
`‖resolvent A z‖ ≤ M / (1 - ‖A - A₀‖ * M)`. -/
theorem norm_resolvent_le_of_norm_sub_mul_lt {A A₀ : E →L[ℂ] E} {z : ℂ}
    (hz₀ : z ∈ resolventSet ℂ A₀) {M : ℝ} (hM : ‖resolvent A₀ z‖ ≤ M)
    (hsmall : ‖A - A₀‖ * M < 1) : ‖resolvent A z‖ ≤ M / (1 - ‖A - A₀‖ * M) := by
  have hz := mem_resolventSet_of_norm_sub_mul_lt hz₀ hM hsmall
  have hsplit : resolvent A z = resolvent A₀ z + resolvent A z * (A - A₀) * resolvent A₀ z := by
    rw [← resolvent_sub_resolvent_eq hz hz₀]; abel
  have h1 : ‖resolvent A z‖ ≤ M + ‖resolvent A z‖ * (‖A - A₀‖ * M) := by
    calc ‖resolvent A z‖
        = ‖resolvent A₀ z + resolvent A z * (A - A₀) * resolvent A₀ z‖ := congrArg norm hsplit
      _ ≤ ‖resolvent A₀ z‖ + ‖resolvent A z * (A - A₀) * resolvent A₀ z‖ := norm_add_le _ _
      _ ≤ M + ‖resolvent A z‖ * ‖A - A₀‖ * ‖resolvent A₀ z‖ := by
          gcongr
          exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ M + ‖resolvent A z‖ * (‖A - A₀‖ * M) := by rw [mul_assoc]; gcongr
  rw [le_div_iff₀ (sub_pos.mpr hsmall)]; nlinarith

/-- **Quantitative resolvent difference bound under small perturbation:**
`‖resolvent A z - resolvent A₀ z‖ ≤ M ^ 2 * ‖A - A₀‖ / (1 - ‖A - A₀‖ * M)`. -/
theorem norm_resolvent_sub_resolvent_le_of_norm_sub_mul_lt {A A₀ : E →L[ℂ] E} {z : ℂ}
    (hz₀ : z ∈ resolventSet ℂ A₀) {M : ℝ} (hM : ‖resolvent A₀ z‖ ≤ M)
    (hsmall : ‖A - A₀‖ * M < 1) :
    ‖resolvent A z - resolvent A₀ z‖ ≤ M ^ 2 * ‖A - A₀‖ / (1 - ‖A - A₀‖ * M) := by
  have hz := mem_resolventSet_of_norm_sub_mul_lt hz₀ hM hsmall
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hR := norm_resolvent_le_of_norm_sub_mul_lt hz₀ hM hsmall
  rw [resolvent_sub_resolvent_eq hz hz₀]
  calc ‖resolvent A z * (A - A₀) * resolvent A₀ z‖
      ≤ ‖resolvent A z‖ * ‖A - A₀‖ * ‖resolvent A₀ z‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (M / (1 - ‖A - A₀‖ * M)) * ‖A - A₀‖ * M := by gcongr
    _ = M ^ 2 * ‖A - A₀‖ / (1 - ‖A - A₀‖ * M) := by ring

private lemma exists_pos_norm_resolvent_le_on_compact {A₀ : E →L[ℂ] E} {K : Set ℂ}
    (hK : IsCompact K) (hKR : K ⊆ resolventSet ℂ A₀) :
    ∃ M > 0, ∀ z ∈ K, ‖resolvent A₀ z‖ ≤ M := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuousOn_resolvent_of_subset hKR)
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
    fun z hz ↦ (hC z hz).trans (le_max_left C 1)⟩

/-- **Uniform resolvent set stability on compact sets.** If `A k → A₀` in operator norm and
`K ⊆ resolventSet ℂ A₀` is compact, then eventually `K ⊆ resolventSet ℂ (A k)`. -/
theorem eventually_subset_resolventSet_of_tendsto {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E} {K : Set ℂ}
    (hA : Tendsto A l (𝓝 A₀)) (hK : IsCompact K) (hKR : K ⊆ resolventSet ℂ A₀) :
    ∀ᶠ k in l, K ⊆ resolventSet ℂ (A k) := by
  obtain ⟨M, hMpos, hM⟩ := exists_pos_norm_resolvent_le_on_compact hK hKR
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hA).eventually
    (Iio_mem_nhds (inv_pos.mpr hMpos))] with k hk z hz
  exact mem_resolventSet_of_norm_sub_mul_lt (hKR hz) (hM z hz) <|
    (mul_lt_mul_of_pos_right hk hMpos).trans_eq (inv_mul_cancel₀ hMpos.ne')

/-- **Uniform resolvent norm convergence on compact sets.** If `A k → A₀` in operator norm and
`K ⊆ resolventSet ℂ A₀` is compact, then `resolvent (A k) z → resolvent A₀ z` uniformly on `K`. -/
theorem eventually_norm_resolvent_sub_lt_of_tendsto {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E} {K : Set ℂ}
    (hA : Tendsto A l (𝓝 A₀)) (hK : IsCompact K) (hKR : K ⊆ resolventSet ℂ A₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ z ∈ K, ‖resolvent (A k) z - resolvent A₀ z‖ < ε := by
  obtain ⟨M, hMpos, hM⟩ := exists_pos_norm_resolvent_le_on_compact hK hKR
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hA).eventually
    (Iio_mem_nhds (lt_min (by positivity : (0 : ℝ) < (2 * M)⁻¹)
      (by positivity : (0 : ℝ) < ε / (2 * M ^ 2))))] with k hk z hz
  have hk1 : ‖A k - A₀‖ < (2 * M)⁻¹ := hk.trans_le (min_le_left _ _)
  have hk2 : ‖A k - A₀‖ < ε / (2 * M ^ 2) := hk.trans_le (min_le_right _ _)
  have hmul : ‖A k - A₀‖ * M < 1 / 2 :=
    (mul_lt_mul_of_pos_right hk1 hMpos).trans_eq (by field_simp [hMpos.ne'])
  have hden : (1 : ℝ) / 2 < 1 - ‖A k - A₀‖ * M := by linarith
  calc ‖resolvent (A k) z - resolvent A₀ z‖
      ≤ M ^ 2 * ‖A k - A₀‖ / (1 - ‖A k - A₀‖ * M) :=
        norm_resolvent_sub_resolvent_le_of_norm_sub_mul_lt (hKR hz) (hM z hz)
          (hmul.trans (by norm_num))
    _ ≤ M ^ 2 * ‖A k - A₀‖ / (1 / 2) := by gcongr
    _ = 2 * M ^ 2 * ‖A k - A₀‖ := by ring
    _ < 2 * M ^ 2 * (ε / (2 * M ^ 2)) := by gcongr
    _ = ε := by field_simp [hMpos.ne']

/-- **Persistence of spectral cycles under norm convergence.** If `A k → A₀` in operator norm and
`C` is a spectral cycle for `A₀` isolating `W`, then eventually `C` is a spectral cycle for `A k`
isolating `spectrum ℂ (A k) ∩ {z | z ∉ trace C ∧ windingNumber z C = 1}`. -/
theorem eventually_isSpectralCycle_of_tendsto {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hA : Tendsto A l (𝓝 A₀)) (hC : (A₀.toLinearMap.toPMap ⊤).IsSpectralCycle W C) :
    ∀ᶠ k in l,
      ((A k).toLinearMap.toPMap ⊤).IsSpectralCycle
        (spectrum ℂ (A k) ∩ {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1}) C := by
  let U : ℂ → Set ℂ := fun n ↦
    Subtype.val '' {z : {z : ℂ // z ∉ Cycle.trace C} | Cycle.windingNumber z C = n}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦
    (Cycle.isCompact_trace C).isClosed.isOpen_compl.isOpenMap_subtype_val _
      ((Cycle.isLocallyConstant_windingNumber C).isOpen_fiber n)
  have hU_mem : ∀ n z, z ∈ U n ↔ z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = n := fun n z ↦ by
    simp [U, and_comm]
  have hspec₀_sub : spectrum ℂ A₀ ⊆ U 1 ∪ U 0 := fun s hs ↦ by
    have htr : s ∉ Cycle.trace C := fun h ↦
      hs (Cycle.isIn_iff.mp (isIn_resolventSet_of_isSpectralCycle hC) h)
    by_cases hsW : s ∈ W
    · exact Or.inl ((hU_mem 1 s).mpr ⟨htr, hC.windingNumber_eq_one s hsW⟩)
    · exact Or.inr ((hU_mem 0 s).mpr ⟨htr,
        hC.windingNumber_eq_zero s (by rw [spectrum_toPMap_top]; exact ⟨hs, hsW⟩)⟩)
  filter_upwards [hA.eventually <| upperHemicontinuous_spectrum ℂ (E →L[ℂ] E) A₀ (U 1 ∪ U 0)
    (((hU_open 1).union (hU_open 0)).mem_nhdsSet.mpr hspec₀_sub)] with k hk_mem
  have hk : spectrum ℂ (A k) ⊆ U 1 ∪ U 0 := subset_of_mem_nhdsSet hk_mem
  refine
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
        (mem_resolventSet_toPMap_top_iff _ _).mpr <| by_contra fun hnot ↦ (hk hnot).elim
          (fun h1 ↦ ((hU_mem 1 z).mp h1).1 hz) (fun h0 ↦ ((hU_mem 0 z).mp h0).1 hz)
      subset_spectrum := by rw [spectrum_toPMap_top]; exact inter_subset_left
      isCompact := ?_
      isClosed_sdiff := ?_
      windingNumber_eq_one := fun _ hs ↦ hs.2.2
      windingNumber_eq_zero := fun s hs ↦ by
        rw [spectrum_toPMap_top] at hs
        rcases hk hs.1 with h1 | h0
        · exact (hs.2 ⟨hs.1, (hU_mem 1 s).mp h1⟩).elim
        · exact ((hU_mem 0 s).mp h0).2 }
  · have heq : spectrum ℂ (A k) ∩ {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1} =
        spectrum ℂ (A k) ∩ (U 0)ᶜ := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, hU_mem, mem_ofPred_eq]
      exact ⟨fun ⟨hz, _, h1⟩ ↦ ⟨hz, fun ⟨_, h0⟩ ↦ one_ne_zero (h1.symm.trans h0)⟩,
        fun ⟨hz, hnot0⟩ ↦ (hk hz).elim (fun h1 ↦ ⟨hz, (hU_mem 1 z).mp h1⟩)
          (fun h0 ↦ (hnot0 ((hU_mem 0 z).mp h0)).elim)⟩
    rw [heq]; exact (spectrum.isCompact (A k)).inter_right (hU_open 0).isClosed_compl
  · rw [spectrum_toPMap_top]
    have heq : spectrum ℂ (A k) \
        (spectrum ℂ (A k) ∩ {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1}) =
        spectrum ℂ (A k) ∩ (U 1)ᶜ := by
      ext z; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff, hU_mem, mem_ofPred_eq]; tauto
    rw [heq]; exact (spectrum.isClosed (A k)).inter (hU_open 1).isClosed_compl

/-- **Operator-norm continuity of Dunford–Riesz contour integrals.** If `A k → A₀` in operator
norm, `C` lies in `resolventSet ℂ A₀`, and `φ` is continuous on `C.trace`, then
`(A k).rieszIntegral φ C → A₀.rieszIntegral φ C` in operator norm. -/
theorem tendsto_rieszIntegral_of_tendsto {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E} {φ : ℂ → ℂ} {C : Cycle}
    (hA : Tendsto A l (𝓝 A₀)) (hC : C.IsIn (resolventSet ℂ A₀))
    (hφ : ContinuousOn φ (Cycle.trace C)) :
    Tendsto (fun k ↦ ((A k).toLinearMap.toPMap ⊤).rieszIntegral φ C) l
      (𝓝 ((A₀.toLinearMap.toPMap ⊤).rieszIntegral φ C)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨Mφ, hMφ⟩ := (Cycle.isCompact_trace C).exists_bound_of_continuousOn hφ
  have hL0 : 0 ≤ cycleLength C := cycleLength_nonneg C
  set B : ℝ := max (2 * Real.pi)⁻¹ 1 * (cycleLength C + 1) * (max Mφ 0 + 1)
  have hBpos : 0 < B := by positivity
  filter_upwards [eventually_subset_resolventSet_of_tendsto hA (Cycle.isCompact_trace C)
      (Cycle.isIn_iff.mp hC),
    eventually_norm_resolvent_sub_lt_of_tendsto hA (Cycle.isCompact_trace C)
      (Cycle.isIn_iff.mp hC) (div_pos hε hBpos)] with k hk_res hk_diff
  rw [dist_eq_norm, LinearPMap.rieszIntegral_def, LinearPMap.rieszIntegral_def, ← smul_sub]
  have hcont : ∀ (T : E →L[ℂ] E), Cycle.trace C ⊆ resolventSet ℂ T →
      ContinuousOn (fun s ↦ φ s • (T.toLinearMap.toPMap ⊤).resolvent s) (Cycle.trace C) :=
    fun T hT ↦ hφ.smul ((T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
      fun z hz ↦ (mem_resolventSet_toPMap_top_iff T z).mpr (hT hz))
  rw [← Cycle.integral_sub (hcont (A k) hk_res) (hcont A₀ (Cycle.isIn_iff.mp hC)),
    norm_smul, norm_two_pi_I_inv]
  have hint :
      ‖Cycle.integral (fun s ↦ φ s • ((A k).toLinearMap.toPMap ⊤).resolvent s -
        φ s • (A₀.toLinearMap.toPMap ⊤).resolvent s) C‖ ≤
      cycleLength C * ((max Mφ 0 + 1) * (ε / B)) :=
    Cycle.norm_integral_le_of_norm_le_const fun z hz ↦ by
      rw [← smul_sub, norm_smul, resolvent_toPMap_top (A k) (hk_res hz),
        resolvent_toPMap_top A₀ (Cycle.isIn_iff.mp hC hz)]
      exact mul_le_mul ((hMφ z hz).trans (by linarith [le_max_left Mφ 0]))
        (hk_diff z hz).le (norm_nonneg _) (by positivity)
  have hpos : 0 < (max Mφ 0 + 1) * (ε / B) := by positivity
  calc (2 * Real.pi)⁻¹ *
        ‖Cycle.integral (fun s ↦ φ s • ((A k).toLinearMap.toPMap ⊤).resolvent s -
          φ s • (A₀.toLinearMap.toPMap ⊤).resolvent s) C‖
      ≤ (2 * Real.pi)⁻¹ * (cycleLength C * ((max Mφ 0 + 1) * (ε / B))) := by gcongr
    _ < max (2 * Real.pi)⁻¹ 1 * ((cycleLength C + 1) * ((max Mφ 0 + 1) * (ε / B))) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_lt
          (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (lt_add_one _) hpos)
            (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
    _ = ε := by dsimp only [B]; field_simp [hBpos.ne']

/-- **Operator-norm continuity of Riesz projections.** If `A k → A₀` in operator norm and
`C` lies in `resolventSet ℂ A₀` (in particular, if `C` is a spectral cycle for `A₀`), then
`(A k).rieszProjection C → A₀.rieszProjection C` in operator norm. -/
theorem tendsto_rieszProjection_of_tendsto {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E} {C : Cycle}
    (hA : Tendsto A l (𝓝 A₀)) (hC : C.IsIn (resolventSet ℂ A₀)) :
    Tendsto (fun k ↦ ((A k).toLinearMap.toPMap ⊤).rieszProjection C) l
      (𝓝 ((A₀.toLinearMap.toPMap ⊤).rieszProjection C)) := by
  simpa only [LinearPMap.rieszProjection_def] using
    tendsto_rieszIntegral_of_tendsto hA hC continuousOn_const

end ResolventPerturbation

end ContinuousLinearMap

/-! ## Spectral-subspace convergence in projection gap -/

section ProjectionGap

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Spectral-subspace convergence in projection gap (topological closure form).** On any complete
complex Hilbert space `H`, if `A k → A₀` in operator norm and `C` is a spectral cycle for `A₀`,
then the projection gap between the closures of the Riesz projection ranges tends to `0`. -/
theorem tendsto_projectionGap_topologicalClosure_range_rieszProjection_of_tendsto
    {ι : Type*} {l : Filter ι} {A : ι → H →L[ℂ] H} {A₀ : H →L[ℂ] H}
    {W : Set ℂ} {C : Cycle} (hA : Tendsto A l (𝓝 A₀))
    (hC : (A₀.toLinearMap.toPMap ⊤).IsSpectralCycle W C) :
    let P : ι → H →L[ℂ] H := fun k ↦ ((A k).toLinearMap.toPMap ⊤).rieszProjection C
    let P₀ : H →L[ℂ] H := (A₀.toLinearMap.toPMap ⊤).rieszProjection C
    Tendsto (fun k ↦
      (LinearMap.range (P k).toLinearMap).topologicalClosure.projectionGap
        (LinearMap.range P₀.toLinearMap).topologicalClosure) l (𝓝 0) := by
  intro P P₀
  have hP₀_cl : (LinearMap.range P₀.toLinearMap).topologicalClosure =
      LinearMap.range P₀.toLinearMap :=
    (LinearPMap.isClosed_range_rieszProjection hC).submodule_topologicalClosure_eq
  refine squeeze_zero' (.of_forall fun _ ↦ Submodule.projectionGap_nonneg _ _) ?_
    (tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_rieszProjection_of_tendsto hA (isIn_resolventSet_of_isSpectralCycle hC)))
  filter_upwards [eventually_isSpectralCycle_of_tendsto hA hC] with k hk
  have hPk_cl : (LinearMap.range (P k).toLinearMap).topologicalClosure =
      LinearMap.range (P k).toLinearMap :=
    (LinearPMap.isClosed_range_rieszProjection hk).submodule_topologicalClosure_eq
  have : (LinearMap.range (P k).toLinearMap).HasOrthogonalProjection := by
    rw [← hPk_cl]; infer_instance
  have : (LinearMap.range P₀.toLinearMap).HasOrthogonalProjection := by
    rw [← hP₀_cl]; infer_instance
  have hgap : (LinearMap.range (P k).toLinearMap).topologicalClosure.projectionGap
        (LinearMap.range P₀.toLinearMap).topologicalClosure =
      (LinearMap.range (P k).toLinearMap).projectionGap (LinearMap.range P₀.toLinearMap) := by
    congr 1
  rw [hgap]
  exact Submodule.projectionGap_range_le_norm_sub_of_isIdempotentElem
    (LinearPMap.rieszProjection_mul_self hk) (LinearPMap.rieszProjection_mul_self hC)

/-- **Spectral-subspace convergence in projection gap.** On a complete complex Hilbert space `H`,
if `A k → A₀` in operator norm and `C` is a spectral cycle for `A₀`, then the projection gap
between `range (A k).rieszProjection C` and `range A₀.rieszProjection C` tends to `0`. -/
theorem tendsto_projectionGap_range_rieszProjection_of_tendsto
    {ι : Type*} {l : Filter ι} {A : ι → H →L[ℂ] H} {A₀ : H →L[ℂ] H}
    {W : Set ℂ} {C : Cycle} (hA : Tendsto A l (𝓝 A₀))
    (hC : (A₀.toLinearMap.toPMap ⊤).IsSpectralCycle W C)
    [∀ k, (LinearMap.range (((A k).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
      |>.HasOrthogonalProjection]
    [(LinearMap.range ((A₀.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
      |>.HasOrthogonalProjection] :
    Tendsto (fun k ↦
      (LinearMap.range (((A k).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).projectionGap
        (LinearMap.range ((A₀.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap))
      l (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ ↦ Submodule.projectionGap_nonneg _ _) ?_
    (tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_rieszProjection_of_tendsto hA (isIn_resolventSet_of_isSpectralCycle hC)))
  filter_upwards [eventually_isSpectralCycle_of_tendsto hA hC] with k hk
  exact Submodule.projectionGap_range_le_norm_sub_of_isIdempotentElem
    (LinearPMap.rieszProjection_mul_self hk) (LinearPMap.rieszProjection_mul_self hC)

end ContinuousLinearMap

end ProjectionGap

/-! ## Finite-dimensional eigenvalue convergence and spectral cycle existence -/

namespace ContinuousLinearMap

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private def toEndAlgEquiv : (E →L[ℂ] E) ≃ₐ[ℂ] Module.End ℂ E where
  toFun A := A.toLinearMap
  invFun f := LinearMap.toContinuousLinearMap f
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := by ext; rfl

/-- On a finite-dimensional complex normed space, the operator spectrum agrees with the algebraic
endomorphism spectrum. -/
theorem spectrum_eq_spectrum_toLinearMap (A : E →L[ℂ] E) :
    spectrum ℂ A = spectrum ℂ A.toLinearMap :=
  (AlgEquiv.spectrum_eq (toEndAlgEquiv (E := E)) A).symm

/-- On a finite-dimensional complex normed space, `z ∈ spectrum ℂ A` if and only if `z` is a root
of `A.toLinearMap.charpoly`. -/
theorem mem_spectrum_iff_mem_roots_charpoly (A : E →L[ℂ] E) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ z ∈ A.toLinearMap.charpoly.roots := by
  rw [spectrum_eq_spectrum_toLinearMap, Module.End.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.mem_roots A.toLinearMap.charpoly_monic.ne_zero]

/-- On a finite-dimensional complex normed space, the spectrum of every bounded operator is
finite. -/
private theorem finite_spectrum (A : E →L[ℂ] E) : (spectrum ℂ A).Finite := by
  have heq : spectrum ℂ A = (A.toLinearMap.charpoly.roots.toFinset : Set ℂ) := by
    ext z; simp [mem_spectrum_iff_mem_roots_charpoly]
  rw [heq]; exact Finset.finite_toSet _

private lemma continuous_finset_sum_complex {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_coeff_finset_prod {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → Polynomial ℂ)
    (hf : ∀ i ∈ s, ∀ k : ℕ, Continuous fun x ↦ (f i x).coeff k) :
    ∀ k : ℕ, Continuous fun x ↦ (∏ i ∈ s, f i x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; simpa only [Finset.prod_empty] using continuous_const
  | @insert a s ha ih =>
    intro k
    have hprod : (fun x ↦ (∏ i ∈ insert a s, f i x).coeff k) =
        fun x ↦ ∑ p ∈ Finset.antidiagonal k, (f a x).coeff p.1 * (∏ i ∈ s, f i x).coeff p.2 :=
      funext fun x ↦ by rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [hprod]
    exact continuous_finset_sum_complex _ _ fun p _ ↦
      (hf a (Finset.mem_insert_self a s) p.1).mul
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) p.2)

private lemma continuous_matrix_charpoly_coeff {n : Type*} [Fintype n] [DecidableEq n] (j : ℕ) :
    Continuous (fun M : Matrix n n ℂ ↦ M.charpoly.coeff j) := by
  have hsum : (fun M : Matrix n n ℂ ↦ M.charpoly.coeff j) =
      fun M : Matrix n n ℂ ↦ ∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, Matrix.charmatrix M (σ i) i).coeff j := by
    funext M; rw [Matrix.charpoly, Matrix.det_apply]
    change Polynomial.lcoeff ℂ j _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change Polynomial.lcoeff ℂ j (Equiv.Perm.sign σ • ∏ i, Matrix.charmatrix M (σ i) i) = _
    rw [Units.smul_def, map_zsmul, zsmul_eq_mul]; rfl
  rw [hsum]
  refine continuous_finset_sum_complex _ _ fun σ _ ↦ continuous_const.mul ?_
  refine continuous_coeff_finset_prod Finset.univ
    (fun i (M : Matrix n n ℂ) ↦ Matrix.charmatrix M (σ i) i) (fun i _ k ↦ ?_) j
  have hentry : Continuous (fun M : Matrix n n ℂ ↦ M (σ i) i) :=
    (continuous_apply i).comp (continuous_apply (σ i))
  by_cases hdiag : σ i = i <;> cases k with
  | zero =>
    have heq : (fun M : Matrix n n ℂ ↦ (Matrix.charmatrix M (σ i) i).coeff 0) =
        fun M ↦ -M (σ i) i := funext fun M ↦ by simp [Matrix.charmatrix, hdiag]
    rw [heq]; exact hentry.neg
  | succ m =>
    have heq : (fun M : Matrix n n ℂ ↦ (Matrix.charmatrix M (σ i) i).coeff (m + 1)) =
        fun _ ↦ if σ i = i then (Polynomial.X : Polynomial ℂ).coeff (m + 1) else 0 :=
      funext fun M ↦ by simp [Matrix.charmatrix, hdiag]
    rw [heq]; exact continuous_const

/-- **Continuity of characteristic polynomial coefficients.** On a finite-dimensional complex normed
space `E`, each coefficient `A ↦ (A.toLinearMap.charpoly).coeff j` is continuous on `E →L[ℂ] E`. -/
theorem continuous_charpoly_coeff (j : ℕ) :
    Continuous (fun A : E →L[ℂ] E ↦ (A.toLinearMap.charpoly).coeff j) := by
  let b := Module.finBasis ℂ E
  have hmat : Continuous (fun A : E →L[ℂ] E ↦ LinearMap.toMatrix b b A.toLinearMap) :=
    continuous_pi fun r ↦ continuous_pi fun c ↦ by
      have hrc : (fun A : E →L[ℂ] E ↦ LinearMap.toMatrix b b A.toLinearMap r c) =
          fun A ↦ b.repr (A (b c)) r :=
        funext fun A ↦ LinearMap.toMatrix_apply b b A.toLinearMap r c
      rw [hrc]
      exact (LinearMap.continuous_of_finiteDimensional
        ((Finsupp.lapply r).comp b.repr.toLinearMap)).comp
        (ContinuousLinearMap.apply ℂ E (b c)).continuous
  have heq : (fun A : E →L[ℂ] E ↦ (A.toLinearMap.charpoly).coeff j) =
      (fun M : Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ ↦
        M.charpoly.coeff j) ∘ (fun A : E →L[ℂ] E ↦ LinearMap.toMatrix b b A.toLinearMap) :=
    funext fun A ↦
      congrArg (fun p ↦ p.coeff j) (LinearMap.charpoly_toMatrix (f := A.toLinearMap) b).symm
  rw [heq]; exact (continuous_matrix_charpoly_coeff j).comp hmat

/-- **Eigenvalue convergence with algebraic multiplicity (multiset matching form).** If `A k → A₀`
in operator norm on a finite-dimensional complex normed space, then for every `ε > 0`, eventually
the roots of `(A k).toLinearMap.charpoly` match those of `A₀.toLinearMap.charpoly` bijectively
with multiplicity within distance `ε`. -/
theorem eventually_rel_roots_charpoly_of_tendsto {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E} (hA : Tendsto A l (𝓝 A₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l,
      A₀.toLinearMap.charpoly.roots.Rel (fun z w ↦ ‖z - w‖ < ε)
        ((A k).toLinearMap.charpoly).roots :=
  hA.eventually <| Polynomial.eventually_rel_roots_norm_sub_lt
    (F := fun B : E →L[ℂ] E ↦ B.toLinearMap.charpoly) (x₀ := A₀) (d := Module.finrank ℂ E)
    (fun i _ ↦ (continuous_charpoly_coeff (E := E) i).continuousAt)
    (.of_forall fun B ↦ by
      rw [Polynomial.degree_eq_natDegree B.toLinearMap.charpoly_monic.ne_zero,
        LinearMap.charpoly_natDegree]) hε

/-- **Eigenvalue convergence with algebraic multiplicity (separated-disc form).** If `A k → A₀`
in operator norm and the distinct roots of `A₀.toLinearMap.charpoly` are pairwise separated by at
least `2 * ε` (`ε > 0`), then eventually each ball `Metric.ball z ε` contains exactly
`rootMultiplicity z` roots of `(A k).toLinearMap.charpoly` counted with multiplicity, and every
root of `(A k).toLinearMap.charpoly` lies within `ε` of some root of `A₀.toLinearMap.charpoly`. -/
theorem eventually_countP_roots_charpoly_mem_ball_of_tendsto {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E} (hA : Tendsto A l (𝓝 A₀))
    {ε : ℝ} (hε : 0 < ε)
    [∀ z : ℂ, DecidablePred (· ∈ Metric.ball z ε)]
    (hsep : ∀ z ∈ A₀.toLinearMap.charpoly.roots, ∀ w ∈ A₀.toLinearMap.charpoly.roots,
      z ≠ w → 2 * ε ≤ ‖z - w‖) :
    ∀ᶠ k in l,
      (∀ z ∈ A₀.toLinearMap.charpoly.roots,
        ((A k).toLinearMap.charpoly).roots.countP (· ∈ Metric.ball z ε) =
          A₀.toLinearMap.charpoly.rootMultiplicity z) ∧
      ∀ w ∈ ((A k).toLinearMap.charpoly).roots,
        ∃ z ∈ A₀.toLinearMap.charpoly.roots, ‖w - z‖ < ε := by
  filter_upwards [eventually_rel_roots_charpoly_of_tendsto hA hε] with k hk
  have hiff := (Polynomial.rel_roots_iff_countP_roots_mem_ball hsep).mp hk
  exact ⟨fun z hz ↦ by convert hiff.1 z hz, hiff.2⟩

/-- **Circle-sum spectral cycle constructor in finite dimension.** For any finite subset `Λ` of
`spectrum ℂ A`, there exists `ρ > 0` such that the closed discs `closedBall μ ρ` (`μ ∈ Λ`) are
pairwise disjoint and `∑ μ ∈ Λ, circleCycle μ ρ` is a spectral cycle for `Λ`. -/
theorem exists_sum_circleCycle_isSpectralCycle (A : E →L[ℂ] E) (Λ : Finset ℂ)
    (hΛ : (Λ : Set ℂ) ⊆ spectrum ℂ A) :
    ∃ ρ > 0,
      (A.toLinearMap.toPMap ⊤).IsSpectralCycle (Λ : Set ℂ) (∑ μ ∈ Λ, circleCycle μ ρ) ∧
      ∀ μ ∈ Λ, ∀ ν ∈ Λ, μ ≠ ν → Disjoint (Metric.closedBall μ ρ) (Metric.closedBall ν ρ) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hfin := finite_spectrum A
  obtain ⟨r, hr, -, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := hfin.toFinset) (U := fun _ ↦ Set.univ) fun _ _ ↦ univ_mem
  refine ⟨r / 2, half_pos hr, ?_, fun μ hμ ν hν hne ↦ Set.disjoint_left.mpr fun z hzμ hzν ↦ ?_⟩
  · have hsingle : ∀ μ ∈ Λ,
        (A.toLinearMap.toPMap ⊤).IsSpectralCycle {μ} (circleCycle μ (r / 2)) := fun μ hμ ↦
      LinearPMap.isSpectralCycle_circleCycle (by
        rw [spectrum_toPMap_top]; ext z
        simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
        exact ⟨fun ⟨hzb, hzs⟩ ↦ by_contra fun hne ↦ by
            have := hsep z (hfin.mem_toFinset.mpr hzs) μ (hfin.mem_toFinset.mpr (hΛ hμ)) hne
            linarith,
          fun h ↦ by subst h; exact ⟨by simpa using hr, hΛ hμ⟩⟩) (half_pos hr) (half_lt_self hr)
    suffices ∀ T : Finset ℂ, T ⊆ Λ →
        (A.toLinearMap.toPMap ⊤).IsSpectralCycle (T : Set ℂ) (∑ μ ∈ T, circleCycle μ (r / 2)) from
      this Λ Finset.Subset.rfl
    intro T hT
    induction T using Finset.induction_on with
    | empty => simpa using LinearPMap.isSpectralCycle_empty_zero (A.toLinearMap.toPMap ⊤)
    | @insert μ T hμT ih =>
      rw [Finset.coe_insert, Finset.sum_insert hμT, Set.insert_eq]
      exact (hsingle μ (hT (Finset.mem_insert_self μ T))).add
        (ih (Finset.Subset.trans (Finset.subset_insert μ T) hT))
        (Set.disjoint_singleton_left.mpr hμT)
  · have h1 : dist z μ ≤ r / 2 := Metric.mem_closedBall.mp hzμ
    have h2 : dist z ν ≤ r / 2 := Metric.mem_closedBall.mp hzν
    have htri := dist_triangle μ z ν
    have hlt := hsep μ (hfin.mem_toFinset.mpr (hΛ hμ)) ν (hfin.mem_toFinset.mpr (hΛ hν)) hne
    rw [dist_comm μ z] at htri; linarith

/-- **Existence of a spectral cycle isolating any spectral subset in finite dimension.** -/
theorem exists_isSpectralCycle_of_subset_spectrum (A : E →L[ℂ] E) {Λ : Set ℂ}
    (hΛ : Λ ⊆ spectrum ℂ A) :
    ∃ C : Cycle, (A.toLinearMap.toPMap ⊤).IsSpectralCycle Λ C := by
  have hfin : Λ.Finite := (finite_spectrum A).subset hΛ
  obtain ⟨ρ, -, hC, -⟩ := exists_sum_circleCycle_isSpectralCycle A hfin.toFinset (by simpa using hΛ)
  exact ⟨∑ μ ∈ hfin.toFinset, circleCycle μ ρ, by simpa using hC⟩

end FiniteDimensional

end ContinuousLinearMap

/-! ## Rosenblum's theorem on the Sylvester operator and real Hilbert-space transfer -/

namespace ContinuousLinearMap

section Rosenblum

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private lemma integral_comp_comm_of_continuousOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {f : ℂ → X} {C : Cycle} (hf : ContinuousOn f (Cycle.trace C)) (L : X →L[ℂ] Y) :
    Cycle.integral (fun z ↦ L (f z)) C = L (Cycle.integral f C) :=
  Cycle.integral_comp_comm (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hf hγ) L

/-- **Full-spectrum Riesz projection equals the identity.** If `C` is a spectral cycle for the
entire spectrum `spectrum ℂ A` of a bounded operator `A` on a complex Banach space, then
`(A.toLinearMap.toPMap ⊤).rieszProjection C = 1`. -/
theorem rieszProjection_spectrum_eq_one {A : E →L[ℂ] E} {C : Cycle}
    (hC : (A.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ A) C) :
    (A.toLinearMap.toPMap ⊤).rieszProjection C = 1 := by
  set P := (A.toLinearMap.toPMap ⊤).rieszProjection C
  set N := LinearMap.ker P.toLinearMap
  have : CompleteSpace N := (LinearPMap.isClosed_ker_rieszProjection _ C).completeSpace_coe
  have hinv := LinearPMap.isInvariant_ker_rieszProjection hC.isIn_resolventSet
  let A_N : N →L[ℂ] N := (A.comp N.subtypeL).codRestrict N fun x ↦
    hinv.apply_mem ⟨(x : E), Submodule.mem_top⟩ x.2
  have hAN_eq : A_N.toLinearMap.toPMap ⊤ = LinearPMap.spectralPartOnKer hC.isIn_resolventSet := by
    refine LinearPMap.ext ?_ fun x _ hy ↦ Subtype.ext ?_
    · ext u
      change u ∈ (⊤ : Submodule ℂ N) ↔
        u ∈ (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).domain
      rw [LinearPMap.mem_spectralPartOnKer_domain]; exact ⟨fun _ ↦ ⟨⟩, fun _ ↦ ⟨⟩⟩
    · change (A_N x : E) = ((LinearPMap.spectralPartOnKer hC.isIn_resolventSet ⟨x, hy⟩ : N) : E)
      rw [LinearPMap.coe_spectralPartOnKer_apply]; rfl
  have hspec_empty : spectrum ℂ A_N = ∅ := by
    rw [← spectrum_toPMap_top, hAN_eq, LinearPMap.spectrum_spectralPartOnKer hC,
      spectrum_toPMap_top, Set.sdiff_self]
  have hsub : Subsingleton N := by
    by_contra hnot
    rw [not_subsingleton_iff_nontrivial] at hnot
    obtain ⟨x, y, hxy⟩ := exists_pair_ne N
    have : Nontrivial (N →L[ℂ] N) :=
      ⟨⟨1, 0, fun h ↦ hxy <| sub_eq_zero.mp <| by simpa using DFunLike.congr_fun h (x - y)⟩⟩
    obtain ⟨s₀, hs₀⟩ := spectrum.nonempty A_N
    rw [hspec_empty] at hs₀; exact hs₀
  ext x
  have hmem : x - P x ∈ N := by
    change P (x - P x) = 0; rw [P.map_sub, LinearPMap.rieszProjection_apply_idem hC, sub_self]
  have h0 : x - P x = 0 := congrArg Subtype.val (Subsingleton.elim (⟨x - P x, hmem⟩ : N) 0)
  simpa using (sub_eq_zero.mp h0).symm

/-- **Vanishing of the Riesz projection for a cycle avoiding the spectrum with zero winding.** -/
theorem rieszProjection_eq_zero_of_windingNumber_eq_zero {D : F →L[ℂ] F} {C : Cycle}
    (hCD : C.IsIn (resolventSet ℂ D))
    (hwind : ∀ z ∈ spectrum ℂ D, Cycle.windingNumber z C = 0) :
    (D.toLinearMap.toPMap ⊤).rieszProjection C = 0 := by
  have hsc : (D.toLinearMap.toPMap ⊤).IsSpectralCycle ∅ C :=
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
        (mem_resolventSet_toPMap_top_iff D z).mpr (Cycle.isIn_iff.mp hCD hz)
      subset_spectrum := empty_subset _
      isCompact := isCompact_empty
      isClosed_sdiff := by rw [sdiff_empty, spectrum_toPMap_top]; exact spectrum.isClosed D
      windingNumber_eq_one := fun _ h ↦ h.elim
      windingNumber_eq_zero := fun z hz ↦ by
        rw [sdiff_empty, spectrum_toPMap_top] at hz; exact hwind z hz }
  rw [LinearPMap.rieszProjection_eq_of_isSpectralCycle hsc
    (LinearPMap.isSpectralCycle_empty_zero (D.toLinearMap.toPMap ⊤)),
    LinearPMap.rieszProjection_zero]

private lemma continuousOn_resolvent_comp_comp_resolvent {D : F →L[ℂ] F} {A : E →L[ℂ] E}
    {C : Cycle} (hCD : C.IsIn (resolventSet ℂ D)) (hCA : C.IsIn (resolventSet ℂ A))
    (Y : E →L[ℂ] F) :
    ContinuousOn (fun z ↦ resolvent D z ∘L Y ∘L resolvent A z) (Cycle.trace C) := by
  have h1 : ContinuousOn (fun z ↦ Y ∘L resolvent A z) (Cycle.trace C) :=
    ((compL ℂ E E F Y).continuous.comp_continuousOn
      (continuousOn_resolvent_of_subset (Cycle.isIn_iff.mp hCA))).congr fun _ _ ↦ rfl
  exact ((compL ℂ E F F).continuous₂.comp_continuousOn
    ((continuousOn_resolvent_of_subset (Cycle.isIn_iff.mp hCD)).prodMk h1)).congr fun _ _ ↦ rfl

private def rosenblumInvOfIsIn {D : F →L[ℂ] F} {A : E →L[ℂ] E} {C : Cycle}
    (hCD : C.IsIn (resolventSet ℂ D)) (hCA : C.IsIn (resolventSet ℂ A)) :
    (E →L[ℂ] F) →L[ℂ] (E →L[ℂ] F) :=
  let MD := (exists_pos_norm_resolvent_le_on_compact (Cycle.isCompact_trace C)
    (Cycle.isIn_iff.mp hCD)).choose
  let MA := (exists_pos_norm_resolvent_le_on_compact (Cycle.isCompact_trace C)
    (Cycle.isIn_iff.mp hCA)).choose
  LinearMap.mkContinuous
    { toFun := fun Y ↦ -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun z ↦ resolvent D z ∘L Y ∘L resolvent A z) C
      map_add' := fun Y₁ Y₂ ↦ by
        rw [← smul_add]; congr 1
        rw [← Cycle.integral_add (continuousOn_resolvent_comp_comp_resolvent hCD hCA Y₁)
          (continuousOn_resolvent_comp_comp_resolvent hCD hCA Y₂)]
        exact Cycle.integral_congr fun z _ ↦ by rw [add_comp, comp_add]
      map_smul' := fun c Y ↦ by
        simp only [RingHom.id_apply]; rw [smul_comm]; congr 1
        rw [← Cycle.integral_smul]
        exact Cycle.integral_congr fun z _ ↦ by rw [smul_comp, comp_smul] }
    ((2 * Real.pi)⁻¹ * (cycleLength C * (MD * MA))) fun Y ↦ by
      have hMD := (exists_pos_norm_resolvent_le_on_compact (Cycle.isCompact_trace C)
        (Cycle.isIn_iff.mp hCD)).choose_spec
      have hMA := (exists_pos_norm_resolvent_le_on_compact (Cycle.isCompact_trace C)
        (Cycle.isIn_iff.mp hCA)).choose_spec
      change ‖-(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          Cycle.integral (fun z ↦ resolvent D z ∘L Y ∘L resolvent A z) C‖ ≤
        (2 * Real.pi)⁻¹ * (cycleLength C * (MD * MA)) * ‖Y‖
      rw [norm_smul, norm_neg, norm_two_pi_I_inv, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hbound : ∀ z ∈ Cycle.trace C,
          ‖resolvent D z ∘L Y ∘L resolvent A z‖ ≤ MD * MA * ‖Y‖ := fun z hz ↦ by
        calc ‖resolvent D z ∘L Y ∘L resolvent A z‖
            ≤ ‖resolvent D z‖ * (‖Y‖ * ‖resolvent A z‖) :=
              (opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ MD * (‖Y‖ * MA) :=
              mul_le_mul (hMD.2 z hz) (mul_le_mul_of_nonneg_left (hMA.2 z hz) (norm_nonneg _))
                (by positivity) hMD.1.le
          _ = MD * MA * ‖Y‖ := by ring
      simpa only [cycleLength, mul_assoc] using Cycle.norm_integral_le_of_norm_le_const hbound

/-- The **Rosenblum contour inverse** of the Sylvester operator `D.sylvester A` along a contour
cycle `C`, mapping `Y : E →L[ℂ] F` to `-(2πi)⁻¹ • ∮_C resolvent D z ∘L Y ∘L resolvent A z dz`
whenever `C` lies in `resolventSet ℂ D ∩ resolventSet ℂ A` (and defaulting to `0` otherwise). -/
def rosenblumInv (D : F →L[ℂ] F) (A : E →L[ℂ] E) (C : Cycle) :
    (E →L[ℂ] F) →L[ℂ] (E →L[ℂ] F) := by
  classical
  exact if h : C.IsIn (resolventSet ℂ D) ∧ C.IsIn (resolventSet ℂ A) then
    rosenblumInvOfIsIn h.1 h.2
  else 0

/-- Unfolding lemma for `ContinuousLinearMap.rosenblumInv` at an operator `Y : E →L[ℂ] F`. -/
theorem rosenblumInv_def (D : F →L[ℂ] F) (A : E →L[ℂ] E) (C : Cycle) (Y : E →L[ℂ] F) :
    rosenblumInv D A C Y =
      @ite _ (C.IsIn (resolventSet ℂ D) ∧ C.IsIn (resolventSet ℂ A)) (Classical.propDecidable _)
        (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          Cycle.integral (fun z ↦ resolvent D z ∘L Y ∘L resolvent A z) C) 0 := by
  classical
  by_cases h : C.IsIn (resolventSet ℂ D) ∧ C.IsIn (resolventSet ℂ A)
  · rw [rosenblumInv, dite_eq_left h, ite_eq_left h]; rfl
  · rw [rosenblumInv, dite_eq_right h, ite_eq_right h]; rfl

/-- **Pointwise evaluation of `rosenblumInv`** when `C` lies in both resolvent sets. -/
theorem rosenblumInv_apply {D : F →L[ℂ] F} {A : E →L[ℂ] E} {C : Cycle}
    (hCD : C.IsIn (resolventSet ℂ D)) (hCA : C.IsIn (resolventSet ℂ A)) (Y : E →L[ℂ] F) :
    rosenblumInv D A C Y =
      -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun z ↦ resolvent D z ∘L Y ∘L resolvent A z) C := by
  classical
  rw [rosenblumInv_def, ite_eq_left ⟨hCD, hCA⟩]

@[simp]
theorem rosenblumInv_zero (D : F →L[ℂ] F) (A : E →L[ℂ] E) :
    rosenblumInv D A 0 = 0 := by
  ext Y x
  rw [rosenblumInv_apply (Cycle.IsIn.zero _) (Cycle.IsIn.zero _) Y, map_zero, smul_zero]; simp

private lemma two_pi_I_inv_smul_integral_resolvent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {C : Cycle} (hCT : C.IsIn (resolventSet ℂ T)) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral (resolvent T) C =
      (T.toLinearMap.toPMap ⊤).rieszProjection C := by
  rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]; congr 1
  exact Cycle.integral_congr fun z hz ↦ by
    rw [one_smul, resolvent_toPMap_top T (Cycle.isIn_iff.mp hCT hz)]

private lemma rosenblum_difference_integral_apply {D : F →L[ℂ] F} {A : E →L[ℂ] E} {C : Cycle}
    (hCD : C.IsIn (resolventSet ℂ D))
    (hwindD : ∀ z ∈ spectrum ℂ D, Cycle.windingNumber z C = 0)
    (hCA : (A.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ A) C)
    (Y : E →L[ℂ] F) (v : E) :
    -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Cycle.integral (fun z ↦ resolvent D z (Y v) - Y (resolvent A z v)) C = Y v := by
  have hCA_res := isIn_resolventSet_of_isSpectralCycle hCA
  have hRD := continuousOn_resolvent_of_subset (Cycle.isIn_iff.mp hCD)
  have hRA := continuousOn_resolvent_of_subset (Cycle.isIn_iff.mp hCA_res)
  let evD : (F →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F (Y v)
  let evA : (E →L[ℂ] E) →L[ℂ] F := Y.comp (ContinuousLinearMap.apply ℂ E v)
  have h1 : ContinuousOn (fun z ↦ resolvent D z (Y v)) (Cycle.trace C) :=
    (evD.continuous.comp_continuousOn hRD).congr fun _ _ ↦ rfl
  have h2 : ContinuousOn (fun z ↦ Y (resolvent A z v)) (Cycle.trace C) :=
    (evA.continuous.comp_continuousOn hRA).congr fun _ _ ↦ rfl
  have hI1 : Cycle.integral (fun z ↦ resolvent D z (Y v)) C =
      evD (Cycle.integral (resolvent D) C) := integral_comp_comm_of_continuousOn hRD evD
  have hI2 : Cycle.integral (fun z ↦ Y (resolvent A z v)) C =
      evA (Cycle.integral (resolvent A) C) := integral_comp_comm_of_continuousOn hRA evA
  rw [Cycle.integral_sub h1 h2, hI1, hI2, neg_smul, smul_sub, ← evD.map_smul, ← evA.map_smul,
    two_pi_I_inv_smul_integral_resolvent hCD, two_pi_I_inv_smul_integral_resolvent hCA_res,
    rieszProjection_eq_zero_of_windingNumber_eq_zero hCD hwindD,
    rieszProjection_spectrum_eq_one hCA, map_zero, zero_sub, neg_neg]
  rfl

private lemma comp_resolvent_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {z : ℂ} (hz : z ∈ resolventSet ℂ T) :
    T ∘L resolvent T z = z • resolvent T z - 1 ∧
      resolvent T z ∘L T = z • resolvent T z - 1 := by
  constructor
  · have hmul : (algebraMap ℂ (X →L[ℂ] X) z - T) * resolvent T z = 1 := by
      rw [spectrum.resolvent_eq hz]; exact hz.mul_val_inv
    rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hmul
    exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hmul).symm
  · have hmul : resolvent T z * (algebraMap ℂ (X →L[ℂ] X) z - T) = 1 := by
      rw [spectrum.resolvent_eq hz]; exact hz.val_inv_mul
    rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at hmul
    exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hmul).symm

/-- **Right-inverse identity for Rosenblum's formula:**
`(D.sylvester A).comp (rosenblumInv D A C) = 1`. -/
theorem sylvester_comp_rosenblumInv {D : F →L[ℂ] F} {A : E →L[ℂ] E} {C : Cycle}
    (hCD : C.IsIn (resolventSet ℂ D))
    (hwindD : ∀ z ∈ spectrum ℂ D, Cycle.windingNumber z C = 0)
    (hCA : (A.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ A) C) :
    (D.sylvester A).comp (rosenblumInv D A C) = 1 := by
  have hCA_res := isIn_resolventSet_of_isSpectralCycle hCA
  refine ContinuousLinearMap.ext fun Y ↦ ContinuousLinearMap.ext fun v ↦ ?_
  let ev : (E →L[ℂ] F) →L[ℂ] F :=
    D.comp (ContinuousLinearMap.apply ℂ F v) - ContinuousLinearMap.apply ℂ F (A v)
  have hev : ∀ T : E →L[ℂ] F, (D.sylvester A T) v = ev T := fun T ↦ by simp [ev, sylvester_apply]
  have hcomm := integral_comp_comm_of_continuousOn
    (continuousOn_resolvent_comp_comp_resolvent hCD hCA_res Y) ev
  change (D.sylvester A (rosenblumInv D A C Y)) v = Y v
  rw [hev, rosenblumInv_apply hCD hCA_res Y, ev.map_smul, ← hcomm]
  have hcongr : Cycle.integral (fun z ↦ ev (resolvent D z ∘L Y ∘L resolvent A z)) C =
      Cycle.integral (fun z ↦ resolvent D z (Y v) - Y (resolvent A z v)) C :=
    Cycle.integral_congr fun z hz ↦ by
      have h1 : D (resolvent D z (Y (resolvent A z v))) =
          z • resolvent D z (Y (resolvent A z v)) - Y (resolvent A z v) := by
        simpa using DFunLike.congr_fun (comp_resolvent_eq (Cycle.isIn_iff.mp hCD hz)).1
          (Y (resolvent A z v))
      have h2 : resolvent A z (A v) = z • resolvent A z v - v := by
        simpa using DFunLike.congr_fun (comp_resolvent_eq (Cycle.isIn_iff.mp hCA_res hz)).2 v
      simp only [ev, sub_apply, comp_apply, apply_apply, h1, h2, map_sub, map_smul]; abel
  rw [hcongr]
  exact rosenblum_difference_integral_apply hCD hwindD hCA Y v

/-- **Left-inverse identity for Rosenblum's formula:**
`(rosenblumInv D A C).comp (D.sylvester A) = 1`. -/
theorem rosenblumInv_comp_sylvester {D : F →L[ℂ] F} {A : E →L[ℂ] E} {C : Cycle}
    (hCD : C.IsIn (resolventSet ℂ D))
    (hwindD : ∀ z ∈ spectrum ℂ D, Cycle.windingNumber z C = 0)
    (hCA : (A.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ A) C) :
    (rosenblumInv D A C).comp (D.sylvester A) = 1 := by
  have hCA_res := isIn_resolventSet_of_isSpectralCycle hCA
  refine ContinuousLinearMap.ext fun X ↦ ContinuousLinearMap.ext fun v ↦ ?_
  let ev : (E →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F v
  have hev : ∀ T : E →L[ℂ] F, T v = ev T := fun _ ↦ rfl
  have hcomm := integral_comp_comm_of_continuousOn
    (continuousOn_resolvent_comp_comp_resolvent hCD hCA_res (D.sylvester A X)) ev
  change (rosenblumInv D A C (D.sylvester A X)) v = X v
  rw [hev, rosenblumInv_apply hCD hCA_res (D.sylvester A X), ev.map_smul, ← hcomm]
  have hcongr : Cycle.integral (fun z ↦ ev (resolvent D z ∘L D.sylvester A X ∘L resolvent A z)) C =
      Cycle.integral (fun z ↦ resolvent D z (X v) - X (resolvent A z v)) C :=
    Cycle.integral_congr fun z hz ↦ by
      have h1 : resolvent D z (D (X (resolvent A z v))) =
          z • resolvent D z (X (resolvent A z v)) - X (resolvent A z v) := by
        simpa using DFunLike.congr_fun (comp_resolvent_eq (Cycle.isIn_iff.mp hCD hz)).2
          (X (resolvent A z v))
      have h2 : A (resolvent A z v) = z • resolvent A z v - v := by
        simpa using DFunLike.congr_fun (comp_resolvent_eq (Cycle.isIn_iff.mp hCA_res hz)).1 v
      simp only [ev, apply_apply, comp_apply, sylvester_apply, sub_apply, map_sub, h1, h2,
        map_smul]
      abel
  rw [hcongr]
  exact rosenblum_difference_integral_apply hCD hwindD hCA X v

/-- **Rosenblum's theorem (given a separating spectral cycle).** If `C` is a spectral cycle for
`spectrum ℂ A` lying in `resolventSet ℂ D` with winding number `0` on `spectrum ℂ D`, then
`D.sylvester A` is a unit in `(E →L[ℂ] F) →L[ℂ] (E →L[ℂ] F)`. -/
theorem isUnit_sylvester_of_isSpectralCycle_disjoint {D : F →L[ℂ] F} {A : E →L[ℂ] E} {C : Cycle}
    (hCD : C.IsIn (resolventSet ℂ D))
    (hwindD : ∀ z ∈ spectrum ℂ D, Cycle.windingNumber z C = 0)
    (hCA : (A.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ A) C) :
    IsUnit (D.sylvester A) :=
  ⟨⟨D.sylvester A, rosenblumInv D A C,
      sylvester_comp_rosenblumInv hCD hwindD hCA,
      rosenblumInv_comp_sylvester hCD hwindD hCA⟩, rfl⟩

/-- **Rosenblum's theorem (disjoint spectra on complex Banach spaces).** If `D : F →L[ℂ] F` and
`A : E →L[ℂ] E` have disjoint spectra, then `D.sylvester A` is invertible in
`(E →L[ℂ] F) →L[ℂ] (E →L[ℂ] F)`. -/
theorem isUnit_sylvester_of_disjoint_spectrum {D : F →L[ℂ] F} {A : E →L[ℂ] E}
    (hdisj : Disjoint (spectrum ℂ D) (spectrum ℂ A)) :
    IsUnit (D.sylvester A) := by
  obtain ⟨C, hCin, hCnull, hCwind⟩ := (spectrum.isCompact A).exists_cycle_windingNumber_eq_one
    (spectrum.isClosed D).isOpen_compl hdisj.subset_compl_left
  refine isUnit_sylvester_of_isSpectralCycle_disjoint
    (Cycle.isIn_iff.mpr fun z hz ↦ not_not.mp (Cycle.isIn_iff.mp hCin hz).1)
    (fun z hz ↦ Cycle.isNullHomologous_iff.mp hCnull z (not_not.mpr hz))
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
        (mem_resolventSet_toPMap_top_iff A z).mpr (not_not.mp (Cycle.isIn_iff.mp hCin hz).2)
      subset_spectrum := by rw [spectrum_toPMap_top]
      isCompact := spectrum.isCompact A
      isClosed_sdiff := by rw [spectrum_toPMap_top, Set.sdiff_self]; exact isClosed_empty
      windingNumber_eq_one := hCwind
      windingNumber_eq_zero := fun z hz ↦ by
        rw [spectrum_toPMap_top, Set.sdiff_self] at hz; exact hz.elim }

/-- **Uniform lower bound for the Sylvester operator under disjoint spectra.** If `D` and `A` are
bounded operators on complex Banach spaces with disjoint spectra, then there exists `c > 0` such
that `c * ‖Z‖ ≤ ‖D.sylvester A Z‖` for every `Z : E →L[ℂ] F`. -/
theorem exists_pos_mul_norm_le_norm_sylvester_of_disjoint_spectrum {D : F →L[ℂ] F}
    {A : E →L[ℂ] E} (hdisj : Disjoint (spectrum ℂ D) (spectrum ℂ A)) :
    ∃ c > 0, ∀ Z : E →L[ℂ] F, c * ‖Z‖ ≤ ‖D.sylvester A Z‖ := by
  have hu := isUnit_sylvester_of_disjoint_spectrum hdisj
  set invOp : (E →L[ℂ] F) →L[ℂ] (E →L[ℂ] F) := ↑hu.unit⁻¹
  refine ⟨(‖invOp‖ + 1)⁻¹, by positivity, fun Z ↦ ?_⟩
  have hleft : invOp (D.sylvester A Z) = Z := DFunLike.congr_fun hu.val_inv_mul Z
  have hbound : ‖Z‖ ≤ (‖invOp‖ + 1) * ‖D.sylvester A Z‖ := by
    calc ‖Z‖ = ‖invOp (D.sylvester A Z)‖ := by rw [hleft]
      _ ≤ ‖invOp‖ * ‖D.sylvester A Z‖ := invOp.le_opNorm _
      _ ≤ (‖invOp‖ + 1) * ‖D.sylvester A Z‖ := by nlinarith [norm_nonneg (D.sylvester A Z)]
  rwa [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ‖invOp‖ + 1)]

end Rosenblum

section RealHilbertTransfer

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Complexification intertwines the real and complex Sylvester operators. -/
theorem sylvester_complexifyL2 (D : F →L[ℝ] F) (A : E →L[ℝ] E) (Z : E →L[ℝ] F) :
    D.complexifyL2.sylvester A.complexifyL2 Z.complexifyL2 = (D.sylvester A Z).complexifyL2 := by
  have hsub : ∀ S T : E →L[ℝ] F, (S - T).complexifyL2 = S.complexifyL2 - T.complexifyL2 :=
    fun S T ↦ by simpa only [complexifyL2ₗᵢ_apply] using (complexifyL2ₗᵢ E F).map_sub S T
  rw [sylvester_apply, sylvester_apply, hsub, complexifyL2_comp, complexifyL2_comp]

variable [CompleteSpace E] [CompleteSpace F]

/-- **Real Hilbert-space Sylvester lower bound via complexification.** For bounded operators
`A : E →L[ℝ] E` and `D : F →L[ℝ] F` on complete real Hilbert spaces whose `L²` complexifications
have disjoint complex spectra, there exists `c > 0` such that `c * ‖Z‖ ≤ ‖D.sylvester A Z‖` for
every `Z : E →L[ℝ] F`. -/
theorem exists_pos_mul_norm_le_norm_sylvester_real_of_disjoint_spectrum
    {D : F →L[ℝ] F} {A : E →L[ℝ] E}
    (hdisj : Disjoint (spectrum ℂ D.complexifyL2) (spectrum ℂ A.complexifyL2)) :
    ∃ c > 0, ∀ Z : E →L[ℝ] F, c * ‖Z‖ ≤ ‖D.sylvester A Z‖ := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_norm_le_norm_sylvester_of_disjoint_spectrum hdisj
  refine ⟨c, hc, fun Z ↦ ?_⟩
  have hZ := hbound Z.complexifyL2
  rwa [sylvester_complexifyL2, norm_complexifyL2, norm_complexifyL2] at hZ

end RealHilbertTransfer

/-! ## Nontrivial witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- **Positive Rosenblum witness on `EuclideanSpace ℂ (Fin 2)`.** The diagonal operators
`diag(1, 2)` and `diag(3, 4)` have disjoint spectra, so their Sylvester operator is a unit. -/
theorem isUnit_sylvester_diagTwoOp_witness :
    Disjoint (spectrum ℂ (LinearPMap.diagTwoOp 3 4)) (spectrum ℂ (LinearPMap.diagTwoOp 1 2)) ∧
      IsUnit ((LinearPMap.diagTwoOp 3 4).sylvester (LinearPMap.diagTwoOp 1 2)) := by
  have hdisj : Disjoint (spectrum ℂ (LinearPMap.diagTwoOp 3 4))
      (spectrum ℂ (LinearPMap.diagTwoOp 1 2)) := by
    rw [← spectrum_toPMap_top, ← spectrum_toPMap_top,
      LinearPMap.spectrum_diagTwoOp, LinearPMap.spectrum_diagTwoOp, Set.disjoint_left]
    rintro z (rfl | rfl) (h | h) <;> norm_num at h
  exact ⟨hdisj, isUnit_sylvester_of_disjoint_spectrum hdisj⟩

/-- **Positive perturbation witness on `EuclideanSpace ℂ (Fin 2)`.** Along `A_k = diag(1+(k+1)⁻¹,2)`
converging to `A₀ = diag(1, 2)`, the Riesz projections along `circleCycle 1 (1/2)` converge in norm
to `diag(1, 0)` and the characteristic-polynomial roots match within every `ε > 0`. -/
theorem tendsto_rieszProjection_and_roots_diagTwoOp_witness :
    let A : ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      fun k ↦ LinearPMap.diagTwoOp (1 + ((k : ℂ) + 1)⁻¹) 2
    let A₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearPMap.diagTwoOp 1 2
    Tendsto (fun k ↦ ((A k).toLinearMap.toPMap ⊤).rieszProjection (circleCycle 1 (1 / 2)))
      atTop (𝓝 (LinearPMap.diagTwoOp 1 0)) ∧
    ∀ ε > 0, ∀ᶠ k in atTop,
      A₀.toLinearMap.charpoly.roots.Rel (fun z w ↦ ‖z - w‖ < ε)
        ((A k).toLinearMap.charpoly).roots := by
  intro A A₀
  have hA : Tendsto A atTop (𝓝 A₀) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hinv : Tendsto (fun k : ℕ ↦ ‖((k : ℂ) + 1)⁻¹‖) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ ‖((k : ℂ) + 1)⁻¹‖) = fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) :=
        funext fun k ↦ by
          rw [one_div, norm_inv, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hinv.eventually (Iio_mem_nhds hε)] with k hk
    rw [dist_eq_norm]
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_).trans_lt hk
    have hdiff : (A k - A₀) x = ((k : ℂ) + 1)⁻¹ • LinearPMap.diagTwoOp 1 0 x := by
      ext i; fin_cases i <;> simp [A, A₀, add_mul]
    rw [hdiff, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; simp
  have hiso : Metric.ball (1 : ℂ) 1 ∩ (A₀.toLinearMap.toPMap ⊤).spectrum = {1} := by
    rw [LinearPMap.spectrum_diagTwoOp]; ext z
    simp only [mem_inter_iff, Metric.mem_ball, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨by simp, Or.inl rfl⟩⟩
    rintro ⟨hz, rfl | rfl⟩
    · rfl
    · have : dist (2 : ℂ) 1 = 1 := by norm_num [Complex.dist_eq]
      linarith
  have hsc := LinearPMap.isSpectralCycle_circleCycle hiso
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hP₀ : (A₀.toLinearMap.toPMap ⊤).rieszProjection (circleCycle 1 (1 / 2)) =
      LinearPMap.diagTwoOp 1 0 := by
    rw [← LinearPMap.pointRieszProjection_eq_circleCycle hiso
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1),
      LinearPMap.pointRieszProjection_diagTwoOp_left (by norm_num : (1 : ℂ) ≠ 2)]
  exact ⟨hP₀ ▸ tendsto_rieszProjection_of_tendsto hA (isIn_resolventSet_of_isSpectralCycle hsc),
    fun ε hε ↦ eventually_rel_roots_charpoly_of_tendsto hA hε⟩

/-- **Negative sharpness witness for Rosenblum's theorem on `EuclideanSpace ℂ (Fin 2)`.** The
diagonal operators `D = diag(1, 2)` and `A = diag(1, 0)` share eigenvalue `1`, and the nonzero
operator `diag(1, 0)` lies in the kernel of `D.sylvester A`, so `D.sylvester A` is not a unit. -/
theorem not_isUnit_sylvester_diagTwoOp_witness :
    LinearPMap.diagTwoOp 1 0 ≠ 0 ∧
      (LinearPMap.diagTwoOp 1 2).sylvester (LinearPMap.diagTwoOp 1 0) (LinearPMap.diagTwoOp 1 0) =
        0 ∧
      ¬ IsUnit ((LinearPMap.diagTwoOp 1 2).sylvester (LinearPMap.diagTwoOp 1 0)) := by
  have hne : LinearPMap.diagTwoOp 1 0 ≠ 0 := fun h0 ↦ by
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have h := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ T e₀ 0) h0
    simp [e₀] at h
  have hker : (LinearPMap.diagTwoOp 1 2).sylvester (LinearPMap.diagTwoOp 1 0)
      (LinearPMap.diagTwoOp 1 0) = 0 := by
    rw [sylvester_apply]; ext x i; fin_cases i <;> simp
  refine ⟨hne, hker, fun hunit ↦ hne ?_⟩
  have hinv := DFunLike.congr_fun hunit.val_inv_mul (LinearPMap.diagTwoOp 1 0)
  change (↑hunit.unit⁻¹ :
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      ((LinearPMap.diagTwoOp 1 2).sylvester (LinearPMap.diagTwoOp 1 0) (LinearPMap.diagTwoOp 1 0)) =
    LinearPMap.diagTwoOp 1 0 at hinv
  rw [hker, map_zero] at hinv; exact hinv.symm

end Witnesses

end ContinuousLinearMap

end

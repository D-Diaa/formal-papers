module

public import PaperLib.MeasureTheory.Geometric.MetricCurrent.McShaneKuratowski
public import PaperLib.MeasureTheory.Geometric.MetricCurrent.ProkhorovTrajectory
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Sequences

/-!
# Polish Kuratowski Trajectory Lifting and Unit-Mass Paolini-Stepanov Measures

For a unit-mass boundaryless $1$-current $T \in \mathcal{M}_1(E)$ on a nonempty complete separable
metric space $E$, this module lifts the shift-invariant trajectory measure $\hat{\eta}$ on
`PaperLib.MeasureTheory.CoordLipTrajectory` back to $1$-Lipschitz curves in $E$ via the Borel
left-inverse of `PaperLib.MeasureTheory.kuratowskiSeq`, extends the finite-dimensional
Riemann-Stieltjes pairing to all metric $1$-forms on $E$ by truncated McShane approximation, and
proves arc-length variation saturation and minimal-mass marginal equality to construct the full
sequence of Paolini-Stepanov curve measures on `PaperLib.MeasureTheory.ArcLengthCurve E`.

## Main results

- `PaperLib.MeasureTheory.MetricCurrent1.exists_unitMassPaoliniStepanovMeasures`.

## References

- E. Paolini and E. Stepanov, *Decomposition of acyclic normal currents in a metric space*,
  J. Funct. Anal. **263** (2012), no. 11, 3358–3390,
  <https://doi.org/10.1016/j.jfa.2012.08.009>.
- L. Ambrosio and B. Kirchheim, *Currents in metric spaces*, Acta Math. **185** (2000),
  no. 1, 1–80, <https://doi.org/10.1007/bf02392711>.
-/

universe u

namespace PaperLib.MeasureTheory

public section

open _root_.MeasureTheory ArcLengthCurve Filter Set
open scoped ENNReal NNReal Topology

private lemma integrable_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (N : ℕ) (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun w ↦ ∑ i ∈ Finset.range N, f i w) μ := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf n)

private lemma integral_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (N : ℕ) (hf : ∀ i, Integrable (f i) μ) :
    ∫ w, (∑ i ∈ Finset.range N, f i w) ∂μ = ∑ i ∈ Finset.range N, ∫ w, f i w ∂μ := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range n hf) (hf n), ih]

private lemma exists_admissible_finset_ge_local {E : Type u} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {T : MetricCurrent1 E} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < T.totalMass) :
    ∃ (ω : ℕ → MetricForm1 E) (N : ℕ), IsAdmissibleMassSeq ω ∧
      r ≤ ∑ p ∈ Finset.range N, |T (ω p)| := by
  have hlt : ENNReal.ofReal r < ⨆ (ω : ℕ → MetricForm1 E), ⨆ (_ : IsAdmissibleMassSeq ω),
      ∑' p : ℕ, ENNReal.ofReal |T (ω p)| := by
    change ENNReal.ofReal r < T.eTotalMass
    rw [← ENNReal.ofReal_toReal T.eTotalMass_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (hr0.trans_lt hr)).mpr hr
  obtain ⟨ω, hlt⟩ := lt_iSup_iff.mp hlt
  obtain ⟨hω, hlt⟩ := lt_iSup_iff.mp hlt
  have hsum := T.summable_abs_eval_of_admissible hω
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsum] at hlt
  have hlt_r : r < ∑' p : ℕ, |T (ω p)| :=
    (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (zero_le.trans_lt hlt))).mp hlt
  obtain ⟨N, hN⟩ := (hsum.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds hlt_r)).exists
  exact ⟨ω, N, hω, hN.le⟩

/-- **Unit-mass Paolini-Stepanov curve-measure decomposition**:
for any boundaryless $1$-current $T \in \mathcal{M}_1(E)$ with $\mathbb{M}(T) = 1$ on a nonempty
complete separable Borel metric space $E$, there exists a sequence of Borel measures
$(\overline{\eta}_l)_{l \in \mathbb{N}}$ on `ArcLengthCurve E` satisfying all five Paolini-Stepanov
decomposition axioms. -/
theorem MetricCurrent1.exists_unitMassPaoliniStepanovMeasures
    {E : Type u} [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [Nonempty E]
    [MeasurableSpace E] [BorelSpace E]
    (T : MetricCurrent1 E) (hT : T.IsBoundaryless) (hM : T.totalMass = 1) :
    ∃ η : ℕ → Measure (ArcLengthCurve E),
      (∀ l : ℕ, 0 < l →
        η l univ = T.eTotalMass ∧
        (∀ ω : MetricForm1 E, T ω = (l : ℝ)⁻¹ * ∫ γ, γ.toMetricCurrent1 ω ∂(η l)) ∧
        (Measure.map ArcLengthCurve.startPt (η l) = T.massMeasure ∧
          Measure.map ArcLengthCurve.endPt (η l) = T.massMeasure) ∧
        (∀ᵐ γ ∂(η l), γ.toMetricCurrent1.totalMass = (l : ℝ) ∧ γ.length = (l : ℝ))) ∧
      ArcLengthCurve.HasUnitSubcurveMarginals η := by
  classical
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  obtain ⟨μ_star, hμ_star⟩ := T.exists_massDominatingMeasure
  have := hμ_star.1
  obtain ⟨K, invIota, hK_comp, hK_ne, _, hK_compl, hinv_meas, hinv_spec⟩ :=
    exists_compactExhaustion_invKuratowski μ_star
  let S_inf : Set (ℕ → ℝ) := ⋃ r : ℕ, kuratowskiSeq E '' K r
  have hS_inf_meas : MeasurableSet S_inf :=
    MeasurableSet.iUnion fun r ↦
      ((hK_comp r).image (continuous_kuratowskiSeq E)).isClosed.measurableSet
  obtain ⟨ηHat, hηHat_fin, hηHat_mass, hηHat_shift, hηHat_dom, hηHat_pair⟩ :=
    T.exists_limitTrajectoryMeasure hT
  have hinj := kuratowskiSeq_injective E
  -- Step 1: ηHat concentrates on trajectories valued in S_inf at every time t
  have hηHat_outside_zero : ∀ t : ℝ, ηHat {w | evalSeq t w ∉ S_inf} = 0 := fun t ↦ by
    have h_le_r : ∀ r : ℕ, ηHat {w | evalSeq t w ∉ S_inf} ≤ (1 / 2 : ℝ≥0∞) ^ (r + 1) := fun r ↦ by
      let C_rd : ∀ d : ℕ, Set (Fin (d + 1) → ℝ) := fun d ↦ kuratowskiFin E (d + 1) '' K r
      have hC_comp : ∀ d, IsCompact (C_rd d) :=
        fun d ↦ (hK_comp r).image (continuous_kuratowskiFin E (d + 1))
      have hC_closed : ∀ d, IsClosed (C_rd d) := fun d ↦ (hC_comp d).isClosed
      have hC_ne : ∀ d, (C_rd d).Nonempty := fun d ↦ (hK_ne r).image _
      let B_d : ℕ → Set CoordLipTrajectory := fun d ↦ {w | evalFin (d + 1) t w ∉ C_rd d}
      have hB_meas : ∀ d, MeasurableSet (B_d d) := fun d ↦
        (hC_closed d).isOpen_compl.measurableSet.preimage
          ((continuous_evalFin (d + 1)).comp
            ((continuous_const (y := t)).prodMk continuous_id)).measurable
      have hB_mono : Monotone B_d := fun d₁ d₂ hd w hw hmem₂ ↦ by
        rcases hmem₂ with ⟨x, hxK, hx_eq⟩
        apply hw
        refine ⟨x, hxK, ?_⟩
        ext i
        have hi := congrFun hx_eq ⟨i.val, i.isLt.trans_le (Nat.add_le_add_right hd 1)⟩
        simpa only [kuratowskiFin_apply, evalFin_apply] using hi
      have hB_le : ∀ d : ℕ, ηHat (B_d d) ≤ μ_star (K r)ᶜ := fun d ↦ by
        let ψ_m : ℕ → (Fin (d + 1) → ℝ) → ℝ :=
          fun m y ↦ min 1 (((m : ℝ) + 1) * Metric.infDist y (C_rd d))
        have hψ_nn : ∀ m y, 0 ≤ ψ_m m y := fun m y ↦
          le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg)
        have hψ_le1 : ∀ m y, ψ_m m y ≤ 1 := fun m y ↦ min_le_left 1 _
        have hψ_bl : ∀ m, IsBoundedLip (ψ_m m) := fun m ↦ by
          have hinf : IsLip (fun y : Fin (d + 1) → ℝ ↦ Metric.infDist y (C_rd d)) :=
            ⟨1, zero_le_one, fun x y ↦ by
              simpa [Real.dist_eq, one_mul] using
                (Metric.lipschitz_infDist_pt (C_rd d)).dist_le_mul x y⟩
          refine ⟨(isLip_const 1).min (hinf.smul ((m : ℝ) + 1)), 1, zero_le_one, fun y ↦ ?_⟩
          rw [abs_of_nonneg (hψ_nn m y)]; exact hψ_le1 m y
        have h_int_le : ∀ m : ℕ, ∫ w, ψ_m m (evalFin (d + 1) t w) ∂ηHat ≤ μ_star.real (K r)ᶜ :=
          fun m ↦ by
            refine (hηHat_dom t (d + 1) (Nat.succ_pos d) μ_star hμ_star (ψ_m m)
              (hψ_bl m) (hψ_nn m)).trans ?_
            have hK_meas : MeasurableSet (K r)ᶜ := (hK_comp r).isClosed.measurableSet.compl
            rw [← integral_indicator_one hK_meas]
            refine integral_mono
              (Integrable.of_bound
                ((hψ_bl m).continuous.comp
                  (continuous_kuratowskiFin E (d + 1))).aestronglyMeasurable
                1 (Eventually.of_forall fun x ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nn m _)]; exact hψ_le1 m _))
              ((integrable_const 1).indicator hK_meas) fun x ↦ ?_
            by_cases hx : x ∈ K r
            · have hx_not : x ∉ (K r)ᶜ := not_not.mpr hx
              rw [Set.indicator_of_notMem hx_not]
              have hmem_C : kuratowskiFin E (d + 1) x ∈ C_rd d := ⟨x, hx, rfl⟩
              dsimp only [ψ_m]
              rw [Metric.infDist_zero_of_mem hmem_C, mul_zero, min_eq_right zero_le_one]
            · rw [Set.indicator_of_mem hx]; exact hψ_le1 m _
        have htend_B : Tendsto (fun m : ℕ ↦ ∫ w, ψ_m m (evalFin (d + 1) t w) ∂ηHat)
            atTop (𝓝 (ηHat.real (B_d d))) := by
          rw [← integral_indicator_one (hB_meas d)]
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun m ↦ ((hψ_bl m).continuous.comp ((continuous_evalFin (d + 1)).comp
              ((continuous_const (y := t)).prodMk continuous_id))).aestronglyMeasurable)
            (integrable_const 1)
            (fun m ↦ Eventually.of_forall fun w ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nn m _)]; exact hψ_le1 m _)
            (Eventually.of_forall fun w ↦ ?_)
          by_cases hw : w ∈ B_d d
          · rw [Set.indicator_of_mem hw, Pi.one_apply]
            have hpos : 0 < Metric.infDist (evalFin (d + 1) t w) (C_rd d) :=
              lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦
                hw (((hC_closed d).mem_iff_infDist_zero (hC_ne d)).mpr h0.symm)
            obtain ⟨M, hM_gt⟩ := exists_nat_gt (Metric.infDist (evalFin (d + 1) t w) (C_rd d))⁻¹
            refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ ?_
            have hge1 : 1 ≤ ((m : ℝ) + 1) * Metric.infDist (evalFin (d + 1) t w) (C_rd d) := by
              rw [← div_le_iff₀ hpos, one_div]
              exact hM_gt.le.trans (by exact_mod_cast hm.trans (Nat.le_succ m))
            dsimp only [ψ_m]; exact min_eq_left hge1
          · rw [Set.indicator_of_notMem hw]
            have hmem_C : evalFin (d + 1) t w ∈ C_rd d := not_not.mp hw
            refine tendsto_const_nhds.congr fun m ↦ ?_
            dsimp only [ψ_m]
            rw [Metric.infDist_zero_of_mem hmem_C, mul_zero, min_eq_right zero_le_one]
        have hreal_le : ηHat.real (B_d d) ≤ μ_star.real (K r)ᶜ :=
          le_of_tendsto_of_tendsto' htend_B tendsto_const_nhds h_int_le
        rw [← ENNReal.ofReal_toReal (measure_ne_top ηHat _),
          ← ENNReal.ofReal_toReal (measure_ne_top μ_star _)]
        exact ENNReal.ofReal_le_ofReal hreal_le
      have h_sub_union : {w | evalSeq t w ∉ S_inf} ⊆ ⋃ d : ℕ, B_d d := fun w hw ↦ by
        by_contra hnot
        rw [mem_iUnion, not_exists] at hnot
        have hex_x : ∀ d : ℕ, ∃ x ∈ K r, kuratowskiFin E (d + 1) x = evalFin (d + 1) t w :=
          fun d ↦ not_not.mp (hnot d)
        let x_seq : ℕ → E := fun d ↦ (hex_x d).choose
        obtain ⟨x_lim, hx_lim_K, φ, hφ_mono, hx_tend⟩ :=
          (hK_comp r).tendsto_subseq fun d ↦ (hex_x d).choose_spec.1
        have heq_seq : kuratowskiSeq E x_lim = evalSeq t w := by
          ext k
          rw [kuratowskiSeq_apply, evalSeq_apply]
          have ht1 := ((continuous_kuratowskiCoord E k).tendsto x_lim).comp hx_tend
          have ht2 : Tendsto (fun m : ℕ ↦ kuratowskiCoord E k (x_seq (φ m))) atTop
              (𝓝 (evalCoord k t w)) := by
            refine tendsto_atTop_of_eventually_const (i₀ := k) fun m hm ↦ ?_
            have hk_lt : k < φ m + 1 := Nat.lt_succ_of_le (hm.trans (hφ_mono.id_le m))
            have hi := congrFun (hex_x (φ m)).choose_spec.2 ⟨k, hk_lt⟩
            simpa only [kuratowskiFin_apply, evalFin_apply] using hi
          exact tendsto_nhds_unique ht1 ht2
        exact hw (mem_iUnion.mpr ⟨r, x_lim, hx_lim_K, heq_seq⟩)
      calc ηHat {w | evalSeq t w ∉ S_inf}
          ≤ ηHat (⋃ d : ℕ, B_d d) := measure_mono h_sub_union
        _ = ⨆ d : ℕ, ηHat (B_d d) := hB_mono.measure_iUnion
        _ ≤ μ_star (K r)ᶜ := iSup_le hB_le
        _ ≤ (1 / 2 : ℝ≥0∞) ^ (r + 1) := hK_compl r
    have htend_zero : Tendsto (fun r : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (r + 1)) atTop (𝓝 0) := by
      have hhalf : (1 / 2 : ℝ≥0∞) < 1 := by simp
      exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hhalf).comp (tendsto_add_atTop_nat 1)
    exact le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds htend_zero h_le_r) zero_le
  let G₀ : Set CoordLipTrajectory := ⋂ q : ℚ, {w | evalSeq (q : ℝ) w ∈ S_inf}
  have hG₀_meas : MeasurableSet G₀ :=
    MeasurableSet.iInter fun q ↦ hS_inf_meas.preimage (continuous_evalSeq (q : ℝ)).measurable
  have hG₀_compl_null : ηHat G₀ᶜ = 0 := by
    have hcompl : G₀ᶜ = ⋃ q : ℚ, {w | evalSeq (q : ℝ) w ∉ S_inf} := by
      ext w; simp [G₀]
    rw [hcompl]
    exact measure_iUnion_null fun q ↦ hηHat_outside_zero (q : ℝ)
  have hG₀_ae : ∀ᵐ w ∂ηHat, w ∈ G₀ := ae_iff.mpr hG₀_compl_null
  -- Step 2: Lift G₀ trajectories to 1-Lipschitz curves in E
  let x₀ : E := TopologicalSpace.denseSeq E 0
  let curveApprox : ℝ → ℕ → CoordLipTrajectory → E := fun t n w ↦
    if w ∈ G₀ then invIota (evalSeq (approxRat t n : ℝ) w) else x₀
  have happrox_meas : ∀ t n, Measurable (curveApprox t n) := fun t n ↦
    Measurable.ite hG₀_meas (hinv_meas.comp (continuous_evalSeq _).measurable) measurable_const
  have hrat_lip : ∀ {w : CoordLipTrajectory}, w ∈ G₀ → ∀ q₁ q₂ : ℚ,
      dist (invIota (evalSeq (q₁ : ℝ) w)) (invIota (evalSeq (q₂ : ℝ) w)) ≤
        |(q₁ : ℝ) - (q₂ : ℝ)| := fun {w} hw q₁ q₂ ↦ by
    have h1 := hinv_spec (evalSeq (q₁ : ℝ) w) (mem_iInter.mp hw q₁)
    have h2 := hinv_spec (evalSeq (q₂ : ℝ) w) (mem_iInter.mp hw q₂)
    refine (dist_le_iff_forall_abs_kuratowskiCoord_sub_le E _ _).mpr fun k ↦ ?_
    have hk1 := congrFun h1 k
    have hk2 := congrFun h2 k
    rw [kuratowskiSeq_apply, evalSeq_apply] at hk1 hk2
    rw [hk1, hk2]
    exact abs_evalCoord_sub_le k (q₁ : ℝ) (q₂ : ℝ) w
  have hex_curveLim : ∀ (t : ℝ) (w : CoordLipTrajectory),
      ∃ y : E, Tendsto (fun n : ℕ ↦ curveApprox t n w) atTop (𝓝 y) := fun t w ↦ by
    by_cases hw : w ∈ G₀
    · refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
      obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 / ε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hm_r : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
      have hn_r : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      simp only [curveApprox, hw, ↓reduceIte]
      calc dist (invIota (evalSeq (approxRat t m : ℝ) w))
              (invIota (evalSeq (approxRat t n : ℝ) w))
          ≤ |(approxRat t m : ℝ) - (approxRat t n : ℝ)| := hrat_lip hw _ _
        _ ≤ |(approxRat t m : ℝ) - t| + |t - (approxRat t n : ℝ)| := by
            rw [show (approxRat t m : ℝ) - (approxRat t n : ℝ) =
              ((approxRat t m : ℝ) - t) + (t - (approxRat t n : ℝ)) by ring]
            exact abs_add_le _ _
        _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
            rw [abs_sub_comm t]
            exact add_le_add (abs_approxRat_sub_le t m) (abs_approxRat_sub_le t n)
        _ ≤ 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) :=
            add_le_add (one_div_le_one_div_of_le hN_pos hm_r)
              (one_div_le_one_div_of_le hN_pos hn_r)
        _ = 2 / ((N : ℝ) + 1) := by ring
        _ < ε := (div_lt_iff₀ hN_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hN_gt])
    · refine ⟨x₀, tendsto_const_nhds.congr fun n ↦ ?_⟩
      simp only [curveApprox, hw, ↓reduceIte]
  let curveOfTraj : CoordLipTrajectory → ℝ → E :=
    fun w t ↦ limUnder atTop (fun n : ℕ ↦ curveApprox t n w)
  have htend_curve : ∀ (t : ℝ) (w : CoordLipTrajectory),
      Tendsto (fun n : ℕ ↦ curveApprox t n w) atTop (𝓝 (curveOfTraj w t)) := fun t w ↦ by
    obtain ⟨y, hy⟩ := hex_curveLim t w
    simpa [curveOfTraj, hy.limUnder_eq] using hy
  have hcurve_meas : ∀ t : ℝ, Measurable (fun w ↦ curveOfTraj w t) := fun t ↦
    measurable_of_tendsto_metrizable (happrox_meas t) (tendsto_pi_nhds.mpr (htend_curve t))
  have hcurve_lip : ∀ (w : CoordLipTrajectory) (t₁ t₂ : ℝ),
      dist (curveOfTraj w t₁) (curveOfTraj w t₂) ≤ |t₁ - t₂| := fun w t₁ t₂ ↦ by
    by_cases hw : w ∈ G₀
    · have hlim1 := Tendsto.dist (htend_curve t₁ w) (htend_curve t₂ w)
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hlim2 : Tendsto (fun n : ℕ ↦ |t₁ - t₂| + (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)))
          atTop (𝓝 |t₁ - t₂|) := by
        simpa using (tendsto_const_nhds (x := |t₁ - t₂|)).add (h0.add h0)
      refine le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall fun n ↦ ?_)
      simp only [curveApprox, hw, ↓reduceIte]
      calc dist (invIota (evalSeq (approxRat t₁ n : ℝ) w))
              (invIota (evalSeq (approxRat t₂ n : ℝ) w))
          ≤ |(approxRat t₁ n : ℝ) - (approxRat t₂ n : ℝ)| := hrat_lip hw _ _
        _ ≤ |(approxRat t₁ n : ℝ) - t₁| + |t₁ - t₂| + |t₂ - (approxRat t₂ n : ℝ)| := by
            rw [show (approxRat t₁ n : ℝ) - (approxRat t₂ n : ℝ) =
              (((approxRat t₁ n : ℝ) - t₁) + (t₁ - t₂)) + (t₂ - (approxRat t₂ n : ℝ)) by ring]
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ |t₁ - t₂| + (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) := by
            rw [abs_sub_comm t₂]
            linarith [abs_approxRat_sub_le t₁ n, abs_approxRat_sub_le t₂ n]
    · have hc1 : curveOfTraj w t₁ = x₀ := tendsto_nhds_unique (htend_curve t₁ w)
        (tendsto_const_nhds.congr fun n ↦ by simp only [curveApprox, hw, ↓reduceIte])
      have hc2 : curveOfTraj w t₂ = x₀ := tendsto_nhds_unique (htend_curve t₂ w)
        (tendsto_const_nhds.congr fun n ↦ by simp only [curveApprox, hw, ↓reduceIte])
      rw [hc1, hc2, dist_self]; exact abs_nonneg _
  have hcurve_seq : ∀ {w : CoordLipTrajectory}, w ∈ G₀ → ∀ t : ℝ,
      kuratowskiSeq E (curveOfTraj w t) = evalSeq t w := fun {w} hw t ↦ by
    ext k
    rw [kuratowskiSeq_apply, evalSeq_apply]
    have ht1 := ((continuous_kuratowskiCoord E k).tendsto (curveOfTraj w t)).comp (htend_curve t w)
    have ht2 : Tendsto (fun n : ℕ ↦ kuratowskiCoord E k (curveApprox t n w)) atTop
        (𝓝 (evalCoord k t w)) := by
      have heq : (fun n : ℕ ↦ kuratowskiCoord E k (curveApprox t n w)) =
          fun n : ℕ ↦ w.1 (k, approxRat t n) := by
        ext n
        simp only [curveApprox, hw, ↓reduceIte]
        have hn := congrFun (hinv_spec _ (mem_iInter.mp hw (approxRat t n))) k
        rw [kuratowskiSeq_apply, evalSeq_apply, evalCoord_coe_rat] at hn
        exact hn
      rw [heq]
      exact tendsto_evalCoord k t w
    exact tendsto_nhds_unique ht1 ht2
  have hcurve_fin : ∀ {w : CoordLipTrajectory}, w ∈ G₀ → ∀ (d : ℕ) (t : ℝ),
      kuratowskiFin E d (curveOfTraj w t) = evalFin d t w := fun {w} hw d t ↦ by
    ext i
    have hi := congrFun (hcurve_seq hw t) i.val
    simpa only [kuratowskiSeq_apply, evalSeq_apply, kuratowskiFin_apply, evalFin_apply] using hi
  have hcurve_shift : ∀ {w : CoordLipTrajectory} {s : ℝ},
      w ∈ G₀ → shiftTraj s w ∈ G₀ → ∀ t : ℝ,
      curveOfTraj (shiftTraj s w) t = curveOfTraj w (t + s) := fun {w s} hw hsw t ↦ by
    apply hinj
    rw [hcurve_seq hsw t, evalSeq_shiftTraj, hcurve_seq hw (t + s)]
  -- Step 3: Full pairing identity on E via truncated McShane and Lip truncation
  have hpair_bl : ∀ (f g : E → ℝ) (hf : IsBoundedLip f) (hg : IsBoundedLip g) {L : ℝ},
      0 < L →
      T ⟨f, hf, g, hg.isLip⟩ = (1 / L) * ∫ w,
        riemannStieltjesIntegral (fun t ↦ f (curveOfTraj w t))
          (fun t ↦ g (curveOfTraj w t)) 0 L ∂ηHat := fun f g hf hg {L} hL ↦ by
    let F_n : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ :=
      fun n ↦ mcShaneFin E (n + 1) (Nat.succ_pos n) f
    let G_n : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ :=
      fun n ↦ mcShaneFin E (n + 1) (Nat.succ_pos n) g
    have hF_n : ∀ n, IsBoundedLip (F_n n) ∧ lipConst (F_n n) ≤ lipConst f ∧
        supNorm (F_n n) ≤ supNorm f :=
      fun n ↦ ⟨(isBoundedLip_mcShaneFin E (n + 1) (Nat.succ_pos n) f).1,
        (isBoundedLip_mcShaneFin E (n + 1) (Nat.succ_pos n) f).2.1,
        (isBoundedLip_mcShaneFin E (n + 1) (Nat.succ_pos n) f).2.2.1⟩
    have hG_n : ∀ n, IsBoundedLip (G_n n) ∧ lipConst (G_n n) ≤ lipConst g ∧
        supNorm (G_n n) ≤ supNorm g :=
      fun n ↦ ⟨(isBoundedLip_mcShaneFin E (n + 1) (Nat.succ_pos n) g).1,
        (isBoundedLip_mcShaneFin E (n + 1) (Nat.succ_pos n) g).2.1,
        (isBoundedLip_mcShaneFin E (n + 1) (Nat.succ_pos n) g).2.2.1⟩
    let f_n : ℕ → E → ℝ := fun n x ↦ F_n n (kuratowskiFin E (n + 1) x)
    let g_n : ℕ → E → ℝ := fun n x ↦ G_n n (kuratowskiFin E (n + 1) x)
    have hfn_bl : ∀ n, IsBoundedLip (f_n n) := fun n ↦
      ⟨⟨lipConst (F_n n), lipConst_nonneg _, fun x y ↦
        (abs_sub_le_lipConst_mul_dist (hF_n n).1.isLip _ _).trans
          (mul_le_mul_of_nonneg_left (dist_kuratowskiFin_le E (n + 1) x y) (lipConst_nonneg _))⟩,
        supNorm (F_n n), supNorm_nonneg _, fun x ↦ (hF_n n).1.abs_le_supNorm _⟩
    have hgn_lip : ∀ n, IsLip (g_n n) := fun n ↦
      ⟨lipConst (G_n n), lipConst_nonneg _, fun x y ↦
        (abs_sub_le_lipConst_mul_dist (hG_n n).1.isLip _ _).trans
          (mul_le_mul_of_nonneg_left (dist_kuratowskiFin_le E (n + 1) x y) (lipConst_nonneg _))⟩
    have hgn_lip_le : ∀ n, lipConst (g_n n) ≤ lipConst g := fun n ↦
      (lipConst_le (lipConst_nonneg (G_n n)) fun x y ↦
        (abs_sub_le_lipConst_mul_dist (hG_n n).1.isLip _ _).trans
          (mul_le_mul_of_nonneg_left (dist_kuratowskiFin_le E (n + 1) x y)
            (lipConst_nonneg _))).trans (hG_n n).2.1
    have h_eq_n : ∀ n : ℕ,
        T ⟨f_n n, hfn_bl n, g_n n, hgn_lip n⟩ =
          (1 / L) * ∫ w, rsPairingTraj (n + 1) (F_n n) (G_n n) L w ∂ηHat := fun n ↦ by
      have hp := hηHat_pair (n + 1) (Nat.succ_pos n) (F_n n) (G_n n) (hF_n n).1 (hG_n n).1 L hL
      rw [MetricCurrent1.map_apply] at hp
      have hform : (⟨f_n n, hfn_bl n, g_n n, hgn_lip n⟩ : MetricForm1 E) =
          MetricForm1.comap (kuratowskiFin E (n + 1)) (dist_kuratowskiFin_le E (n + 1))
            ⟨F_n n, (hF_n n).1, G_n n, (hG_n n).1.isLip⟩ :=
        MetricForm1.ext
          (MetricForm1.comap_f (kuratowskiFin E (n + 1)) (dist_kuratowskiFin_le E (n + 1))
            ⟨F_n n, (hF_n n).1, G_n n, (hG_n n).1.isLip⟩).symm
          (MetricForm1.comap_π (kuratowskiFin E (n + 1)) (dist_kuratowskiFin_le E (n + 1))
            ⟨F_n n, (hF_n n).1, G_n n, (hG_n n).1.isLip⟩).symm
      exact (congrArg T hform).trans hp
    have htend_lhs : Tendsto (fun n : ℕ ↦ T ⟨f_n n, hfn_bl n, g_n n, hgn_lip n⟩)
        atTop (𝓝 (T ⟨f, hf, g, hg.isLip⟩)) := by
      have ht1 : Tendsto (fun n : ℕ ↦ T ⟨f_n n, hfn_bl n, g_n n, hgn_lip n⟩ -
          T ⟨f, hf, g_n n, hgn_lip n⟩) atTop (𝓝 0) := by
        have hint0 : Tendsto (fun n : ℕ ↦ ∫ x, |f_n n x - f x| ∂μ_star) atTop (𝓝 0) := by
          rw [show (0 : ℝ) = ∫ _ : E, (0 : ℝ) ∂μ_star by simp]
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * supNorm f)
            (fun n ↦ ((hfn_bl n).sub hf).continuous.abs.aestronglyMeasurable)
            (integrable_const _)
            (fun n ↦ Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_abs]
              have h1 := ((hF_n n).1.abs_le_supNorm (kuratowskiFin E (n + 1) x)).trans (hF_n n).2.2
              have h2 := hf.abs_le_supNorm x
              linarith [abs_sub (f_n n x) (f x)])
            (Eventually.of_forall fun x ↦ by
              have ht := tendsto_mcShaneFin_kuratowskiFin E hf x
              have hsub : Tendsto (fun n ↦ f_n n x - f x) atTop (𝓝 0) := by
                simpa only [sub_self] using ht.sub (tendsto_const_nhds (x := f x))
              simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hsub)
        have h0_mul : Tendsto (fun n : ℕ ↦ lipConst g * ∫ x, |f_n n x - f x| ∂μ_star)
            atTop (𝓝 0) := by
          simpa only [mul_zero] using hint0.const_mul (lipConst g)
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) h0_mul)
        rw [sub_zero, Real.norm_eq_abs, ← T.map_sub_left (hfn_bl n) hf (hgn_lip n)]
        let diffForm : MetricForm1 E :=
          ⟨fun x ↦ f_n n x - f x, (hfn_bl n).sub hf, g_n n, hgn_lip n⟩
        exact (hμ_star.2 diffForm).trans
          (mul_le_mul_of_nonneg_right (hgn_lip_le n) (integral_nonneg fun _ ↦ abs_nonneg _))
      have ht2 : Tendsto (fun n : ℕ ↦ T ⟨f, hf, g_n n, hgn_lip n⟩) atTop
          (𝓝 (T ⟨f, hf, g, hg.isLip⟩)) :=
        T.continuous_of_tendsto f hf g_n hgn_lip g hg.isLip (lipConst g) hgn_lip_le
          (tendsto_mcShaneFin_kuratowskiFin E hg)
      simpa only [zero_add, sub_add_cancel] using ht1.add ht2
    have htend_rhs : Tendsto (fun n : ℕ ↦
        (1 / L) * ∫ w, rsPairingTraj (n + 1) (F_n n) (G_n n) L w ∂ηHat)
        atTop (𝓝 ((1 / L) * ∫ w,
          riemannStieltjesIntegral (fun t ↦ f (curveOfTraj w t))
            (fun t ↦ g (curveOfTraj w t)) 0 L ∂ηHat)) := by
      refine Tendsto.const_mul (1 / L) <|
        tendsto_integral_of_dominated_convergence
          (fun _ ↦ supNorm f * lipConst g * L)
          (fun n ↦
            (continuous_rsPairingTraj (hF_n n).1 (hG_n n).1.isLip hL.le).aestronglyMeasurable)
          (integrable_const _)
          (fun n ↦ Eventually.of_forall fun w ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_rsPairingTraj_le (hF_n n).1 (hG_n n).1.isLip hL.le w).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul (hF_n n).2.2 (hG_n n).2.1
                  (lipConst_nonneg _) (supNorm_nonneg f)) hL.le))
          (hG₀_ae.mono fun w hw ↦ ?_)
      have hcw_cont : Continuous (curveOfTraj w) :=
        (LipschitzWith.of_dist_le_mul (K := 1) fun s t ↦ by
          simpa [Real.dist_eq, one_mul] using hcurve_lip w s t).continuous
      have hKw_comp : IsCompact (curveOfTraj w '' Icc 0 L) := isCompact_Icc.image hcw_cont
      have hunif_f : TendstoUniformlyOn (fun n t ↦ f_n n (curveOfTraj w t))
          (fun t ↦ f (curveOfTraj w t)) atTop (Icc 0 L) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp
          (tendstoUniformlyOn_mcShaneFin_of_isCompact hf hKw_comp) ε hε] with n hn t ht
        exact hn (curveOfTraj w t) ⟨t, ht, rfl⟩
      have hunif_g : TendstoUniformlyOn (fun n t ↦ g_n n (curveOfTraj w t))
          (fun t ↦ g (curveOfTraj w t)) atTop (Icc 0 L) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp
          (tendstoUniformlyOn_mcShaneFin_of_isCompact hg hKw_comp) ε hε] with n hn t ht
        exact hn (curveOfTraj w t) ⟨t, ht, rfl⟩
      have heq_rs : ∀ n : ℕ, rsPairingTraj (n + 1) (F_n n) (G_n n) L w =
          riemannStieltjesIntegral (fun t ↦ f_n n (curveOfTraj w t))
            (fun t ↦ g_n n (curveOfTraj w t)) 0 L := fun n ↦ by
        rw [rsPairingTraj_apply]
        exact riemannStieltjesIntegral_congr
          (fun t _ ↦ by dsimp only [f_n]; rw [hcurve_fin hw (n + 1) t])
          (fun t _ ↦ by dsimp only [g_n]; rw [hcurve_fin hw (n + 1) t])
      simp_rw [heq_rs]
      have ht_first : Tendsto (fun n : ℕ ↦
          riemannStieltjesIntegral (fun t ↦ f_n n (curveOfTraj w t))
            (fun t ↦ g_n n (curveOfTraj w t)) 0 L -
          riemannStieltjesIntegral (fun t ↦ f (curveOfTraj w t))
            (fun t ↦ g_n n (curveOfTraj w t)) 0 L) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        let δ : ℝ := ε / ((lipConst g + 1) * L)
        have hδ : 0 < δ := by have := lipConst_nonneg g; dsimp [δ]; positivity
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_f δ hδ] with n hn
        rw [Real.dist_eq, sub_zero,
          ← riemannStieltjesIntegral_sub_left
            (L₁ := lipConst (f_n n)) (L₂ := lipConst f) (K := lipConst (g_n n))
            (fun s _ t _ ↦ (abs_sub_le_lipConst_mul_dist (hfn_bl n).isLip _ _).trans
              (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _)))
            (fun s _ t _ ↦ (abs_sub_le_lipConst_mul_dist hf.isLip _ _).trans
              (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _)))
            (fun s _ t _ ↦ (abs_sub_le_lipConst_mul_dist (hgn_lip n) _ _).trans
              (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _)))]
        have hbd := abs_riemannStieltjesIntegral_le_of_lipschitzOn hL.le
          (M := δ) (L_F := lipConst (f_n n) + lipConst f) (K := lipConst g)
          (fun t ht ↦ by
            have ht' := hn t ht
            rw [Real.dist_eq, abs_sub_comm] at ht'
            exact ht'.le)
          (fun s _ t _ ↦ by
            rw [show (f_n n (curveOfTraj w s) - f (curveOfTraj w s)) -
                (f_n n (curveOfTraj w t) - f (curveOfTraj w t)) =
                (f_n n (curveOfTraj w s) - f_n n (curveOfTraj w t)) -
                  (f (curveOfTraj w s) - f (curveOfTraj w t)) by ring]
            refine (abs_sub _ _).trans ?_
            have h1 := (abs_sub_le_lipConst_mul_dist (hfn_bl n).isLip _ _).trans
              (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _))
            have h2 := (abs_sub_le_lipConst_mul_dist hf.isLip _ _).trans
              (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _))
            linarith)
          (fun s _ t _ ↦ ((abs_sub_le_lipConst_mul_dist (hgn_lip n) _ _).trans
            (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _))).trans
            (mul_le_mul_of_nonneg_right (hgn_lip_le n) (abs_nonneg _)))
        rw [sub_zero] at hbd
        have hlt_ε : δ * lipConst g * L < ε := by
          have hLg : 0 < lipConst g + 1 := by have := lipConst_nonneg g; positivity
          have heq : δ * (lipConst g + 1) * L = ε := by
            dsimp [δ]; field_simp [hLg.ne', hL.ne']
          have : δ * lipConst g * L < δ * (lipConst g + 1) * L := by nlinarith
          linarith
        exact hbd.trans_lt hlt_ε
      have ht_second : Tendsto (fun n : ℕ ↦
          riemannStieltjesIntegral (fun t ↦ f (curveOfTraj w t))
            (fun t ↦ g_n n (curveOfTraj w t)) 0 L) atTop
          (𝓝 (riemannStieltjesIntegral (fun t ↦ f (curveOfTraj w t))
            (fun t ↦ g (curveOfTraj w t)) 0 L)) :=
        tendsto_riemannStieltjesIntegral_of_tendsto_uniform
          (L_F := lipConst f) (K := lipConst g)
          (fun s _ t _ ↦ (abs_sub_le_lipConst_mul_dist hf.isLip _ _).trans
            (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg f)))
          (Eventually.of_forall fun n s _ t _ ↦
            ((abs_sub_le_lipConst_mul_dist (hgn_lip n) _ _).trans
              (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _))).trans
              (mul_le_mul_of_nonneg_right (hgn_lip_le n) (abs_nonneg _)))
          hunif_g
      simpa only [zero_add, sub_add_cancel] using ht_first.add ht_second
    exact tendsto_nhds_unique (htend_lhs.congr h_eq_n) htend_rhs
  have hpair_full : ∀ (ω : MetricForm1 E) {L : ℝ}, 0 < L →
      T ω = (1 / L) * ∫ w,
        riemannStieltjesIntegral (fun t ↦ ω.f (curveOfTraj w t))
          (fun t ↦ ω.π (curveOfTraj w t)) 0 L ∂ηHat := fun ω {L} hL ↦ by
    let π_R : ℕ → E → ℝ := fun R x ↦ max (-(R : ℝ)) (min (R : ℝ) (ω.π x))
    have hπ_R_bl : ∀ R : ℕ, IsBoundedLip (π_R R) ∧ lipConst (π_R R) ≤ lipConst ω.π := fun R ↦ by
      have hlip : ∀ x y : E, |π_R R x - π_R R y| ≤ lipConst ω.π * dist x y := fun x y ↦ by
        dsimp only [π_R]
        refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
        exact abs_sub_le_lipConst_mul_dist ω.hπ x y
      have hsup : ∀ x : E, |π_R R x| ≤ (R : ℝ) := fun x ↦ by
        dsimp only [π_R]
        rw [abs_le]
        exact ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg R)) (min_le_left _ _)⟩
      exact ⟨⟨⟨lipConst ω.π, lipConst_nonneg ω.π, hlip⟩,
        (R : ℝ), Nat.cast_nonneg R, hsup⟩, lipConst_le (lipConst_nonneg ω.π) hlip⟩
    have h_eq_R : ∀ R : ℕ,
        T ⟨ω.f, ω.hf, π_R R, (hπ_R_bl R).1.isLip⟩ =
          (1 / L) * ∫ w, riemannStieltjesIntegral (fun t ↦ ω.f (curveOfTraj w t))
            (fun t ↦ π_R R (curveOfTraj w t)) 0 L ∂ηHat :=
      fun R ↦ hpair_bl ω.f (π_R R) ω.hf (hπ_R_bl R).1 hL
    have htend_lhs : Tendsto (fun R : ℕ ↦ T ⟨ω.f, ω.hf, π_R R, (hπ_R_bl R).1.isLip⟩)
        atTop (𝓝 (T ω)) :=
      T.continuous_of_tendsto ω.f ω.hf π_R (fun R ↦ (hπ_R_bl R).1.isLip) ω.π ω.hπ
        (lipConst ω.π) (fun R ↦ (hπ_R_bl R).2) fun x ↦
          tendsto_atTop_of_eventually_const (i₀ := ⌈|ω.π x|⌉₊) fun R hR ↦ by
            have hxR : |ω.π x| ≤ (R : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hR)
            rcases abs_le.mp hxR with ⟨h1, h2⟩
            dsimp only [π_R]
            rw [min_eq_right h2, max_eq_right h1]
    have htend_rhs : Tendsto (fun R : ℕ ↦
        (1 / L) * ∫ w, riemannStieltjesIntegral (fun t ↦ ω.f (curveOfTraj w t))
          (fun t ↦ π_R R (curveOfTraj w t)) 0 L ∂ηHat)
        atTop (𝓝 ((1 / L) * ∫ w, riemannStieltjesIntegral (fun t ↦ ω.f (curveOfTraj w t))
          (fun t ↦ ω.π (curveOfTraj w t)) 0 L ∂ηHat)) := by
      refine Tendsto.const_mul (1 / L) <|
        tendsto_integral_of_dominated_convergence
          (fun _ ↦ supNorm ω.f * lipConst ω.π * L)
          (fun R ↦ (measurable_rs_of_measurable_curve hcurve_lip hcurve_meas
            ω.hf.isLip (hπ_R_bl R).1.isLip hL.le).aestronglyMeasurable)
          (integrable_const _)
          (fun R ↦ Eventually.of_forall fun w ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_riemannStieltjesIntegral_le_of_lipschitzOn hL.le
              (M := supNorm ω.f) (L_F := lipConst ω.f) (K := lipConst ω.π)
              (fun t _ ↦ ω.hf.abs_le_supNorm _)
              (fun s _ t _ ↦ (abs_sub_le_lipConst_mul_dist ω.hf.isLip _ _).trans
                (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _)))
              (fun s _ t _ ↦ ((abs_sub_le_lipConst_mul_dist (hπ_R_bl R).1.isLip _ _).trans
                (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _))).trans
                (mul_le_mul_of_nonneg_right (hπ_R_bl R).2 (abs_nonneg _)))).trans_eq (by ring))
          (Eventually.of_forall fun w ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
            ⟨⌈|ω.π (curveOfTraj w 0)| + lipConst ω.π * L⌉₊, fun R hR ↦ by
              refine (riemannStieltjesIntegral_congr (fun _ _ ↦ rfl) (fun t ht ↦ ?_)).symm
              have h_abs_t : |ω.π (curveOfTraj w t)| ≤ (R : ℝ) := by
                have hd : dist (curveOfTraj w t) (curveOfTraj w 0) ≤ L :=
                  (hcurve_lip w t 0).trans (by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2)
                have hdiff := (abs_sub_le_lipConst_mul_dist ω.hπ
                  (curveOfTraj w t) (curveOfTraj w 0)).trans
                  (mul_le_mul_of_nonneg_left hd (lipConst_nonneg ω.π))
                have hceil : |ω.π (curveOfTraj w 0)| + lipConst ω.π * L ≤ (R : ℝ) :=
                  (Nat.le_ceil _).trans (Nat.cast_le.mpr hR)
                linarith [abs_sub_abs_le_abs_sub (ω.π (curveOfTraj w t)) (ω.π (curveOfTraj w 0))]
              rcases abs_le.mp h_abs_t with ⟨h1, h2⟩
              dsimp only [π_R]
              rw [min_eq_right h2, max_eq_right h1]⟩))
    exact tendsto_nhds_unique (htend_lhs.congr h_eq_R) htend_rhs
  -- Step 4: Admissible mass saturation, exact unit mass of ηHat, and curve projection family
  have happrox : ∀ m : ℕ, ∃ (ω : ℕ → MetricForm1 E) (N : ℕ), IsAdmissibleMassSeq ω ∧
      1 - 1 / ((m : ℝ) + 1) ≤ ∑ p ∈ Finset.range N, |T (ω p)| := fun m ↦
    exists_admissible_finset_ge_local
      (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
      (by rw [hM]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
  let ωSeq : ℕ → ℕ → MetricForm1 E := fun m ↦ (happrox m).choose
  let NSeq : ℕ → ℕ := fun m ↦ (happrox m).choose_spec.choose
  have hωSeq_adm : ∀ m, IsAdmissibleMassSeq (ωSeq m) :=
    fun m ↦ (happrox m).choose_spec.choose_spec.1
  have hωSeq_ge : ∀ m : ℕ, 1 - 1 / ((m : ℝ) + 1) ≤
      ∑ p ∈ Finset.range (NSeq m), |T (ωSeq m p)| :=
    fun m ↦ (happrox m).choose_spec.choose_spec.2
  let gAdm : ℝ → ℕ → CoordLipTrajectory → ℝ := fun L m w ↦
    ∑ p ∈ Finset.range (NSeq m),
      |riemannStieltjesIntegral (fun t ↦ (ωSeq m p).f (curveOfTraj w t))
        (fun t ↦ (ωSeq m p).π (curveOfTraj w t)) 0 L|
  have hgAdm_meas : ∀ {L : ℝ}, 0 ≤ L → ∀ m : ℕ, Measurable (gAdm L m) := fun {L} hL m ↦
    Finset.measurable_sum (Finset.range (NSeq m)) fun p _ ↦
      continuous_abs.measurable.comp (measurable_rs_of_measurable_curve hcurve_lip hcurve_meas
        (ωSeq m p).hf.isLip (ωSeq m p).hπ hL)
  have hgAdm_le_var : ∀ {L : ℝ}, 0 ≤ L → ∀ (m : ℕ) (w : CoordLipTrajectory),
      gAdm L m w ≤ (eVariationOn (curveOfTraj w) (Icc 0 L)).toReal := fun {L} hL m w ↦
    sum_abs_rs_le_toReal_eVariationOn (hcurve_lip w) hL (hωSeq_adm m) (NSeq m)
  have hvar_le_L : ∀ {L : ℝ}, 0 ≤ L → ∀ w : CoordLipTrajectory,
      (eVariationOn (curveOfTraj w) (Icc 0 L)).toReal ≤ L := fun {L} hL w ↦ by
    have h1 := eVariationOn_Icc_le_of_oneLip (hcurve_lip w) 0 L
    rw [sub_zero] at h1
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal hL)
  let gSup : ℝ → CoordLipTrajectory → ℝ := fun L w ↦
    (⨆ m : ℕ, ENNReal.ofReal (gAdm L m w)).toReal
  have hgSup_meas : ∀ {L : ℝ}, 0 ≤ L → Measurable (gSup L) := fun {L} hL ↦
    (Measurable.iSup fun m ↦ (hgAdm_meas hL m).ennreal_ofReal).ennreal_toReal
  have hgAdm_le_gSup : ∀ {L : ℝ}, 0 ≤ L → ∀ (m : ℕ) (w : CoordLipTrajectory),
      gAdm L m w ≤ gSup L w := fun {L} hL m w ↦ by
    have htop : (⨆ k : ℕ, ENNReal.ofReal (gAdm L k w)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun k ↦
        ENNReal.ofReal_le_ofReal ((hgAdm_le_var hL k w).trans (hvar_le_L hL w)))
    have hle := ENNReal.toReal_mono htop (le_iSup (fun k ↦ ENNReal.ofReal (gAdm L k w)) m)
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hle
  have hgSup_le_var : ∀ {L : ℝ}, 0 ≤ L → ∀ w : CoordLipTrajectory,
      gSup L w ≤ (eVariationOn (curveOfTraj w) (Icc 0 L)).toReal := fun {L} hL w ↦ by
    have hle : (⨆ m : ℕ, ENNReal.ofReal (gAdm L m w)) ≤
        ENNReal.ofReal (eVariationOn (curveOfTraj w) (Icc 0 L)).toReal :=
      iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (hgAdm_le_var hL m w)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal ENNReal.toReal_nonneg)
  have hgSup_nonneg : ∀ L w, 0 ≤ gSup L w := fun _ _ ↦ ENNReal.toReal_nonneg
  have h_int_gSup_ge : ∀ {L : ℝ}, 0 < L → L ≤ ∫ w, gSup L w ∂ηHat := fun {L} hL ↦ by
    have hgSup_int : Integrable (gSup L) ηHat :=
      Integrable.of_bound (hgSup_meas hL.le).aestronglyMeasurable L
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hgSup_nonneg L w)]
          exact (hgSup_le_var hL.le w).trans (hvar_le_L hL.le w))
    have h_m : ∀ m : ℕ, L * (1 - 1 / ((m : ℝ) + 1)) ≤ ∫ w, gSup L w ∂ηHat := fun m ↦ by
      have hp_int : ∀ p, Integrable (fun w ↦
          riemannStieltjesIntegral (fun t ↦ (ωSeq m p).f (curveOfTraj w t))
            (fun t ↦ (ωSeq m p).π (curveOfTraj w t)) 0 L) ηHat := fun p ↦
        Integrable.of_bound
          (measurable_rs_of_measurable_curve hcurve_lip hcurve_meas
            (ωSeq m p).hf.isLip (ωSeq m p).hπ hL.le).aestronglyMeasurable
          (supNorm (ωSeq m p).f * lipConst (ωSeq m p).π * L)
          (Eventually.of_forall fun w ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_riemannStieltjesIntegral_le_of_lipschitzOn hL.le
              (M := supNorm (ωSeq m p).f) (L_F := lipConst (ωSeq m p).f)
              (K := lipConst (ωSeq m p).π)
              (fun t _ ↦ (ωSeq m p).hf.abs_le_supNorm _)
              (fun s _ t _ ↦ (abs_sub_le_lipConst_mul_dist (ωSeq m p).hf.isLip _ _).trans
                (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _)))
              (fun s _ t _ ↦ (abs_sub_le_lipConst_mul_dist (ωSeq m p).hπ _ _).trans
                (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _)))).trans_eq
              (by ring))
      calc L * (1 - 1 / ((m : ℝ) + 1))
          ≤ L * ∑ p ∈ Finset.range (NSeq m), |T (ωSeq m p)| :=
            mul_le_mul_of_nonneg_left (hωSeq_ge m) hL.le
        _ = ∑ p ∈ Finset.range (NSeq m),
              |∫ w, riemannStieltjesIntegral (fun t ↦ (ωSeq m p).f (curveOfTraj w t))
                (fun t ↦ (ωSeq m p).π (curveOfTraj w t)) 0 L ∂ηHat| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [hpair_full (ωSeq m p) hL, abs_mul, abs_of_pos (one_div_pos.mpr hL)]
            field_simp [hL.ne']
        _ ≤ ∑ p ∈ Finset.range (NSeq m),
              ∫ w, |riemannStieltjesIntegral (fun t ↦ (ωSeq m p).f (curveOfTraj w t))
                (fun t ↦ (ωSeq m p).π (curveOfTraj w t)) 0 L| ∂ηHat :=
            Finset.sum_le_sum fun p _ ↦ abs_integral_le_integral_abs
        _ = ∫ w, gAdm L m w ∂ηHat :=
            (integral_sum_range (NSeq m) fun p ↦
              by simpa only [Real.norm_eq_abs] using (hp_int p).norm).symm
        _ ≤ ∫ w, gSup L w ∂ηHat :=
            integral_mono
              (integrable_sum_range (NSeq m) fun p ↦
                by simpa only [Real.norm_eq_abs] using (hp_int p).norm)
              hgSup_int (hgAdm_le_gSup hL.le m)
    have htend_L : Tendsto (fun m : ℕ ↦ L * (1 - 1 / ((m : ℝ) + 1))) atTop (𝓝 L) := by
      have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul L
    exact le_of_tendsto_of_tendsto' htend_L tendsto_const_nhds h_m
  have hηHat_real_univ : ηHat.real univ = 1 := by
    have hle1 : ηHat.real univ ≤ 1 := hηHat_mass.trans_eq hM
    have hge1 : 1 ≤ ηHat.real univ := by
      have h1 := h_int_gSup_ge zero_lt_one
      have h2 : ∫ w, gSup 1 w ∂ηHat ≤ ∫ _ : CoordLipTrajectory, (1 : ℝ) ∂ηHat :=
        integral_mono
          (Integrable.of_bound (hgSup_meas zero_le_one).aestronglyMeasurable 1
            (Eventually.of_forall fun w ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hgSup_nonneg 1 w)]
              exact (hgSup_le_var zero_le_one w).trans (hvar_le_L zero_le_one w)))
          (integrable_const 1)
          (fun w ↦ (hgSup_le_var zero_le_one w).trans (hvar_le_L zero_le_one w))
      rw [integral_const, smul_eq_mul, mul_one] at h2
      exact h1.trans h2
    exact le_antisymm hle1 hge1
  have heTotal_one : T.eTotalMass = 1 := by
    rw [← ENNReal.ofReal_toReal T.eTotalMass_ne_top, ← MetricCurrent1.totalMass_def,
      hM, ENNReal.ofReal_one]
  have hηHat_univ : ηHat univ = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ηHat univ), ← Measure.real_def,
      hηHat_real_univ, ENNReal.ofReal_one]
  have hgSup_ae_eq : ∀ {L : ℝ}, 0 < L → ∀ᵐ w ∂ηHat, gSup L w = L := fun {L} hL ↦ by
    have hgSup_int : Integrable (gSup L) ηHat :=
      Integrable.of_bound (hgSup_meas hL.le).aestronglyMeasurable L
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hgSup_nonneg L w)]
          exact (hgSup_le_var hL.le w).trans (hvar_le_L hL.le w))
    have hdiff_nn : ∀ w, 0 ≤ L - gSup L w := fun w ↦
      sub_nonneg.mpr ((hgSup_le_var hL.le w).trans (hvar_le_L hL.le w))
    have hint_zero : ∫ w, (L - gSup L w) ∂ηHat = 0 := by
      rw [integral_sub (integrable_const L) hgSup_int, integral_const, smul_eq_mul,
        hηHat_real_univ, one_mul]
      have h_le : ∫ w, gSup L w ∂ηHat ≤ L := by
        have h := integral_mono hgSup_int (integrable_const L)
          (fun w ↦ (hgSup_le_var hL.le w).trans (hvar_le_L hL.le w))
        rwa [integral_const, smul_eq_mul, hηHat_real_univ, one_mul] at h
      linarith [h_int_gSup_ge hL]
    have hae0 := (integral_eq_zero_iff_of_nonneg hdiff_nn
      ((integrable_const L).sub hgSup_int)).mp hint_zero
    filter_upwards [hae0] with w hw
    linarith [show L - gSup L w = 0 from hw]
  let U_set : ℕ → Set CoordLipTrajectory := fun l ↦
    G₀ ∩ {w | gSup (l : ℝ) w = (l : ℝ)}
  have hU_meas : ∀ {l : ℕ}, 0 < l → MeasurableSet (U_set l) := fun {l} _ ↦
    hG₀_meas.inter (measurableSet_eq_fun (hgSup_meas (Nat.cast_nonneg l)) measurable_const)
  have hU_ae : ∀ {l : ℕ}, 0 < l → ∀ᵐ w ∂ηHat, w ∈ U_set l := fun {l} hl ↦
    hG₀_ae.and (hgSup_ae_eq (Nat.cast_pos.mpr hl))
  have hU_var : ∀ {l : ℕ} {w : CoordLipTrajectory}, 0 < l → w ∈ U_set l →
      (eVariationOn (curveOfTraj w) (Icc 0 (l : ℝ))).toReal = (l : ℝ) := fun {l w} _ hw ↦
    le_antisymm (hvar_le_L (Nat.cast_nonneg l) w)
      (hw.2.symm.trans_le (hgSup_le_var (Nat.cast_nonneg l) w))
  let proj : ℕ → CoordLipTrajectory → ArcLengthCurve E := fun l w ↦
    if hl : 0 < l then
      if hw : w ∈ U_set l then
        mkClampedArcCurve (curveOfTraj w) (hcurve_lip w) (l : ℝ) (Nat.cast_nonneg l)
          (hU_var hl hw)
      else ArcLengthCurve.const (curveOfTraj w 0)
    else ArcLengthCurve.const (curveOfTraj w 0)
  have hproj_meas : ∀ l : ℕ, Measurable (proj l) := fun l ↦ by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have hlen0 : (fun w : CoordLipTrajectory ↦ (proj 0 w).length) = fun _ ↦ 0 := by
        ext w; simp [proj]
      refine ArcLengthCurve.measurable_toArcLengthCurve
        (by rw [hlen0]; exact measurable_const) fun q ↦ ?_
      have heq : (fun w : CoordLipTrajectory ↦ proj 0 w (q : ℝ)) = fun w ↦ curveOfTraj w 0 := by
        ext w; simp [proj]
      rw [heq]; exact hcurve_meas 0
    · refine ArcLengthCurve.measurable_toArcLengthCurve ?_ fun q ↦ ?_
      · have heq : (fun w : CoordLipTrajectory ↦ (proj l w).length) =
            fun w ↦ if w ∈ U_set l then (l : ℝ) else 0 := by
          ext w
          by_cases hw : w ∈ U_set l <;> simp [proj, hl, hw]
        rw [heq]
        exact Measurable.ite (hU_meas hl) measurable_const measurable_const
      · have heq : (fun w : CoordLipTrajectory ↦ proj l w (q : ℝ)) =
            fun w ↦ if w ∈ U_set l then curveOfTraj w (max 0 (min (q : ℝ) (l : ℝ)))
              else curveOfTraj w 0 := by
          ext w
          by_cases hw : w ∈ U_set l <;> simp [proj, hl, hw]
        rw [heq]
        exact Measurable.ite (hU_meas hl) (hcurve_meas _) (hcurve_meas 0)
  let η : ℕ → Measure (ArcLengthCurve E) :=
    fun l ↦ if 0 < l then Measure.map (proj l) ηHat else 0
  -- Step 5: Identify the start/end marginal bar_μ with T.massMeasure
  let bar_μ : Measure E := Measure.map (fun w ↦ curveOfTraj w 0) ηHat
  have hbar_fin : IsFiniteMeasure bar_μ := Measure.isFiniteMeasure_map ηHat _
  have hbar_shift_int : ∀ (t : ℝ) {h : E → ℝ}, IsBoundedLip h →
      ∫ w, h (curveOfTraj w t) ∂ηHat = ∫ x, h x ∂bar_μ := fun t {h} hh ↦ by
    have hae_shift : ∀ᵐ w ∂ηHat, shiftTraj t w ∈ G₀ := by
      rw [ae_iff]
      have hpre : {w | shiftTraj t w ∉ G₀} = (shiftTraj t) ⁻¹' G₀ᶜ := rfl
      rw [hpre, ← Measure.map_apply (continuous_shiftTraj t).measurable hG₀_meas.compl,
        hηHat_shift t]
      exact hG₀_compl_null
    have hcongr : ∫ w, h (curveOfTraj w t) ∂ηHat =
        ∫ w, h (curveOfTraj (shiftTraj t w) 0) ∂ηHat := by
      refine integral_congr_ae ?_
      filter_upwards [hG₀_ae, hae_shift] with w hw hsw
      rw [hcurve_shift hw hsw 0, zero_add]
    have hmap : ∫ w, h (curveOfTraj w 0) ∂(Measure.map (shiftTraj t) ηHat) =
        ∫ w, h (curveOfTraj (shiftTraj t w) 0) ∂ηHat :=
      integral_map (continuous_shiftTraj t).measurable.aemeasurable
        (hh.continuous.measurable.comp (hcurve_meas 0)).aestronglyMeasurable
    rw [hηHat_shift t] at hmap
    rw [hcongr, ← hmap, integral_map (hcurve_meas 0).aemeasurable
      hh.continuous.aestronglyMeasurable]
  have hbar_dom : IsMassDominatingMeasure1 T bar_μ := by
    refine ⟨hbar_fin, fun ω ↦ ?_⟩
    have h_abs_f : IsBoundedLip (fun x ↦ |ω.f x|) :=
      ⟨ω.hf.isLip.abs, supNorm ω.f, supNorm_nonneg ω.f, fun x ↦ by
        rw [abs_abs]; exact ω.hf.abs_le_supNorm x⟩
    let C_ω : ℝ := lipConst ω.f * lipConst ω.π
    have h_m : ∀ m : ℕ, |T ω| ≤ lipConst ω.π * (∫ x, |ω.f x| ∂bar_μ) +
        C_ω * (1 / ((m : ℝ) + 1)) := fun m ↦ by
      let M : ℕ := m + 1
      have hM_pos : 0 < M := Nat.succ_pos m
      have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      let grid : ℕ → ℝ := uniformGridPt 0 1 M
      have hpt_le : ∀ w : CoordLipTrajectory,
          |riemannStieltjesIntegral (fun t ↦ ω.f (curveOfTraj w t))
            (fun t ↦ ω.π (curveOfTraj w t)) 0 1| ≤
          (lipConst ω.π / (M : ℝ)) * (∑ j ∈ Finset.range M, |ω.f (curveOfTraj w (grid j))|) +
            C_ω * (1 / ((m : ℝ) + 1)) := fun w ↦ by
        let S_w : ℝ := ∑ j ∈ Finset.range M, ω.f (curveOfTraj w (grid j)) *
          (ω.π (curveOfTraj w (grid (j + 1))) - ω.π (curveOfTraj w (grid j)))
        have hrs := abs_riemannStieltjesIntegral_sub_sum_le zero_le_one hM_pos
          (L_F := lipConst ω.f) (K := lipConst ω.π)
          (fun s _ t _ ↦ (abs_sub_le_lipConst_mul_dist ω.hf.isLip _ _).trans
            (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _)))
          (fun s _ t _ ↦ (abs_sub_le_lipConst_mul_dist ω.hπ _ _).trans
            (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _)))
          grid (fun j _ ↦ ⟨le_rfl, monotone_uniformGridPt zero_le_one M (Nat.le_succ j)⟩)
        have hS_le : |S_w| ≤ (lipConst ω.π / (M : ℝ)) *
            ∑ j ∈ Finset.range M, |ω.f (curveOfTraj w (grid j))| := by
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, mul_comm (lipConst ω.π / (M : ℝ))]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hstep : grid (j + 1) - grid j = 1 / (M : ℝ) := by
            simpa [grid] using uniformGridPt_succ_sub 0 1 M j
          have hd : dist (curveOfTraj w (grid (j + 1))) (curveOfTraj w (grid j)) ≤ 1 / (M : ℝ) :=
            (hcurve_lip w _ _).trans (by rw [hstep, abs_of_pos (one_div_pos.mpr hM_r)])
          exact ((abs_sub_le_lipConst_mul_dist ω.hπ _ _).trans
            (mul_le_mul_of_nonneg_left hd (lipConst_nonneg ω.π))).trans_eq (by ring)
        have hM_cast : (M : ℝ) = (m : ℝ) + 1 := by dsimp [M]; push_cast; rfl
        have hrs' : |riemannStieltjesIntegral (fun t ↦ ω.f (curveOfTraj w t))
            (fun t ↦ ω.π (curveOfTraj w t)) 0 1 - S_w| ≤ C_ω * (1 / ((m : ℝ) + 1)) := by
          refine hrs.trans_eq ?_
          rw [hM_cast]; dsimp [C_ω]; ring
        linarith [abs_sub_abs_le_abs_sub
          (riemannStieltjesIntegral (fun t ↦ ω.f (curveOfTraj w t))
            (fun t ↦ ω.π (curveOfTraj w t)) 0 1) S_w]
      have hrs_int : Integrable (fun w ↦
          |riemannStieltjesIntegral (fun t ↦ ω.f (curveOfTraj w t))
            (fun t ↦ ω.π (curveOfTraj w t)) 0 1|) ηHat :=
        Integrable.of_bound
          (continuous_abs.measurable.comp (measurable_rs_of_measurable_curve hcurve_lip hcurve_meas
            ω.hf.isLip ω.hπ zero_le_one)).aestronglyMeasurable
          (supNorm ω.f * lipConst ω.π)
          (Eventually.of_forall fun w ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            exact (abs_riemannStieltjesIntegral_le_of_lipschitzOn zero_le_one
              (M := supNorm ω.f) (L_F := lipConst ω.f) (K := lipConst ω.π)
              (fun t _ ↦ ω.hf.abs_le_supNorm _)
              (fun s _ t _ ↦ (abs_sub_le_lipConst_mul_dist ω.hf.isLip _ _).trans
                (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _)))
              (fun s _ t _ ↦ (abs_sub_le_lipConst_mul_dist ω.hπ _ _).trans
                (mul_le_mul_of_nonneg_left (hcurve_lip w s t) (lipConst_nonneg _)))).trans_eq
              (by ring))
      have hgrid_int : ∀ j, Integrable (fun w ↦ |ω.f (curveOfTraj w (grid j))|) ηHat := fun j ↦
        Integrable.of_bound
          (h_abs_f.continuous.measurable.comp (hcurve_meas (grid j))).aestronglyMeasurable
          (supNorm ω.f)
          (Eventually.of_forall fun w ↦ by
            rw [Real.norm_eq_abs, abs_abs]; exact ω.hf.abs_le_supNorm _)
      have hT1 := hpair_full ω zero_lt_one
      rw [one_div_one, one_mul] at hT1
      calc |T ω|
          ≤ ∫ w, |riemannStieltjesIntegral (fun t ↦ ω.f (curveOfTraj w t))
              (fun t ↦ ω.π (curveOfTraj w t)) 0 1| ∂ηHat := by
            rw [hT1]; exact abs_integral_le_integral_abs
        _ ≤ ∫ w, ((lipConst ω.π / (M : ℝ)) *
              (∑ j ∈ Finset.range M, |ω.f (curveOfTraj w (grid j))|) +
                C_ω * (1 / ((m : ℝ) + 1))) ∂ηHat :=
            integral_mono hrs_int
              (((integrable_sum_range M hgrid_int).const_mul _).add
                (integrable_const _)) hpt_le
        _ = lipConst ω.π * (∫ x, |ω.f x| ∂bar_μ) + C_ω * (1 / ((m : ℝ) + 1)) := by
            rw [integral_add
              ((integrable_sum_range M hgrid_int).const_mul _) (integrable_const _),
              integral_const_mul, integral_sum_range M hgrid_int,
              integral_const, smul_eq_mul, hηHat_real_univ, one_mul]
            congr 1
            have hsum_eq : (∑ j ∈ Finset.range M, ∫ w, |ω.f (curveOfTraj w (grid j))| ∂ηHat) =
                (M : ℝ) * ∫ x, |ω.f x| ∂bar_μ := by
              simp_rw [hbar_shift_int _ h_abs_f]
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [hsum_eq]
            field_simp [hM_r.ne']
    have htend_m : Tendsto (fun m : ℕ ↦ lipConst ω.π * (∫ x, |ω.f x| ∂bar_μ) +
        C_ω * (1 / ((m : ℝ) + 1))) atTop (𝓝 (lipConst ω.π * ∫ x, |ω.f x| ∂bar_μ)) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := lipConst ω.π * ∫ x, |ω.f x| ∂bar_μ)).add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C_ω)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend_m h_m
  have hbar_eq_massMeasure : bar_μ = T.massMeasure := by
    refine le_antisymm ?_ (T.massMeasure_le_of_isMassDominatingMeasure1 hbar_dom)
    refine le_sInf fun μ hμ ↦ ?_
    have := hμ.1
    have h_int_dom : ∀ {φ : E → ℝ}, IsBoundedLip φ → (∀ x, 0 ≤ φ x) →
        ∫ x, φ x ∂bar_μ ≤ ∫ x, φ x ∂μ := fun {φ} hφ hφ_nn ↦ by
      let Φ_n : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ :=
        fun n ↦ mcShaneFin E (n + 1) (Nat.succ_pos n) φ
      have hΦ_n : ∀ n, IsBoundedLip (Φ_n n) ∧ supNorm (Φ_n n) ≤ supNorm φ ∧
          (∀ u, 0 ≤ Φ_n n u) := fun n ↦ by
        have hm := isBoundedLip_mcShaneFin E (n + 1) (Nat.succ_pos n) φ
        exact ⟨hm.1, hm.2.2.1, hm.2.2.2 hφ_nn⟩
      have h_step_n : ∀ n : ℕ,
          ∫ w, Φ_n n (evalFin (n + 1) 0 w) ∂ηHat ≤
            ∫ x, Φ_n n (kuratowskiFin E (n + 1) x) ∂μ :=
        fun n ↦ hηHat_dom 0 (n + 1) (Nat.succ_pos n) μ hμ (Φ_n n) (hΦ_n n).1 (hΦ_n n).2.2
      have htend_l : Tendsto (fun n : ℕ ↦ ∫ w, Φ_n n (evalFin (n + 1) 0 w) ∂ηHat)
          atTop (𝓝 (∫ x, φ x ∂bar_μ)) := by
        rw [integral_map (hcurve_meas 0).aemeasurable hφ.continuous.aestronglyMeasurable]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ supNorm φ)
          (fun n ↦ ((hΦ_n n).1.continuous.comp ((continuous_evalFin (n + 1)).comp
            ((continuous_const (y := (0 : ℝ))).prodMk continuous_id))).aestronglyMeasurable)
          (integrable_const _)
          (fun n ↦ Eventually.of_forall fun w ↦ by
            rw [Real.norm_eq_abs]; exact ((hΦ_n n).1.abs_le_supNorm _).trans (hΦ_n n).2.1)
          (hG₀_ae.mono fun w hw ↦ by
            have ht := tendsto_mcShaneFin_kuratowskiFin E hφ (curveOfTraj w 0)
            refine ht.congr fun n ↦ ?_
            dsimp only [Φ_n]
            rw [hcurve_fin hw (n + 1) 0])
      have htend_r : Tendsto (fun n : ℕ ↦ ∫ x, Φ_n n (kuratowskiFin E (n + 1) x) ∂μ)
          atTop (𝓝 (∫ x, φ x ∂μ)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ supNorm φ)
          (fun n ↦ ((hΦ_n n).1.continuous.comp
            (continuous_kuratowskiFin E (n + 1))).aestronglyMeasurable)
          (integrable_const _)
          (fun n ↦ Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]; exact ((hΦ_n n).1.abs_le_supNorm _).trans (hΦ_n n).2.1)
          (Eventually.of_forall fun x ↦ tendsto_mcShaneFin_kuratowskiFin E hφ x)
      exact le_of_tendsto_of_tendsto htend_l htend_r (Eventually.of_forall h_step_n)
    have hcompact : ∀ C : Set E, IsCompact C → bar_μ C ≤ μ C := fun C hC ↦ by
      rcases C.eq_empty_or_nonempty with rfl | hCne
      · simp
      · let g_n : ℕ → E → ℝ := fun n x ↦ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x C)
        have hgn_le1 : ∀ n x, g_n n x ≤ 1 := fun n x ↦ by
          have hnn : 0 ≤ ((n : ℝ) + 1) * Metric.infDist x C :=
            mul_nonneg (by positivity) Metric.infDist_nonneg
          exact max_le zero_le_one (by linarith)
        have hgn_bl : ∀ n : ℕ, IsBoundedLip (g_n n) := fun n ↦ by
          have hinf : IsLip (fun x : E ↦ Metric.infDist x C) :=
            ⟨1, zero_le_one, fun x y ↦ by
              simpa [Real.dist_eq, one_mul] using (Metric.lipschitz_infDist_pt C).dist_le_mul x y⟩
          refine ⟨(isLip_const 0).max ((isLip_const 1).sub (hinf.smul ((n : ℝ) + 1))),
            1, zero_le_one, fun x ↦ ?_⟩
          rw [abs_of_nonneg (le_max_left 0 _)]; exact hgn_le1 n x
        have hconv : ∀ x : E, Tendsto (fun n ↦ g_n n x) atTop (𝓝 (C.indicator 1 x)) := fun x ↦ by
          by_cases hx : x ∈ C
          · rw [Set.indicator_of_mem hx, Pi.one_apply]
            refine tendsto_const_nhds.congr fun n ↦ ?_
            dsimp only [g_n]
            rw [Metric.infDist_zero_of_mem hx, mul_zero, sub_zero, max_eq_right zero_le_one]
          · rw [Set.indicator_of_notMem hx]
            have hpos : 0 < Metric.infDist x C := lt_of_le_of_ne Metric.infDist_nonneg
              (fun h0 ↦ hx ((hC.isClosed.mem_iff_infDist_zero hCne).mpr h0.symm))
            obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist x C)⁻¹
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
            have hge : 1 ≤ ((n : ℝ) + 1) * Metric.infDist x C := by
              rw [← div_le_iff₀ hpos, one_div]
              exact hN.le.trans (by exact_mod_cast hn.trans (Nat.le_succ n))
            dsimp only [g_n]
            exact max_eq_left (sub_nonpos.mpr hge)
        have hdom_tend : ∀ ν : Measure E, [IsFiniteMeasure ν] →
            Tendsto (fun n ↦ ∫ x, g_n n x ∂ν) atTop (𝓝 (ν.real C)) := fun ν _ ↦ by
          rw [← integral_indicator_one hC.measurableSet]
          exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun n ↦ (hgn_bl n).continuous.aestronglyMeasurable) (integrable_const 1)
            (fun n ↦ Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]; exact hgn_le1 n x)
            (Eventually.of_forall hconv)
        have hreal : bar_μ.real C ≤ μ.real C :=
          le_of_tendsto_of_tendsto (hdom_tend bar_μ) (hdom_tend μ)
            (Eventually.of_forall fun n ↦ h_int_dom (hgn_bl n) fun _ ↦ le_max_left 0 _)
        rw [← ENNReal.ofReal_toReal (measure_ne_top bar_μ C),
          ← ENNReal.ofReal_toReal (measure_ne_top μ C)]
        exact ENNReal.ofReal_le_ofReal hreal
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [hA.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top bar_μ A)]
    exact iSup₂_le fun C hCA ↦ iSup_le fun hC ↦ (hcompact C hC).trans (measure_mono hCA)
  -- Step 6: Verify all five Paolini-Stepanov family clauses for η
  refine ⟨η, fun l hl ↦ ?_, ?_⟩
  · have hη_eq : η l = Measure.map (proj l) ηHat := by simp only [η, hl, ↓reduceIte]
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [hη_eq, Measure.map_apply (hproj_meas l) MeasurableSet.univ, preimage_univ,
        hηHat_univ, heTotal_one]
    · intro ω
      have hmeas_ω : Measurable (fun γ : ArcLengthCurve E ↦ γ.toMetricCurrent1 ω) :=
        ArcLengthCurve.measurable_currentEval ω.hf.isLip ω.hπ
      rw [hη_eq, integral_map (hproj_meas l).aemeasurable hmeas_ω.aestronglyMeasurable,
        hpair_full ω (Nat.cast_pos.mpr hl), one_div]
      congr 1
      refine integral_congr_ae ((hU_ae hl).mono fun w hw ↦ ?_)
      dsimp only
      symm
      have hproj_eq : proj l w = mkClampedArcCurve (curveOfTraj w) (hcurve_lip w) (l : ℝ)
          (Nat.cast_nonneg l) (hU_var hl hw) := by simp only [proj, hl, hw, ↓reduceDIte]
      rw [hproj_eq, ArcLengthCurve.toMetricCurrent1_apply, ArcLengthCurve.currentEval_def,
        mkClampedArcCurve_length]
      exact riemannStieltjesIntegral_congr
        (fun t ht ↦ by
          dsimp only [Function.comp_apply]
          rw [mkClampedArcCurve_apply, min_eq_left ht.2, max_eq_right ht.1])
        (fun t ht ↦ by
          dsimp only [Function.comp_apply]
          rw [mkClampedArcCurve_apply, min_eq_left ht.2, max_eq_right ht.1])
    · rw [hη_eq, Measure.map_map ArcLengthCurve.measurable_startPt (hproj_meas l),
        ← hbar_eq_massMeasure]
      refine Measure.map_congr (Eventually.of_forall fun w ↦ ?_)
      dsimp only [Function.comp_apply]
      by_cases hw : w ∈ U_set l
      · have hproj_eq : proj l w = mkClampedArcCurve (curveOfTraj w) (hcurve_lip w) (l : ℝ)
            (Nat.cast_nonneg l) (hU_var hl hw) := by simp only [proj, hl, hw, ↓reduceDIte]
        rw [hproj_eq, ArcLengthCurve.startPt_def, mkClampedArcCurve_apply,
          min_eq_left (Nat.cast_nonneg l), max_self]
      · have hproj_eq : proj l w = ArcLengthCurve.const (curveOfTraj w 0) := by
          simp only [proj, hl, hw, ↓reduceDIte]
        rw [hproj_eq, ArcLengthCurve.startPt_const]
    · rw [hη_eq, Measure.map_map ArcLengthCurve.measurable_endPt (hproj_meas l),
        ← hbar_eq_massMeasure]
      have hae_shift_l : ∀ᵐ w ∂ηHat, shiftTraj (l : ℝ) w ∈ G₀ := by
        rw [ae_iff]
        have hpre : {w | shiftTraj (l : ℝ) w ∉ G₀} = (shiftTraj (l : ℝ)) ⁻¹' G₀ᶜ := rfl
        rw [hpre, ← Measure.map_apply (continuous_shiftTraj (l : ℝ)).measurable hG₀_meas.compl,
          hηHat_shift (l : ℝ)]
        exact hG₀_compl_null
      have hmap_end : Measure.map (ArcLengthCurve.endPt ∘ proj l) ηHat =
          Measure.map ((fun w ↦ curveOfTraj w 0) ∘ shiftTraj (l : ℝ)) ηHat := by
        refine Measure.map_congr ?_
        filter_upwards [hU_ae hl, hae_shift_l] with w hw hsw
        dsimp only [Function.comp_apply]
        have hproj_eq : proj l w = mkClampedArcCurve (curveOfTraj w) (hcurve_lip w) (l : ℝ)
            (Nat.cast_nonneg l) (hU_var hl hw) := by simp only [proj, hl, hw, ↓reduceDIte]
        rw [hproj_eq, ArcLengthCurve.endPt_def, mkClampedArcCurve_length, mkClampedArcCurve_apply,
          min_self, max_eq_right (Nat.cast_nonneg l), hcurve_shift hw.1 hsw 0, zero_add]
      rw [hmap_end, ← Measure.map_map (hcurve_meas 0) (continuous_shiftTraj (l : ℝ)).measurable,
        hηHat_shift (l : ℝ)]
    · let M_good : Set (ArcLengthCurve E) :=
        {γ | γ.length = (l : ℝ)} ∩
          ⋂ k : ℕ, ⋃ m : ℕ,
            {γ | (l : ℝ) - 1 / ((k : ℝ) + 1) ≤
              ∑ p ∈ Finset.range (NSeq m), |γ.toMetricCurrent1 (ωSeq m p)|}
      have hM_good_meas : MeasurableSet M_good :=
        (ArcLengthCurve.measurable_length (measurableSet_singleton (l : ℝ))).inter <|
          MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦
            measurableSet_le measurable_const
              (Finset.measurable_sum (Finset.range (NSeq m)) fun p _ ↦
                continuous_abs.measurable.comp
                  (ArcLengthCurve.measurable_currentEval (ωSeq m p).hf.isLip (ωSeq m p).hπ))
      have hM_good_ae : ∀ᵐ γ ∂(η l), γ ∈ M_good := by
        rw [hη_eq, ae_map_iff (p := (· ∈ M_good)) (hproj_meas l).aemeasurable hM_good_meas]
        filter_upwards [hU_ae hl] with w hw
        have hproj_eq : proj l w = mkClampedArcCurve (curveOfTraj w) (hcurve_lip w) (l : ℝ)
            (Nat.cast_nonneg l) (hU_var hl hw) := by simp only [proj, hl, hw, ↓reduceDIte]
        have hlen_w : (proj l w).length = (l : ℝ) := by rw [hproj_eq, mkClampedArcCurve_length]
        refine ⟨hlen_w, mem_iInter.mpr fun k ↦ ?_⟩
        have hlt_sup : ENNReal.ofReal ((l : ℝ) - 1 / ((k : ℝ) + 1)) <
            ⨆ m : ℕ, ENNReal.ofReal (gAdm (l : ℝ) m w) := by
          have htop : (⨆ m : ℕ, ENNReal.ofReal (gAdm (l : ℝ) m w)) ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun m ↦
              ENNReal.ofReal_le_ofReal
                ((hgAdm_le_var (Nat.cast_nonneg l) m w).trans (hvar_le_L (Nat.cast_nonneg l) w)))
          rw [← ENNReal.ofReal_toReal htop]
          change ENNReal.ofReal ((l : ℝ) - 1 / ((k : ℝ) + 1)) <
            ENNReal.ofReal (gSup (l : ℝ) w)
          rw [hw.2]
          have hpos_l : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
          exact (ENNReal.ofReal_lt_ofReal_iff hpos_l).mpr
            (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
        obtain ⟨m, hm_lt⟩ := lt_iSup_iff.mp hlt_sup
        refine mem_iUnion.mpr ⟨m, ?_⟩
        have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
        have hk_le1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have hg_le : (l : ℝ) - 1 / ((k : ℝ) + 1) ≤ gAdm (l : ℝ) m w := by
          have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_lt.le
          rwa [ENNReal.toReal_ofReal (by linarith),
            ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h
        have heval_eq : ∀ p, (proj l w).toMetricCurrent1 (ωSeq m p) =
            riemannStieltjesIntegral (fun t ↦ (ωSeq m p).f (curveOfTraj w t))
              (fun t ↦ (ωSeq m p).π (curveOfTraj w t)) 0 (l : ℝ) := fun p ↦ by
          rw [hproj_eq, ArcLengthCurve.toMetricCurrent1_apply, ArcLengthCurve.currentEval_def,
            mkClampedArcCurve_length]
          exact riemannStieltjesIntegral_congr
            (fun t ht ↦ by
              dsimp only [Function.comp_apply]
              rw [mkClampedArcCurve_apply, min_eq_left ht.2, max_eq_right ht.1])
            (fun t ht ↦ by
              dsimp only [Function.comp_apply]
              rw [mkClampedArcCurve_apply, min_eq_left ht.2, max_eq_right ht.1])
        change (l : ℝ) - 1 / ((k : ℝ) + 1) ≤
          ∑ p ∈ Finset.range (NSeq m), |(proj l w).toMetricCurrent1 (ωSeq m p)|
        simp_rw [heval_eq]
        exact hg_le
      filter_upwards [hM_good_ae] with γ ⟨hγ_len, hγ_inter⟩
      refine ⟨le_antisymm (γ.totalMass_toMetricCurrent1_le_length.trans_eq hγ_len) ?_, hγ_len⟩
      have h_le_k : ∀ k : ℕ, (l : ℝ) - 1 / ((k : ℝ) + 1) ≤ γ.toMetricCurrent1.totalMass :=
        fun k ↦ by
          obtain ⟨m, hm⟩ := mem_iUnion.mp (mem_iInter.mp hγ_inter k)
          have hsum := γ.toMetricCurrent1.summable_abs_eval_of_admissible (hωSeq_adm m)
          exact hm.trans ((hsum.sum_le_tsum (Finset.range (NSeq m)) fun _ _ ↦ abs_nonneg _).trans
            (γ.toMetricCurrent1.tsum_abs_eval_le_totalMass (hωSeq_adm m)))
      have htend_k : Tendsto (fun k : ℕ ↦ (l : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 (l : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (l : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact le_of_tendsto_of_tendsto' htend_k tendsto_const_nhds h_le_k
  · -- Unit subcurve marginals
    have hiter_shift : ∀ (j : ℕ) (w : CoordLipTrajectory),
        (shiftTraj 1)^[j] w = shiftTraj (j : ℝ) w := by
      intro j
      induction j with
      | zero =>
        intro w; apply Subtype.ext; ext ⟨k, q⟩
        rw [Function.iterate_zero_apply, Nat.cast_zero, shiftTraj_coe_apply, add_zero,
          evalCoord_coe_rat]
      | succ j ih =>
        intro w; apply Subtype.ext; ext ⟨k, q⟩
        rw [Function.iterate_succ_apply', ih w, shiftTraj_coe_apply, evalCoord_shiftTraj,
          shiftTraj_coe_apply, Nat.cast_add, Nat.cast_one]
        congr 1; ring
    have hmarginals := ArcLengthCurve.hasUnitSubcurveMarginals_of_shiftInvariant
      (continuous_shiftTraj 1).measurable (hηHat_shift 1) hproj_meas fun l hl j hj ↦ by
        have hae_shift_j : ∀ᵐ w ∂ηHat, shiftTraj (j : ℝ) w ∈ U_set 1 := by
          rw [ae_iff]
          have hpre : {w | shiftTraj (j : ℝ) w ∉ U_set 1} =
              (shiftTraj (j : ℝ)) ⁻¹' (U_set 1)ᶜ := rfl
          rw [hpre, ← Measure.map_apply (continuous_shiftTraj (j : ℝ)).measurable
            (hU_meas Nat.zero_lt_one).compl, hηHat_shift (j : ℝ)]
          exact ae_iff.mp (hU_ae Nat.zero_lt_one)
        filter_upwards [hU_ae hl, hae_shift_j] with w hw hsw
        rw [hiter_shift j w]
        have hproj_l : proj l w = mkClampedArcCurve (curveOfTraj w) (hcurve_lip w) (l : ℝ)
            (Nat.cast_nonneg l) (hU_var hl hw) := by simp only [proj, hl, hw, ↓reduceDIte]
        have hproj_1 : proj 1 (shiftTraj (j : ℝ) w) =
            mkClampedArcCurve (curveOfTraj (shiftTraj (j : ℝ) w))
              (hcurve_lip (shiftTraj (j : ℝ) w)) ((1 : ℕ) : ℝ) (Nat.cast_nonneg 1)
              (hU_var Nat.zero_lt_one hsw) := by
          simp only [proj, Nat.zero_lt_one, hsw, ↓reduceDIte]
        have hlen_l : (proj l w).length = (l : ℝ) := by rw [hproj_l, mkClampedArcCurve_length]
        have hlen_1 : (proj 1 (shiftTraj (j : ℝ) w)).length = 1 := by
          rw [hproj_1, mkClampedArcCurve_length, Nat.cast_one]
        have hj1_le : (j : ℝ) + 1 ≤ (proj l w).length := by
          rw [hlen_l]; exact_mod_cast Nat.succ_le_of_lt hj
        refine ArcLengthCurve.ext
          (by rw [(proj l w).unitSubcurve_length hj1_le, hlen_1]) fun s ↦ ?_
        rw [← ((proj l w).unitSubcurve j).apply_clamp s,
          ← (proj 1 (shiftTraj (j : ℝ) w)).apply_clamp s,
          (proj l w).unitSubcurve_length hj1_le, hlen_1]
        set u := max 0 (min s 1)
        have hu : u ∈ Icc (0 : ℝ) 1 :=
          ⟨le_max_left 0 _, max_le zero_le_one (min_le_right s 1)⟩
        rw [(proj l w).unitSubcurve_apply hj1_le hu]
        have hju : (j : ℝ) + u ∈ Icc (0 : ℝ) (l : ℝ) :=
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) j, hu.1],
            by rw [hlen_l] at hj1_le; linarith [hu.2]⟩
        have hl_app : proj l w ((j : ℝ) + u) = curveOfTraj w ((j : ℝ) + u) := by
          rw [hproj_l, mkClampedArcCurve_apply, min_eq_left hju.2, max_eq_right hju.1]
        have h1_app : proj 1 (shiftTraj (j : ℝ) w) u = curveOfTraj w ((j : ℝ) + u) := by
          rw [hproj_1, mkClampedArcCurve_apply, Nat.cast_one, min_eq_left hu.2, max_eq_right hu.1,
            hcurve_shift hw.1 hsw.1 u, add_comm]
        rw [hl_app, h1_app]
    intro l hl j hj
    have hηl : η l = Measure.map (proj l) ηHat := by simp only [η, hl, ↓reduceIte]
    have hη1 : η 1 = Measure.map (proj 1) ηHat := by simp only [η, Nat.zero_lt_one, ↓reduceIte]
    rw [hηl, hη1]
    exact hmarginals l hl j hj

end

end PaperLib.MeasureTheory

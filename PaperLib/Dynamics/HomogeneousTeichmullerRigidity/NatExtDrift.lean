module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyBackLimit
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Ergodic Negative Drift, Natural-Extension Topology, and Kernel Directions

This module provides the ergodic, topological, and measurable-selection infrastructure used by
`LyapunovGap` to prove the strict subadditive Lyapunov gap `θ_U < Λ_k`:

1. **Ergodic negative drift (`ErgodicDrift`)**: if `birkhoffSum T f n x → -∞` a.e. for an
   integrable observable `f` on a probability measure-preserving system `(X, T, μ)`, then
   `∫ f dμ < 0` (`integral_neg_of_ae_tendsto_atBot_birkhoffSum`).
2. **Polish topology and local cutoffs on the natural extension (`NatExtTopology`)**: equips
   `RvDiscrete`, `RvNatExtSpace`, and `RvNatExt` with Polish Borel topologies, establishes openness
   of first-return cylinders `rvCylOpen`, local continuity of `rvNatExtShift`, and distance-based
   continuous cutoffs (`exists_cutoff_rvCylCompact`, `continuous_cutoff_mul`).
3. **Measurable maximizing kernel directions (`MaxDirection`)**: selects measurable directions
   `Q_n y ∈ ker (P_fwd y).1` achieving `log ‖A_k^{(n)}(y) ∘L (Q_n y).1‖ ≥ U_n(y) - log 2`
   (`exists_measurable_ker_dir`). -/

@[expose] public section

universe u

open scoped InnerProductSpace BigOperators ENNReal NNReal BoundedContinuousFunction Matrix
open MeasureTheory Filter Topology ContinuousLinearMap InnerProductSpace Set Function

namespace Dynamics

/-! ### 1. Ergodic Negative Drift Lemma -/

section ErgodicDrift

private lemma birkhoffSum_succ'_eq {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    birkhoffSum T f (n + 1) x = f x + birkhoffSum T f n (T x) := by
  simp only [birkhoffSum, Finset.sum_range_succ', Function.iterate_zero, id_eq,
    Function.iterate_succ_apply, add_comm]

private lemma birkhoffSum_sub_eq {X : Type*} (T : X → X) (f g : X → ℝ) (n : ℕ) (x : X) :
    birkhoffSum T (fun y ↦ f y - g y) n x = birkhoffSum T f n x - birkhoffSum T g n x := by
  simp only [birkhoffSum, Finset.sum_sub_distrib]

private def birkhoffMaxFin {X : Type*} (T : X → X) (f : X → ℝ) : ℕ → X → ℝ
  | 0, _ => 0
  | n + 1, x => max (birkhoffMaxFin T f n x) (birkhoffSum T f (n + 1) x)

private lemma birkhoffMaxFin_nonneg {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    0 ≤ birkhoffMaxFin T f n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_max_of_le_left ih

private lemma monotone_birkhoffMaxFin {X : Type*} (T : X → X) (f : X → ℝ) (x : X) :
    Monotone (fun n ↦ birkhoffMaxFin T f n x) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private lemma measurable_birkhoffMaxFin {X : Type*} [MeasurableSpace X] {T : X → X}
    (hT : Measurable T) {f : X → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffMaxFin T f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hsum : Measurable (birkhoffSum T f (n + 1)) :=
      Finset.measurable_sum _ fun k _ ↦ hf.comp (hT.iterate k)
    exact ih.max hsum

private lemma birkhoffMaxFin_succ_bellman {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    birkhoffMaxFin T f (n + 1) x = max 0 (f x + birkhoffMaxFin T f n (T x)) := by
  induction n with
  | zero =>
    simp [birkhoffMaxFin, birkhoffSum_one_apply]
  | succ n ih =>
    change max (birkhoffMaxFin T f (n + 1) x) (birkhoffSum T f (n + 2) x) = _
    rw [ih, birkhoffSum_succ'_eq, max_assoc]
    congr 1
    exact max_add_add_left (f x) (birkhoffMaxFin T f n (T x)) (birkhoffSum T f (n + 1) (T x))

lemma ae_iterate_of_mp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, P (T^[n] x) := by
  rw [ae_all_iff]
  intro n
  induction n with
  | zero => simpa using hP
  | succ n ih =>
    have hstep : ∀ᵐ x ∂μ, P (T^[n] (T x)) := hT.quasiMeasurePreserving.ae ih
    filter_upwards [hstep] with x hx
    rwa [Function.iterate_succ_apply]

private lemma setIntegral_neg_of_lt_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {S : Set X} (hS : MeasurableSet S) {h : X → ℝ}
    (hh_meas : Measurable h) (hh_int : IntegrableOn h S μ)
    (hneg : ∀ x ∈ S, h x < 0) (hpos : 0 < μ S) :
    ∫ x in S, h x ∂μ < 0 := by
  let A : ℕ → Set X := fun k ↦ S ∩ {x | h x ≤ -(((k + 1 : ℕ) : ℝ)⁻¹)}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    hS.inter (measurableSet_le hh_meas measurable_const)
  have hcov : S = ⋃ k : ℕ, A k := by
    ext x
    simp only [Set.mem_iUnion, A, Set.mem_inter_iff, Set.mem_ofPred]
    constructor
    · intro hxS
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.mpr (hneg x hxS))
      refine ⟨k, hxS, ?_⟩
      rw [one_div] at hk
      push_cast
      linarith
    · rintro ⟨_, hxS, _⟩
      exact hxS
  have hex : ∃ k : ℕ, 0 < μ (A k) := by
    by_contra hall
    push Not at hall
    have hnull : ∀ k, μ (A k) = 0 := fun k ↦ nonpos_iff_eq_zero.mp (hall k)
    have hzero : μ S = 0 := by rw [hcov]; exact measure_iUnion_null hnull
    exact hpos.ne' hzero
  obtain ⟨k, hk_pos⟩ := hex
  set c : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  have hreal_pos : 0 < μ.real (A k) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hk_pos.ne' (measure_ne_top μ (A k))
  have hle : ∫ x in S, h x ∂μ ≤ ∫ x in S, (A k).indicator (fun _ ↦ -c) x ∂μ := by
    refine setIntegral_mono_on hh_int
      ((integrable_const (-c)).indicator (hA_meas k)).integrableOn hS fun x hxS ↦ ?_
    by_cases hxA : x ∈ A k
    · rw [Set.indicator_of_mem hxA]; exact hxA.2
    · rw [Set.indicator_of_notMem hxA]; exact (hneg x hxS).le
  have heval : ∫ x in S, (A k).indicator (fun _ ↦ -c) x ∂μ = -c * μ.real (A k) := by
    rw [setIntegral_indicator (hA_meas k), Set.inter_eq_right.mpr Set.inter_subset_left,
      setIntegral_const, smul_eq_mul, mul_comm]
  rw [heval] at hle
  have hprod_neg : -c * μ.real (A k) < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) hreal_pos
  exact lt_of_le_of_lt hle hprod_neg

private lemma integral_neg_of_ae_tendsto_atBot_measurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f μ)
    (hbot : ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffSum T f n x) atTop atBot) :
    ∫ x, f x ∂μ < 0 := by
  let Mfin : ℕ → X → ℝ := birkhoffMaxFin T f
  let Menn : X → ℝ≥0∞ := fun x ↦ ⨆ N : ℕ, ENNReal.ofReal (Mfin N x)
  let Minf : X → ℝ := fun x ↦ (Menn x).toReal
  have hMfin_meas : ∀ N, Measurable (Mfin N) := measurable_birkhoffMaxFin hT.measurable hf_meas
  have hMinf_meas : Measurable Minf := (Measurable.iSup fun N ↦
    ENNReal.measurable_ofReal.comp (hMfin_meas N)).ennreal_toReal
  have hMinf_nn : ∀ x, 0 ≤ Minf x := fun _ ↦ ENNReal.toReal_nonneg
  have hstab : ∀ x, Tendsto (fun n ↦ birkhoffSum T f n x) atTop atBot →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, Mfin N x = Minf x := by
    intro x hx
    obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atBot.mp hx 0).exists_forall_of_atTop
    have hconst : ∀ N ≥ N₀, Mfin N x = Mfin N₀ x := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        change max (Mfin k x) (birkhoffSum T f (k + 1) x) = Mfin N₀ x
        rw [ih, max_eq_left]
        exact (hN₀ (k + 1) (by omega)).trans (birkhoffMaxFin_nonneg T f N₀ x)
    have hsup : Menn x = ENNReal.ofReal (Mfin N₀ x) := by
      refine le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal ?_)
        (le_iSup (fun N ↦ ENNReal.ofReal (Mfin N x)) N₀)
      by_cases hle : N ≤ N₀
      · exact monotone_birkhoffMaxFin T f x hle
      · rw [hconst N (by omega)]
    have hminf_eq : Minf x = Mfin N₀ x := by
      dsimp only [Minf]
      rw [hsup, ENNReal.toReal_ofReal (birkhoffMaxFin_nonneg T f N₀ x)]
    exact ⟨N₀, fun N hN ↦ (hconst N hN).trans hminf_eq.symm⟩
  have hbell : ∀ᵐ x ∂μ, Minf x = max 0 (f x + Minf (T x)) := by
    filter_upwards [hbot, hT.quasiMeasurePreserving.ae hbot] with x hx hTx
    obtain ⟨N₁, hN₁⟩ := hstab x hx
    obtain ⟨N₂, hN₂⟩ := hstab (T x) hTx
    let N := max N₁ N₂
    have h1 : Mfin (N + 1) x = Minf x := hN₁ (N + 1) (by omega)
    have h2 : Mfin N (T x) = Minf (T x) := hN₂ N (le_max_right _ _)
    rw [← h1, ← h2]
    exact birkhoffMaxFin_succ_bellman T f N x
  let B : ℕ → Set X := fun R ↦
    {x | Minf x = 0 ∧ Minf (T x) ≤ (R : ℝ) ∧ f x + Minf (T x) < 0}
  have hB_meas : ∀ R, MeasurableSet (B R) := fun R ↦
    (measurableSet_eq_fun hMinf_meas measurable_const).inter
      ((measurableSet_le (hMinf_meas.comp hT.measurable) measurable_const).inter
        (measurableSet_lt (hf_meas.add (hMinf_meas.comp hT.measurable)) measurable_const))
  have hex_R : ∃ R : ℕ, 0 < μ (B R) := by
    by_contra hall
    push Not at hall
    have hnull_U : μ (⋃ R : ℕ, B R) = 0 :=
      measure_iUnion_null fun R ↦ nonpos_iff_eq_zero.mp (hall R)
    have hcob : ∀ᵐ x ∂μ, f x = Minf x - Minf (T x) := by
      filter_upwards [hbell, compl_mem_ae_iff.mpr hnull_U] with x hbx hxnot
      by_cases hx0 : Minf x = 0
      · obtain ⟨R, hR⟩ := exists_nat_ge (Minf (T x))
        have hnotB : x ∉ B R := fun hxB ↦ hxnot (Set.mem_iUnion.mpr ⟨R, hxB⟩)
        have hge : 0 ≤ f x + Minf (T x) := by
          by_contra hlt
          exact hnotB ⟨hx0, hR, not_le.mp hlt⟩
        have hle : f x + Minf (T x) ≤ 0 := by
          have := le_max_right 0 (f x + Minf (T x))
          rwa [← hbx, hx0] at this
        linarith
      · have heq : Minf x = f x + Minf (T x) := by
          by_contra hne
          have hle : f x + Minf (T x) ≤ 0 := by
            by_contra hgt
            exact hne (by rw [hbx, max_eq_right (not_le.mp hgt).le])
          rw [max_eq_left hle] at hbx
          exact hx0 hbx
        linarith
    have hae_inf : ∀ᵐ x ∂μ, Tendsto (fun n ↦ Minf (T^[n] x)) atTop atTop := by
      filter_upwards [ae_iterate_of_mp hT hcob, hbot] with x hcx hbx
      have htele : ∀ n, birkhoffSum T f n x = Minf x - Minf (T^[n] x) := by
        intro n
        induction n with
        | zero => simp [birkhoffSum_zero_apply]
        | succ n ih =>
          rw [birkhoffSum_succ_apply, ih, hcx n, Function.iterate_succ_apply']
          ring
      have hrew : (fun n ↦ Minf (T^[n] x)) = fun n ↦ Minf x - birkhoffSum T f n x := by
        funext n; linarith [htele n]
      rw [hrew]
      exact Filter.tendsto_atTop.mpr fun M ↦ by
        filter_upwards [Filter.tendsto_atBot.mp hbx (Minf x - M)] with n hn
        linarith
    have hcov_C : (Set.univ : Set X) = ⋃ C : ℕ, {x | Minf x ≤ (C : ℝ)} := by
      ext x; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred, true_iff]
      exact exists_nat_ge (Minf x)
    have hex_C : ∃ C : ℕ, 0 < μ {x | Minf x ≤ (C : ℝ)} := by
      by_contra hC
      push Not at hC
      have h0 : μ Set.univ = 0 := by
        rw [hcov_C]
        exact measure_iUnion_null fun C ↦ nonpos_iff_eq_zero.mp (hC C)
      rw [measure_univ] at h0
      exact one_ne_zero h0
    obtain ⟨C, hC_pos⟩ := hex_C
    let E : Set X := {x | Minf x ≤ (C : ℝ)}
    have hE_meas : MeasurableSet E := measurableSet_le hMinf_meas measurable_const
    let ind : ℕ → X → ℝ := fun n x ↦ E.indicator (fun _ ↦ (1 : ℝ)) (T^[n] x)
    have hind_int_eq : ∀ n, ∫ x, ind n x ∂μ = μ.real E := fun n ↦ by
      have hcomp : ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) (T^[n] x) ∂μ =
          ∫ y, E.indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
        rw [← integral_map (hT.measurable.iterate n).aemeasurable
          (measurable_const.indicator hE_meas).aestronglyMeasurable, (hT.iterate n).map_eq]
      dsimp only [ind]
      rw [hcomp, integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]
    have htend0 : Tendsto (fun n ↦ ∫ x, ind n x ∂μ) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _x, (0 : ℝ) ∂μ by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
        (integrable_const 1) ?_ ?_
      · intro n
        exact ((measurable_const.indicator hE_meas).comp
          (hT.measurable.iterate n)).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun x ↦ ?_
        dsimp only [ind]
        by_cases hx : T^[n] x ∈ E
        · rw [Set.indicator_of_mem hx, norm_one]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact zero_le_one
      · filter_upwards [hae_inf] with x hx
        classical
        have hex0 : ∃ N, ∀ n ≥ N, (C : ℝ) + 1 ≤ Minf (T^[n] x) :=
          (Filter.tendsto_atTop.mp hx ((C : ℝ) + 1)).exists_forall_of_atTop
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.find hex0) fun n hn ↦ ?_
        have hgt : (C : ℝ) + 1 ≤ Minf (T^[n] x) := Nat.find_spec hex0 n hn
        dsimp only [ind]
        exact Set.indicator_of_notMem (by simp only [E, Set.mem_ofPred]; linarith) _
    simp_rw [hind_int_eq] at htend0
    have hE0 : μ.real E = 0 := tendsto_nhds_unique tendsto_const_nhds htend0
    have hE_real_pos : 0 < μ.real E := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos hC_pos.ne' (measure_ne_top μ E)
    exact hE_real_pos.ne' hE0
  obtain ⟨R, hR_pos⟩ := hex_R
  have hBR_int : Integrable ((B R).indicator (fun x ↦ f x + Minf (T x))) μ := by
    refine Integrable.mono' (hf_int.norm.add (integrable_const (R : ℝ))) ?_ ?_
    · exact ((hf_meas.add (hMinf_meas.comp hT.measurable)).indicator
        (hB_meas R)).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ B R
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
        have h1 : |f x + Minf (T x)| ≤ |f x| + |Minf (T x)| := abs_add_le _ _
        have h2 : |Minf (T x)| = Minf (T x) := abs_of_nonneg (hMinf_nn _)
        rw [h2] at h1
        have h3 : Minf (T x) ≤ (R : ℝ) := hx.2.1
        change |f x + Minf (T x)| ≤ ‖f x‖ + (R : ℝ)
        rw [Real.norm_eq_abs]
        linarith
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact add_nonneg (norm_nonneg _) (Nat.cast_nonneg R)
  have hBR_neg : ∫ x, (B R).indicator (fun x ↦ f x + Minf (T x)) x ∂μ < 0 := by
    rw [integral_indicator (hB_meas R)]
    exact setIntegral_neg_of_lt_zero (hB_meas R)
      (hf_meas.add (hMinf_meas.comp hT.measurable))
      ((integrable_indicator_iff (hB_meas R)).mp hBR_int)
      (fun x hx ↦ hx.2.2) hR_pos
  have hle_K : ∀ K : ℕ, R ≤ K →
      ∫ x, f x ∂μ ≤ ∫ x, (B R).indicator (fun x ↦ f x + Minf (T x)) x ∂μ +
        ∫ x, {y | (K : ℝ) < Minf y}.indicator (fun y ↦ |f y|) x ∂μ := by
    intro K hRK
    let hK : X → ℝ := fun x ↦ min (Minf x) (K : ℝ)
    have hhK_meas : Measurable hK := hMinf_meas.min measurable_const
    have hhK_int : Integrable hK μ := by
      refine Integrable.mono' (integrable_const (K : ℝ)) hhK_meas.aestronglyMeasurable ?_
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hMinf_nn x) (Nat.cast_nonneg K))]
      exact min_le_right _ _
    have hhK_T_int : Integrable (fun x ↦ hK (T x)) μ :=
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hhK_int).comp_measurePreserving hT)
    have hdiff_zero : ∫ x, (hK x - hK (T x)) ∂μ = 0 := by
      rw [integral_sub hhK_int hhK_T_int]
      have hcomp : ∫ x, hK (T x) ∂μ = ∫ x, hK x ∂μ := by
        rw [← integral_map hT.measurable.aemeasurable hhK_meas.aestronglyMeasurable, hT.map_eq]
      rw [hcomp, sub_self]
    have hK_meas : MeasurableSet {y | (K : ℝ) < Minf y} :=
      measurableSet_lt measurable_const hMinf_meas
    have htail_int : Integrable ({y | (K : ℝ) < Minf y}.indicator (fun y ↦ |f y|)) μ :=
      (hf_int.abs).indicator hK_meas
    have hpw : ∀ᵐ x ∂μ, f x - (hK x - hK (T x)) ≤
        (B R).indicator (fun y ↦ f y + Minf (T y)) x +
          {y | (K : ℝ) < Minf y}.indicator (fun y ↦ |f y|) x := by
      filter_upwards [hbell] with x hbx
      by_cases hgt : (K : ℝ) < Minf x
      · have hnotB : x ∉ B R := fun hxB ↦ by
          have : (K : ℝ) < 0 := hxB.1 ▸ hgt
          linarith [Nat.cast_nonneg (α := ℝ) K]
        rw [Set.indicator_of_notMem hnotB, zero_add,
          Set.indicator_of_mem (show x ∈ {y | (K : ℝ) < Minf y} from hgt)]
        have hh1 : hK x = (K : ℝ) := min_eq_right hgt.le
        have hh2 : hK (T x) ≤ (K : ℝ) := min_le_right _ _
        have hf_le : f x ≤ |f x| := le_abs_self _
        linarith
      · have hle : Minf x ≤ (K : ℝ) := not_lt.mp hgt
        have hh1 : hK x = Minf x := min_eq_left hle
        rw [Set.indicator_of_notMem (show x ∉ {y | (K : ℝ) < Minf y} from hgt), add_zero]
        by_cases hx0 : Minf x = 0
        · have hh1' : hK x = 0 := hh1.trans hx0
          by_cases hxB : x ∈ B R
          · rw [Set.indicator_of_mem hxB]
            have hTle : Minf (T x) ≤ (K : ℝ) := hxB.2.1.trans (Nat.cast_le.mpr hRK)
            have hh2 : hK (T x) = Minf (T x) := min_eq_left hTle
            linarith
          · rw [Set.indicator_of_notMem hxB]
            have hsum_le : f x + Minf (T x) ≤ 0 := by
              have := le_max_right 0 (f x + Minf (T x))
              rwa [← hbx, hx0] at this
            have hh2 : hK (T x) ≤ Minf (T x) := min_le_left _ _
            linarith
        · have hnotB : x ∉ B R := fun hxB ↦ hx0 hxB.1
          rw [Set.indicator_of_notMem hnotB]
          have heq : Minf x = f x + Minf (T x) := by
            by_contra hne
            have hle0 : f x + Minf (T x) ≤ 0 := by
              by_contra hgt0
              exact hne (by rw [hbx, max_eq_right (not_le.mp hgt0).le])
            rw [max_eq_left hle0] at hbx
            exact hx0 hbx
          have hh2 : hK (T x) ≤ Minf (T x) := min_le_left _ _
          linarith
    have hsub_int : Integrable (fun x ↦ hK x - hK (T x)) μ := hhK_int.sub hhK_T_int
    calc ∫ x, f x ∂μ
        = ∫ x, (f x - (hK x - hK (T x))) ∂μ := by
          rw [integral_sub hf_int hsub_int, hdiff_zero, sub_zero]
      _ ≤ ∫ x, ((B R).indicator (fun y ↦ f y + Minf (T y)) x +
            {y | (K : ℝ) < Minf y}.indicator (fun y ↦ |f y|) x) ∂μ :=
          integral_mono_ae (hf_int.sub hsub_int) (hBR_int.add htail_int) hpw
      _ = ∫ x, (B R).indicator (fun y ↦ f y + Minf (T y)) x ∂μ +
            ∫ x, {y | (K : ℝ) < Minf y}.indicator (fun y ↦ |f y|) x ∂μ :=
          integral_add hBR_int htail_int
  have htail_tend : Tendsto
      (fun K : ℕ ↦ ∫ x, {y | (K : ℝ) < Minf y}.indicator (fun y ↦ |f y|) x ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _x, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |f x|) ?_ hf_int.abs ?_ ?_
    · intro K
      exact ((continuous_abs.measurable.comp hf_meas).indicator
        (measurableSet_lt measurable_const hMinf_meas)).aestronglyMeasurable
    · intro K
      refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : (K : ℝ) < Minf x
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_abs]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact abs_nonneg _
    · refine Eventually.of_forall fun x ↦ ?_
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge (Minf x)
      refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ ?_
      have hnot : ¬ (K : ℝ) < Minf x := not_lt.mpr (hK₀.trans (Nat.cast_le.mpr hK))
      exact Set.indicator_of_notMem hnot _
  have hlim_rhs : Tendsto (fun K : ℕ ↦
      ∫ x, (B R).indicator (fun y ↦ f y + Minf (T y)) x ∂μ +
        ∫ x, {y | (K : ℝ) < Minf y}.indicator (fun y ↦ |f y|) x ∂μ)
      atTop (𝓝 (∫ x, (B R).indicator (fun y ↦ f y + Minf (T y)) x ∂μ)) := by
    simpa using tendsto_const_nhds.add htail_tend
  have hfinal : ∫ x, f x ∂μ ≤ ∫ x, (B R).indicator (fun y ↦ f y + Minf (T y)) x ∂μ :=
    ge_of_tendsto hlim_rhs (eventually_atTop.mpr ⟨R, hle_K⟩)
  exact lt_of_le_of_lt hfinal hBR_neg

/-- **Ergodic Negative Drift Lemma**: if `f` is integrable on a probability measure-preserving
system `(X, T, μ)` and `birkhoffSum T f n x → -∞` for `μ`-a.e. `x`, then `∫ x, f x ∂μ < 0`. -/
theorem integral_neg_of_ae_tendsto_atBot_birkhoffSum {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Integrable f μ)
    (hbot : ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffSum T f n x) atTop atBot) :
    ∫ x, f x ∂μ < 0 := by
  let g : X → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g μ := hf.congr hfg
  have hbot_g : ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffSum T g n x) atTop atBot := by
    filter_upwards [hbot, ae_iterate_of_mp hT hfg] with x hbx heq
    have hsum_eq : ∀ n, birkhoffSum T f n x = birkhoffSum T g n x := fun n ↦
      Finset.sum_congr rfl fun k _ ↦ heq k
    simpa [hsum_eq] using hbx
  rw [integral_congr_ae hfg]
  exact integral_neg_of_ae_tendsto_atBot_measurable hT hg_meas hg_int hbot_g

end ErgodicDrift

/-! ### 2. Polish Topology, Open Cylinders, and Cutoffs on the Natural Extension -/

section NatExtTopology

instance instTopologicalSpaceRvDiscrete (α : Type*) : TopologicalSpace (RvDiscrete α) := ⊥

instance instDiscreteTopologyRvDiscrete (α : Type*) : DiscreteTopology (RvDiscrete α) :=
  ⟨rfl⟩

instance instBorelSpaceRvDiscrete (α : Type*) : BorelSpace (RvDiscrete α) :=
  ⟨le_antisymm (fun _ _ ↦ MeasurableSpace.measurableSet_generateFrom trivial) le_top⟩

instance instTopologicalSpaceRvNatExtSpace {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    (π : PermPair 𝒜) (γ₀ : List Bool) : ∀ n : ℕ, TopologicalSpace (RvNatExtSpace π γ₀ n)
  | 0 => inferInstance
  | _ + 1 => inferInstance

instance instBorelSpaceRvNatExtSpace {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    (π : PermPair 𝒜) (γ₀ : List Bool) : ∀ n : ℕ, BorelSpace (RvNatExtSpace π γ₀ n)
  | 0 => inferInstance
  | _ + 1 => inferInstance

instance instSecondCountableRvNatExtSpace {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    (π : PermPair 𝒜) (γ₀ : List Bool) : ∀ n : ℕ, SecondCountableTopology (RvNatExtSpace π γ₀ n)
  | 0 => inferInstance
  | _ + 1 => inferInstance

instance instCompletelyMetrizableRvNatExtSpace {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    (π : PermPair 𝒜) (γ₀ : List Bool) :
    ∀ n : ℕ, TopologicalSpace.IsCompletelyMetrizableSpace (RvNatExtSpace π γ₀ n)
  | 0 => ⟨⟨inferInstance, rfl, isClosed_closure.completeSpace_coe⟩⟩
  | _ + 1 => inferInstance

variable {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]

/-- First-return open cylinder `U_η ⊆ RvCylCompact π γ₀`. -/
def rvCylOpen (π : PermPair 𝒜) (γ₀ : List Bool) (η : FirstReturnWord π γ₀) :
    Set (RvCylCompact π γ₀) :=
  {y | y.1 ∈ rvSimplexCyl π (η.1 ++ γ₀)}

@[simp]
lemma mem_rvCylOpen {π : PermPair 𝒜} {γ₀ : List Bool} {η : FirstReturnWord π γ₀}
    {y : RvCylCompact π γ₀} :
    y ∈ rvCylOpen π γ₀ η ↔ y.1 ∈ rvSimplexCyl π (η.1 ++ γ₀) :=
  Iff.rfl

lemma isOpen_rvCylOpen {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (η : FirstReturnWord π γ₀) :
    IsOpen (rvCylOpen π γ₀ η) := by
  classical
  have heq : rvCylOpen π γ₀ η =
      ⋂ α : 𝒜, (fun y : RvCylCompact π γ₀ ↦ (rvPathMatRealInv (η.1 ++ γ₀) π *ᵥ y.1) α) ⁻¹'
        Set.Ioi 0 := by
    ext y
    simp only [rvCylOpen, Set.mem_ofPred, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi]
    have hyS : y.1 ∈ rvSimplex 𝒜 := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos y.2
    constructor
    · intro hy
      have hyc : y.1 ∈ rvCylinder π (η.1 ++ γ₀) := (rvSimplexCyl_def π (η.1 ++ γ₀) ▸ hy).2
      rw [rvCylinder_def] at hyc
      obtain ⟨z, hz_pos, hzy⟩ := hyc
      intro α
      have hinv : rvPathMatRealInv (η.1 ++ γ₀) π *ᵥ y.1 = z := by
        rw [← hzy]
        exact rvPathMatRealInv_mulVec hπ hm (η.1 ++ γ₀) z
      rw [hinv]
      exact hz_pos α
    · intro hpos
      rw [rvSimplexCyl_def, Set.mem_inter_iff, rvCylinder_def]
      refine ⟨hyS, rvPathMatRealInv (η.1 ++ γ₀) π *ᵥ y.1, hpos, ?_⟩
      have hmul : rvPathMatReal (η.1 ++ γ₀) π * rvPathMatRealInv (η.1 ++ γ₀) π = 1 := by
        rw [rvPathMatRealInv_eq]
        exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by
          rw [det_rvPathMatReal hπ hm _]; exact one_ne_zero))
      change rvPathMatReal (η.1 ++ γ₀) π *ᵥ (rvPathMatRealInv (η.1 ++ γ₀) π *ᵥ y.1) = y.1
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  rw [heq]
  refine isOpen_iInter_of_finite fun α ↦ isOpen_Ioi.preimage ?_
  have hcont : Continuous fun y : RvCylCompact π γ₀ ↦
      rvPathMatRealInv (η.1 ++ γ₀) π *ᵥ y.1 :=
    (continuous_mulVec_real (rvPathMatRealInv (η.1 ++ γ₀) π)).comp continuous_subtype_val
  exact (continuous_apply α).comp hcont

lemma ae_mem_iUnion_rvCylOpen {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ∀ᵐ y ∂(rvInvMeasureCyl π γ₀), y ∈ ⋃ η : FirstReturnWord π γ₀, rvCylOpen π γ₀ η := by
  have hinv_ac : rvInvMeasure π γ₀ ≪ rvRefMeasure π γ₀ :=
    (Measure.absolutelyContinuous_of_le
      (rvInvMeasure_le_smul_rvRefMeasure hπ hm hγ₀_pos hunb)).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hae_inv : ∀ᵐ z ∂(rvInvMeasure π γ₀),
      ∃ η : List Bool, IsFirstReturnWord π γ₀ η ∧ z ∈ rvSimplexCyl π (η ++ γ₀) :=
    hinv_ac.ae_le (ae_exists_firstReturnWord_rvRefMeasure hπ hm hunb)
  have hmp : MeasurePreserving (Subtype.val : RvCylCompact π γ₀ → 𝒜 → ℝ)
      (rvInvMeasureCyl π γ₀) (rvInvMeasure π γ₀) :=
    ⟨measurable_subtype_coe, map_val_rvInvMeasureCyl hπ hm hγ₀_pos hunb⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hae_inv] with y ⟨η, hη, hyη⟩
  exact Set.mem_iUnion.mpr ⟨⟨η, hη⟩, hyη⟩

lemma continuousOn_rvNatExtShift_cyl {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hunb : IsUnbordered γ₀) (η : FirstReturnWord π γ₀) :
    ContinuousOn (rvNatExtShift hπ hm hγ₀_loop hunb)
      {x : RvNatExt π γ₀ | x 0 ∈ rvCylOpen π γ₀ η} := by
  classical
  let V : Set (RvNatExt π γ₀) := {x | x 0 ∈ rvCylOpen π γ₀ η}
  rw [continuousOn_pi]
  intro n
  cases n with
  | zero =>
    have hcont_val : ContinuousOn (fun x : RvNatExt π γ₀ ↦
        (rvNatExtShift hπ hm hγ₀_loop hunb x 0).1) V := by
      have heq : Set.EqOn (fun x : RvNatExt π γ₀ ↦ (rvNatExtShift hπ hm hγ₀_loop hunb x 0).1)
          (fun x : RvNatExt π γ₀ ↦ rvProjAction (rvPathMatRealInv η.1 π) (x 0).1) V := by
        intro x hx
        have hxη : (x 0).1 ∈ rvSimplexCyl π (η.1 ++ γ₀) := hx
        have hsub : rvSimplexCyl π (η.1 ++ γ₀) ⊆ rvSimplexCyl π γ₀ := by
          let ws₁ : FirstReturnList π γ₀ 1 :=
            ⟨[η.1], rfl, fun w hw ↦ by simp only [List.mem_singleton] at hw; exact hw ▸ η.2⟩
          simpa [ws₁] using rvSimplexCyl_firstReturnList_subset hπ hm ws₁
        have hx0 : (x 0).1 ∈ rvSimplexCyl π γ₀ := hsub hxη
        change (rvInducedMapCyl hπ hm hunb.1 (x 0)).1 =
          rvProjAction (rvPathMatRealInv η.1 π) (x 0).1
        rw [rvInducedMapCyl_of_mem hπ hm hunb.1 hx0]
        rw [rvSimplexCyl_append_eq_projAction hπ hm η.2.2.1] at hxη
        obtain ⟨y, hy, hy_eq⟩ := hxη
        have hyS : y ∈ rvSimplex 𝒜 := (rvSimplexCyl_def π γ₀ ▸ hy).1
        have hdet : (rvPathMatReal η.1 π).det ≠ 0 := by
          rw [det_rvPathMatReal hπ hm η.1]; exact one_ne_zero
        have hBy : IsPosLengthVec (rvPathMatReal η.1 π *ᵥ y) :=
          isPosLengthVec_mulVec_of_nonneg_det_ne_zero (rvPathMatReal_entry_nonneg η.1 π) hdet hyS.1
        have hLpos : 0 < ietTotalLength (rvPathMatReal η.1 π *ᵥ y) := ietTotalLength_pos_of_pos hBy
        have hinv : rvPathMatRealInv η.1 π *ᵥ rvProjAction (rvPathMatReal η.1 π) y =
            (ietTotalLength (rvPathMatReal η.1 π *ᵥ y))⁻¹ • y := by
          change rvPathMatRealInv η.1 π *ᵥ
            ((ietTotalLength (rvPathMatReal η.1 π *ᵥ y))⁻¹ • (rvPathMatReal η.1 π *ᵥ y)) = _
          rw [Matrix.mulVec_smul, rvPathMatRealInv_mulVec hπ hm η.1]
        have htot : ietTotalLength (rvPathMatRealInv η.1 π *ᵥ
            rvProjAction (rvPathMatReal η.1 π) y) =
            (ietTotalLength (rvPathMatReal η.1 π *ᵥ y))⁻¹ := by
          rw [hinv, ietTotalLength_smul, hyS.2, mul_one]
        have hback : rvProjAction (rvPathMatRealInv η.1 π)
            (rvProjAction (rvPathMatReal η.1 π) y) = y := by
          change (ietTotalLength (rvPathMatRealInv η.1 π *ᵥ
              rvProjAction (rvPathMatReal η.1 π) y))⁻¹ •
            (rvPathMatRealInv η.1 π *ᵥ rvProjAction (rvPathMatReal η.1 π) y) = y
          rw [htot, inv_inv, hinv, smul_smul, mul_inv_cancel₀ hLpos.ne', one_smul]
        rw [← hy_eq, (rvInducedMap_projAction hπ hm hunb.1 η.2 hy).1, hback]
      refine ContinuousOn.congr ?_ heq
      have hlin : Continuous fun x : RvNatExt π γ₀ ↦ rvPathMatRealInv η.1 π *ᵥ (x 0).1 :=
        (continuous_mulVec_real _).comp (continuous_subtype_val.comp (continuous_apply 0))
      have htot : Continuous fun x : RvNatExt π γ₀ ↦
          ietTotalLength (rvPathMatRealInv η.1 π *ᵥ (x 0).1) :=
        continuous_ietTotalLength.comp hlin
      have hne : ∀ x ∈ V, ietTotalLength (rvPathMatRealInv η.1 π *ᵥ (x 0).1) ≠ 0 := by
        intro x hx
        have hxη : (x 0).1 ∈ rvSimplexCyl π (η.1 ++ γ₀) := hx
        rw [rvSimplexCyl_append_eq_projAction hπ hm η.2.2.1] at hxη
        obtain ⟨y, hy, hy_eq⟩ := hxη
        have hyS : y ∈ rvSimplex 𝒜 := (rvSimplexCyl_def π γ₀ ▸ hy).1
        have hdet : (rvPathMatReal η.1 π).det ≠ 0 := by
          rw [det_rvPathMatReal hπ hm η.1]; exact one_ne_zero
        have hLpos : 0 < ietTotalLength (rvPathMatReal η.1 π *ᵥ y) :=
          ietTotalLength_pos_of_pos (isPosLengthVec_mulVec_of_nonneg_det_ne_zero
            (rvPathMatReal_entry_nonneg η.1 π) hdet hyS.1)
        have hinv : rvPathMatRealInv η.1 π *ᵥ (x 0).1 =
            (ietTotalLength (rvPathMatReal η.1 π *ᵥ y))⁻¹ • y := by
          rw [← hy_eq]
          change rvPathMatRealInv η.1 π *ᵥ
            ((ietTotalLength (rvPathMatReal η.1 π *ᵥ y))⁻¹ • (rvPathMatReal η.1 π *ᵥ y)) = _
          rw [Matrix.mulVec_smul, rvPathMatRealInv_mulVec hπ hm η.1]
        rw [hinv, ietTotalLength_smul, hyS.2, mul_one]
        exact inv_ne_zero hLpos.ne'
      have hproj : (fun x : RvNatExt π γ₀ ↦ rvProjAction (rvPathMatRealInv η.1 π) (x 0).1) =
          fun x ↦ (ietTotalLength (rvPathMatRealInv η.1 π *ᵥ (x 0).1))⁻¹ •
            (rvPathMatRealInv η.1 π *ᵥ (x 0).1) := by
        funext x; rw [rvProjAction_def, rvProj_def]
      rw [hproj]
      exact (htot.continuousOn.inv₀ hne).smul hlin.continuousOn
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hcont_val).subtype_mk _)
  | succ m =>
    cases m with
    | zero =>
      refine (continuousOn_const (c := (⟨ULift.up η⟩ : RvWordAtom π γ₀))).congr fun x hx ↦ ?_
      have hW : rvInducedWord π γ₀ (x 0).1 = η.1 := rvInducedWord_of_mem hπ hm hunb.1 η.2 hx
      have hFR : rvInducedFRWord hγ₀_loop hunb (x 0).1 = η := Subtype.ext hW
      change (⟨ULift.up (rvInducedFRWord hγ₀_loop hunb (x 0).1)⟩ : RvWordAtom π γ₀) =
        ⟨ULift.up η⟩
      rw [hFR]
    | succ k =>
      exact (continuous_apply (k + 1)).continuousOn

/-- Distance-based continuous cutoff `χ : RvCylCompact π γ₀ → ℝ` supported inside a closed
subset `W ⊆ ⋃ η ∈ S, U_η` with arbitrarily small weighted complement integral. -/
lemma exists_cutoff_rvCylCompact {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {Φ : RvCylCompact π γ₀ → ℝ} (hΦ_nn : ∀ y, 0 ≤ Φ y)
    (hΦ_int : Integrable Φ (rvInvMeasureCyl π γ₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (FirstReturnWord π γ₀)) (W : Set (RvCylCompact π γ₀))
      (χ : RvCylCompact π γ₀ → ℝ),
      IsClosed W ∧ W ⊆ (⋃ η ∈ S, rvCylOpen π γ₀ η) ∧
      Continuous χ ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ y, y ∉ W → χ y = 0) ∧
      ∫ y, (1 - χ y) * Φ y ∂(rvInvMeasureCyl π γ₀) < ε := by
  classical
  let νc := rvInvMeasureCyl π γ₀
  have _ : IsProbabilityMeasure νc := isProbabilityMeasure_rvInvMeasureCyl hπ hm hγ₀_pos hunb
  have _ : Nonempty (FirstReturnWord π γ₀) := ⟨⟨γ₀, isFirstReturnWord_self hunb hγ₀_loop⟩⟩
  obtain ⟨e_fr, he_surj⟩ := exists_surjective_nat (FirstReturnWord π γ₀)
  let Sseq : ℕ → Finset (FirstReturnWord π γ₀) := fun N ↦ (Finset.range N).image e_fr
  let Useq : ℕ → Set (RvCylCompact π γ₀) := fun N ↦ ⋃ η ∈ Sseq N, rvCylOpen π γ₀ η
  have hUseq_open : ∀ N, IsOpen (Useq N) := fun N ↦
    isOpen_biUnion fun η _ ↦ isOpen_rvCylOpen hπ hm hγ₀_pos η
  have htend_U : Tendsto (fun N ↦ ∫ y, (Useq N)ᶜ.indicator Φ y ∂νc) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _y, (0 : ℝ) ∂νc by simp]
    refine tendsto_integral_of_dominated_convergence Φ ?_ hΦ_int ?_ ?_
    · intro N
      exact hΦ_int.aestronglyMeasurable.indicator (hUseq_open N).measurableSet.compl
    · intro N
      refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ (Useq N)ᶜ
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hΦ_nn y)]
      · rw [Set.indicator_of_notMem hy, norm_zero]; exact hΦ_nn y
    · filter_upwards [ae_mem_iUnion_rvCylOpen hπ hm hγ₀_pos hunb] with y hy
      obtain ⟨η, hyη⟩ := Set.mem_iUnion.mp hy
      obtain ⟨m, rfl⟩ := he_surj η
      refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun N hN ↦ ?_
      have hmem : y ∈ Useq N := Set.mem_biUnion
        (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩) hyη
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) _
  obtain ⟨N₀, hN₀⟩ := (tendsto_order.mp htend_U).2 (ε / 2) (half_pos hε) |>.exists
  let S := Sseq N₀
  let U := Useq N₀
  have hU_open : IsOpen U := hUseq_open N₀
  by_cases hUc : Uᶜ.Nonempty
  · let Km : ℕ → Set (RvCylCompact π γ₀) :=
      fun m ↦ {y | ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Metric.infDist y Uᶜ}
    have hKm_closed : ∀ m, IsClosed (Km m) := fun m ↦
      isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
    have htend_K : Tendsto (fun m ↦ ∫ y, (Km m)ᶜ.indicator Φ y ∂νc)
        atTop (𝓝 (∫ y, Uᶜ.indicator Φ y ∂νc)) := by
      refine tendsto_integral_of_dominated_convergence Φ ?_ hΦ_int ?_ ?_
      · intro m
        exact hΦ_int.aestronglyMeasurable.indicator (hKm_closed m).measurableSet.compl
      · intro m
        refine Eventually.of_forall fun y ↦ ?_
        by_cases hy : y ∈ (Km m)ᶜ
        · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hΦ_nn y)]
        · rw [Set.indicator_of_notMem hy, norm_zero]; exact hΦ_nn y
      · refine Eventually.of_forall fun y ↦ ?_
        by_cases hyU : y ∈ U
        · have hpos : 0 < Metric.infDist y Uᶜ :=
            (Metric.infDist_pos_iff_notMem_closure hUc).mp
              (by rw [hU_open.isClosed_compl.closure_eq]; exact Set.notMem_compl_iff.mpr hyU)
          obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hpos
          rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyU)]
          refine tendsto_atTop_of_eventually_const (i₀ := m₀) fun m hm ↦ ?_
          have hmem : y ∈ Km m := by
            have hle1 : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ((m₀ + 1 : ℕ) : ℝ)⁻¹ :=
              inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
            rw [one_div] at hm₀
            exact hle1.trans (by push_cast; exact hm₀.le)
          exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) _
        · have hyUc : y ∈ Uᶜ := hyU
          have hd0 : Metric.infDist y Uᶜ = 0 := Metric.infDist_zero_of_mem hyUc
          rw [Set.indicator_of_mem hyUc]
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun m _ ↦ ?_
          have hnotK : y ∈ (Km m)ᶜ := by
            simp only [Set.mem_compl_iff, Km, Set.mem_ofPred, hd0, not_le]
            positivity
          exact Set.indicator_of_mem hnotK _
    obtain ⟨m₀, hm₀⟩ :=
      (tendsto_order.mp htend_K).2 ε (lt_trans hN₀ (half_lt_self hε)) |>.exists
    let δ : ℝ := ((m₀ + 1 : ℕ) : ℝ)⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
    let W : Set (RvCylCompact π γ₀) := {y | δ / 2 ≤ Metric.infDist y Uᶜ}
    let χ : RvCylCompact π γ₀ → ℝ :=
      fun y ↦ min 1 (max 0 (2 * Metric.infDist y Uᶜ / δ - 1))
    refine ⟨S, W, χ, isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ), ?_, ?_,
      fun y ↦ ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, ?_, ?_⟩
    · intro y hyW
      have hpos : 0 < Metric.infDist y Uᶜ := lt_of_lt_of_le (half_pos hδ_pos) hyW
      have hnot : y ∉ closure Uᶜ := (Metric.infDist_pos_iff_notMem_closure hUc).mpr hpos
      rw [hU_open.isClosed_compl.closure_eq] at hnot
      exact Set.notMem_compl_iff.mp hnot
    · exact continuous_const.min (continuous_const.max
        (((continuous_const.mul (Metric.continuous_infDist_pt Uᶜ)).div_const δ).sub
          continuous_const))
    · intro y hyW
      have hlt : Metric.infDist y Uᶜ < δ / 2 := not_le.mp hyW
      have hneg : 2 * Metric.infDist y Uᶜ / δ - 1 < 0 := by
        rw [sub_lt_zero, div_lt_one hδ_pos]; linarith
      dsimp only [χ]
      rw [max_eq_left hneg.le, min_eq_right zero_le_one]
    · have hcut_int : Integrable (fun y ↦ (1 - χ y) * Φ y) νc := by
        refine Integrable.mono' hΦ_int
          (((continuous_const.sub (continuous_const.min (continuous_const.max
            (((continuous_const.mul (Metric.continuous_infDist_pt Uᶜ)).div_const δ).sub
              continuous_const)))).aestronglyMeasurable).mul hΦ_int.aestronglyMeasurable) ?_
        refine Eventually.of_forall fun y ↦ ?_
        have h0 : 0 ≤ 1 - χ y := sub_nonneg.mpr (min_le_left _ _)
        have h1 : 1 - χ y ≤ 1 := by linarith [le_min zero_le_one (le_max_left (0 : ℝ)
          (2 * Metric.infDist y Uᶜ / δ - 1))]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (hΦ_nn y))]
        exact mul_le_of_le_one_left (hΦ_nn y) h1
      have hle : ∫ y, (1 - χ y) * Φ y ∂νc ≤ ∫ y, (Km m₀)ᶜ.indicator Φ y ∂νc := by
        refine integral_mono hcut_int
          (hΦ_int.indicator (hKm_closed m₀).measurableSet.compl) fun y ↦ ?_
        by_cases hyK : y ∈ Km m₀
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyK)]
          have hge1 : 1 ≤ 2 * Metric.infDist y Uᶜ / δ - 1 := by
            have h1 : 2 ≤ 2 * Metric.infDist y Uᶜ / δ := by
              rw [le_div_iff₀ hδ_pos]; linarith [show δ ≤ Metric.infDist y Uᶜ from hyK]
            linarith
          have hχ1 : χ y = 1 := by
            dsimp only [χ]
            rw [max_eq_right (le_trans zero_le_one hge1), min_eq_left hge1]
          rw [hχ1, sub_self, zero_mul]
        · rw [Set.indicator_of_mem (Set.mem_compl hyK)]
          have h1 : 1 - χ y ≤ 1 := by
            linarith [le_min zero_le_one (le_max_left (0 : ℝ)
              (2 * Metric.infDist y Uᶜ / δ - 1))]
          exact mul_le_of_le_one_left (hΦ_nn y) h1
      exact lt_of_le_of_lt hle hm₀
  · have hU_univ : U = Set.univ := Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hUc)
    refine ⟨S, Set.univ, fun _ ↦ 1, isClosed_univ, by change Set.univ ⊆ U; rw [hU_univ],
      continuous_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ h ↦ (h trivial).elim, ?_⟩
    simpa using hε

lemma continuous_cutoff_mul {X : Type*} [TopologicalSpace X] {π : PermPair 𝒜}
    {γ₀ : List Bool} {U W : Set (RvCylCompact π γ₀)} (hU : IsOpen U) (hW : IsClosed W)
    (hWU : W ⊆ U) {χ : RvCylCompact π γ₀ → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ y, y ∉ W → χ y = 0) {h : RvNatExt π γ₀ × X → ℝ}
    (hh : ContinuousOn h {p : RvNatExt π γ₀ × X | p.1 0 ∈ U}) :
    Continuous fun p : RvNatExt π γ₀ × X ↦ χ (p.1 0) * h p := by
  have hO₁ : IsOpen {p : RvNatExt π γ₀ × X | p.1 0 ∈ U} :=
    hU.preimage ((continuous_apply 0).comp continuous_fst)
  have hO₂ : IsOpen {p : RvNatExt π γ₀ × X | p.1 0 ∈ Wᶜ} :=
    hW.isOpen_compl.preimage ((continuous_apply 0).comp continuous_fst)
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.1 0 ∈ U
  · have hcont₁ : ContinuousOn (fun q : RvNatExt π γ₀ × X ↦ χ (q.1 0) * h q)
        {q | q.1 0 ∈ U} :=
      ((hχ.comp ((continuous_apply 0).comp continuous_fst)).continuousOn).mul hh
    exact hcont₁.continuousAt (hO₁.mem_nhds hp)
  · have hpW : p.1 0 ∈ Wᶜ := fun hmem ↦ hp (hWU hmem)
    have hcont₂ : ContinuousOn (fun q : RvNatExt π γ₀ × X ↦ χ (q.1 0) * h q)
        {q | q.1 0 ∈ Wᶜ} :=
      continuousOn_const.congr fun q hq ↦ by rw [hχ0 (q.1 0) hq, zero_mul]
    exact hcont₂.continuousAt (hO₂.mem_nhds hpW)

end NatExtTopology

/-! ### 3. Measurable Maximizing Kernel Directions -/

section MaxDirection

private lemma norm_sub_proj1_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (P : Proj1 E) : ‖ContinuousLinearMap.id ℝ E - P.1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  let Q := ContinuousLinearMap.id ℝ E - P.1
  have horth : ⟪P.1 x, Q x⟫_ℝ = 0 := by
    have hQx : Q x = x - P.1 x := rfl
    calc ⟪P.1 x, Q x⟫_ℝ = ⟪x, P.1.adjoint (Q x)⟫_ℝ := (adjoint_inner_right _ _ _).symm
      _ = ⟪x, P.1 (x - P.1 x)⟫_ℝ := by rw [proj1_adjoint_eq, hQx]
      _ = ⟪x, 0⟫_ℝ := by
          congr 1; rw [map_sub]
          change P.1 x - (P.1 ∘L P.1) x = 0
          rw [proj1_idem, sub_self]
      _ = 0 := inner_zero_right _
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hsum : P.1 x + Q x = x := by change P.1 x + (x - P.1 x) = x; abel
  rw [hsum] at hpyth
  have hsq : ‖Q x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg (P.1 x)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma exists_dense_ker_dir_index {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {d : ℕ → E} (hd : DenseRange d) {M : E →L[ℝ] E} (hM : Function.Injective M) (P : Proj1 E) :
    ∃ r : ℕ, (1 / 2 : ℝ) * ‖M ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ *
        ‖(ContinuousLinearMap.id ℝ E - P.1) (d r)‖ <
      ‖M ((ContinuousLinearMap.id ℝ E - P.1) (d r))‖ := by
  let S : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - P.1
  have hN0 : 0 < ‖M ∘L S‖ := norm_comp_sub_proj1_pos hdim hM P
  have hex_v : ∃ v : E, (2 / 3 : ℝ) * ‖M ∘L S‖ * ‖v‖ < ‖(M ∘L S) v‖ := by
    by_contra hall
    push Not at hall
    have hle : ‖M ∘L S‖ ≤ (2 / 3 : ℝ) * ‖M ∘L S‖ :=
      ContinuousLinearMap.opNorm_le_bound (M ∘L S) (by positivity) hall
    linarith
  obtain ⟨v, hv⟩ := hex_v
  have hSv_le : ‖S v‖ ≤ ‖v‖ := by
    calc ‖S v‖ ≤ ‖S‖ * ‖v‖ := S.le_opNorm v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (norm_sub_proj1_le_one P) (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  have hv_mem : (1 / 2 : ℝ) * ‖M ∘L S‖ * ‖S v‖ < ‖M (S v)‖ := by
    have hv_pos : 0 < ‖v‖ := by
      by_contra h0
      have hv0 : v = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
      simp [hv0] at hv
    have h1 : (1 / 2 : ℝ) * ‖M ∘L S‖ * ‖S v‖ ≤ (1 / 2 : ℝ) * ‖M ∘L S‖ * ‖v‖ :=
      mul_le_mul_of_nonneg_left hSv_le (by positivity)
    have h2 : (1 / 2 : ℝ) * ‖M ∘L S‖ * ‖v‖ < (2 / 3 : ℝ) * ‖M ∘L S‖ * ‖v‖ := by
      nlinarith [mul_pos hN0 hv_pos]
    exact lt_of_le_of_lt h1 (lt_trans h2 hv)
  let O : Set E := {u | (1 / 2 : ℝ) * ‖M ∘L S‖ * ‖S u‖ < ‖M (S u)‖}
  have hO_open : IsOpen O :=
    isOpen_lt (continuous_const.mul (S.continuous.norm)) ((M.continuous.comp S.continuous).norm)
  exact hd.exists_mem_open hO_open ⟨v, hv_mem⟩

private lemma proj1_comp_projOfVec_sub_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : Proj1 E) (u : E)
    (hu : (ContinuousLinearMap.id ℝ E - P.1) u ≠ 0) :
    P.1 ∘L (fvProjVec ((ContinuousLinearMap.id ℝ E - P.1) u) hu).1 = 0 := by
  have hPu : P.1 ((ContinuousLinearMap.id ℝ E - P.1) u) = 0 := by
    change P.1 (u - P.1 u) = 0
    rw [map_sub]
    change P.1 u - (P.1 ∘L P.1) u = 0
    rw [proj1_idem, sub_self]
  rw [fvProjVec_val, ContinuousLinearMap.comp_smul, comp_rankOne, hPu]
  ext v
  simp

private lemma measurable_projOfVec_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) (Q₀ : Proj1 E)
    [∀ P : Proj1 E, Decidable ((ContinuousLinearMap.id ℝ E - P.1) u ≠ 0)] :
    Measurable fun P : Proj1 E ↦
      if h : (ContinuousLinearMap.id ℝ E - P.1) u ≠ 0 then
        fvProjVec ((ContinuousLinearMap.id ℝ E - P.1) u) h
      else Q₀ := by
  classical
  let g : Proj1 E → E := fun P ↦ (ContinuousLinearMap.id ℝ E - P.1) u
  have hg_cont : Continuous g :=
    (ContinuousLinearMap.apply ℝ E u).continuous.comp (continuous_const.sub continuous_subtype_val)
  let O : Set (Proj1 E) := {P | g P ≠ 0}
  have hO_open : IsOpen O := isOpen_ne.preimage hg_cont
  let fQ : Proj1 E → Proj1 E := fun P ↦
    if h : (ContinuousLinearMap.id ℝ E - P.1) u ≠ 0 then
      fvProjVec ((ContinuousLinearMap.id ℝ E - P.1) u) h
    else Q₀
  have hcont_O : ContinuousOn fQ O := by
    have hval : ContinuousOn (fun P : Proj1 E ↦
        (‖g P‖ ^ 2)⁻¹ • rankOne ℝ (g P) (g P)) O := by
      have hsc : ContinuousOn (fun P : Proj1 E ↦ (‖g P‖ ^ 2)⁻¹) O :=
        ((hg_cont.norm.pow 2).continuousOn).inv₀ fun P hP ↦
          pow_ne_zero 2 (norm_ne_zero_iff.mpr hP)
      have hrk : ContinuousOn (fun P : Proj1 E ↦ rankOne ℝ (g P) (g P)) O :=
        (continuous_rankOne_self.comp hg_cont).continuousOn
      exact hsc.smul hrk
    have hsub : ContinuousOn (fun P : Proj1 E ↦ (fQ P).1) O :=
      hval.congr fun P hP ↦ by
        have hgP : (ContinuousLinearMap.id ℝ E - P.1) u ≠ 0 := hP
        dsimp only [fQ]
        rw [dite_eq_left_of_eq_true (eq_true hgP), fvProjVec_val]
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hsub).subtype_mk _)
  intro S hS
  have hsplit : fQ ⁻¹' S = (fQ ⁻¹' S ∩ O) ∪ if Q₀ ∈ S then Oᶜ else ∅ := by
    ext P
    by_cases hP : P ∈ O
    · simp [hP]
    · have hnot : ¬ (ContinuousLinearMap.id ℝ E - P.1) u ≠ 0 := hP
      have hfQ_eq : fQ P = Q₀ := by
        dsimp only [fQ]
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
      by_cases hQ : Q₀ ∈ S <;> simp [hfQ_eq, hP, hQ]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · have hmeas_O : Measurable (O.domRestrict fQ) :=
      (continuousOn_iff_continuous_domRestrict.mp hcont_O).measurable
    have hpre : fQ ⁻¹' S ∩ O = Subtype.val '' ((O.domRestrict fQ) ⁻¹' S) := by
      ext P
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists,
        exists_and_right, exists_eq_right, Set.domRestrict_apply]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
    rw [hpre]
    exact (MeasurableEmbedding.subtype_coe hO_open.measurableSet).measurableSet_image.mpr
      (hmeas_O hS)
  · split_ifs
    · exact hO_open.measurableSet.compl
    · exact MeasurableSet.empty

lemma measurable_of_countable_idx {α β γ ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [Countable ι]
    {idx : α → ι} (hidx : ∀ i, MeasurableSet (idx ⁻¹' {i}))
    {P : α → β} (hP : Measurable P)
    {F : ι → β → γ} (hF : ∀ i, Measurable (F i)) :
    Measurable fun x ↦ F (idx x) (P x) := by
  intro S hS
  have hpre : (fun x ↦ F (idx x) (P x)) ⁻¹' S =
      ⋃ i : ι, idx ⁻¹' {i} ∩ P ⁻¹' (F i ⁻¹' S) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨idx x, rfl, hx⟩, fun ⟨i, hi, hx⟩ ↦ hi ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ (hidx i).inter (hP (hF i hS))

private lemma exists_factor_rvInducedWedgeOp_gap {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {g k : ℕ} (hkg : k ≤ g) (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) (n : ℕ) :
    ∃ F : (Fin n → FirstReturnWord π γ₀) →
        (wedgeFund g k hkg →L[ℝ] wedgeFund g k hkg),
      ∀ y : 𝒜 → ℝ, rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y =
        F fun j : Fin n ↦ rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[j.1] y) := by
  induction n with
  | zero =>
    exact ⟨fun _ ↦ ContinuousLinearMap.id ℝ _, fun y ↦
      rvInducedWedgeOp_zero hπ hm hkg e he hγ₀_loop hunb y⟩
  | succ n ih =>
    rcases ih with ⟨F, hF⟩
    refine ⟨fun w ↦ rvWordWedgeOp hπ hm hkg e he (w (Fin.last n)) ∘L
        F (fun j : Fin n ↦ w j.castSucc), fun y ↦ ?_⟩
    rw [rvInducedWedgeOp_add hπ hm hkg e he hγ₀_loop hunb n 1 y, rvInducedWedgeOp_one, hF y]
    rfl

/-- Measurable selection of a rank-one direction `Q y ∈ ker (P_fwd y).1` achieving
`log ‖A_k^{(n)}(y) ∘L (Q y).1‖ ≥ log ‖A_k^{(n)}(y) ∘L (id - (P_fwd y).1)‖ - log 2`. -/
lemma exists_measurable_ker_dir {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    {P_fwd : (𝒜 → ℝ) → Proj1 (wedgeFund g k hkg)} (hPfwd_meas : Measurable P_fwd) (n : ℕ) :
    ∃ Q : (𝒜 → ℝ) → Proj1 (wedgeFund g k hkg), Measurable Q ∧
      (∀ y, (P_fwd y).1 ∘L (Q y).1 = 0) ∧
      (∀ y, Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L
            (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖ - Real.log 2 ≤
          Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L (Q y).1‖) := by
  classical
  let E := wedgeFund g k hkg
  have hdim : 2 ≤ Module.finrank ℝ E := two_le_finrank_wedgeFund hk1 hkg
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Proj1 E))
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let A : (𝒜 → ℝ) → E →L[ℝ] E := rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n
  let good : (𝒜 → ℝ) → ℕ → Prop := fun y r ↦
    (1 / 2 : ℝ) * ‖A y ∘L (ContinuousLinearMap.id ℝ E - (P_fwd y).1)‖ *
        ‖(ContinuousLinearMap.id ℝ E - (P_fwd y).1) (d r)‖ <
      ‖A y ((ContinuousLinearMap.id ℝ E - (P_fwd y).1) (d r))‖
  have hex : ∀ y, ∃ r : ℕ, good y r := fun y ↦
    exists_dense_ker_dir_index hdim hd
      (rvInducedWedgeOp_injective hπ hm hkg e he hγ₀_loop hunb n y) (P_fwd y)
  obtain ⟨Fop, hFop⟩ := exists_factor_rvInducedWedgeOp_gap hπ hm hkg e he hγ₀_loop hunb n
  let idxW : (𝒜 → ℝ) → Fin n → FirstReturnWord π γ₀ :=
    fun y j ↦ rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[j.1] y)
  have hidxW : ∀ w, MeasurableSet (idxW ⁻¹' {w}) := fun w ↦ by
    have heq : idxW ⁻¹' {w} =
        ⋂ j : Fin n, ((rvInducedMap π γ₀)^[j.1]) ⁻¹' (rvInducedWord π γ₀ ⁻¹' {(w j).1}) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, idxW]
      exact ⟨fun h j ↦ congrArg Subtype.val (congrFun h j),
        fun h ↦ funext fun j ↦ Subtype.ext (h j)⟩
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      ((measurable_rvInducedMap hπ hm hunb.1).iterate j.1)
        (measurableSet_preimage_rvInducedWord hπ hm hunb.1 {(w j).1})
  have hgood_meas : ∀ r : ℕ, MeasurableSet {y | good y r} := fun r ↦ by
    let lhs : (𝒜 → ℝ) → ℝ := fun y ↦
      (1 / 2 : ℝ) * ‖A y ∘L (ContinuousLinearMap.id ℝ E - (P_fwd y).1)‖ *
        ‖(ContinuousLinearMap.id ℝ E - (P_fwd y).1) (d r)‖
    let rhs : (𝒜 → ℝ) → ℝ := fun y ↦
      ‖A y ((ContinuousLinearMap.id ℝ E - (P_fwd y).1) (d r))‖
    have hlhs : Measurable lhs := by
      let Flhs : (Fin n → FirstReturnWord π γ₀) → Proj1 E → ℝ := fun w P ↦
        (1 / 2 : ℝ) * ‖Fop w ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ *
          ‖(ContinuousLinearMap.id ℝ E - P.1) (d r)‖
      have heq : lhs = fun y ↦ Flhs (idxW y) (P_fwd y) := funext fun y ↦ by
        dsimp only [lhs, Flhs, A]; rw [hFop y]
      rw [heq]
      refine measurable_of_countable_idx hidxW hPfwd_meas (F := Flhs) fun w ↦ ?_
      have hc1 : Continuous fun P : Proj1 E ↦
          ‖Fop w ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ :=
        ((compL ℝ E E E (Fop w)).continuous.comp (continuous_const.sub continuous_subtype_val)).norm
      have hc2 : Continuous fun P : Proj1 E ↦
          ‖(ContinuousLinearMap.id ℝ E - P.1) (d r)‖ :=
        ((ContinuousLinearMap.apply ℝ E (d r)).continuous.comp
          (continuous_const.sub continuous_subtype_val)).norm
      exact ((continuous_const.mul hc1).mul hc2).measurable
    have hrhs : Measurable rhs := by
      let Frhs : (Fin n → FirstReturnWord π γ₀) → Proj1 E → ℝ := fun w P ↦
        ‖Fop w ((ContinuousLinearMap.id ℝ E - P.1) (d r))‖
      have heq : rhs = fun y ↦ Frhs (idxW y) (P_fwd y) := funext fun y ↦ by
        dsimp only [rhs, Frhs, A]; rw [hFop y]
      rw [heq]
      refine measurable_of_countable_idx hidxW hPfwd_meas (F := Frhs) fun w ↦ ?_
      have hc : Continuous fun P : Proj1 E ↦
          ‖Fop w ((ContinuousLinearMap.id ℝ E - P.1) (d r))‖ :=
        ((Fop w).continuous.comp ((ContinuousLinearMap.apply ℝ E (d r)).continuous.comp
          (continuous_const.sub continuous_subtype_val))).norm
      exact hc.measurable
    exact measurableSet_lt hlhs hrhs
  let rOf : (𝒜 → ℝ) → ℕ := fun y ↦ Nat.find (hex y)
  have hrOf_meas : ∀ r : ℕ, MeasurableSet (rOf ⁻¹' {r}) := fun r ↦ by
    have heq : rOf ⁻¹' {r} = {y | good y r} ∩ ⋂ j : Fin r, {y | good y j.1}ᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred,
        Set.mem_iInter, Set.mem_compl_iff, rOf]
      rw [Nat.find_eq_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ h2 j.1 j.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 ⟨j, hj⟩⟩⟩
    rw [heq]
    exact (hgood_meas r).inter (MeasurableSet.iInter fun j ↦ (hgood_meas j.1).compl)
  let mkQ : ℕ → Proj1 E → Proj1 E := fun r P ↦
    if h : (ContinuousLinearMap.id ℝ E - P.1) (d r) ≠ 0 then
      fvProjVec ((ContinuousLinearMap.id ℝ E - P.1) (d r)) h
    else Q₀
  let Q : (𝒜 → ℝ) → Proj1 E := fun y ↦ mkQ (rOf y) (P_fwd y)
  have hQ_meas : Measurable Q :=
    measurable_of_countable_idx hrOf_meas hPfwd_meas (F := mkQ) fun r ↦
      measurable_projOfVec_sub (d r) Q₀
  have hne_w : ∀ y, (ContinuousLinearMap.id ℝ E - (P_fwd y).1) (d (rOf y)) ≠ 0 := by
    intro y h0
    have hspec : good y (rOf y) := Nat.find_spec (hex y)
    dsimp only [good] at hspec
    rw [h0, norm_zero, mul_zero, map_zero, norm_zero] at hspec
    exact lt_irrefl 0 hspec
  refine ⟨Q, hQ_meas, fun y ↦ ?_, fun y ↦ ?_⟩
  · have hQ_eq : Q y = fvProjVec ((ContinuousLinearMap.id ℝ E - (P_fwd y).1) (d (rOf y)))
        (hne_w y) := by
      dsimp only [Q, mkQ]; rw [dite_eq_left_of_eq_true (eq_true (hne_w y))]
    rw [hQ_eq]
    exact proj1_comp_projOfVec_sub_eq_zero (P_fwd y) (d (rOf y)) (hne_w y)
  · have hspec : good y (rOf y) := Nat.find_spec (hex y)
    set w := (ContinuousLinearMap.id ℝ E - (P_fwd y).1) (d (rOf y))
    have hw0 : w ≠ 0 := hne_w y
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hQ_eq : Q y = fvProjVec w hw0 := by
      dsimp only [Q, mkQ]; rw [dite_eq_left_of_eq_true (eq_true hw0)]
    have hnorm_Q : ‖A y ∘L (Q y).1‖ = ‖A y w‖ / ‖w‖ := by
      rw [hQ_eq, norm_comp_proj1_of_unit (A y) (norm_smul_inv_norm hw0) rfl, map_smul, norm_smul]
      simp [div_eq_inv_mul]
    have hN0 : 0 < ‖A y ∘L (ContinuousLinearMap.id ℝ E - (P_fwd y).1)‖ :=
      norm_comp_sub_proj1_pos hdim
        (rvInducedWedgeOp_injective hπ hm hkg e he hγ₀_loop hunb n y) (P_fwd y)
    have hge : ‖A y ∘L (ContinuousLinearMap.id ℝ E - (P_fwd y).1)‖ / 2 ≤ ‖A y ∘L (Q y).1‖ := by
      rw [hnorm_Q, le_div_iff₀ hwn]
      have hspec' : (1 / 2 : ℝ) * ‖A y ∘L (ContinuousLinearMap.id ℝ E - (P_fwd y).1)‖ * ‖w‖ <
          ‖A y w‖ := hspec
      linarith
    have hlog := Real.log_le_log (half_pos hN0) hge
    rwa [Real.log_div hN0.ne' two_ne_zero] at hlog

end MaxDirection


end Dynamics
